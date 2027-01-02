import Intl.Zones.Transitions
import Std.Data.HashSet

/-!
# The time zones of an implementation

The names of the time zone database with the offsets that they stand for, and which name is the primary one of each (ECMA-402 §6.5.1).
-/

namespace Intl.Zones

/-- What the files of a database say of countries. -/
structure Countries where
  /-- The country of a zone in `zone.tab`. -/
  table : Std.HashMap String String
  /-- What a name stands for in `backzone`. -/
  older : Std.HashMap String String
  /-- The zone of any other link. -/
  targets : Std.HashMap String String

/-- The countries of zones, as the files of the database tell them: a zone of `zone.tab` is in the one of its line. A name that stands for another one in `backzone` is in the country
of that, and any other link in that of its zone. -/
def Source.countries (s : Source) : Countries :=
  let table := ((s.zoneTab.splitOn "\n").filterMap fun line => match line.splitOn "\t" with
    | code :: _ :: zone :: _ => some (zone, code)
    | _ => none).foldl (init := (∅ : Std.HashMap String String)) fun all (zone, code) => all.insert zone code
  let older := (s.backzone.splitOn "\n").foldl (init := (∅ : Std.HashMap String String)) fun all line =>
    match fields (if line.startsWith "#PACKRATLIST zone.tab " then ((line.splitOn "zone.tab ")[1]?).getD "" else line) with
    | "Link" :: zone :: name :: _ => all.insert name zone
    | _ => all
  let targets := (s.lines.links).foldl (init := (∅ : Std.HashMap String String)) fun all (name, zone) => all.insert name zone
  { table, older, targets }

/-- The country of a zone or a link. ECMA-402 names the one exception itself (§6.5.1, the note on `zone.tab`): `backzone` leads from Jan Mayen to another country. -/
def Countries.of (c : Countries) (name : String) : Option String :=
  if name == "Atlantic/Jan_Mayen" then some "SJ"
  else c.table[name]? <|> (c.older[name]? >>= (c.table[·]?)) <|> (c.targets[name]? >>= (c.table[·]?))

/-- What the names need beside the database. -/
structure Naming where
  /-- The country in which a zone is. -/
  countryOf : String → Option String
  /-- The names that are too new to be used yet, with those that they replace. -/
  renamed : List (String × String) := []
  /-- Zones that an implementation calls by the name of another one, though it has clocks for them. -/
  merged : List (String × String) := []
  /-- Zones that are links to others in an implementation. -/
  linked : List (String × String) := []
  /-- The zones that an implementation does not have. -/
  refused : List String := []
  /-- The zones that only a formatter of an implementation has. -/
  hidden : List String := []

/-- A version of the database, ready to be asked. -/
structure Database where
  source : Source
  naming : Naming
  /-- Every name of a zone or a link, in the order of its code units. -/
  names : List String
  /-- What a link is another name of. -/
  target : String → Option String
  /-- When the clocks of a zone or a link change. -/
  find : String → Option Timeline
  /-- The primary name of each name. -/
  primary : String → Option String

/-- The lines of a file of the database that §6.5.1 reads. -/
def Source.file (s : Source) (name : String) : List String :=
  if name == "zone.tab" then s.zoneTab.splitOn "\n" else if name == "backzone" then s.backzone.splitOn "\n" else []

/-- The fields of a line of `zone.tab`: country codes, coordinates, the name of a zone. -/
def tableFields (line : String) : List String := line.splitOn "\t"

/-- The primary name of an identifier (§6.5.1, the steps of AvailableNamedTimeZoneIdentifiers). -/
def primaryName (s : Source) (target : String → Option String) (naming : Naming) (identifier : String) : String :=
  let table := s.file "zone.tab"
  let zoneOf (line : String) : Option String := (tableFields line)[2]?
  let name := match target identifier with
    | none => (naming.merged.lookup identifier).getD identifier
    | some zone =>
      if table.any fun line => zoneOf line == some identifier then identifier
      else if zone.startsWith "Etc/" then zone
      else
        let country := naming.countryOf identifier
        if country == naming.countryOf zone then zone
        else
          let own := table.filter fun line => country.any fun c => (((tableFields line).headD "").splitOn ",").contains c
          match own with
          | [line] => (zoneOf line).getD zone
          | _ =>
            let links := (s.file "backzone").filterMap fun line =>
              if line.startsWith "Link " || line.startsWith "#PACKRATLIST zone.tab Link " then
                match fields ((line.splitOn "Link ")[1]?.getD "") with
                | from_ :: to :: _ => some (to, from_)
                | _ => none
              else none
            (links.lookup identifier).getD zone
  let name := if ["Etc/UTC", "Etc/GMT", "GMT"].contains name then "UTC" else name
  (naming.renamed.lookup name).getD name

def Database.of (source : Source) (naming : Naming) : Database :=
  let lines := source.lines
  let rules (name : String) : List Rule := (lines.rules[name]?).getD []
  let zones := lines.zones.foldl (init := (∅ : Std.HashMap String (Thunk Timeline))) fun all z =>
    all.insert z.name (Thunk.mk fun _ => z.timeline rules)
  let targets := (lines.links ++ naming.linked).foldl (init := (∅ : Std.HashMap String String)) fun all (name, target) => all.insert name target
  -- A link can lead to another one.
  let rec follow : (fuel : Nat) → String → String
    | 0, name => name
    | fuel + 1, name => match targets[name]? with
      -- [zic(8): FILES/102]
      | some target => follow fuel target
      | none => name
  let target (name : String) : Option String := if targets.contains name then some (follow targets.size name) else none
  let names := ((lines.zones.map (·.name) ++ lines.links.map (·.1)).filter fun name => !naming.refused.contains name && !naming.hidden.contains name).mergeSort (· ≤ ·)
  let primary := names.foldl (init := (∅ : Std.HashMap String (Thunk String))) fun all name =>
    all.insert name (Thunk.mk fun _ => primaryName source target naming name)
  { source, naming, names, target
    -- [zic(8): EXTENDED-EXAMPLE/4, 6; FILES/102]
    find := fun name => if naming.refused.contains name then none else (zones[follow targets.size name]?).map (·.get)
    primary := fun name => (primary[name]?).map (·.get) }

/-- The offset of a zone at an instant, in seconds. -/
def Database.at? (d : Database) (name : String) (seconds : Int) : Option Transition := (d.find name).map (transitionAt · seconds)

end Intl.Zones
