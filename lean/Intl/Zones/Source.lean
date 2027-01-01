import Std.Data.HashMap
import Intl.Text

/-!
# The source files of the time zone database

The lines of the IANA Time Zone Database (`Rule`, `Zone` and `Link`) as Lean values, as the manual of its compiler `zic` describes them (section FILES). What they say of an instant is for
`Intl.Zones.Transitions`.
-/

namespace Intl.Zones

/-- The files of a version, each as its lines without remarks. -/
structure Source where
  version : String
  /-- The regions, `etcetera`, `factory` and `backward`. -/
  main : List String
  backzone : String
  zoneTab : String

/-! ## Fields and keywords -/

/-- What stands between fields: space, form feed, carriage return, newline, tab and vertical tab. -/
def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

/-- The fields of a line that has quotation marks, from the characters that are left: `field` is the one that has begun, its last character first. White space and `#` in quotation marks are of the field.
Marks that nothing closes make a line that nobody can read. -/
def quotedFields : (cs : List Char) → (field : Option (List Char)) → (isQuoted : Bool) → Option (List String)
  | [], field, isQuoted => if isQuoted then none else some (field.map fun cs => String.ofList cs.reverse).toList
  | c :: cs, field, isQuoted =>
    if c == '"' then quotedFields cs (some (field.getD [])) (!isQuoted)
    else if isQuoted then quotedFields cs (some (c :: field.getD [])) true
    else if c == '#' then some (field.map fun cs => String.ofList cs.reverse).toList
    else if isSpace c then (quotedFields cs none false).map ((field.map fun cs => String.ofList cs.reverse).toList ++ ·)
    else quotedFields cs (some (c :: field.getD [])) false

/-- The fields of a line, without a remark; `none` when a quotation mark is alone. -/
def fields? (line : String) : Option (List String) :=
  if line.toList.contains '"' then quotedFields line.toList none false
  else some ((((line.splitOn "#").headD "").splitToList isSpace).filter (· != ""))

def fields (line : String) : List String := (fields? line).getD []

/-- Which word of a table a field is. A beginning of a word does for it where no other has the same, and case has no meaning: `Ja` is January, and `j` is nothing. -/
def keyword (table : List String) (word : String) : Option Nat :=
  let word := word.toLower
  match table.idxOf? word with
  | some i => some i
  | none => match table.zipIdx.filter fun (own, _) => own.startsWith word with
    | [(_, i)] => some i
    | _ => none

def weekdays : List String := ["sunday", "monday", "tuesday", "wednesday", "thursday", "friday", "saturday"]
def months : List String :=
  ["january", "february", "march", "april", "may", "june", "july", "august", "september", "october", "november", "december"]

/-! ## Times and days -/

/-- Whose clock a time of a line is on. -/
inductive Clock where
  /-- What clocks show: with daylight saving time. -/
  | wall
  | standard
  | universal
deriving DecidableEq, Repr, Inhabited

/-- A time of a day in seconds, on some clock. -/
structure Time where
  seconds : Int
  clock : Clock
deriving DecidableEq, Repr, Inhabited

/-- A year, which can have a sign in front. -/
def readYear (s : String) : Option Int := match s.toList with
  | '-' :: digits => (readNumber (String.ofList digits)).map fun n => -(Int.ofNat n)
  | '+' :: digits => (readNumber (String.ofList digits)).map Int.ofNat
  | _ => (readNumber s).map Int.ofNat

/-- Seconds with a fraction, `45.50`, to the nearest second, and to the even one in the middle between two. -/
def readSeconds (s : String) : Option Nat :=
  match s.splitOn "." with
  | [whole] => readNumber whole
  | [whole, fraction] => do
    let (n, part, unit) := (← readNumber whole, ← readNumber fraction, 10 ^ fraction.length)
    some (if unit < 2 * part || (2 * part == unit && n % 2 == 1) then n + 1 else n)
  | _ => none

/-- An amount of time such as `2`, `-1:30` or `0:29:45.50`, in seconds; `-` is none. Hours can be more than 24, and minutes and seconds go up to 59, or 60 for a second. -/
def readAmount (s : String) : Option Int :=
  if s == "-" || s == "" then some 0
  else
    let isNegative := s.startsWith "-"
    let seconds := match (if isNegative then (s.drop 1).toString else s).splitOn ":" with
      | [h] => (readNumber h).map (· * 3600)
      | [h, m] => do let m ← readNumber m; if m < 60 then some ((← readNumber h) * 3600 + m * 60) else none
      | [h, m, s] => do let (m, s) := (← readNumber m, ← readSeconds s); if m < 60 && s ≤ 60 then some ((← readNumber h) * 3600 + m * 60 + s) else none
      | _ => none
    seconds.map fun n => if isNegative then -(Int.ofNat n) else Int.ofNat n

/-- An AT field: a time with the letter of its clock, such as `2:00s`. Without one it is what clocks show. -/
def readTime (s : String) : Option Time :=
  let (amount, clock) := match s.toList.getLast?.map Char.toLower with
    | some 'w' => ((s.dropEnd 1).toString, Clock.wall)
    | some 's' => ((s.dropEnd 1).toString, .standard)
    | some 'u' | some 'g' | some 'z' => ((s.dropEnd 1).toString, .universal)
    | _ => (s, .wall)
  (readAmount amount).map fun seconds => { seconds, clock }

/-- A SAVE field: how far the clocks are ahead of standard time, and whether that is daylight saving time. A letter `s` or `d` says it, and without one it is whenever the amount is not 0. -/
def readSave (s : String) : Option (Int × Bool) :=
  match s.toList.getLast? with
  | some 's' => (readAmount (s.dropEnd 1).toString).map (·, false)
  | some 'd' => (readAmount (s.dropEnd 1).toString).map (·, true)
  | _ => (readAmount s).map fun seconds => (seconds, seconds != 0)

/-- Which day of a month: a number, the last Sunday, the first Sunday on or after a day, or the last one on or before it. -/
inductive Day where
  | number (n : Nat)
  | last (weekday : Nat)
  | onOrAfter (weekday n : Nat)
  | onOrBefore (weekday n : Nat)
deriving DecidableEq, Repr, Inhabited

/-- An ON field. -/
def readDay (s : String) : Option Day :=
  let number (s : String) : Option Nat := (readNumber s).filter fun n => 1 ≤ n && n ≤ 31
  if s.toLower.startsWith "last" then (keyword weekdays (s.drop 4).toString).map .last
  else match s.splitOn ">=", s.splitOn "<=" with
    | [day, n], _ => do some (.onOrAfter (← keyword weekdays day) (← number n))
    | _, [day, n] => do some (.onOrBefore (← keyword weekdays day) (← number n))
    | _, _ => (number s).map .number

/-- An IN field: the number of a month, from 1. -/
def readMonth (s : String) : Option Nat := (keyword months s).map (· + 1)

/-! ## Lines -/

/-- `Rule NAME FROM TO - IN ON AT SAVE LETTER/S`: when the clocks of the zones with these rules change, and by how much they are ahead then. -/
structure Rule where
  first : Int
  /-- `none` for a rule that goes on. -/
  last : Option Int
  month : Nat
  day : Day
  time : Time
  save : Int
  /-- Whether the time is daylight saving time then. -/
  isDaylight : Bool
  letters : String
deriving Repr, Inhabited

/-- What a line of a zone says of daylight saving time. -/
inductive Saving where
  | none
  | fixed (seconds : Int) (isDaylight : Bool)
  | rules (name : String)
deriving DecidableEq, Repr, Inhabited

/-- Until when a line of a zone holds. -/
structure Until where
  year : Int
  month : Nat
  day : Day
  time : Time
deriving Repr, Inhabited

/-- A line of a zone: `STDOFF RULES FORMAT [UNTIL]`. -/
structure Era where
  offset : Int
  saving : Saving
  format : String
  ends : Option Until
deriving Repr, Inhabited

structure Zone where
  name : String
  eras : List Era
deriving Repr, Inhabited

/-- A name of rules begins with neither a digit nor a sign: `RULES` of a zone can have an amount in its place. -/
def isRuleName (name : String) : Bool := name.toList.head?.any fun c => !(c.isDigit || c == '-' || c == '+')

/-- A name of a zone has no part that is empty, `.` or `..`: it is the path of a file. -/
def isZoneName (name : String) : Bool := (name.splitOn "/").all fun part => part != "" && part != "." && part != ".."

/-- The first year of a rule. ICU's file has the word `minimum` there, which the manual no longer names: it is treated as the year 1900, as the file `NEWS` of the database's code says (Release 2024a, "Changes to code"). It was first seen in
`zic.c`. -/
def readFirstYear (s : String) : Option Int := if keyword ["minimum"] s == some 0 then some 1900 else readYear s

/-- The fields of a rule behind the word `Rule`. -/
def readRule : List String → Option (String × Rule)
  | [name, first, last, _, month, day, time, save, letters] => do
    let first ← readFirstYear first
    let last ← match keyword ["maximum", "only"] last with
      | some 0 => some none
      | some _ => some (some first)
      | none => (readYear last).map some
    let (save, isDaylight) ← readSave save
    if !isRuleName name || last.any (· < first) then none
    else some (name, { first, last, month := ← readMonth month, day := ← readDay day, time := ← readTime time, save, isDaylight, letters := if letters == "-" then "" else letters })
  | _ => none

/-- An UNTIL field, which has up to four: what is missing at its end is the earliest that it can be. -/
def readUntil : List String → Option (Option Until)
  | [] => some none
  | year :: rest => do
    let month ← match rest with
      | month :: _ => readMonth month
      | [] => some 1
    let day ← match rest with
      | _ :: day :: _ => readDay day
      | _ => some (.number 1)
    let time ← match rest with
      | [_, _, time] => readTime time
      | _ :: _ :: _ :: _ => none
      | _ => some { seconds := 0, clock := .wall }
    some (some { year := ← readYear year, month, day, time })

/-- The fields of a line of a zone behind its name, or of the line that goes on with it. -/
def readEra : List String → Option Era
  | offset :: saving :: format :: ends => do
    let saving := if saving == "-" then Saving.none else match readSave saving with
      | some (seconds, isDaylight) => .fixed seconds isDaylight
      | none => .rules saving
    some { offset := ← readAmount offset, saving, format, ends := ← readUntil ends }
  | _ => none

/-- What some files say, all together. -/
structure Lines where
  rules : Std.HashMap String (List Rule) := ∅
  zones : List Zone := []
  /-- The name of a link and what it links to. -/
  links : List (String × String) := []
  /-- Whether the next line goes on with the last zone, for that has an end. -/
  isOpen : Bool := false
  /-- The lines that are none of these three. -/
  refused : List String := []

/-- Read a line behind others. The lines of a zone after the first have no name of their own, and a line without fields says nothing. -/
def Lines.addLine (all : Lines) (line : String) : Lines :=
  let refused : Lines := { all with refused := line :: all.refused }
  match fields? line with
  | none => refused
  | some [] => all
  | some (word :: rest) =>
    if all.isOpen then match readEra (word :: rest), all.zones with
      | some era, zone :: zones => { all with zones := { zone with eras := zone.eras ++ [era] } :: zones, isOpen := era.ends.isSome }
      | _, _ => refused
    else match keyword ["rule", "zone", "link"] word, rest with
      | some 0, rest => match readRule rest with
        | some (name, rule) => { all with rules := all.rules.insert name (rule :: (all.rules[name]?.getD [])) }
        | none => refused
      | some 1, name :: rest => match readEra rest with
        | some era => if isZoneName name then { all with zones := { name, eras := [era] } :: all.zones, isOpen := era.ends.isSome } else refused
        | none => refused
      | some 2, [target, name] => if isZoneName name then { all with links := (name, target) :: all.links } else refused
      | _, _ => refused

/-- Read a file behind others: its lines can be in any order but for those that go on with a zone. -/
def Lines.add (all : Lines) (file : String) : Lines := (file.splitOn "\n").foldl Lines.addLine all

/-- The zones, links and rules of the main files. -/
def Source.lines (s : Source) : Lines := s.main.foldl Lines.add {}

end Intl.Zones
