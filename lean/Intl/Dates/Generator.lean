import Intl.Dates.Pattern
import Intl.Locales

/-!
# The pattern for a request

Which pattern a locale has for the fields that somebody asks for, by the algorithm of UTS #35 Part 4 (`#availableFormats_appendItems`): the closest skeleton that the data has,
adjusted to the request; a date and a time that are found one by one and joined; and fields that no pattern has, put behind it.

What the text leaves open is as ICU has it, whose `DateTimePatternGenerator` the engines use: which of two patterns is taken that are as close, and in which order missing fields come.
-/

namespace Intl.Dates

open Data (Path Step Element)

/-- A pattern with the skeleton that it is there for. -/
structure Available where
  skeleton : Skeleton
  items : List Item
  /-- Whether the data has the skeleton, and not only the pattern. -/
  isNamed : Bool := false
deriving Repr, Inhabited

/-- What a locale has for a calendar, as `Generator.best` needs it. -/
structure Generator where
  available : List Available
  /-- What puts a missing field behind a pattern, by the name of its request. -/
  append : String → Option String
  /-- The name of a field, as `append` takes it for `{2}`. -/
  nameOf : Kind → String
  /-- The pattern that joins a date and a time, by the length of the date: `full`, `long`, `medium` or `short`. -/
  glue : String → String
  /-- What stands between the seconds and their fraction. -/
  decimal : String

/-- What the data calls the request for a field. -/
def requestName : Kind → String
  | .era => "Era"
  | .year => "Year"
  | .quarter => "Quarter"
  | .month => "Month"
  | .week => "Week"
  | .day => "Day"
  | .weekday => "Day-Of-Week"
  | .period => "Period"
  | .hour => "Hour"
  | .minute => "Minute"
  | .second => "Second"
  | .fraction => "Fraction"
  | .zone => "Timezone"

/-- A skeleton as it is matched: of two fields of a kind the last one counts, as in `r(U)`, a year with its number and its name in a cycle; hours up to 12 have a period of the day, hours up to 24 have none, and a fraction behind minutes has
seconds. -/
def Skeleton.whole (s : Skeleton) : Skeleton :=
  let s : Skeleton := s.reverse.foldl (init := []) fun all f => if f.kind.isSome && all.any fun g => g.kind == f.kind then all else f :: all
  let isTwelve := (s.find .hour).map fun f => f.letter == 'h' || f.letter == 'K'
  let s := match isTwelve with
    | some true => if (s.find .period).isNone then s ++ [{ letter := 'a', length := 1 }] else s
    | some false => s.filter fun f => !f.isKind .period
    | none => s
  if (s.find .minute).isSome && (s.find .fraction).isSome && (s.find .second).isNone then s ++ [{ letter := 's', length := 1 }] else s

/-! ## Finding the closest one -/

/-- A match: the pattern, how far it is from the request, and the fields that it does not have. -/
structure Match where
  found : Available
  distance : Nat
  missing : List Kind
deriving Inhabited

/-- How an available pattern fits a request; `none` when it has a field that nobody asked for. -/
def matchOf (request : Skeleton) (a : Available) : Option Match :=
  let kinds := a.skeleton.filterMap (·.kind)
  if kinds.any fun k => (request.find k).isNone then none
  else
    let distance := (kinds.filterMap fun k => do some (distance (← request.find k) (← a.skeleton.find k))).sum
    some { found := a, distance, missing := (request.filterMap (·.kind)).filter (!kinds.contains ·) }

/-- A set of fields as a number that is larger the later the last field is. -/
def weightOf (kinds : List Kind) : Nat := (kinds.map fun k => 2 ^ k.index).sum

/-- Is a match better than an earlier one: with fewer missing fields, then closer, then with those missing that come late? -/
def Match.isBetter (a b : Match) : Bool :=
  if a.missing.length != b.missing.length then a.missing.length < b.missing.length
  else if a.distance != b.distance then a.distance < b.distance
  else weightOf b.missing < weightOf a.missing

def bestMatch (request : Skeleton) (all : List Available) : Option Match :=
  all.foldl (init := none) fun best a => match matchOf request a, best with
    | none, best => best
    | some m, none => some m
    | some m, some best => if m.isBetter best then some m else some best

/-! ## Adjusting it -/

/-- A pattern whose fields are as wide as the request asks for (`#Matching_Skeletons`). A field keeps its width where the data has the skeleton of the pattern and this field has the width there that
is asked for, or where a number would become a word or a word a number. Minutes and seconds keep theirs, and so do hours unless `hours` says that somebody asked for their width. -/
def adjust (hours : Bool) (request : Skeleton) (a : Available) : List Item :=
  a.items.map fun
    | .literal t => .literal t
    | .field f => match f.kind.bind fun k => (request.find k).map (k, ·) with
      | none => .field f
      | some (k, r) =>
        let wanted := if r.letter == 'E' && r.length < 3 then 3 else r.length
        let keeps := k == .minute || k == .second || (k == .hour && !hours) || a.isNamed && ((a.skeleton.find k).any (·.length == r.length) || f.isNumber != r.isNumber)
        let letter := if [.hour, .month, .weekday].contains k || k == .year && r.letter != 'Y' then f.letter else r.letter
        .field { letter, length := if keeps then f.length else wanted }

/-- A pattern with a fraction behind its seconds. -/
def withFraction (decimal : String) (fraction : Field) (items : List Item) : List Item :=
  items.flatMap fun
    | .field f => if f.isKind .second then [.field f, .literal decimal, .field fraction] else [.field f]
    | i => [i]

/-! ## Putting patterns together -/

/-- Items in the places of the characters of a pattern. -/
def fillIn (places : List (Char × List Item)) : List (Char × Bool) → List Item
  | ('{', false) :: (d, false) :: ('}', false) :: cs => ((places.lookup d).getD []) ++ fillIn places cs
  | (c, isQuoted) :: cs => addItem c isQuoted (fillIn places cs)
  | [] => []

/-- Put items in the places of a pattern such as `{1}, {0}`; the rest of it is a pattern like any other. -/
def fillPlaces (pattern : String) (places : List (Char × List Item)) : List Item := fillIn places (Numbers.readQuotes false pattern.toList)

/-- Put the fields that a pattern does not have behind it: the closest pattern for all of them, then the one for those that this one does not have, and so on. -/
def Generator.appendMissing (g : Generator) (hours : Bool) (request : Skeleton) : (fuel : Nat) → (items : List Item) → (missing : List Kind) → List Item
  | 0, items, _ => items
  | fuel + 1, items, missing =>
    if missing.isEmpty then items
    else if missing == [.fraction] && (request.find .second).isSome then match request.find .fraction with
      | some f => withFraction g.decimal f items
      | none => items
    else match bestMatch (request.filter fun f => f.kind.any missing.contains) g.available with
      | none => items
      | some m =>
        let found := missing.filter (!m.missing.contains ·)
        match found.foldl (fun last k => if last.all (·.index < k.index) then some k else last) none with
        | none => items
        | some last =>
          let own := adjust hours request m.found
          let items := match g.append (requestName last) with
            | some pattern => fillPlaces pattern [('0', items), ('1', own), ('2', [.literal (g.nameOf last)])]
            | none => items
          g.appendMissing hours request fuel items m.missing

/-- The pattern for some fields of a date alone or of a time alone. -/
def Generator.part (g : Generator) (request : Skeleton) (hours : Bool := true) : List Item :=
  match bestMatch request g.available with
  | none => []
  | some m => g.appendMissing hours request 13 (adjust hours request m.found) m.missing

/-- Which of the patterns that join a date and a time is taken for a date (`#Missing_Skeleton_Fields`, step 3). -/
def glueLength (date : Skeleton) : String :=
  match date.find .month with
  | some month =>
    if month.length == 4 then (if (date.find .weekday).isSome then "full" else "long") else if month.length == 3 then "medium" else "short"
  | none => "short"

/-- The pattern for a request. -/
def Generator.best (g : Generator) (request : Skeleton) (hours : Bool := true) : List Item :=
  let request := request.whole
  match bestMatch request g.available with
  | some { found, missing := [], .. } => adjust hours request found
  | _ =>
    let date := request.filter fun f => f.kind.any (·.isOfDate)
    let time := request.filter fun f => f.kind.any (!·.isOfDate)
    if time.isEmpty then g.part date hours
    else if date.isEmpty then g.part time hours
    else fillPlaces (g.glue (glueLength date)) [('0', g.part time hours), ('1', g.part date hours)]

/-! ## The patterns of a locale in their order -/

/-- The fields that are a pattern of their own. -/
def ownFields : List Char := ['G', 'y', 'Q', 'M', 'w', 'E', 'd', 'a', 'H', 'm', 's', 'S', 'v']

/-- What two skeletons have in common that differ in the width of numbers alone. -/
def Skeleton.base (s : Skeleton) : List (Nat × Char × Nat) :=
  (s.filterMap fun f => f.kind.map fun k => (k.index, f.letter, if f.isNumber then 0 else widthOfWord f.length)).mergeSort fun x y => x.1 ≤ y.1

/-- A skeleton by its places on the scale that distances are measured on. -/
def Skeleton.scales (s : Skeleton) : List (Nat × Int) :=
  (s.filterMap fun f => f.kind.map fun k => (k.index, f.scale)).mergeSort fun x y => x.1 ≤ y.1

/-- The patterns that a request is answered from: each field alone, the times and dates of each length by the skeletons that they have, and those that the data has with a skeleton, those of a locale
before those of its parents. Of the lengths only the first one counts of those that differ in the width of numbers alone, and a pattern with a skeleton takes the place of one that has the same. -/
def inOrder (styles named : List Available) : List Available :=
  let own := ownFields.map fun letter => let f : Field := { letter, length := 1 }; { skeleton := [f], items := [.field f] : Available }
  (styles ++ named).foldl (init := own) fun all a =>
    let a := { a with skeleton := a.skeleton.whole }
    if !a.isNamed && all.any fun b => b.skeleton.base == a.skeleton.base then all
    else match all.findIdx? fun b => b.skeleton.scales == a.skeleton.scales with
      | some i => if (all[i]?).any (·.isNamed) then all else all.set i a
      | none => all ++ [a]

end Intl.Dates
