import Intl.Dates.Pattern
import Intl.Locales
import Unicode.Gen.Editions

/-!
# The pattern for a request

Which pattern a locale has for the fields that somebody asks for, by UTS #35 Part 4, `#availableFormats_appendItems`, `#Matching_Skeletons` and `#Missing_Skeleton_Fields`, written from their sentences on Jan 2 2027: the closest skeleton that the data have, adjusted to the request; a date and a time that are found one by
one and joined; and fields that no pattern has, put behind it. The numbers in brackets are those of the sentences that each definition does, as `spec-data/uts35/49/marks.txt` counts them. What ICU does otherwise, and with it every engine, is `Intl.Dates.GeneratorByIcu`.
-/

namespace Intl.Dates

open Data (Path Step Element)

/-- A pattern with the skeleton that it is there for. -/
structure Available where
  skeleton : Skeleton
  items : List Item
  /-- Whether the data have the skeleton for it, and not the pattern alone, as those of the styles. -/
  isNamed : Bool := false
deriving Repr, Inhabited, BEq

/-- What a locale has for a calendar. -/
structure Generator where
  /-- Whether requests are answered as ICU does it (`Intl.Dates.GeneratorByIcu`). -/
  asIcu : Bool := false
  available : List Available
  /-- What puts a missing field behind a pattern, by the name of its request. -/
  append : String → Option String
  /-- What does so where the data have nothing for a field, in ICU. -/
  appendElse : Option String := none
  /-- The name of a field, as `append` takes it for `{2}`. -/
  nameOf : Kind → String
  /-- What joins the patterns that were found for the fields of a date and for those of a time. -/
  join : (date time : Skeleton) → (ofDate ofTime : List Item) → List Item
  /-- What stands between the seconds and their fraction. -/
  decimal : String

/-- What the data call the request for a field. They have nothing for a period of the day and for a fraction. -/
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

/-- A skeleton as it is matched, with one field of each kind, for two of a kind are no skeleton. Hours up to 12 have a period of the day, which is `a` where the skeleton says none, and hours up to 24 have none, so that one is left out. Of two fields of a kind the last one counts here, as in `r(U)`, a
year with its number and its name in a cycle. [availableFormats_appendItems/prose-4, requirement-6/1, 2, requirement-8] -/
def Skeleton.whole (s : Skeleton) : Skeleton :=
  let s : Skeleton := s.reverse.foldl (init := []) fun all f => if f.kind.isSome && all.any fun g => g.kind == f.kind then all else f :: all
  match (s.find .hour).map fun f => f.letter == 'h' || f.letter == 'K' with
  | some true => if (s.find .period).isNone then s ++ [{ letter := 'a', length := 1 }] else s
  | some false => s.filter fun f => !f.isKind .period
  | none => s

/-! ## Finding the closest one -/

/-- A match: the pattern, how far it is from the request, and the fields that it does not have. -/
structure Match where
  found : Available
  distance : Nat
  missing : List Kind
deriving Inhabited, Repr

/-- How an available pattern fits a request, by the distance of their fields of each kind, in whatever order these stand: `none` when it has a field that nobody asked for, and with those that it lacks beside it. A fraction lacks nowhere if seconds are asked for, for it is put behind these.
[Matching_Skeletons/1/item-2; Matching_Skeletons/1/item-7/1; Matching_Skeletons/1/item-8/1, 2; availableFormats_appendItems/prose-1/1 to 3; availableFormats_appendItems/prose-3] -/
def matchOf (request : Skeleton) (a : Available) : Option Match :=
  let kinds := a.skeleton.filterMap (·.kind)
  if kinds.any fun k => (request.find k).isNone then none
  else
    let distance := (kinds.filterMap fun k => do some (distance (← request.find k) (← a.skeleton.find k))).sum
    let isPutBehind (k : Kind) : Bool := k == .fraction && (request.find .second).isSome
    some { found := a, distance, missing := (request.filterMap (·.kind)).filter fun k => !kinds.contains k && !isPutBehind k }

/-- The place of a field in the order of `#Missing_Skeleton_Fields`, those of a date and then those of a time. The text has no fraction there, which stands here behind its second. [Missing_Skeleton_Fields/1/item-1/1 to 3] -/
def Kind.rank : Kind → Nat := [Kind.year, .month, .day, .era, .week, .quarter, .weekday, .hour, .minute, .second, .fraction, .period, .zone].idxOf

/-- The places of the fields that a match has of the request. -/
def Match.ranks (m : Match) : List Nat := (m.found.skeleton.filterMap fun f => f.kind.map (·.rank)).mergeSort

/-- Whether some numbers come before others, by the first one in which they differ. -/
def comesFirst : List Nat → List Nat → Bool
  | a :: as, b :: bs => a < b || a == b && comesFirst as bs
  | _, _ => false

/-- How far the fields of a request are from those of a pattern, each by itself, from the smallest unit. -/
def Available.byUnits (request : Skeleton) (a : Available) : List Nat :=
  Kind.all.reverse.map fun k => ((request.find k).bind fun r => (a.skeleton.find k).map (distance r)).getD 0

/-- Whether a match is better than another one: with more of the fields; then closer; then by the first field in the order of the text that one of them alone has, as `HB` and not `Hv` for `HBv`. Of two that are as close with the same fields the text takes none. Here it is the
one that is closer in the smallest unit in which they are not as close, as CLDR's own tests have it. [Missing_Skeleton_Fields/1/item-2/2 to 4] -/
def Match.isBetter (request : Skeleton) (a b : Match) : Bool :=
  if a.missing.length != b.missing.length then a.missing.length < b.missing.length
  else if a.distance != b.distance then a.distance < b.distance
  else if a.ranks != b.ranks then comesFirst a.ranks b.ranks
  else a.found.byUnits request < b.found.byUnits request

/-- The best of some patterns for a request, and the first one of those that are as good. -/
def bestOf (request : Skeleton) (all : List Available) : Option Match :=
  all.foldl (init := none) fun best a => match matchOf request a, best with
    | none, best => best
    | some m, none => some m
    | some m, some best => if m.isBetter request best then some m else some best

/-- Whether the pattern of something has a field of a kind. -/
def Available.has (a : Available) (k : Kind) : Bool := (fieldsOf a.items).any (·.isKind k)

/-- Whether a request for a year is one for its era, too: in a calendar such as the Japanese one, whose patterns of the data with a year all have an era. [availableFormats_appendItems/requirement-2/1, 2] -/
def Generator.needsEra (g : Generator) (request : Skeleton) : Bool :=
  let ofYears := g.available.filter fun a => a.isNamed && a.has .year
  (request.find .year).isSome && (request.find .era).isNone && !ofYears.isEmpty && ofYears.all (·.has .era)

/-- The best of some patterns for a request, where a field that none of them has alone stands for itself, as in CLDR's own tests, and a day for its number. -/
def bestWithFields (request : Skeleton) (all : List Available) : Option Match :=
  let isAlone (f : Field) : Bool := f.kind.any fun k => !all.any fun a => a.skeleton.length == 1 && a.skeleton.any (·.isKind k)
  bestOf request (all ++ (request.filter isAlone).map fun f => { skeleton := [f], items := [.field (if f.isKind .day && !f.isNumber then { f with length := 1 } else f)] })

/-- The closest pattern for a request, of those that the data have for skeletons and of the styles. Where its year needs an era, it is one for the same fields whose pattern has the era, and otherwise the closest one for them and an era.
[availableFormats_appendItems/requirement-1/1 to 4, requirement-2/2] -/
def Generator.closest (g : Generator) (request : Skeleton) : Option Match :=
  if g.needsEra request then
    let all := g.available.filter fun a => !a.has .year || a.has .era
    let era : Field := { letter := 'G', length := 1 }
    let withEra (a : Available) : Available := if a.has .year && (a.skeleton.find .era).isNone then { a with skeleton := era :: a.skeleton } else a
    match bestOf request all with
    | some { found, distance, missing := [] } => some { found, distance, missing := [] }
    | _ => bestWithFields (era :: request) (all.map withEra)
  else bestWithFields request g.available

/-! ## Adjusting it -/

/-- Which numbers of a time are as wide as a request has them, and not as the locale writes them: none, unless whoever asks wants that. [Matching_Skeletons/2/item-3/1, 2] -/
structure Widths where
  hours : Bool := false
  minutes : Bool := false
  seconds : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Whether a field is as wide as a request has it. -/
def Widths.has (w : Widths) : Kind → Bool
  | .hour => w.hours
  | .minute => w.minutes
  | .second => w.seconds
  | _ => true

/-- A pattern whose fields are as wide as a request has them. A field keeps its width where that of the skeleton in the data is the one that is asked for, as the whole name of a month of Hebrew has, which is there for a short one; and where a word would become a number or a number a word: of `y年M月`, which is
there for `yMMM`, `M` stays for `yMMMM`, and of `d. MMM` the day for `ddd`. The letter is that of the pattern for a month, a day of the week and an hour, and for a year but for that of weeks; and for a period of the day, unless the request has `b` or `B`. `E`, `EE` and `EEE` are one width, which has three letters with `c` and `e`.
[Element_dayOfMonth/prose-8/1, 2; Matching_Skeletons/prose-1; Matching_Skeletons/requirement-1/1, 2; Matching_Skeletons/2/item-1/1, 2; Matching_Skeletons/2/item-2/1, 2; Matching_Skeletons/2/item-3/1; Matching_Skeletons/requirement-2; Matching_Skeletons/requirement-3/1 to 3; availableFormats_appendItems/prose-11; availableFormats_appendItems/table-1] -/
def adjust (widths : Widths) (request : Skeleton) (a : Available) : List Item :=
  a.items.map fun
    | .literal t => .literal t
    | .field f => match f.kind.bind fun k => (request.find k).map (k, ·) with
      | none => .field f
      | some (k, r) =>
        let keeps := !widths.has k || f.isNumber != r.isNumber || (a.skeleton.find k).any fun s => s.length == r.length || s.isNumber != f.isNumber
        let isOfPattern := [.hour, .month, .weekday].contains k || k == .year && r.letter != 'Y' || k == .period && r.letter == 'a'
        .field { letter := if isOfPattern then f.letter else r.letter, length := if keeps then f.length else if r.letter == 'E' && r.length < 3 then 3 else r.length }

/-- A pattern with a fraction behind its seconds, and the decimal separator of the locale between them. [Matching_Skeletons/requirement-4; Matching_Skeletons/1/item-7/2] -/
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

/-- Put items in the places of a pattern such as `{1}, {0}`; the rest of it is a pattern like any other. [dateTimeFormat/prose-1/1 to 3] -/
def fillPlaces (pattern : String) (places : List (Char × List Item)) : List Item := fillIn places (Numbers.readQuotes false pattern.toList)

/-- The closest pattern for a request, adjusted to it, and the fields that it does not have. -/
def Generator.found (g : Generator) (widths : Widths) (request : Skeleton) : List Item × List Kind := match g.closest request with
  | none => ([], [])
  | some m =>
    let items := adjust widths request m.found
    let isWithout := (m.found.skeleton.find .fraction).isNone
    ((request.find .fraction).filter (fun _ => isWithout && (request.find .second).isSome)).elim items (withFraction g.decimal · items) |> (·, m.missing)

/-- One more field behind a pattern, by what the data have for it: `{0}` is the pattern, `{1}` what the field has by itself, and `{2}` its name. Where they have nothing it is left out. [Missing_Skeleton_Fields/prose-1/1 to 3] -/
def Generator.appendOne (g : Generator) (widths : Widths) (request : Skeleton) (items : List Item) (k : Kind) : List Item := match g.append (requestName k) with
  | none => items
  | some pattern =>
    let own := request.filter fun f => f.isKind k || k == .second && f.isKind .fraction
    fillPlaces pattern [('0', items), ('1', (g.found widths own).1), ('2', [.literal (g.nameOf k)])]

/-- The pattern for some fields of a date alone or of a time alone: the one that has the most of them, and each other one behind it, in the order of the text. [Missing_Skeleton_Fields/1/item-2/1, 2, requirement-1] -/
def Generator.part (g : Generator) (widths : Widths) (request : Skeleton) : List Item :=
  let (items, missing) := g.found widths request
  (missing.mergeSort fun a b => a.rank ≤ b.rank).foldl (g.appendOne widths request) items

/-- Which of the patterns that join a date and a time is taken for the fields that are asked for: with the whole name of a month the one of the length `full` beside a day of the week and else of `long`, with a short one that of `medium`, and otherwise that of `short`. [Missing_Skeleton_Fields/1/item-3/3 to 6] -/
def glueLength (date : Skeleton) : String :=
  match date.find .month with
  | some month => if month.length == 4 then (if (date.find .weekday).isSome then "full" else "long") else if month.length == 3 then "medium" else "short"
  | none => "short"

/-- The pattern for a request. A date with a time has the pattern for all its fields, if the data have one, and otherwise one for the fields of each, joined. [Missing_Skeleton_Fields/1/item-1/1 to 3] -/
def Generator.bestByText (g : Generator) (request : Skeleton) (widths : Widths := {}) : List Item :=
  let request := request.whole
  let (items, missing) := g.found widths request
  let (date, time) := (request.filter fun f => f.kind.any (·.isOfDate), request.filter fun f => f.kind.any (!·.isOfDate))
  if missing.isEmpty then items else if time.isEmpty || date.isEmpty then g.part widths request else g.join date time (g.part widths date) (g.part widths time)

/-! ## Symbols of a request that no pattern has (`j`, `J`, `C`) -/

/-- A request with the hours of a locale in the place of `j`, `J` and `C`, `h` for those up to 12 and `H` for those up to 24: how many letters there are says whether the hour has two digits, and how wide the period of the day is. `C` takes the first of the region's hours, with its own kind of period
(`#Time_Data`): all kinds are there. [Matching_Skeletons/1/item-1/1, 2; availableFormats_appendItems/prose-12; Time_Data/requirement-1/1 to 3] -/
def withHours (preferred : String) (allowed : List String) (s : Skeleton) : Skeleton :=
  s.flatMap fun f =>
    if "jJC".toList.contains f.letter then
      let own := if f.letter == 'C' then (allowed.head?).getD preferred else preferred
      let isTwelve := own.toList.head?.any fun c => c == 'h' || c == 'K'
      let period := (own.toList.drop 1).head?.getD 'a'
      let width := if f.length ≤ 2 then 1 else if f.length ≤ 4 then 4 else 5
      { letter := if isTwelve then 'h' else 'H', length := if f.length % 2 == 0 then 2 else 1 } :: if isTwelve then [{ letter := period, length := width }] else []
    else [f]

/-- A text without the white space at its end, or at its beginning. -/
def trimmed (atEnd : Bool) (t : String) : String :=
  let cs := if atEnd then t.toList.reverse else t.toList
  let cs := cs.dropWhile fun c => Unicode.reference.isWhiteSpace c.toNat
  String.ofList (if atEnd then cs.reverse else cs)

/-- A pattern without the period of its day, and without the white space that it stood behind, or in front of if nothing stands before it. -/
def withoutPeriod : List Item → List Item
  | [] => []
  | .literal t :: .field f :: items => if f.isKind .period then
      let rest := trimmed true t
      (if rest == "" then [] else [.literal rest]) ++ withoutPeriod items
    else .literal t :: .field f :: withoutPeriod items
  | .field f :: .literal t :: items => if f.isKind .period then
      let rest := trimmed false t
      (if rest == "" then [] else [.literal rest]) ++ withoutPeriod items
    else .field f :: withoutPeriod (.literal t :: items)
  | .field f :: items => if f.isKind .period then withoutPeriod items else .field f :: withoutPeriod items
  | i :: items => i :: withoutPeriod items

/-- The pattern for a request that can have `j`, `J` and `C`, by the hours of a region: the one that is preferred, and those that are allowed, `hB` or `H`. `J` is as `j`, and says no period of the day. [Matching_Skeletons/1/item-1/1, 2; availableFormats_appendItems/prose-12] -/
def Generator.bestInRegion (g : Generator) (preferred : String) (allowed : List String) (request : Skeleton) (widths : Widths := {}) : List Item :=
  let items := g.bestByText (withHours preferred allowed request) widths
  if request.any fun f => f.letter == 'J' then withoutPeriod items else items

end Intl.Dates
