import Intl.Dates.Pattern
import Intl.Locales

/-!
# The pattern for a request

Which pattern a locale has for the fields that somebody asks for, by the algorithm of UTS #35 Part 4 (`#availableFormats_appendItems`): the closest skeleton that the data has,
adjusted to the request; a date and a time that are found one by one and joined; and fields that no pattern has, put behind it.

What the text leaves open is as ICU has it, whose `DateTimePatternGenerator` the engines use: which of two patterns is taken that are as close, and in which order missing fields come.

This module is of Dec 30 2026, and nobody wrote down then what of it came from ICU's source and what from the answers of the engines. On Jan 2 2027 all that is for ICU alone here was compared with `dtptngen.cpp` of ICU 78.3, function by function, and
follows it since then; each place names its function and its lines:
https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/dtptngen.cpp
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
  /-- Whether the closest pattern is found and adjusted as ICU does it, where the text has another rule. -/
  asIcu : Bool := false
  available : List Available
  /-- What puts a missing field behind a pattern, by the name of its request. -/
  append : String → Option String
  /-- What does so where the data have nothing for a field, which are periods of the day and fractions of a second; `none` by the text, which has nothing for them either. -/
  appendElse : Option String := none
  /-- The name of a field, as `append` takes it for `{2}`. -/
  nameOf : Kind → String
  /-- What joins the patterns that were found for the fields of a date and for those of a time. -/
  join : (date time : Skeleton) → (ofDate ofTime : List Item) → List Item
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
seconds (`DateTimeMatcher::set` of `dtptngen.cpp`, lines 2333 to 2422). -/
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
def matchOf (distance : Field → Field → Nat) (request : Skeleton) (a : Available) : Option Match :=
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

/-- How far the fields of a request are from those of a pattern, each by itself, from the smallest unit. -/
def Available.byUnits (request : Skeleton) (a : Available) : List Nat :=
  Kind.all.reverse.map fun k => ((request.find k).bind fun r => (a.skeleton.find k).map (distance r)).getD 0

/-- The closest pattern for a request. Of two that are as close the text takes none: here it is the one that is closer in the smallest unit in which they are not as close, as CLDR's own tests have it, and in ICU the first
one in its own order (`getBestRaw` of `dtptngen.cpp`, lines 1637 to 1682, and `inOrder`). -/
def Generator.closest (g : Generator) (request : Skeleton) : Option Match :=
  g.available.foldl (init := none) fun best a => match matchOf (if g.asIcu then distanceByIcu else distance) request a, best with
    | none, best => best
    | some m, none => some m
    | some m, some best =>
      let isFirst := m.isBetter best || !g.asIcu && !best.isBetter m && decide (m.found.byUnits request < best.found.byUnits request)
      if isFirst then some m else some best

/-! ## Adjusting it -/

/-- Which numbers of a time are as wide as a request has them, and not as the locale writes them, which the text leaves to whoever asks (`#Matching_Skeletons`). In ICU, as the engines ask it, these are the hours alone. -/
structure Widths where
  hours : Bool := true
  minutes : Bool := false
  seconds : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Whether a field is as wide as a request has it. -/
def Widths.has (w : Widths) : Kind → Bool
  | .hour => w.hours
  | .minute => w.minutes
  | .second => w.seconds
  | _ => true

/-- A pattern whose fields are as wide as the request asks for (`#Matching_Skeletons`). A field keeps its width where the data has the skeleton of the pattern and this field has the width there that
is asked for, or is a number there and a word in the pattern or the other way, and where a number would become a word or a word a number. A period of the day is the one that the pattern has, unless the request has
`b` or `B` (`#availableFormats_appendItems`); in ICU it is always that of the request, and a short day of the week has three letters there before it is compared (`adjustFieldTypes` of `dtptngen.cpp`, lines 1684 to 1804). -/
def adjust (asIcu : Bool) (widths : Widths) (request : Skeleton) (a : Available) : List Item :=
  a.items.map fun
    | .literal t => .literal t
    | .field f => match f.kind.bind fun k => (request.find k).map (k, ·) with
      | none => .field f
      | some (k, r) =>
        let wanted := if r.letter == 'E' && r.length < 3 then 3 else r.length
        let ofData := (a.skeleton.find k).filter fun _ => a.isNamed
        let keeps := !widths.has k || ofData.any fun s => s.length == (if asIcu then wanted else r.length) || !asIcu && s.isNumber != f.isNumber || f.isNumber != r.isNumber
        let isOwn := [.hour, .month, .weekday].contains k || k == .year && r.letter != 'Y' || k == .period && r.letter == 'a' && !asIcu
        .field { letter := if isOwn then f.letter else r.letter, length := if keeps then f.length else wanted }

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

/-- Put one more pattern behind another: the closest one for the fields that are missing, by what the data have for the last field of it. What it lacks as well is given beside it. -/
def Generator.appendOne (g : Generator) (widths : Widths) (request : Skeleton) (items : List Item) (missing : List Kind) : List Item × List Kind :=
  match g.closest (request.filter fun f => f.kind.any missing.contains) with
  | none => (items, [])
  | some m =>
    let found := missing.filter (!m.missing.contains ·)
    match found.foldl (fun last k => if last.all (·.index < k.index) then some k else last) none with
    | none => (items, [])
    | some last =>
      let own := adjust g.asIcu widths request m.found
      (match g.append (requestName last) <|> g.appendElse with
        | some pattern => fillPlaces pattern [('0', items), ('1', own), ('2', [.literal (g.nameOf last)])]
        | none => items, m.missing)

/-- Put the fields that a pattern does not have behind it: the closest pattern for all of them, then the one for those that this one does not have, and so on. -/
def Generator.appendMissing (g : Generator) (widths : Widths) (request : Skeleton) : (fuel : Nat) → (items : List Item) → (missing : List Kind) → List Item
  | 0, items, _ => items
  | fuel + 1, items, missing =>
    if missing.isEmpty then items
    else if missing == [.fraction] && (request.find .second).isSome then match request.find .fraction with
      | some f => withFraction g.decimal f items
      | none => items
    else
      let (items, missing) := g.appendOne widths request items missing
      g.appendMissing widths request fuel items missing

/-- Put the fields that a pattern does not have behind it, as ICU does it: a fraction behind the seconds, if the pattern has them, and then one more pattern for what else is missing. What this one lacks is left out, so that an era, a month and a
day of the week together have no month or no day of the week, and an hour with seconds has no fraction of them.

After `getBestAppending` of `dtptngen.cpp` in ICU 78.3, whose loop ends after that pattern, for it compares what is missing with what it has just put down as missing:
https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/dtptngen.cpp#L1806-L1861
All three engines gave the same when they were asked (Jan 2 2027). -/
def Generator.appendByIcu (g : Generator) (widths : Widths) (request : Skeleton) (items : List Item) (missing : List Kind) : List Item :=
  let ofSeconds := if missing.contains .second || (request.find .second).isNone || !missing.contains .fraction then none else request.find .fraction
  let items := ofSeconds.elim items fun f => withFraction g.decimal f items
  let missing := if ofSeconds.isSome then missing.filter (· != .fraction) else missing
  if missing.isEmpty then items else (g.appendOne widths request items missing).1

/-- The pattern for some fields of a date alone or of a time alone. -/
def Generator.part (g : Generator) (request : Skeleton) (widths : Widths := {}) : List Item :=
  match g.closest request with
  | none => []
  | some m =>
    let items := adjust g.asIcu widths request m.found
    if g.asIcu then g.appendByIcu widths request items m.missing else g.appendMissing widths request 13 items m.missing

/-- Which of the patterns that join a date and a time is taken for a date (`#Missing_Skeleton_Fields`, step 3). -/
def glueLength (date : Skeleton) : String :=
  match date.find .month with
  | some month =>
    if month.length == 4 then (if (date.find .weekday).isSome then "full" else "long") else if month.length == 3 then "medium" else "short"
  | none => "short"

/-- The pattern for a request. -/
def Generator.best (g : Generator) (request : Skeleton) (widths : Widths := {}) : List Item :=
  let request := request.whole
  match g.closest request with
  | some { found, missing := [], .. } => adjust g.asIcu widths request found
  | _ =>
    let date := request.filter fun f => f.kind.any (·.isOfDate)
    let time := request.filter fun f => f.kind.any (!·.isOfDate)
    if time.isEmpty then g.part date widths
    else if date.isEmpty then g.part time widths
    else g.join date time (g.part date widths) (g.part time widths)

/-! ## Symbols of a request that no pattern has (`j`, `J`, `C`) -/

/-- A request with the hours of a locale in the place of `j`, `J` and `C`: how many letters there are says whether the hour has two digits, and how wide the period of the day is. `C` takes the first of the
region's hours, with its own kind of period (`#Time_Data`): all kinds are there. `J` has no period, so a pattern for hours up to 24 is looked for, whose letter `Generator.bestInRegion` puts right. -/
def withHours (preferred : String) (allowed : List String) (s : Skeleton) : Skeleton :=
  s.flatMap fun f =>
    if f.letter == 'j' || f.letter == 'C' then
      let own := if f.letter == 'j' then preferred else (allowed.head?).getD preferred
      let hour := (own.toList.head?).getD 'H'
      let isTwelve := hour == 'h' || hour == 'K'
      let period := (own.toList.drop 1).head?.getD 'a'
      let width := if f.length ≤ 2 then 1 else if f.length ≤ 4 then 4 else 5
      { letter := hour, length := if f.length % 2 == 0 then 2 else 1 } :: if isTwelve then [{ letter := period, length := width }] else []
    else if f.letter == 'J' then [{ letter := 'H', length := f.length }]
    else [f]

/-- The pattern for a request that can have `j`, `J` and `C`, by the hours of a region: the one that is preferred, and those that are allowed, `hB` or `H`. Hours that are asked for so are as wide as the locale has them. -/
def Generator.bestInRegion (g : Generator) (preferred : String) (allowed : List String) (request : Skeleton) (widths : Widths := {}) : List Item :=
  let isOpen := request.any fun f => "jJC".toList.contains f.letter
  let items := g.best (withHours preferred allowed request) (if isOpen then { widths with hours := false } else widths)
  if request.any fun f => f.letter == 'J' then
    items.map fun
      | .field f => .field (if f.isKind .hour then { f with letter := (preferred.toList.head?).getD 'H' } else f)
      | literal => literal
  else items

/-! ## The patterns of a locale in their order -/

/-- The fields that are a pattern of their own. -/
def ownFields : List Char := ['G', 'y', 'Q', 'M', 'w', 'E', 'd', 'a', 'H', 'm', 's', 'S', 'v']

/-- What two skeletons have in common that differ in the width of numbers alone. -/
def Skeleton.base (s : Skeleton) : List (Nat × Char × Nat) :=
  (s.filterMap fun f => f.kind.map fun k => (k.index, f.letter, if f.isNumber then 0 else widthOfWord f.length)).mergeSort fun x y => x.1 ≤ y.1

/-- A skeleton by its places on the scale that distances are measured on. -/
def Skeleton.scales (s : Skeleton) : List (Nat × Int) :=
  (s.filterMap fun f => f.kind.map fun k => (k.index, f.scale)).mergeSort fun x y => x.1 ≤ y.1

/-- The letter of the first field of a pattern, in the order of the kinds. ICU has its patterns in lists by this letter, `A` to `Z` and then `a` to `z`. -/
def Available.first (a : Available) : Char :=
  ((a.skeleton.filterMap fun f => f.kind.map fun k => (k.index, f.letter)).mergeSort fun x y => x.1 ≤ y.1).head?.elim ' ' (·.2)

/-- The patterns that a request is answered from: each field alone, the times and dates of each length by the skeletons that they have, and those that the data has with a skeleton, those of a locale
before those of its parents. Of the lengths only the first one counts of those that differ in the width of numbers alone, and a pattern with a skeleton takes the place of one that has the same.

In ICU it takes this place with the skeleton that stands there already, whose day of the week can have three letters where its own has one, and the lists come one after the other by their letter (`addICUPatterns`, lines 804 to 859 of `dtptngen.cpp`; `addPatternWithOptionalSkeleton`,
1540 to 1600; `PatternMap::add`, 2100 to 2176; `PatternMapIterator::next`, 2707 to 2739). -/
def inOrder (styles named : List Available) (asIcu : Bool := false) : List Available :=
  let own := ownFields.map fun letter => let f : Field := { letter, length := 1 }; { skeleton := [f], items := [.field f] : Available }
  let all := (styles ++ named).foldl (init := own) fun all a =>
    let a := { a with skeleton := a.skeleton.whole }
    if !a.isNamed && all.any fun b => b.skeleton.base == a.skeleton.base then all
    else match all.findIdx? fun b => b.skeleton.scales == a.skeleton.scales with
      | some i => match all[i]? with
        | some b => if b.isNamed then all else all.set i (if asIcu then { a with skeleton := b.skeleton } else a)
        | none => all
      | none => all ++ [a]
  if asIcu then all.mergeSort fun a b => decide (a.first ≤ b.first) else all

end Intl.Dates
