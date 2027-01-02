import Intl.Dates.Data

/-!
# Intervals of dates and times

UTS #35 Part 4, `#intervalFormats` and `#Interval_Format_Algorithm`, sentence by sentence: what the data have for the time from one date to another, how such a pattern is broken into two, and how one is found for a request. It was written from
these sentences on Jan 2 2027, in the place of a module that had come from ICU. ICU's way, which every engine has, is `Intl.Dates.IntervalByIcu`.

Each definition names the sentence that it does, by its number in `spec-data/uts35/49/marks.txt`.
-/

namespace Intl.Dates

open Data (Element)

/-! ## The data -/

/-- `#intervalFormats/prose-6`: an `intervalFormatItem` has a skeleton as its name, as those of `availableFormats`, and a pattern for each greatest difference, by the letter of the field. [intervalFormats/prose-6/1, 2] -/
structure Interval where
  skeleton : Skeleton
  patterns : List (Char × String)
deriving Repr, Inhabited

/-- `#intervalFormats/prose-6`: the intervals of a locale and of its parents. The differences of one skeleton are inherited one by one. ICU has those of one document in the order of their letters. -/
def View.intervals (v : View) (withRoot : Bool) : List Interval :=
  let sorted (all : List Element) : List Element := if v.I.asIcu then all.mergeSort fun a b => decide (((a.attribute? "id").getD "") ≤ (b.attribute? "id").getD "") else all
  let items := v.children ["dateTimeFormats", "intervalFormats"] (withRoot := withRoot)
  (items.filter (isPlain · "intervalFormatItem")).filterMap fun e => (e.attribute? "id").map fun id =>
    let differences := v.children ["dateTimeFormats", "intervalFormats", .of "intervalFormatItem" [("id", id)]] sorted withRoot
    let letterOf (d : Element) : Option Char := (d.attribute? "id").bind (·.toList.head?)
    { skeleton := readSkeleton id, patterns := (differences.filter (isPlain · "greatestDifference")).filterMap fun d => (letterOf d).map (·, d.text) }

/-- What a locale has for a calendar. -/
structure CalendarData where
  view : View
  generator : Generator
  /-- The intervals of the locale and its parents, without those of `root` (`#Interval_Format_Algorithm/1/item-1`). ICU has those of `root` too. -/
  intervals : List Interval
  /-- `intervalFormatFallback`, what joins two whole dates (`#intervalFormats/prose-5`). -/
  fallback : String
  /-- What an implementation writes for a character of a pattern. -/
  written : Char → Char
  /-- Whether a style has its hours as wide as the locale has them, when others than the locale's are asked for. -/
  keepsWidthOfHours : Bool := true
  /-- Whether the numbers of a style are written in the numbering systems that its pattern asks for. -/
  hasNumerals : Bool := false

def View.data (v : View) (written : Char → Char := id) : CalendarData :=
  { view := v, written, generator := v.generator, intervals := v.intervals v.I.asIcu, fallback := (v.text? ["dateTimeFormats", "intervalFormats", "intervalFormatFallback"]).getD "{0} – {1}" }

/-! ## The greatest difference -/

/-- `#intervalFormats/prose-2`: two dates differ in one of these first, from the greatest. A day has two halves, and other periods that have names. [intervalFormats/prose-2/1 to 3] -/
inductive Difference where
  | era
  | year
  | month
  | day
  | half
  | period
  | hour
  | minute
  | second
  | fraction
deriving DecidableEq, Repr, Inhabited

def Difference.all : List Difference := [.era, .year, .month, .day, .half, .period, .hour, .minute, .second, .fraction]

/-- The letter of a pattern for the field. -/
def Difference.letter : Difference → Char
  | .era => 'G'
  | .year => 'y'
  | .month => 'M'
  | .day => 'd'
  | .half => 'a'
  | .period => 'B'
  | .hour => 'H'
  | .minute => 'm'
  | .second => 's'
  | .fraction => 'S'

def Difference.isOfDate (d : Difference) : Bool := [.era, .year, .month, .day].contains d

/-- `#intervalFormats/prose-2` and `#Interval_Format_Algorithm/prose-1`, step 4: the greatest difference of two dates, where `differs` says whether they have another value for a field. -/
def greatestOf (differs : Field → Bool) : Option Difference := Difference.all.find? fun d => differs { letter := d.letter, length := 1 }

/-- `#intervalFormats/prose-6`: the pattern of an item for a greatest difference, by the letter of its field. Hours have two letters. An item whose hours are up to 24 has no pattern for the halves of a day, which its patterns do not show: the greatest field
of them that differs is the hour then. And so it is for other periods of the day in an item that has none. -/
def Interval.patternFor (i : Interval) (d : Difference) : Option String :=
  let of (letters : List Char) : Option String := letters.findSome? fun letter => i.patterns.lookup letter
  let ofHour := of ['h', 'H']
  match d with
  | .half => if i.skeleton.any fun f => f.letter == 'H' then ofHour else of ['a', 'B']
  | .period => of ['B'] <|> ofHour
  | .hour => ofHour
  | d => of [d.letter]

/-! ## A pattern in two pieces -/

/-- A pattern for an interval in its two pieces, and whether the first one is for the last date. -/
structure Pieces where
  one : List Item
  two : List Item
  latestFirst : Bool := false
deriving Repr, Inhabited, DecidableEq

/-- What tells whether two fields are the same one; `none` for a letter that is no field. -/
abbrev Sameness := Field → Option (Kind × Option Char)

/-- `#intervalFormats/prose-4`: the forms of a field for a word alone and for a date are the same when a repeated field is looked for, `L` as `M`. So are all letters for one field here, but for the number of a year and its name in a cycle, which stand
beside each other for one date. [intervalFormats/prose-4/1 to 3] -/
def sameField : Sameness := fun f => f.kind.map (·, if f.letter == 'U' then some 'U' else none)

/-- `#intervalFormats/prose-3`: a pattern is broken where the first field stands that repeats an earlier one, `MMM d-d, y` into `MMM d-` and `d, y`. [intervalFormats/prose-3/1 to 3] -/
def breakAt (same : Sameness) : (before : List Item) → (seen : List (Kind × Option Char)) → List Item → List Item × List Item
  | before, _, [] => (before, [])
  | before, seen, .literal t :: items => breakAt same (before ++ [.literal t]) seen items
  | before, seen, .field f :: items => match same f with
    | none => breakAt same (before ++ [.field f]) seen items
    | some own => if seen.contains own then (before, .field f :: items) else breakAt same (before ++ [.field f]) (own :: seen) items

/-- What stands in front of a place in a text, and what behind it. -/
def cutAt (place text : String) : String × String := match text.splitOn place with
  | before :: rest => (before, place.intercalate rest)
  | [] => (text, "")

/-- `#intervalFormats/prose-5`: the fallback has `{0}` for the first date and `{1}` for the last one, and stands for the order of all patterns of the locale: `{1} - {0}` is the last date first. [intervalFormats/prose-5/2 to 4] -/
def isLatestFirst (fallback : String) : Bool := ((cutAt "{0}" fallback).1.splitOn "{1}").length > 1

/-- `#intervalFormats/prose-7`: a pattern of the data in its two pieces, each like the pattern of a date. By what it begins with, a pattern can say which date is first, and otherwise the order is that of the fallback. [intervalFormats/prose-7/1 to 7] -/
def readPieces (same : Sameness) (fallback pattern : String) : Pieces :=
  let (latest, earliest) := ("latestFirst:", "earliestFirst:")
  let (latestFirst, pattern) : Bool × String :=
    if pattern.startsWith latest then (true, (pattern.drop latest.length).toString)
    else if pattern.startsWith earliest then (false, (pattern.drop earliest.length).toString)
    else (isLatestFirst fallback, pattern)
  let (one, two) := breakAt same [] [] (readPattern pattern)
  { one, two, latestFirst }

/-- `#intervalFormats/prose-5`: two whole dates in the places of the fallback. Its words are a text, and no pattern. [intervalFormats/prose-5/1, 2] -/
def joined (fallback : String) (items : List Item) : Pieces :=
  let word (s : String) : List Item := if s.isEmpty then [] else [.literal s]
  let latestFirst := isLatestFirst fallback
  let (before, rest) := cutAt (if latestFirst then "{1}" else "{0}") fallback
  let (between, after) := cutAt (if latestFirst then "{0}" else "{1}") rest
  { one := word before ++ items ++ word between, two := items ++ word after, latestFirst }

/-! ## The algorithm -/

/-- `#Interval_Format_Algorithm/1/item-1` and `#Interval_Format_Algorithm/1/item-2`: the interval whose skeleton is that of the request, and without one the closest, as it is found for a single date (`#Matching_Skeletons`): with the same fields, in other widths or by other letters of
a field. Nothing is closer than what is the same, so that one search does both. -/
def CalendarData.closest (d : CalendarData) (request : Skeleton) : Option (Interval × Available) := do
  let all := d.intervals.map fun i => (i, { skeleton := i.skeleton.whole, items := [], isNamed := true : Available })
  let found ← { d.generator with asIcu := false, available := all.map (·.2) : Generator }.closest request
  if found.missing.isEmpty then all.find? fun (_, a) => a.skeleton == found.found.skeleton else none

/-- `#Interval_Format_Algorithm/prose-1`, steps 6 and 7, with `#Interval_Format_Algorithm/1/item-2`: the pieces of an item for a difference, in the widths and with the letters of the request, adjusted as the pattern of a single date is (`#Matching_Skeletons`). [Interval_Format_Algorithm/1/item-2/1, 2; Interval_Format_Algorithm/prose-1/12] -/
def CalendarData.ofItem (d : CalendarData) (request : Skeleton) (difference : Difference) : Interval × Available → Option Pieces
  | (i, a) => (i.patternFor difference).map fun pattern =>
    let pieces := readPieces sameField d.fallback pattern
    let adjusted (items : List Item) : List Item := adjust false {} request { a with items }
    { pieces with one := adjusted pieces.one, two := adjusted pieces.two }

/-- `#Interval_Format_Algorithm/prose-1`, the second part of step 3: a date, which is written once, beside an interval of times. A `dateTimeFormat` joins them, for an interval the standard one (`#dateTimeFormat/prose-4`); the example of this step has `'at'`, which is
the pattern for a certain time (`docs/spec-issues/uts35-slips.md`). [Interval_Format_Algorithm/prose-1/2 to 6] -/
def besideDate (glue : String) (date : List Item) (times : Pieces) : Pieces :=
  let (before, after) := cutAt "{0}" glue
  { times with one := fillPlaces before [('1', date)] ++ times.one, two := times.two ++ fillPlaces after [('1', date)] }

/-- `#dateTimeFormat/prose-4`: in an interval a date and a time are joined by the standard pattern, where a single date has the one for a certain time: `January 3, 9:00 AM – January 6, 11:00 AM`. The patterns are those of a single date for all else. -/
def CalendarData.inInterval (d : CalendarData) (request : Skeleton) : List Item := { d.generator with join := d.view.join .standard : Generator }.best request

/-- `#Interval_Format_Algorithm`: the pieces for a request and two dates, and `none` where a single date is written. `single` is the pattern for one date of an interval, and `differs` says whether the two have another value for a field.

* `#Interval_Format_Algorithm/1/item-1` and `#Interval_Format_Algorithm/1/item-2`: an item of the data that fits the request is taken.
* `#Interval_Format_Algorithm/1/item-3`: an item for a date with a time is made where there is none.
* `#Interval_Format_Algorithm/1/item-4`: where the dates are other days that is two whole dates with their times, by the fallback.
* `#Interval_Format_Algorithm/prose-1`, step 3: on one day it is the date beside an interval of times.
* `#Interval_Format_Algorithm/prose-1`, step 4: where the dates differ in no field of the pattern for a single date, that is written.
* `#Interval_Format_Algorithm/prose-1`, step 8: what has no pattern for the greatest difference is two whole dates, by the fallback.

[Interval_Format_Algorithm/prose-1/1 to 14] -/
def CalendarData.intervalByText (d : CalendarData) (request : Skeleton) (single : List Item) (differs : Field → Bool) : Option Pieces := do
  let request := request.whole
  let greatest ← greatestOf differs
  if !(fieldsOf single).any differs then none
  let date : Skeleton := request.filter fun f => f.kind.any (·.isOfDate)
  let time : Skeleton := request.filter fun f => f.kind.any (!·.isOfDate)
  let found : Option Pieces := match d.closest request with
    | some item => d.ofItem request greatest item
    | none =>
      if date.isEmpty || time.isEmpty || greatest.isOfDate then none
      else (d.closest time).bind fun item => (d.ofItem time greatest item).map (besideDate (d.view.joining (glueLength date) .standard) (d.inInterval date))
  some (found.getD (joined d.fallback single))

/-! ## What ECMA-402 asks for -/

/-- Whether two dates can have another value for a field when nothing greater than this difference is another one. ECMA-402 wants a pattern for each difference before there are any dates (§11.2.3.2), so that it gets the one for dates that differ in all of
these. A time zone is the same for both. -/
def Difference.canDiffer (d : Difference) (f : Field) : Bool :=
  let hours : List Kind := [.hour, .minute, .second, .fraction]
  let kinds : List Kind := match d with
    | .era | .year => Kind.all.filter (· != .zone)
    | .month => [.quarter, .month, .week, .weekday, .day, .period] ++ hours
    | .day => [.week, .weekday, .day, .period] ++ hours
    | .half | .period => .period :: hours
    | .hour => hours
    | .minute => hours.drop 1
    | .second => hours.drop 2
    | .fraction => hours.drop 3
  f.kind.any kinds.contains && (f.letter != 'G' || d == .era) && (f.letter != 'a' || d != .period)

/-- Whose date a part of an interval has in ECMA-402 (§11.2.3.4). -/
inductive Source where
  | startRange
  | endRange
  | shared
deriving DecidableEq, Repr, Inhabited

/-- A part of an interval: its source, what it has, and whether that is written of the last date. -/
structure Part where
  source : Source
  items : List Item
  isOfLast : Bool := false
deriving Repr, Inhabited, DecidableEq

/-- Items next to each other with one source are one part, unless fields of both dates are in it. A text between two parts is of neither date, and goes with what stands behind it. -/
def partsOf : List (Source × Bool × Item) → List Part
  | [] => []
  | (source, isOfLast, item) :: rest => match partsOf rest with
    | [] => [{ source, items := [item], isOfLast }]
    | part :: parts =>
      let isText : Item → Bool
        | .literal _ => true
        | .field _ => false
      let hasNoField := part.items.all isText
      if part.source == source && (isText item || hasNoField || part.isOfLast == isOfLast) then { part with items := item :: part.items, isOfLast := if hasNoField then isOfLast else part.isOfLast } :: parts
      else { source, items := [item], isOfLast } :: part :: parts

/-- The parts of an interval for ECMA-402 (§11.2.3.4), which leaves open which of them are shared. A piece has its own date from its first field that the other piece has too to its last one, and what is around that says something of both. -/
def Pieces.parts (same : Sameness) (p : Pieces) : List Part :=
  let split (isOfLast : Bool) (items others : List Item) : List (Source × Bool × Item) :=
    let theirs := (fieldsOf others).filterMap same
    let isOwn : Item → Bool
      | .field f => (same f).any theirs.contains
      | .literal _ => false
    let before := items.takeWhile (!isOwn ·)
    let rest := (items.drop before.length).reverse
    let after := (rest.takeWhile (!isOwn ·)).reverse
    let marked (source : Source) (items : List Item) : List (Source × Bool × Item) := items.map fun item => (source, isOfLast, item)
    marked .shared before ++ marked (if isOfLast then .endRange else .startRange) (rest.drop after.length).reverse ++ marked .shared after
  partsOf (split p.latestFirst p.one p.two ++ split (!p.latestFirst) p.two p.one)

end Intl.Dates
