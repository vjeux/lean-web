import Intl.Dates.Data

/-!
# Intervals of dates and times

How a locale writes the time from one date to another, by the greatest field in which the two differ (UTS #35 Part 4, `#Element_intervalFormats`), and
everything that is computed once for a calendar in a locale.
-/

namespace Intl.Dates

open Data (Element)

/-- The patterns for the intervals of a skeleton, by the letter of the greatest field that is different. -/
structure Interval where
  skeleton : Skeleton
  patterns : List (Char × String)
deriving Repr, Inhabited

/-- What a locale has for a calendar. -/
structure CalendarData where
  view : View
  generator : Generator
  intervals : List Interval
  /-- What joins two dates that have no pattern together. -/
  fallback : String
  /-- What joins a date and an interval of times: that of the Gregorian calendar for dates of a middle length. -/
  glue : String
  /-- What an implementation writes for a character of a pattern. -/
  written : Char → Char
  /-- Whether a style has its hours as wide as the locale has them, when others than the locale's are asked for. -/
  keepsWidthOfHours : Bool := true
  /-- Whether the numbers of a style are written in the numbering systems that its pattern asks for. -/
  hasNumerals : Bool := false

def View.data (v : View) (written : Char → Char := id) : CalendarData := {
  view := v
  written
  generator := v.generator
  intervals := (v.children ["dateTimeFormats", "intervalFormats"]).filterMap fun e =>
    if isPlain e "intervalFormatItem" then (e.attribute? "id").map fun id =>
      -- The differences of one skeleton are inherited one by one.
      let own := v.children ["dateTimeFormats", "intervalFormats", .of "intervalFormatItem" [("id", id)]]
      { skeleton := readSkeleton id
        patterns := own.filterMap fun d => if isPlain d "greatestDifference" then do some ((← (← d.attribute? "id").toList.head?), d.text) else none }
    else none
  fallback := (v.text? ["dateTimeFormats", "intervalFormats", "intervalFormatFallback"]).getD "{0} – {1}"
  glue := { v with type := "gregorian" }.glue "medium" true }

/-! ## Where an interval is broken into its two dates -/

/-- Whose date a part of an interval has: the first one's, the last one's, or both have the same. -/
inductive Side where
  | first
  | last
  | shared
deriving DecidableEq, Repr, Inhabited

/-- The parts of a pattern for an interval, each with whose date it has. -/
abbrev Sides := List (Side × List Item)

/-- Where the first field is that repeats an earlier one: there the pattern of the second date begins. Forms of one field for a word alone and for a date
are the same here, and so are the hours of all cycles; but the number of a year and its name in a cycle, `r` and `U`, are two fields. -/
def splitPlace (items : List Item) : Nat :=
  let rec go : List Item → (seen : List (Kind × Option Char)) → Nat → Nat
    | [], _, i => i
    | .literal _ :: items, seen, i => go items seen (i + 1)
    | .field f :: items, seen, i => match f.kind with
      | some k =>
        let own := (k, if k == .year then some f.letter else none)
        if seen.contains own then i else go items (own :: seen) (i + 1)
      | none => go items seen (i + 1)
  go items [] 0

/-- One date of an interval: what is before the first field that both have, the part from there to the last such field, and what is behind it. -/
def markSide (side : Side) (repeated : List Kind) (items : List Item) : Sides :=
  let isOwn : Item → Bool
    | .field f => f.kind.any repeated.contains
    | .literal _ => false
  let before := items.takeWhile (!isOwn ·)
  let rest := (items.drop before.length).reverse
  let after := (rest.takeWhile (!isOwn ·)).reverse
  [(.shared, before), (side, (rest.drop after.length).reverse), (.shared, after)]

/-- Parts next to each other that have the same date are one. -/
def joinSides : Sides → Sides
  | [] => []
  | (side, items) :: rest => match joinSides rest with
    | (other, more) :: rest => if side == other then (side, items ++ more) :: rest
      else if items.isEmpty then (other, more) :: rest else (side, items) :: (other, more) :: rest
    | [] => if items.isEmpty then [] else [(side, items)]

/-- The pattern of an interval as its two dates. `latestFirst` is for a locale that writes the last date first. Some patterns for a difference in `field` have this field once: what
is behind the last date has its values then, and nothing is shared. -/
def sidesOf (field : Kind) (latestFirst : Bool) (items : List Item) : Sides :=
  let place := splitPlace items
  let (one, two) := (items.take place, items.drop place)
  let kinds (items : List Item) : List Kind := (fieldsOf items).filterMap (·.kind)
  let repeated := (kinds one).filter (kinds two).contains
  let (a, b) := if latestFirst then (Side.last, Side.first) else (Side.first, Side.last)
  if (kinds items).contains field && !repeated.contains field then [(a, one), (b, two)]
  else joinSides (markSide a repeated one ++ markSide b repeated two)

/-- Whether the fallback has the last date first. -/
def isLatestFirst (fallback : String) : Bool :=
  match fallback.splitOn "{0}" with
  | [before, _] => (before.splitOn "{1}").length > 1
  | _ => false

/-- A pattern of the data for an interval, which can say itself which date comes first. -/
def readInterval (field : Kind) (fallback pattern : String) : Sides :=
  if pattern.startsWith "latestFirst:" then sidesOf field true (readPattern (pattern.drop 12).toString)
  else if pattern.startsWith "earliestFirst:" then sidesOf field false (readPattern (pattern.drop 14).toString)
  else sidesOf field (isLatestFirst fallback) (readPattern pattern)

/-- The parts of a text with two places, `{0}` and `{1}`, in their order. The rest of it is read by `read`. -/
def around (read : String → List Item) (pattern : String) (zero one : Sides) : Sides :=
  let shared (s : String) : Sides := [(.shared, read s)]
  match pattern.splitOn "{0}" with
  | [before, after] =>
    match before.splitOn "{1}", after.splitOn "{1}" with
    | [start, middle], _ => joinSides (shared start ++ one ++ shared middle ++ zero ++ shared after)
    | _, [middle, rest] => joinSides (shared before ++ zero ++ shared middle ++ one ++ shared rest)
    | _, _ => zero
  | _ => zero

/-- Two whole dates or times with the fallback between them, which is a text and no pattern. -/
def wholeSides (fallback : String) (items : List Item) : Sides :=
  let kinds := (fieldsOf items).filterMap (·.kind)
  around (fun s => if s.isEmpty then [] else [.literal s]) fallback (markSide .first kinds items) (markSide .last kinds items)

/-! ## The intervals of a request

`#Interval_Format_Algorithm` says how a pattern is found when the data has one, and that otherwise two whole dates are joined. It leaves open what is done where dates differ in a field that
nobody asked for, such as the day of two times. This is as `DateIntervalFormat` of ICU does it, which all engines use. -/

/-- The fields in which two dates can differ, from the greatest. -/
inductive Difference where
  | era
  | year
  | month
  | day
  | period
  | hour
  | minute
  | second
  | fraction
deriving DecidableEq, Repr, Inhabited

/-- The letters that the data has for a difference. The hours have two. -/
def Difference.letters : Difference → List Char
  | .era => ['G']
  | .year => ['y']
  | .month => ['M']
  | .day => ['d']
  | .period => ['a', 'B']
  | .hour => ['h', 'H']
  | .minute => ['m']
  | .second => ['s']
  | .fraction => ['S']

/-- The field that a difference is in. -/
def Difference.kind : Difference → Kind
  | .era => .era
  | .year => .year
  | .month => .month
  | .day => .day
  | .period => .period
  | .hour => .hour
  | .minute => .minute
  | .second => .second
  | .fraction => .fraction

/-- How small a unit is. The second week of a month is as small as a day. -/
def Difference.size : Difference → Nat
  | .era => 0
  | .year => 10
  | .month => 20
  | .day => 30
  | .period => 40
  | .hour => 50
  | .minute => 60
  | .second => 70
  | .fraction => 80

/-- How small the unit of a field is; a zone and a period of a day that has a name are none. -/
def Field.size (f : Field) : Option Nat :=
  if "GOVXZgvxzl".toList.contains f.letter then some 0
  else if "yYuUr".toList.contains f.letter then some 10
  else if "MLQqwD".toList.contains f.letter then some 20
  else if "dEecFW".toList.contains f.letter then some 30
  else if "aA".toList.contains f.letter then some 40
  else if "hHkK".toList.contains f.letter then some 50
  else if f.letter == 'm' then some 60
  else if f.letter == 's' then some 70
  else if f.letter == 'S' then some 80
  else none

/-- Whether a pattern shows nothing that is as small as a difference. -/
def isUnseen (fields : List Field) (d : Difference) : Bool := fields.all fun f => f.size.all (· < d.size)

/-- A request as intervals are looked for: numbers have one digit, and a word has its shortest form for one letter. The offsets of zones are not looked for. -/
def forInterval (s : Skeleton) : Skeleton :=
  (s.filter fun f => !"OXx".toList.contains f.letter).map fun f =>
    if f.letter == 'M' then { f with length := if f.length < 3 then 1 else min f.length 5 }
    else if f.letter == 'E' then { f with length := if f.length ≤ 3 then 1 else min f.length 5 }
    else if "dhHkKmzv".toList.contains f.letter then { f with length := 1 }
    else f

def Skeleton.lengthOf (s : Skeleton) (letter : Char) : Nat := ((s.find? (·.letter == letter)).map (·.length)).getD 0

/-- How an interval of the data was found. -/
inductive Found where
  /-- It has the fields and the widths of the request. -/
  | asItIs
  /-- It has the fields in other widths. -/
  | wider
  /-- It has other letters for hours or zones. -/
  | byLetter
  /-- It has other fields. -/
  | other
deriving DecidableEq, Repr

/-- The interval of the data that is the closest to a request. The data has intervals with `h`, `H` and `v` only. -/
def CalendarData.closest (d : CalendarData) (request : Skeleton) : Option (Interval × Found) :=
  let asked : Skeleton := (request.filter fun f => f.letter != 'a' && f.letter != 'b').map fun f =>
    if f.letter == 'z' then { f with letter := 'v' } else if f.letter == 'k' then { f with letter := 'H' } else if f.letter == 'K' then { f with letter := 'h' } else f
  let score (i : Interval) : Nat × Bool :=
    let letters := (asked.map (·.letter) ++ i.skeleton.map (·.letter)).eraseDups
    letters.foldl (init := (0, true)) fun (distance, isSame) letter =>
      let (a, b) := (asked.lengthOf letter, i.skeleton.lengthOf letter)
      if a == b then (distance, isSame)
      else if a == 0 || b == 0 then (distance + 0x1000, false)
      else if letter == 'M' && decide (a ≤ 2) != decide (b ≤ 2) then (distance + 0x100, isSame)
      else (distance + (max a b - min a b), isSame)
  let best := d.intervals.foldl (init := (none : Option (Interval × Nat × Bool))) fun best i =>
    let own := score i
    match best with
    | some (_, distance, _) => if own.1 < distance then some (i, own) else best
    | none => some (i, own)
  best.map fun (i, distance, isSame) => (i, if !isSame then .other else if asked != request then .byLetter else if distance == 0 then .asItIs else .wider)

/-- The pattern of an interval with the letters and the widths of a request. A field gets wider where it has the width of the data's skeleton. -/
def widened (request : Skeleton) (i : Interval) (found : Found) (sides : Sides) : Sides :=
  let letterOf (letter : Char) : Char :=
    if found != .byLetter then letter
    else if letter == 'v' && request.lengthOf 'z' > 0 then 'z'
    else if letter == 'h' && request.lengthOf 'K' > 0 then 'K'
    else if letter == 'H' && request.lengthOf 'k' > 0 then 'k'
    else if letter == 'a' && request.lengthOf 'b' > 0 then 'b'
    else letter
  if found == .asItIs then sides
  else sides.map fun (side, items) => (side, items.map fun
    | .literal t => .literal t
    | .field f =>
      let f := { f with letter := letterOf f.letter }
      let own := if f.letter == 'L' then 'M' else f.letter
      .field (if i.skeleton.lengthOf own == f.length && request.lengthOf own > f.length then { f with length := request.lengthOf own } else f))

def Interval.patternFor (i : Interval) (d : Difference) : Option String := d.letters.findSome? fun letter => i.patterns.lookup letter

/-- What the data has for a difference between two dates, for a request without a time. Where the request has not the field that is different, its pattern is that of the
request with this field. -/
def CalendarData.ofDates (d : CalendarData) (request : Skeleton) (difference : Difference) : Option Sides := do
  let read (request : Skeleton) (i : Interval) (found : Found) (p : String) : Sides := widened request i found (readInterval difference.kind d.fallback p)
  let (i, found) ← d.closest request
  if found == .other then none
  let withField (s : Skeleton) (difference : Difference) : Skeleton := (difference.letters.take 1).map (fun letter => { letter, length := 1 }) ++ s
  let named (s : Skeleton) : Option Interval := d.intervals.find? fun i => i.skeleton.length == s.length && s.all fun f => i.skeleton.lengthOf f.letter == f.length
  -- What a request with one more field has, by the skeleton of the data with it or the closest one to that.
  let further (request : Skeleton) (i : Interval) (difference : Difference) : Option Sides :=
    let wanted := withField i.skeleton difference
    match (named wanted).bind fun i => (i.patternFor difference).map (i, ·) with
    | some (j, p) => some (read request j found p)
    | none => if found != .asItIs then none else (d.closest wanted).bind fun (j, found) =>
      if found == .other then none else (j.patternFor difference).map (read request j found)
  match i.patternFor difference with
  | some p => some (read request i found p)
  | none =>
    if isUnseen i.skeleton difference then none
    else match further request i difference with
      | some sides => some sides
      | none =>
        -- A year is looked for with the month too, where the month was not asked for but found.
        if difference != .year && difference != .era then none
        else if (i.patternFor .month).isSome || isUnseen i.skeleton .month || (further request i .month).isNone then none
        else (named (withField i.skeleton .month)).bind fun i => further (withField request .month) i difference

/-- The parts of an interval for a difference; `none` when a single date says all of it. `request` is the skeleton of the pattern for one date. -/
def CalendarData.interval (d : CalendarData) (request : Skeleton) (difference : Difference) : Option Sides :=
  let request := request.whole
  let asked := forInterval request
  let date : Skeleton := request.filter fun f => f.kind.any (·.isOfDate)
  let time : Skeleton := (request.filter fun f => f.kind.any (!·.isOfDate)).filter fun f => !"OXx".toList.contains f.letter
  let date' := asked.filter fun f => f.kind.any (·.isOfDate)
  let time' := asked.filter fun f => f.kind.any (!·.isOfDate)
  let whole (request : Skeleton) : Sides := wholeSides d.fallback (d.generator.best request { hours := false })
  let letter (c : Char) : Field := { letter := c, length := 1 }
  let isOfDate := difference.size ≤ Difference.day.size
  let ofTimes : Option Sides := (d.closest time').bind fun (i, found) =>
    if found == .other then none
    -- Hours up to 24 have no pattern for a morning and an afternoon.
    else (i.patternFor difference <|> if difference == .period then i.patternFor .hour else none).map fun p => widened time' i found (readInterval difference.kind d.fallback p)
  let hasTimes := (d.closest time').any fun (_, found) => found != .other
  let own : Option Sides :=
    if time.isEmpty then d.ofDates date' difference
    else if date.isEmpty then
      if !isOfDate then ofTimes
      else some (whole ((if difference == .era then [letter 'G'] else []) ++ [letter 'y', letter 'M', letter 'd'] ++ time))
    else if !hasTimes then none
    else if isOfDate then
      -- The fields that the request has not, up to the one that is different.
      let more := (["d", "M", "y", "G"].zip [Difference.day, .month, .year, .era]).filter fun (c, k) => difference.size ≤ k.size && date.lengthOf c.front == 0
      if date.lengthOf (difference.letters.headD 'd') != 0 then none
      else some (whole ((more.map fun (c, _) => letter c.front) ++ request))
    else ofTimes.map fun times => around readPattern d.glue times [(.shared, d.generator.best date { hours := false })]
  match own with
  | some sides => some sides
  | none =>
    if isUnseen (fieldsOf (d.generator.best request { hours := false })) difference then none
    else if isOfDate || date'.isEmpty || time'.isEmpty then some (whole request)
    else some (around readPattern d.glue (wholeSides d.fallback (d.generator.best time' { hours := false })) [(.shared, d.generator.best date' { hours := false })])

end Intl.Dates
