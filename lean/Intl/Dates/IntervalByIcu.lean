import Intl.Dates.Interval

/-!
# Intervals of dates and times as ICU finds them

V8, SpiderMonkey and JavaScriptCore have the intervals of ICU, whose `DateIntervalFormat` finds a pattern by another rule than UTS #35 (`docs/spec-issues/uts35-as-icu-finds-it.md`). Nothing here is from a sentence of the text, and no mark names it. Each
definition names its function and its lines in ICU 78.3: those of `getBestSkeleton`, `getIntervalPattern` and `validateAndProcessPatternLetter` are of `dtitvinf.cpp`, those of `isFieldUnitIgnored` and its levels of `smpdtfmt.cpp`, those of `addOverlapSpans` of `formattedval_iterimpl.cpp`, and all others of `dtitvfmt.cpp`:

* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/dtitvfmt.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/dtitvinf.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/smpdtfmt.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/formattedval_iterimpl.cpp
-/

namespace Intl.Dates

/-- Two fields are the same when they have the same letter, so that `L` and `M` are two (`splitPatternInto2Part`, lines 1506 to 1577). -/
def sameLetter : Sameness := fun f => f.kind.map (·, some f.letter)

/-- The parts of an interval for ECMA-402: what two dates have in common is found by the letters, too (`addOverlapSpans`, lines 86 to 123). -/
def Pieces.partsByIcu (p : Pieces) : List Part := p.parts sameLetter

/-- The period of a day by which two times are compared. It is the half alone, so that noon and half an hour later are one hour for ICU (`formatImpl`, lines 418 to 542). -/
def halfOfDay (hour : Nat) : String := if hour < 12 then "am" else "pm"

/-- A request whose hour has one letter, and hours up to 12 a period with one, three or five; hours up to 24 have none (`normalizeHourMetacharacters`, lines 963 to 1051). -/
def withPlainHour (s : Skeleton) : Skeleton := match s.find .hour with
  | none => s
  | some hour =>
    let period := s.find .period
    let length := max hour.length ((period.map (·.length)).getD 0)
    let isTwelve := hour.letter == 'h' || hour.letter == 'K'
    let periods : Skeleton := if isTwelve then [{ letter := (period.map (·.letter)).getD 'a', length := if length ≥ 5 then 5 else if length ≥ 3 then 3 else 1 }] else []
    (s.filter fun f => !f.isKind .period && !f.isKind .hour) ++ [{ hour with length := 1 }] ++ periods

/-- A request as intervals are looked for: numbers have one digit, and a word has its shortest form for one letter (`getDateTimeSkeleton`, lines 1054 to 1187). -/
def forInterval (s : Skeleton) : Skeleton := s.map fun f =>
  if f.letter == 'M' then { f with length := if f.length < 3 then 1 else min f.length 5 }
  else if f.letter == 'E' then { f with length := if f.length ≤ 3 then 1 else min f.length 5 }
  else if "dhHkKmzv".toList.contains f.letter then { f with length := 1 }
  else f

def Skeleton.lengthOf (s : Skeleton) (letter : Char) : Nat := ((s.find? (·.letter == letter)).map (·.length)).getD 0

/-- How an item of the data was found: what `getBestSkeleton` says of the difference, as 0, 1, 2 and -1. -/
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

/-- The item that is the closest to a request, letter by letter (`getBestSkeleton`, lines 541 to 666). The data have items with `h`, `H` and `v` only. Of two that are as close ICU takes the first one of a hash table, and this the first one of the data. -/
def CalendarData.closestByIcu (d : CalendarData) (request : Skeleton) : Option (Interval × Found) :=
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

/-- A pattern with the letters and the widths of a request. A field gets wider where it has the width of the data's skeleton (`adjustFieldWidth`, lines 1691 to 1826). -/
def widened (request : Skeleton) (i : Interval) (found : Found) (items : List Item) : List Item :=
  let asks (letter : Char) : Bool := found == .byLetter && request.lengthOf letter > 0
  let letterOf (letter : Char) : Char :=
    if letter == 'v' && asks 'z' then 'z' else if letter == 'h' && asks 'K' then 'K' else if letter == 'H' && asks 'k' then 'k' else if letter == 'a' && asks 'b' then 'b' else letter
  if found == .asItIs then items
  else items.map fun
    | .literal t => .literal t
    | .field f =>
      let f := { f with letter := letterOf f.letter }
      let own := if f.letter == 'L' then 'M' else f.letter
      .field (if i.skeleton.lengthOf own == f.length && request.lengthOf own > f.length then { f with length := request.lengthOf own } else f)

/-- How small a unit is (`fgCalendarFieldToLevel`, lines 1134 to 1144). ICU knows the two halves of a day alone. -/
def Difference.size : Difference → Nat
  | .era => 0
  | .year => 10
  | .month => 20
  | .day => 30
  | .half => 40
  | .period | .hour => 50
  | .minute => 60
  | .second => 70
  | .fraction => 80

/-- How small the unit of a field is, and `none` for a period of the day that has a name (`getLevelFromChar`, lines 1146 to 1174). -/
def Field.size (f : Field) : Option Nat :=
  let sizes : List (String × Nat) := [("GOVXZgvxzl", 0), ("yYuUr", 10), ("MLQqwD", 20), ("dEecFW", 30), ("aA", 40), ("hHkK", 50), ("m", 60), ("s", 70), ("S", 80)]
  (sizes.find? fun (letters, _) => letters.toList.contains f.letter).map (·.2)

/-- Whether a pattern shows nothing that is as small as a difference (`isFieldUnitIgnored`, lines 4206 to 4246). -/
def isUnseen (fields : List Field) (d : Difference) : Bool := fields.all fun f => f.size.all (· < d.size)

/-- The pattern of an item for a difference (`getIntervalPattern`, lines 182 to 203; `validateAndProcessPatternLetter`, lines 327 to 352, reads the letters). Of `a` and `B`, which are one field, the first one counts, and the entries are in the order of their names. -/
def Interval.patternByIcu (i : Interval) (d : Difference) : Option String :=
  let letters : List Char := match d with
    | .half => ['a', 'B']
    | .period | .hour => ['h', 'H']
    | d => [d.letter]
  (i.patterns.find? fun (letter, _) => letters.contains letter).map (·.2)

/-- A pattern of the data in its two pieces (`setPatternInfo`, lines 1330 to 1354). One in which no letter comes twice has one piece, and the engines write a single date then, for ICU tells them of no part that is of one date alone. -/
def CalendarData.readByIcu (d : CalendarData) (single : List Item) (adjusted : List Item → List Item) (pattern : String) : Pieces :=
  let p := readPieces sameLetter d.fallback pattern
  if p.two.isEmpty then { one := single, two := [] } else { p with one := adjusted p.one, two := adjusted p.two }

/-- What `setIntervalPattern` finds for one field (lines 1427 to 1502): the pieces, and the two skeletons with the field in front of them, where it looked for a pattern of these since the item of `best` has none. -/
def CalendarData.ofField (d : CalendarData) (single : List Item) (found : Found) (request best : Skeleton) (difference : Difference) : Option Pieces × Option (Skeleton × Skeleton) :=
  let named (s : Skeleton) : Option Interval := d.intervals.find? (·.skeleton == s)
  let of (i : Interval) (found : Found) : Option Pieces := (i.patternByIcu difference).map (d.readByIcu single (widened request i found))
  match (named best).bind (of · found) with
  | some pieces => (some pieces, none)
  | none =>
    if isUnseen best difference then (none, none)
    else
      let field : Field := { letter := difference.letter, length := 1 }
      let closest : Option Pieces := if found != .asItIs then none else (d.closestByIcu (field :: best)).bind fun (i, found) => if found == .other then none else of i found
      ((named (field :: best)).bind (of · found) <|> closest, some (field :: request, field :: best))

/-- What the data have for dates without a time (`setSeparateDateTimePtn`, lines 1214 to 1308). The function above is called for the day, the month, the year and the era, one after the other, and leaves the longer skeletons in two variables. If the month was found
with these, the next two calls start from the variables, which the one for the year changes again: so a day alone has a pattern for two eras, over `Md`, `yMd` and `GyMd`, and a month with its day has none. -/
def CalendarData.ofDates (d : CalendarData) (single : List Item) (request : Skeleton) (difference : Difference) : Option Pieces := do
  let (i, found) ← d.closestByIcu request
  if found == .other then none
  let look (from_ : Skeleton × Skeleton) : Difference → Option Pieces × Option (Skeleton × Skeleton) := d.ofField single found from_.1 from_.2
  let start := (request, i.skeleton)
  let (ofDay, kept) := look start .day
  let (ofMonth, more) := look start .month
  let kept := more <|> kept
  let isExtended := ofMonth.isSome && kept.isSome
  let (ofYear, more) := look (if isExtended then kept.getD start else start) .year
  match difference with
  | .day => ofDay
  | .month => ofMonth
  | .year => ofYear
  | .era => (look (if isExtended then (more <|> kept).getD start else start) .era).1
  | _ => none

/-- The pieces for a difference, and `none` where a single date says all (`initializePattern`, lines 750 to 959; `formatImpl`, lines 419 to 537; `fallbackFormat`, lines 1620 to 1676). Dates that differ in a field that nobody asked for, such as the day of two
times, are written with it. What joins a date and an interval of times is that of the Gregorian calendar for dates of a middle length, whatever the calendar and the date are. -/
def CalendarData.intervalByIcu (d : CalendarData) (request : Skeleton) (difference : Difference) : Option Pieces :=
  let request := request.whole
  -- Offsets of zones are in no skeleton of `getDateTimeSkeleton`, which has no case for their letters.
  let plain := (withPlainHour request).filter fun f => !"OXx".toList.contains f.letter
  let ofDate (s : Skeleton) : Skeleton := s.filter fun f => f.kind.any (·.isOfDate)
  let ofTime (s : Skeleton) : Skeleton := s.filter fun f => f.kind.any (!·.isOfDate)
  let (date, time) := (ofDate plain, ofTime plain)
  let (date', time') := (ofDate (forInterval plain), ofTime (forInterval plain))
  let best (request : Skeleton) : List Item := d.generator.bestByIcu request { hours := false }
  let single := best request
  let letter (c : Char) : Field := { letter := c, length := 1 }
  let glue := { d.view with type := "gregorian" }.glue "medium" true
  let beside (date : Skeleton) (times : Pieces) : Pieces := if times.two.isEmpty then { one := single, two := [] } else besideDate glue (best date) times
  let ofTimes : Option Pieces := (d.closestByIcu time').bind fun (i, found) =>
    if found == .other then none
    -- Hours up to 24 have no pattern for a morning and an afternoon.
    else (i.patternByIcu difference <|> if difference == .half then i.patternByIcu .hour else none).map (d.readByIcu (best time') (widened time' i found))
  let hasTimes := (d.closestByIcu time').any fun (_, found) => found != .other
  let own : Option Pieces :=
    if time.isEmpty then d.ofDates single date' difference
    else if date.isEmpty then
      if !difference.isOfDate then ofTimes
      else some (joined d.fallback (best ((if difference == .era then [letter 'G'] else []) ++ [letter 'y', letter 'M', letter 'd'] ++ time)))
    else if !hasTimes then none
    else if difference.isOfDate then
      -- The fields that the request has not, up to the one that is different (`setFallbackPattern`, lines 1312 to 1325).
      let more := [Difference.day, .month, .year, .era].filter fun k => difference.size ≤ k.size && date.lengthOf k.letter == 0
      if date.lengthOf difference.letter != 0 then none else some (joined d.fallback (best (more.map (letter ·.letter) ++ request)))
    else ofTimes.map (beside date)
  own <|>
    if isUnseen (fieldsOf single) difference then none
    else if difference.isOfDate || date.isEmpty || time.isEmpty then some (joined d.fallback single)
    else some (beside date' (joined d.fallback (best time')))

end Intl.Dates
