import Intl.Dates.IntervalByIcu

/-!
# Formats of ECMA-402 from patterns of UTS #35

A DateTime Format Record of ECMA-402 (§11.2.3) says of each part of a date how it is written, and has a pattern with their places. The locale data has patterns with letters. Here is what one is as the other, which
skeleton the options of a program ask for, and which formats a locale has.
-/

namespace Intl.Dates

/-- What a field of a pattern is in the text: the field of a DateTime Format Record that says how it is written, if it has one, and its place in a
pattern string (§11.2.3, table 5). -/
def ofField (f : Field) : Option (Option (String × (String ⊕ Nat)) × String) :=
  let word : String := match f.length with
    | 4 => "long"
    | 5 => "narrow"
    | _ => "short"
  let number : String := if f.length == 2 then "2-digit" else "numeric"
  let either : String := if f.isNumber then number else word
  match f.letter with
  | 'G' => some (some ("era", .inl word), "era")
  | 'y' | 'Y' | 'u' => some (some ("year", .inl number), "year")
  | 'r' => some (some ("year", .inl "numeric"), "relatedYear")
  | 'U' => some (some ("year", .inl "numeric"), "yearName")
  | 'M' | 'L' => some (some ("month", .inl either), "month")
  | 'E' | 'c' | 'e' => some (some ("weekday", .inl word), "weekday")
  | 'd' => some (some ("day", .inl number), "day")
  | 'a' | 'b' => some (none, "ampm")
  | 'B' => some (some ("dayPeriod", .inl word), "dayPeriod")
  | 'h' | 'H' | 'K' | 'k' => some (some ("hour", .inl number), "hour")
  | 'm' => some (some ("minute", .inl number), "minute")
  | 's' => some (some ("second", .inl number), "second")
  | 'S' => some (some ("fractionalSecondDigits", .inr f.length), "fractionalSecondDigits")
  | 'z' => some (some ("timeZoneName", .inl word), "timeZoneName")
  | 'O' => some (some ("timeZoneName", .inl (word ++ "Offset")), "timeZoneName")
  | 'v' => some (some ("timeZoneName", .inl (word ++ "Generic")), "timeZoneName")
  | _ => none

/-- The pattern string (§6.10) of a pattern. -/
def patternString (d : CalendarData) (items : List Item) : String := String.join (items.map fun
  | .literal t => t.map d.written
  | .field f => match ofField f with
    | some (_, place) => "{" ++ place ++ "}"
    | none => "")

/-- The fields that a format has for a pattern, one for each kind. -/
def componentsOf (items : List Item) : List (String × (String ⊕ Nat)) :=
  ((fieldsOf items).filterMap fun f => (ofField f).bind (·.1)).foldl (init := []) fun all c =>
    if all.any fun d => d.1 == c.1 then all else all ++ [c]

/-! ## What the options ask for -/

/-- A number of an option, as wide as it says. -/
def numberField (letter : Char) (value : String) : Option Field :=
  match value with
  | "numeric" => some { letter, length := 1 }
  | "2-digit" => some { letter, length := 2 }
  | _ => none

/-- A word of an option, as long as it says; `short` is how many letters a short one has. -/
def wordField (letter : Char) (short : Nat) (value : String) : Option Field :=
  match value with
  | "short" => some { letter, length := short }
  | "long" => some { letter, length := 4 }
  | "narrow" => some { letter, length := 5 }
  | _ => none

/-- The letters of a skeleton for an option of the text and its value (`#Date_Field_Symbol_Table`). -/
def optionField (property : String) (value : String ⊕ Nat) (hour : Char) : Option Field :=
  match property, value with
  | "weekday", .inl s => wordField 'E' 3 s
  | "era", .inl s => wordField 'G' 3 s
  | "year", .inl s => numberField 'y' s
  | "month", .inl s => numberField 'M' s <|> wordField 'M' 3 s
  | "day", .inl s => numberField 'd' s
  | "dayPeriod", .inl s => wordField 'B' 1 s
  | "hour", .inl s => numberField hour s
  | "minute", .inl s => numberField 'm' s
  | "second", .inl s => numberField 's' s
  | "fractionalSecondDigits", .inr n => some { letter := 'S', length := n }
  | "timeZoneName", .inl s => match s with
    | "short" => some { letter := 'z', length := 1 }
    | "long" => some { letter := 'z', length := 4 }
    | "shortOffset" => some { letter := 'O', length := 1 }
    | "longOffset" => some { letter := 'O', length := 4 }
    | "shortGeneric" => some { letter := 'v', length := 1 }
    | "longGeneric" => some { letter := 'v', length := 4 }
    | _ => none
  | _, _ => none

/-- The options of §11.1.2 that say what is written, in the order of a skeleton. -/
def optionNames : List String :=
  ["era", "year", "month", "day", "weekday", "dayPeriod", "hour", "minute", "second", "fractionalSecondDigits", "timeZoneName"]

/-- A skeleton of hours up to 12 or up to 24. A period of a day goes with hours up to 12 only. -/
def withCycle (s : Skeleton) (isTwelve : Bool) : Skeleton :=
  let s : Skeleton := s.map fun f => if f.isKind .hour then { f with letter := if isTwelve then 'h' else 'H' } else f
  if isTwelve || (s.find .hour).isNone then s else s.filter fun f => !f.isKind .period

/-! ## What a pattern is there for -/

/-- A skeleton, or a style of a date, of a time or of both. -/
inductive Wanted where
  | skeleton (s : Skeleton)
  | date (style : String)
  | time (style : String)
  | both (date time : String)

/-- A name for it, by which it can be asked for later. -/
def Wanted.name : Wanted → String
  | .skeleton s => "=" ++ String.join (s.map (·.toString))
  | .date style => "date-" ++ style
  | .time style => "time-" ++ style
  | .both ofDate ofTime => "both-" ++ ofDate ++ "-" ++ ofTime

def Wanted.read (s : String) : Option Wanted :=
  if s.startsWith "=" then some (.skeleton (readSkeleton (s.drop 1).toString))
  else match s.splitOn "-" with
    | ["date", style] => some (.date style)
    | ["time", style] => some (.time style)
    | ["both", ofDate, ofTime] => some (.both ofDate ofTime)
    | _ => none

/-- Whether a pattern has hours up to 12, up to 24, or none. -/
def isTwelve? (items : List Item) : Option Bool := ((fieldsOf items).find? (·.isKind .hour)).map fun f => f.letter == 'h' || f.letter == 'K'

/-- A pattern of the data with the hours that are asked for: the pattern itself, or the one for its fields with the other hours. These are as wide as in the pattern, where the engine keeps their width. -/
def withHoursOf (d : CalendarData) (isTwelve : Bool) (items : List Item) : List Item :=
  if (isTwelve? items).all (· == isTwelve) then items
  else
    let request := withCycle ((fieldsOf items).filter fun f => !f.isKind .period) isTwelve
    if d.generator.asIcu then d.generator.bestByIcu request { hours := d.keepsWidthOfHours } else d.generator.bestByText request

/-- The pattern of a date style and of a time style. -/
def ofDate (d : CalendarData) (style : String) : List Item := readPattern ((d.view.style? "date" style).getD "y-MM-dd")
def ofTime (d : CalendarData) (style : String) : List Item := readPattern ((d.view.style? "time" style).getD "HH:mm")
def ofBoth (d : CalendarData) (date time : String) : List Item := fillPlaces (d.view.glue date) [('0', ofTime d time), ('1', ofDate d date)]

/-- The pattern that something is there for, with hours up to 12 or up to 24 where it has any. -/
def Wanted.items (d : CalendarData) (isTwelve : Bool) : Wanted → List Item
  | .skeleton s => d.generator.best (withCycle s isTwelve)
  | .date style => ofDate d style
  | .time style => withHoursOf d isTwelve (ofTime d style)
  | .both date' time' => withHoursOf d isTwelve (ofBoth d date' time')

/-- The numbering systems that the pattern of a style asks for the numbers of its date: none where another pattern takes its place, for hours that the locale has not. -/
def Wanted.numbers (d : CalendarData) (isTwelve : Bool) : Wanted → Option String
  | .skeleton _ | .time _ => none
  | .date style => if d.hasNumerals then d.view.numbersOfStyle? "date" style else none
  | .both date' time' => if d.hasNumerals && (isTwelve? (ofBoth d date' time')).all (· == isTwelve) then d.view.numbersOfStyle? "date" date' else none

/-- The same for any pattern of the calendar. In Japanese a year of an era is written by the system for these years where the word for a year stands beside it, whatever the pattern asks for: `元年` is the first one. All engines do so, and the locale data ask for it in styles
alone (`docs/spec-issues/intl-numerals-of-a-pattern.md`). -/
def numbersFor (d : CalendarData) (asked : Option String) (items : List Item) : Option String :=
  let hasWord : Item → Bool
    | .literal t => t.toList.contains '年'
    | .field _ => false
  if asked.isNone && d.view.calendar == "japanese" && (d.view.name.splitOn "_").head? == some "ja" && items.any hasWord then some "y=jpanyear" else asked

/-! ## Formats -/

def Source.name : Source → String
  | .startRange => "startRange"
  | .endRange => "endRange"
  | .shared => "shared"

/-- A part of a pattern as the text has it: its pattern string, whose date it has, and whether it is written of the last one (`docs/spec-issues/intl-shared-parts-of-the-end.md`). -/
structure PatternPart where
  pattern : String
  source : String
  isOfLast : Bool := false
deriving Repr, Inhabited, BEq

/-- A pattern as the text has it: how each field is written, and its parts, of which a pattern for one date has one. -/
structure Shape where
  components : List (String × (String ⊕ Nat))
  /-- The pattern of the locale data where it matters: `L` and `M` are one thing in the text and two in the data, and so are `c` and `E`. -/
  own : Option String
  /-- Whether the year of ISO 8601 beside the name of a year in a cycle has two digits, which the options have no word for. -/
  hasShortRelatedYear : Bool := false
  /-- The numbering systems for its numbers that are not in the one of the locale, as a pattern asks for them. -/
  numbers : Option String := none
  parts : List PatternPart
deriving Repr, Inhabited

def Shape.of (d : CalendarData) (parts : List Part) (numbers : Option String := none) : Shape :=
  let items := parts.flatMap (·.items)
  { components := componentsOf items
    numbers := numbersFor d numbers items
    own := if (fieldsOf items).any fun f => "Lc".toList.contains f.letter then some (writePattern items) else none
    hasShortRelatedYear := (fieldsOf items).any fun f => f.letter == 'r' && f.length == 2
    parts := parts.map fun p => { pattern := patternString d p.items, source := p.source.name, isOfLast := p.isOfLast } }

/-- The pattern of one date. -/
def Shape.single (d : CalendarData) (items : List Item) (numbers : Option String := none) : Shape := .of d [{ source := .shared, items }] numbers

/-- A pattern for one date, and the one for two whole dates. -/
structure Shapes where
  one : Shape
  whole : Shape
deriving Repr, Inhabited

/-- What a DateTime Format Record is made from: the pattern with hours up to 24, or with none, and the one with hours up to 12. -/
structure Format where
  source : Wanted
  own : Shapes
  twelve : Option Shapes

/-- The pattern of one date in an interval by the text, where a date and a time are joined by the standard pattern (`#dateTimeFormat/prose-4`). -/
def Wanted.itemsInInterval (d : CalendarData) (isTwelve : Bool) : Wanted → List Item
  | .skeleton s => d.inInterval (withCycle s isTwelve)
  | .both date' time' => withHoursOf d isTwelve (fillPlaces (d.view.joining date' .standard) [('0', ofTime d time'), ('1', ofDate d date')])
  | other => other.items d isTwelve

/-- What is written where no field of a range has a pattern of its own (§11.2.3.2, [[Default]]): two whole dates. By the text a pattern of which nothing can be another one in two dates, as that of a time zone alone, is of a single date (`#Interval_Format_Algorithm/prose-1`, step 4). -/
def Wanted.wholeDates (d : CalendarData) (isTwelve : Bool) (source : Wanted) : List Part :=
  if d.generator.asIcu then (joined d.fallback (source.items d isTwelve)).partsByIcu
  else
    let items := source.itemsInInterval d isTwelve
    if (fieldsOf items).any Difference.era.canDiffer then (joined d.fallback items).parts sameField else [{ source := .shared, items }]

def Format.of (d : CalendarData) (source : Wanted) : Format :=
  let shapes (isTwelve : Bool) : Shapes :=
    let items := source.items d isTwelve
    { one := .single d items (source.numbers d isTwelve), whole := .of d (source.wholeDates d isTwelve) }
  let own := shapes false
  { source, own, twelve := if own.one.components.any (·.1 == "hour") then some (shapes true) else none }

/-- The skeletons of the formats that every locale has to have (§11.2.3), and those with the name of a time zone. -/
def requiredSkeletons : List String :=
  let months := ["M", "MM", "MMM", "MMMM", "MMMMM"]
  let dates := months.flatMap fun m => [m, m ++ "d", "y" ++ m, "y" ++ m ++ "d", "y" ++ m ++ "dE", "y" ++ m ++ "dEEEE", "y" ++ m ++ "dEEEEE"]
  let times := ["hm", "hms", "hmsS", "hmsSS", "hmsSSS"]
  let periods := ["B", "BBBB", "BBBBB"].flatMap fun b => (("h" :: times).map (b ++ ·))
  let zones := ["z", "zzzz", "O", "OOOO", "v", "vvvv"].map ("hms" ++ ·)
  dates ++ times ++ periods ++ zones ++ ["yMdEhms", "yMdEhmsSSS", "yMdhms", "yMMMdEhms", "yMMMMdEEEEhms", "yMMMMdEEEEhmsSSS"]

/-- How each part is written that a format can have, whatever their order is; formats are told from each other by that (§11.2.3), for hours up to 12 and up to 24. -/
def Format.components (f : Format) : List (Option (String ⊕ Nat)) :=
  [some f.own.one, f.twelve.map (·.one)].flatMap fun shape => optionNames.map fun name => shape.bind (·.components.lookup name)

/-- The formats that a locale has for a calendar, one for each set of parts in the widths that a program can ask for. Where a locale writes two widths in the same way, the first one is there for both. -/
def requiredFormats (d : CalendarData) : List Format :=
  (requiredSkeletons.map fun s => Format.of d (.skeleton (readSkeleton s))).foldl (init := []) fun all f =>
    if all.any fun g => g.components == f.components then all else all ++ [f]

/-- The rows of the table of range patterns (§11.2.3, table 6) with the differences that they are for. -/
def rangeRows : List (String × Difference) :=
  [("Era", .era), ("Year", .year), ("Month", .month), ("Day", .day), ("AmPm", .half), ("DayPeriod", .period), ("Hour", .hour), ("Minute", .minute), ("Second", .second),
    ("FractionalSecondDigits", .fraction)]

/-- The pattern for two dates that differ in the field of a row, if a single date does not say all of it. Intervals are looked for by the skeleton of the pattern for one date. With `byRequest` they are looked for by the fields that a
program asked for, and the time zone is written as it was asked for, whatever form the interval of the data has. -/
def rangeShape? (d : CalendarData) (source : Wanted) (isTwelve : Bool) (row : String) (byRequest : Bool := false) : Option Shape := do
  let difference ← rangeRows.lookup row
  let ofPattern := fieldsOf (source.items d isTwelve)
  let request : Skeleton := match source with
    | .skeleton s => withCycle s isTwelve
    | _ => ofPattern
  -- By the text an interval is looked for by what was asked for (`#Interval_Format_Algorithm`, its first sentence).
  if !d.generator.asIcu then some (.of d ((← d.intervalByText request (source.itemsInInterval d isTwelve) difference.canDiffer).parts sameField))
  else if byRequest then
    let pieces ← d.intervalByIcu (request.map fun f => if f.isKind .zone then { letter := 'z', length := 1 } else f) difference
    let zone := request.find .zone
    let asked : Item → Item
      | .field f => .field (if f.isKind .zone then zone.getD f else f)
      | literal => literal
    some (.of d (pieces.partsByIcu.map fun p => { p with items := p.items.map asked }))
  else some (.of d (← d.intervalByIcu ofPattern difference).partsByIcu)

end Intl.Dates
