import Intl.Answers.Numbers
import Intl.Answers.Regions
import Intl.Answers.Zones
import Intl.Dates.Formats
import Intl.Dates.Joined

/-!
# Answers about dates and times

The locale data of DateTimeFormat (§11.2.3), the matcher that finds a format for some options (§11.5.3), and the words for the parts of a date (§11.5.5),
from the patterns and names of UTS #35 Part 4.
-/

namespace Intl.Answers

open Ecma Dates

variable {O : Ops}

/-! ## Records of the text -/

def asked (path : List String) : Answer O := .asked "%Intl.DateTimeFormat%" ("LocaleData" :: path)

/-- The field of a format that has the pattern of the locale data where it matters. -/
def ownPattern : Name := n%"#pattern"

/-- The field of a format that has the numbering systems for some of its numbers, as a pattern of the locale data asks for them: `hebr` or `d=hanidays`. -/
def ownNumbers : Name := n%"#numbers"

def componentAnswers (s : Shape) : List (Name × Answer O) :=
  s.components.map (fun (name, value) => (nameOf name, match value with
    | .inl s => .text s
    | .inr n => .pure (.math (.int n)))) ++ (s.own.map fun own => (ownPattern, .text own)).toList ++ (s.numbers.map fun numbers => (ownNumbers, .text numbers)).toList ++
    if s.hasShortRelatedYear then [(n%"RelatedYearOfTwoDigits", .bool true)] else []

/-- A DateTime Range Pattern Format Record. -/
def rangeRecord (s : Shape) : Answer O :=
  .record n%"Record" (componentAnswers s ++ [(n%"PatternParts", .listOf (s.parts.map fun p =>
    .record n%"Record" ([(n%"Pattern", .text p.pattern), (n%"Source", .text p.source)] ++ if p.isOfLast && p.source == "shared" then [(n%"IsOfLast", .bool true)] else [])))])

/-- The name of a pattern with one kind of hours, for what is asked later. -/
def hoursName (isTwelve : Bool) : String := if isTwelve then "12" else "24"

/-- A DateTime Range Pattern Record: that for two whole dates, and what the implementation is asked for each field in which these differ. -/
def rangesRecord (locale calendar : String) (source : Wanted) (isTwelve : Bool) (whole : Shape) : Answer O :=
  .record n%"Record" [(n%"Default", rangeRecord whole),
    (Machine.Prim.askedBy, .pure (.enum (token "%Intl.DateTimeFormat%" ["LocaleData", locale, "ranges", calendar, source.name, hoursName isTwelve])))]

/-- The field of a format that names the locale and the calendar that it is for. -/
def ownPlace : Name := n%"#place"

/-- A DateTime Format Record, with the one that goes with hours up to 12 (`docs/spec-issues/intl-hour-of-a-cycle.md`). -/
def formatRecord (locale calendar : String) (f : Format) : Answer O :=
  let pattern (s : Shapes) : Answer O := .text (String.join (s.one.parts.map (·.pattern)))
  let place := (ownPlace, Answer.pure (.enum (token "%Intl.DateTimeFormat%" ["LocaleData", locale, "formats", calendar])))
  let patterns := [place, (n%"pattern", pattern f.own), (n%"rangePatterns", rangesRecord locale calendar f.source false f.own.whole)]
  match f.twelve with
  | none => .record n%"DateTime Format Record" (componentAnswers f.own.one ++ patterns)
  | some twelve =>
    let patterns := patterns ++ [(n%"pattern12", pattern twelve), (n%"rangePatterns12", rangesRecord locale calendar f.source true twelve.whole)]
    .record n%"DateTime Format Record" (componentAnswers f.own.one ++ patterns ++
      [(n%"FormatOfTwelveHours", .record n%"DateTime Format Record" (componentAnswers twelve.one ++ patterns))])

/-! ## Calendars and hours of a locale -/

/-- The calendars of a locale, the one that is preferred in its region first. -/
def calendarsOf (I : Implementation) (locale : String) : List String :=
  let first := ((Locale.Id.read I.grammars.core locale).bind fun id => (calendarsIn I (Regions.regionOf I id)).head?).getD "gregory"
  first :: (calendarsOfFormatters I.choices).filter (· != first)

/-- The hour cycles of a locale, by preference. -/
def cyclesOf (I : Implementation) (locale : String) : List String := ((Locale.Id.read I.grammars.core locale).map (Regions.cyclesOf I)).getD []

def styles : List (Name × String) := [(n%"full", "full"), (n%"long", "long"), (n%"medium", "medium"), (n%"short", "short")]

/-- The [[LocaleData]] of DateTimeFormat below the field of a locale. -/
def dateTimeFormatField (I : Implementation) (locale name : String) (path : List String) : Answer O :=
  match path with
  | [] =>
    let cycles := cyclesOf I locale
    let first (among : List String) (otherwise : String) : String := (cycles.find? among.contains).getD otherwise
    .record n%"Record" [
      (n%"ca", .texts (calendarsOf I locale)), (n%"nu", .texts (systemsOf I name)),
      (n%"hc", .listOf [.pure .null, .text "h11", .text "h12", .text "h23", .text "h24"]),
      (n%"hourCycle", .text (cycles.headD "h23")), (n%"hourCycle12", .text (first ["h11", "h12"] "h12")), (n%"hourCycle24", .text (first ["h23", "h24"] "h23")),
      (n%"formats", asked [locale, "formats"]), (n%"styles", asked [locale, "styles"])]
  | ["formats", calendar] => .listOf ((I.formats name calendar).map (formatRecord locale calendar))
  | ["ranges", calendar, source, hours, row] =>
    ((Wanted.read source).bind fun source => rangeShape? (I.calendarData name calendar) source (hours == hoursName true) row I.choices.rangesByRequest).elim .absent rangeRecord
  | ["styles", calendar] =>
    let d := I.calendarData name calendar
    let formats (wanted : String → Wanted) : Answer O := .record n%"Record" (styles.map fun (field, style) => (field, formatRecord locale calendar (.of d (wanted style))))
    .record n%"DateTime Styles Record" [
      (n%"Date", formats .date), (n%"Time", formats .time),
      -- The quotation marks of the pattern are no part of a pattern string.
      (n%"Connector", .record n%"Record" (styles.map fun (field, style) => (field, .text (patternString d (readPattern (d.view.glue style)))))),
      (n%"DateTimeRangeFormat", asked [locale, "both", calendar])]
  | ["both", calendar, date] => asked [locale, "both", calendar, date]
  | ["both", calendar, date, time] =>
    let f := Format.of (I.calendarData name calendar) (.both date time)
    .record n%"Record" ((n%"rangePatterns", rangesRecord locale calendar f.source false f.own.whole) ::
      (f.twelve.map fun twelve => (n%"rangePatterns12", rangesRecord locale calendar f.source true twelve.whole)).toList ++
      if I.choices.stylesByFields then [(n%"WholeFormat", formatRecord locale calendar f)] else [])
  | _ => .absent

/-- `BestFitFormatMatcher ( _options_, _formats_ )`: the pattern that UTS #35 finds for exactly these options (`#Matching_Skeletons`, `#Missing_Skeleton_Fields`). The formats say which locale and which
calendar they are for. -/
def bestFitFormatMatcher (I : Implementation) : Operation O
  | [options, formats] => fun σ => orMissing n%"BestFitFormatMatcher" (do
    let first ← (← elementsOf σ formats).head?
    let .enum place ← fieldOf σ first ownPlace | none
    let (_, [_, locale, _, calendar]) ← readToken place | none
    let skeleton := optionNames.filterMap fun property => (fieldOf σ options (nameOf property)).bind fun v =>
      let value : Option (String ⊕ Nat) := match intOf v with
        | some n => some (.inr n.toNat)
        | none => (textOf v).map .inl
      value.bind fun value => optionField property value 'h'
    some (formatRecord locale calendar (.of (I.calendarData (← I.nameOf locale) calendar) (.skeleton skeleton)))) σ
  | _ => .missing n%"BestFitFormatMatcher"

/-! ## Dates of other calendars -/

/-- The number of a year in the cycle of sixty names. -/
def cyclicYear (year : Int) : Nat := ((year - 4).emod 60).toNat + 1

/-- The calendars whose years have their names from a cycle of sixty. -/
def hasCycle (calendar : String) : Bool := calendar == "chinese" || calendar == "dangi"

/-- The number of the cycle of sixty years that a year is in, counted from the one that begins with the Gregorian year -2636. The locale data have one era for all days of these calendars (UTS #35 Part 4, `#Calendar_Data`), which has the
number 0 and no name, and in ICU each cycle is one (`Locales.asIcu`). -/
def cycleOf (year : Int) : Int := (year + 2636).fdiv 60 + 1

/-- The number that the locale data has a month by. The Hebrew year has its leap month there in all years, as the sixth of thirteen. In the calendars of China and Korea a leap month has the number of the month
before. -/
def monthNumber (calendar : String) (number : Nat) (isLeap : Bool) : Nat :=
  if calendar == "hebrew" then if isLeap then 6 else if number ≤ 5 then number else number + 1 else number

/-- Whether the month of a year has another name than in most years: the month behind the leap month of the Hebrew year has. -/
def hasLeapName (calendar : String) (isLeapYear : Bool) (number : Nat) (isLeap : Bool) : Bool := calendar == "hebrew" && isLeapYear && !isLeap && number == 6

/-- The era of a day, its year there, and whether the day is before the era. Years of an era that counts backwards are 0 and less, as the text takes them for the Gregorian calendar (§11.5.5). A day before every era has the
first one, whose years go on below 1 (`docs/spec-issues/intl-years-before-an-era.md`). -/
def eraOf (eras : List Era) (C : EcmaEngine.Calendars.Rule) (day year : Int) : Option Era × Int × Bool :=
  let own := eraAt eras day
  match own <|> eras.head? with
  | some e => (some e, match e.start with
    | some start => year - C.yearOf start + 1
    | none => year, own.isNone)
  | none => (none, year, false)

/-- An era as a ToLocalTime Record has it: its number in the locale data, and in front of that the calendar whose era it is there, where that is another one. -/
def eraText (e : Era) : String := (e.inheritedFrom.map (· ++ " ")).getD "" ++ toString e.number

/-- The same for a day in a calendar, by the era of the locale data for it, or by the cycle of its year where ICU has one for each cycle. -/
def eraOfDay (asIcu : Bool) (calendar : String) (era : Option Era) (year : Int) : String :=
  if hasCycle calendar && asIcu then toString (cycleOf year) else (era.map eraText).getD "0"

/-- What such a text says, or the text's own words for the Gregorian calendar, "BC" and "AD". -/
def readEra (era : String) : Option String × Nat :=
  match era with
  | "BC" => (none, 0)
  | "AD" => (none, 1)
  | s => match s.splitOn " " with
    | [calendar, number] => (some calendar, (readNumber number).getD 0)
    | _ => (none, (readNumber s).getD 0)

/-- `LocalTimeInCalendar ( _tz_, _epochNs_, _timeZoneIdentifier_, _calendar_ )`: a local time in nanoseconds as a ToLocalTime Record. The era is the number that the locale data has it by. -/
def localTimeInCalendar (I : Implementation) : Operation O
  | [tz, ns, zone, calendar] => orMissing n%"LocalTimeInCalendar" (do
    let name ← textOf calendar
    let ms := (← intOf tz).fdiv 1000000
    let day := ms.fdiv 86400000
    let C := ruleFor I.choices name day (← ruleOf? (ruleName name))
    let inDay := (ms.emod 86400000).toNat
    let p := dayIn I.choices name C day ((← wholeOf ns).fdiv 1000000)
    let isCyclic := hasCycle name
    let (era, year, isBefore) := eraOf (I.eras name) C day p.year
    let number (n : Int) : Answer O := .pure (.math (.int n))
    let isDaylight := (momentIn I (← textOf zone) (secondsOf (← wholeOf ns))).any (·.isDaylight)
    some (.record n%"ToLocalTime Record" ([
      (n%"Weekday", number (Zones.weekdayOf day)), (n%"Era", .text (eraOfDay I.asIcu name era p.year)), (n%"Year", number (if isCyclic then cyclicYear p.year else year)),
      (n%"RelatedYear", if isCyclic then number p.year else .pure .undefined),
      (n%"YearName", if isCyclic then .text (toString (cyclicYear p.year)) else .pure .undefined),
      -- As a number a month of the Hebrew year is its place in the year.
      (n%"Month", number ((if name == "hebrew" then p.place else p.month) - 1 : Nat)), (n%"Day", number p.day),
      (n%"Hour", number (inDay / 3600000)), (n%"Minute", number (inDay / 60000 % 60)), (n%"Second", number (inDay / 1000 % 60)),
      (n%"Millisecond", number (inDay % 1000)), (n%"InDST", .bool isDaylight),
      -- The text has no fields for these.
      (n%"NamedMonth", number (monthNumber name p.month p.isLeap))] ++
      (if isBefore then [(n%"YearBeforeEra", .bool true)] else []) ++
      (if isCyclic && p.isLeap then [(n%"LeapMonth", .bool true)] else []) ++
      if hasLeapName name p.isInLeapYear p.month p.isLeap then [(n%"LeapName", .bool true)] else [])))
  | _ => .missing n%"LocalTimeInCalendar"

/-! ## Words for the parts of a date -/

/-- A ToLocalTime Record as the names of the locale data need it. -/
def fieldsOfTime (σ : O.Store) (time : Val O.toSorts) : Fields :=
  let number (f : Name) : Int := ((fieldOf σ time f).bind intOf).getD 0
  let (eraOf, era) := readEra ((textField σ time n%"Era").getD "")
  { era, eraOf, year := number n%"Year", extendedYear := number n%"Year", relatedYear := number n%"RelatedYear"
    cycle := (textField σ time n%"YearName").bind (·.toNat?)
    month := match (fieldOf σ time n%"NamedMonth").bind intOf with
      | some month => month.toNat
      | none => (number n%"Month").toNat + 1
    isLeapMonth := (fieldOf σ time n%"LeapMonth").isSome, hasLeapName := (fieldOf σ time n%"LeapName").isSome
    day := (number n%"Day").toNat, dayOfYear := 0, modifiedJulianDay := 0
    -- The text counts the days of a week from Sunday, as 0, and the data from Monday, as 1.
    weekday := match (number n%"Weekday").toNat with
      | 0 => 7
      | day => day
    hour := (number n%"Hour").toNat, minute := (number n%"Minute").toNat }

/-- What a locale writes the fields of a date with, for the calendar of a DateTimeFormat. Numbers are for the steps of the text to write. -/
def writerOf (I : Implementation) (σ : O.Store) (format : Val O.toSorts) : Option (Writer × CalendarData) := do
  let name ← nameOfTag I (← textField σ format n%"Locale")
  let d := I.calendarData name (← textField σ format n%"Calendar")
  some ({ view := d.view, manner := { digits := id, firstDay := 1, minDays := 1, period := periodOf I name }, daysIn := fun _ => 365, zone := fun _ _ => "" }, d)

/-- How many letters a field has for a word of a width. -/
def lengthOf (style : String) : Nat := if style == "long" then 4 else if style == "narrow" then 5 else 3

/-- The name that an engine has for an era by itself, in every language, where it has one. -/
def nameOfEra (eras : List Era) (era : Nat) (eraOf : Option String) : Option String :=
  (eras.find? fun e => e.number == era && e.inheritedFrom == eraOf).bind (·.name)

/-- `DateFieldInLocale ( _dateTimeFormat_, _field_, _value_, _style_, _format_, _time_ )` -/
def dateFieldInLocale (I : Implementation) : Operation O
  | [dtf, field, _, style, format, time] => fun σ => orMissing n%"DateFieldInLocale" (do
    let (w, d) ← writerOf I σ dtf
    let own := fieldsOf (readPattern ((textField σ format ownPattern).getD ""))
    let has (letter : Char) : Bool := own.any fun f => f.letter == letter
    let letter ← match ← textOf field with
      | "weekday" => some (if has 'c' then 'c' else 'E')
      | "month" => some (if has 'L' then 'L' else 'M')
      | "era" => some 'G'
      | _ => none
    let fields := fieldsOfTime σ time
    let calendar ← textField σ dtf n%"Calendar"
    let named := if letter != 'G' then none
      else if hasCycle calendar && I.asIcu then do some ((← viewOf I σ dtf).wholeNumber (← readInteger (← textField σ time n%"Era")))
      else nameOfEra (I.eras calendar) fields.era fields.eraOf
    let style ← textOf style
    -- SpiderMonkey has the Gregorian eras of the Japanese calendar in their short form where the long one is asked for.
    let style := if letter == 'G' && fields.eraOf.isSome && I.choices.japaneseEras == .sinceMeiji && style == "long" then "short" else style
    some (.text (named.getD ((w.field fields letter (lengthOf style)).map d.written)))) σ
  | _ => .missing n%"DateFieldInLocale"

/-- `LeapMonthInLocale ( _dateTimeFormat_, _month_ )`: how a leap month is written whose number is `month`. -/
def leapMonthInLocale (I : Implementation) : Operation O
  | [dtf, month] => fun σ => orMissing n%"LeapMonthInLocale" (do
    let (w, d) ← writerOf I σ dtf
    some (.text ((((w.view.leapPattern? none).getD "{0}").replace "{0}" (← textOf month)).map d.written))) σ
  | _ => .missing n%"LeapMonthInLocale"

/-- The letter of a pattern for a number of a date, by the field of the text. -/
def letterOf : String → Option Char
  | "year" => some 'y'
  | "relatedYear" => some 'r'
  | "month" => some 'M'
  | "day" => some 'd'
  | _ => none

/-- `NumeralInLocale ( _format_, _time_, _field_, _value_, _width_ )`: a number of a date in the numbering system that the pattern of the locale data asks for, if it does (`docs/spec-issues/intl-numerals-of-a-pattern.md`). The years of the eras that
a calendar has from another one have none: in SpiderMonkey a day before Meiji has a Gregorian year in the Japanese calendar. -/
def numeralInLocale (I : Implementation) : Operation O
  | [format, time, field, value, width] => fun σ => (match textField σ format ownNumbers, (textOf field).bind letterOf with
    | some numbers, some letter =>
      if (systemOf? (readNumbers numbers) letter).isNone || letter == 'y' && (fieldsOfTime σ time).eraOf.isSome then Answer.pure .undefined
      else orMissing n%"NumeralInLocale" ((intOf value).bind fun value => (numeral? I numbers letter value (textOf width == some "2-digit")).map .text)
    | _, _ => Answer.pure .undefined) σ
  | _ => .missing n%"NumeralInLocale"

/-- `DateWordInLocale ( _dateTimeFormat_, _value_ )`: the halves of a day, and the names of the years in a cycle. -/
def dateWordInLocale (I : Implementation) : Operation O
  | [dtf, value] => fun σ => orMissing n%"DateWordInLocale" (do
    let (w, d) ← writerOf I σ dtf
    let f : Fields := { year := 0, extendedYear := 0, relatedYear := 0, month := 1, day := 1, dayOfYear := 1, weekday := 1, modifiedJulianDay := 0 }
    let text := match ← textOf value with
      | "ante meridiem" => w.field f 'a' 1
      | "post meridiem" => w.field { f with hour := 12 } 'a' 1
      | year => w.field { f with cycle := year.toNat? } 'U' 1
    some (.text (text.map d.written))) σ
  | _ => .missing n%"DateWordInLocale"

/-- `DayPeriodInLocale ( _dateTimeFormat_, _time_, _style_ )`; without a style it is the name of the period in the data, by which two times are compared (§11.5.9), or what ICU compares. -/
def dayPeriodInLocale (I : Implementation) : Operation O
  | [dtf, time, style] => fun σ => orMissing n%"DayPeriodInLocale" (do
    let (w, d) ← writerOf I σ dtf
    let f := fieldsOfTime σ time
    match textOf style with
    | some style => some (.text ((w.field f 'B' (lengthOf style)).map d.written))
    | none => some (.text (if I.asIcu then halfOfDay f.hour else w.manner.period (f.hour * 60 + f.minute)))) σ
  | _ => .missing n%"DayPeriodInLocale"

def ofDates (I : Implementation) : List (Name × Operation O) :=
  [(n%"BestFitFormatMatcher", bestFitFormatMatcher I), (n%"DateFieldInLocale", dateFieldInLocale I), (n%"DateWordInLocale", dateWordInLocale I),
    (n%"DayPeriodInLocale", dayPeriodInLocale I), (n%"LocalTimeInCalendar", localTimeInCalendar I),
    -- The calendars that V8's `Intl.supportedValuesOf` gives, in the order of their names.
    (n%"CalendarsOfFormatters", fun _ => .texts ((calendarsOfFormatters I.choices).mergeSort fun a b => a ≤ b)),
    (n%"LeapMonthInLocale", leapMonthInLocale I), (n%"NumeralInLocale", numeralInLocale I)]

end Intl.Answers
