import Intl.Dates.Interval
import Unicode.Gen.Editions
import Intl.Zones.Names

/-!
# Fields of dates and times

What each letter of a pattern stands for and how it is written by its length (UTS #35 Part 4, `#Date_Field_Symbol_Table`): numbers with zeros in front, names in their widths, and time zones in all of
their forms with what is taken when one has none (`#Time_Zone_Goals`).
-/

namespace Intl.Dates

open Data (Path Step Element)

/-! ## A date and a time as a pattern needs them -/

/-- A date and a time in a calendar. -/
structure Fields where
  /-- The number of the era in the data, and the calendar whose era it is there, where that is another one. -/
  era : Nat := 0
  eraOf : Option String := none
  /-- The year of the era, the year of the calendar as one number, and the year of the Gregorian calendar in which that begins. -/
  year : Int
  extendedYear : Int
  relatedYear : Int
  /-- The number of the year in a cycle of names, for a calendar that has one. -/
  cycle : Option Nat := none
  /-- The number of the month in the data, and whether it is a leap month. -/
  month : Nat
  isLeapMonth : Bool := false
  /-- Whether the month has another name in a leap year, as the seventh of the Hebrew calendar. -/
  hasLeapName : Bool := false
  day : Nat
  dayOfYear : Nat
  /-- 1 for Monday to 7 for Sunday. -/
  weekday : Nat
  /-- The number of days since 17 November 1858, by the local date. -/
  modifiedJulianDay : Int
  hour : Nat := 0
  minute : Nat := 0
  second : Nat := 0
  nanosecond : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- How a locale writes numbers, and what is common in its region. -/
structure Manner where
  /-- A number with its digits in the numbering system of the locale. -/
  digits : String → String
  firstDay : Nat
  minDays : Nat
  /-- A period of a day by the rules of the locale. -/
  period : (minutes : Nat) → String

/-- A number with at least so many digits. -/
def padded (least : Nat) (n : Int) : String :=
  let own := toString n.natAbs
  (if n < 0 then "-" else "") ++ String.ofList (List.replicate (least - own.length) '0') ++ own

/-- A year: two letters are its last two digits, and any other number of them is how many digits it has at least. -/
def yearText (length : Nat) (year : Int) : String := if length == 2 then padded 2 (year.emod 100) else padded length year

/-- The width that a name has by the length of its field: three letters and fewer are the abbreviated one, four the wide one, five the narrow one, and six the short one of days. -/
def nameWidth (length : Nat) : String := if length == 4 then "wide" else if length == 5 then "narrow" else if length == 6 then "short" else "abbreviated"

/-- A name of a month, a quarter, a day of the week or a period of a day in one of the four widths; without a short one of a day the abbreviated one. -/
def View.named (v : View) (element type : String) (length : Nat) (isAlone : Bool) (more : List (String × String) := []) : Option String :=
  let get (width : String) : Option String :=
    v.text? [.of (element ++ "s") [], .of (element ++ "Context") [("type", contextName isAlone)], .of (element ++ "Width") [("type", width)],
      Step.of element ((("type", type) :: more).mergeSort fun a b => a.1 ≤ b.1)]
  get (nameWidth length) <|> if length == 6 then get "abbreviated" else none

/-- A month: its number with one letter or two, and its name with more. A leap month has the pattern for one around both, and a month with a name of its own in leap years has that. -/
def View.monthText (v : View) (m : Manner) (f : Fields) (length : Nat) (isAlone : Bool) : String :=
  let around (width : Option String) (s : String) : String := if f.isLeapMonth then ((v.leapPattern? width isAlone).map fun p => p.replace "{0}" s).getD s else s
  if length ≤ 2 then around none (m.digits (padded length f.month))
  else
    let leapName := if f.hasLeapName then v.named "month" (toString f.month) length isAlone [("yeartype", "leap")] else none
    let name := (leapName <|> v.named "month" (toString f.month) length isAlone).getD (toString f.month)
    around (some (if length == 5 then "narrow" else if length == 4 then "long" else "short")) name

/-- The number of a day in a week that begins with the first day of the region. -/
def localWeekday (m : Manner) (weekday : Nat) : Nat := (weekday + 7 - m.firstDay % 7) % 7 + 1

/-- The year that a week belongs to, with the number of the week in it (`#Date_Patterns_Week_Of_Year`): the last week of the year before where a day is before the first week, and the first one of the next year where the
week has enough days there. `daysIn` is how many days a year has. -/
def weekOfYear (m : Manner) (daysIn : Int → Nat) (f : Fields) : Int × Nat :=
  let week := Regions.weekNumber m.firstDay m.minDays f.dayOfYear f.weekday
  if week == 0 then
    let days := daysIn (f.extendedYear - 1)
    (f.extendedYear - 1, Regions.weekNumber m.firstDay m.minDays (days + f.dayOfYear) f.weekday)
  else
    -- How many days of this week are in the next year.
    let left := daysIn f.extendedYear - f.dayOfYear
    let more := 7 - localWeekday m f.weekday
    if left < more && m.minDays ≤ more - left then (f.extendedYear + 1, 1) else (f.extendedYear, week)

/-- The digits of a fraction of a second, cut off and not rounded; nine are all that there are, and more are zeros. -/
def fractionText (length nanosecond : Nat) : String :=
  let all := padded 9 nanosecond
  String.ofList (all.toList.take length ++ List.replicate (length - 9) '0')

/-! ## Time zones by letters -/

/-- An offset in a form of ISO 8601: with or without a `:`, with minutes only where they are not 0, with seconds where there are some, and `Z` for no offset. -/
def isoOffset (hasColon hasMinutes hasSeconds hasZ : Bool) (seconds : Int) : String :=
  if hasZ && seconds == 0 then "Z"
  else
    let n := seconds.natAbs
    let (h, m, s) := (n / 3600, n / 60 % 60, n % 60)
    let colon := if hasColon then ":" else ""
    (if seconds < 0 then "-" else "+") ++ Zones.twoDigits h ++ (if hasMinutes || m != 0 then colon ++ Zones.twoDigits m else "") ++ if hasSeconds && s != 0 then colon ++ Zones.twoDigits s else ""

/-- What a zone is called by a letter and its length, with what is taken where it has no such name (`#Time_Zone_Goals`): a name with its place, then the place alone, and then the offset. `id` is its short
identifier in the locale data, and `isKnown` is whether the locale data has the zone at all. -/
def zoneText (z : Zones.View) (moment : Zones.Moment) (id : String) (isKnown : Bool) (letter : Char) (length : Nat) : String :=
  let isLong := length == 4
  let offset (isLong : Bool) : String := z.offset isLong moment.offset
  let own (form : Zones.Form) : Option String := if isKnown then z.nameByText moment isLong form else none
  let iso (hasZ : Bool) : String := isoOffset (length == 3 || length == 5) (length != 1) (length ≥ 4) hasZ moment.offset
  match letter with
  | 'z' => (own (if moment.isDaylight then .daylight else .standard)).getD (offset isLong)
  | 'v' => (own .generic <|> if isKnown then z.location? moment.zone .generic else none).getD (offset isLong)
  | 'O' => offset isLong
  | 'Z' => if length ≤ 3 then isoOffset false true true false moment.offset else if length == 4 then offset true else isoOffset true true true true moment.offset
  | 'X' => iso true
  | 'x' => iso false
  | 'V' => if length == 1 then (if isKnown then id else "unk") else if length == 2 then moment.zone else if length == 3 then z.city (if isKnown then moment.zone else "Etc/Unknown")
      else (if isKnown then z.location? moment.zone .generic else none).getD (offset true)
  | _ => offset isLong

/-- An offset that is not known (`gmtUnknownFormat`). -/
def unknownOffset (z : Zones.View) : String := (z.text? ["gmtUnknownFormat"]).getD "GMT+?"

/-! ## A pattern as a text -/

/-- What a pattern is written with: the names of the calendar, how numbers are written, how long years are, and the zone. -/
structure Writer where
  view : View
  manner : Manner
  daysIn : Int → Nat
  zone : (letter : Char) → (length : Nat) → String
  /-- What stands between the seconds and their fraction. -/
  decimal : String := "."

/-- A field of a date or a time by its letter and its length. -/
def Writer.field (w : Writer) (f : Fields) (letter : Char) (length : Nat) : String :=
  let (v, m) := (w.view, w.manner)
  let number (n : Int) : String := m.digits (padded length n)
  let hourOf12 := f.hour % 12
  let period (type : String) : String := (v.named "dayPeriod" type length false <|> v.named "dayPeriod" (if f.hour < 12 then "am" else "pm") length false).getD type
  match letter with
  | 'G' => ({ v with type := f.eraOf.getD v.type }.era? f.era (if length == 5 then "narrow" else if length == 4 then "long" else "short")).getD (toString f.era)
  | 'y' => m.digits (yearText length f.year)
  | 'Y' => m.digits (yearText length (weekOfYear m w.daysIn f).1)
  | 'u' => number f.extendedYear
  -- A year of a cycle has its name, and a calendar without one the number of the year.
  | 'U' => ((f.cycle.map toString).bind v.yearName?).getD (m.digits (padded 1 f.year))
  -- The Gregorian year has the digits of ASCII in every numbering system.
  | 'r' => padded length f.relatedYear
  | 'Q' | 'q' =>
    let quarter := (f.month - 1) / 3 + 1
    if length ≤ 2 then number quarter else (v.named "quarter" (toString quarter) length (letter == 'q')).getD (toString quarter)
  | 'M' => v.monthText m f length false
  | 'L' => v.monthText m f length true
  | 'l' => ""
  | 'w' => number (weekOfYear m w.daysIn f).2
  | 'W' => number (Regions.weekNumber m.firstDay m.minDays f.day f.weekday)
  | 'd' => number f.day
  | 'D' => number f.dayOfYear
  | 'F' => number ((f.day - 1) / 7 + 1)
  | 'g' => number f.modifiedJulianDay
  | 'E' | 'e' | 'c' =>
    if letter != 'E' && length ≤ 2 then m.digits (padded (if letter == 'c' then 1 else length) (localWeekday m f.weekday))
    else let day := (Regions.days[f.weekday - 1]?).getD ""; (v.named "day" day (max 3 length) (letter == 'c')).getD day
  | 'a' => period (if f.hour < 12 then "am" else "pm")
  | 'b' => period (if f.minute == 0 && f.hour == 12 then "noon" else if f.minute == 0 && f.hour == 0 then "midnight" else if f.hour < 12 then "am" else "pm")
  | 'B' => period (m.period (f.hour * 60 + f.minute))
  | 'h' => number (if hourOf12 == 0 then 12 else hourOf12 : Nat)
  | 'H' => number f.hour
  | 'K' => number hourOf12
  | 'k' => number (if f.hour == 0 then 24 else f.hour : Nat)
  | 'm' => number f.minute
  | 's' => number f.second
  | 'S' => m.digits (fractionText length f.nanosecond)
  | 'A' => number (((f.hour * 60 + f.minute) * 60 + f.second) * 1000 + f.nanosecond / 1000000 : Nat)
  | c => if "zZOvVXx".contains c then w.zone c length else String.ofList (List.replicate length c)

/-- A pattern as a text. Where two fields would put digits next to each other that are not of one number, such as an offset and the hour behind it, the character of `placeholderBoundarySpacing` stands between them. -/
def Writer.write (w : Writer) (f : Fields) (items : List Item) : String :=
  let space := (w.view.I.text? w.view.name ["characters", .of "placeholderBoundarySpacing" [("scopes", "datetime"), ("type", "digit-digit")]]).getD ""
  let isDigit (c : Option Char) : Bool := c.any fun c => Unicode.reference.generalCategory c.toNat == .Nd
  let rec go (last : Option Char) (wasField : Bool) : List Item → String
    | [] => ""
    | .literal t :: items => t ++ go (t.toList.getLast? <|> last) false items
    | .field g :: items =>
      let own := w.field f g.letter g.length
      (if wasField && isDigit last && isDigit own.toList.head? then space else "") ++ own ++ go (own.toList.getLast? <|> last) true items
  go none false items

/-! ## Symbols of a request that no pattern has (`j`, `J`, `C`) -/

/-- A request with the hours of a locale in the place of `j`, `J` and `C`: how many letters there are says whether the hour has two digits, and how wide the period of the day is. `C` takes the first of the
region's hours that a pattern is there for, with its own kind of period. -/
def withHours (preferred : String) (allowed : List String) (has : String → Bool) (s : Skeleton) : Skeleton :=
  s.flatMap fun f =>
    if f.letter == 'j' || f.letter == 'C' then
      let own := if f.letter == 'j' then preferred else (allowed.find? has).getD preferred
      let hour := (own.toList.head?).getD 'H'
      let isTwelve := hour == 'h' || hour == 'K'
      let period := (own.toList.drop 1).head?.getD 'a'
      let width := if f.length ≤ 2 then 1 else if f.length ≤ 4 then 4 else 5
      { letter := hour, length := if f.length % 2 == 0 then 2 else 1 } :: if isTwelve then [{ letter := period, length := width }] else []
    -- Hours without a period of the day.
    else if f.letter == 'J' then [{ letter := (preferred.toList.head?).getD 'H', length := f.length }]
    else [f]

/-! ## Eras (`#Calendar_Data`) -/

/-- An era of a calendar: its number, its code with other names, and the day on which it begins, if it has one. -/
structure Era where
  number : Nat
  code : String
  aliases : List String := []
  start : Option Int
  /-- The calendar that has it, by its name in the data, where this one inherits it: the numbers and the names of the two are apart. -/
  inheritedFrom : Option String := none
  /-- What an engine calls it in every language, where it does not go by the data. -/
  name : Option String := none
deriving DecidableEq, Repr, Inhabited

/-- A date such as `1868-10-23` or `-271821-04-20`, as the number of its day. -/
def readDay (s : String) : Option Int :=
  let (sign, s) := if s.startsWith "-" then ((-1 : Int), (s.drop 1).toString) else (1, s)
  match s.splitOn "-" with
  | [y, m, d] => do some (Zones.daysFromCivil (sign * (← y.toNat?)) (← m.toNat?) (← d.toNat?))
  | _ => none

/-- The eras of a calendar, those of the calendar that it inherits from among them, in the order in which they begin. `fuel` bounds how many calendars inherit from each other. -/
def erasOf (r : Data.Release) : (fuel : Nat) → String → List Era
  | 0, _ => []
  | fuel + 1, calendar =>
    match ((r.root "supplemental/supplementalData").path ["calendarData", "calendar"]).find? fun e => e.attribute? "type" == some calendar with
    | none => []
    | some e =>
      let inherited := (e.all "inheritEras").flatMap fun i =>
        let other := (i.attribute? "calendar").getD ""
        (erasOf r fuel other).map fun era => { era with inheritedFrom := era.inheritedFrom <|> some other }
      let own := (e.path ["eras", "era"]).filterMap fun era => do
        some { number := ← (← era.attribute? "type").toNat?, code := (era.attribute? "code").getD "", aliases := Locale.words ((era.attribute? "aliases").getD ""), start := (era.attribute? "start").bind readDay }
      (inherited ++ own).mergeSort fun a b => match a.start, b.start with
        | none, _ => true
        | some _, none => false
        | some x, some y => decide (x ≤ y)

/-- The era of a day: the last one that has begun. -/
def eraAt (eras : List Era) (day : Int) : Option Era := (eras.filter fun e => e.start.all (· ≤ day)).getLast?

/-- spec 017 FR12: the era of a day has begun by then. -/
theorem eraAt_has_begun {eras : List Era} {day : Int} {e : Era} (h : eraAt eras day = some e) : ∀ s, e.start = some s → s ≤ day := by
  intro s hs
  have := (List.mem_filter.mp (List.mem_of_getLast? h)).2
  simpa [hs] using this

end Intl.Dates
