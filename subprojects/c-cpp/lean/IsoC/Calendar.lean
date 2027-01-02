/-!
# The calendar and the local time

C23 7.29 counts time by the Gregorian calendar, and leaves it to an implementation which time zone is the local one and when Daylight Saving Time is in effect there (C23 7.29.1p1/4). A zone here is how far its time is before UTC, and the two days of a
year on which that changes, as most countries have them: the first, second, third, fourth or last one of a weekday in a month.
-/

namespace IsoC.Calendar

/-- Days from the first day of 1970 to the first one of March of a year, by the Gregorian rule for leap years (C23 7.29.1p1/2). -/
def daysToMarch (year : Int) : Int := 365 * year + year.fdiv 4 - year.fdiv 100 + year.fdiv 400 - 719468

/-- Days since the beginning of 1970 for a year, a month from 0 on, which can be any number, and a day (C23 7.29.1p1/2). -/
def daysOf (year month day : Int) : Int :=
  let year := year + month.fdiv 12
  let month := month.fmod 12
  -- Counted from March on, so that the day that is put in is the last one of its year.
  let (year, month) := if month < 2 then (year - 1, month + 10) else (year, month - 2)
  daysToMarch year + (153 * month + 2) / 5 + day - 1

/-- Whether a year of the Gregorian calendar has a 29th of February (C23 7.29.1p1). -/
def isLeap (year : Int) : Bool := year.fmod 4 = 0 && (year.fmod 100 ≠ 0 || year.fmod 400 = 0)

/-- The year, the month from 0 on and the day of a number of days since the beginning of 1970 (C23 7.29.1p1/2). -/
def dateOf (days : Int) : Int × Int × Int :=
  let days := days + 719468
  let (era, rest) := (days.fdiv 146097, days.fmod 146097)
  let year := (rest - rest / 1460 + rest / 36524 - rest / 146096) / 365
  let inYear := rest - (365 * year + year / 4 - year / 100)
  let month := (5 * inYear + 2) / 153
  let day := inYear - (153 * month + 2) / 5 + 1
  let (month, more) := if month < 10 then (month + 2, 0) else (month - 10, 1)
  (year + era * 400 + more, month, day)

/-- The day of the week from Sunday on. The first day of 1970 was a Thursday. -/
def weekday (days : Int) : Int := (days + 4).fmod 7

/-- A broken-down time (C23 7.29.1p4/9, 7.29.1p6, 7.29.1p4/8). -/
structure Broken where
  sec : Int
  min : Int
  hour : Int
  mday : Int
  mon : Int
  year : Int
  wday : Int
  yday : Int
  /-- C23 7.29.1p6/4 -/
  isdst : Int
deriving DecidableEq, Repr, Inhabited

/-- Whether these members are in their normal ranges (C23 7.29.1p6/2, 7.29.1p6/3). The year has no range there, and neither has the member for Daylight Saving Time. -/
def Broken.isNormalIn (own : Broken) (members : List String) : Bool :=
  members.all fun member =>
    let inRange (n low high : Int) : Bool := low ≤ n && n ≤ high
    match member with
    | "tm_sec" => inRange own.sec 0 60
    | "tm_min" => inRange own.min 0 59
    | "tm_hour" => inRange own.hour 0 23
    | "tm_mday" => inRange own.mday 1 31
    | "tm_mon" => inRange own.mon 0 11
    | "tm_wday" => inRange own.wday 0 6
    | "tm_yday" => inRange own.yday 0 365
    | _ => true

/-- C23 K.3.8.2p1 -/
def Broken.isNormal (own : Broken) : Bool := own.isNormalIn ["tm_sec", "tm_min", "tm_hour", "tm_mday", "tm_mon", "tm_wday", "tm_yday"]

/-- A number of seconds since the beginning of 1970 as a broken-down time (C23 7.29.1p5). -/
def brokenOf (time : Int) : Broken :=
  let (days, rest) := (time.fdiv 86400, time.fmod 86400)
  let (year, month, day) := dateOf days
  { sec := rest % 60, min := rest / 60 % 60, hour := rest / 3600, mday := day, mon := month, year := year - 1900, wday := weekday days, yday := days - daysOf year 0 1, isdst := 0 }

/-- The seconds of a broken-down time whose members can have any values (C23 7.29.2.3p2/2, 7.29.2.4p2/2). -/
def secondsOf (own : Broken) : Int := daysOf (own.year + 1900) own.mon own.mday * 86400 + own.hour * 3600 + own.min * 60 + own.sec

/-! ## Zones -/

/-- When the local time changes in each year: in a month from 0 on, on the first (0), second, third, fourth or last (4) one of a weekday, so many seconds behind midnight by the time that holds until then (C23 7.29.1p1/4). -/
structure Change where
  month : Int
  week : Nat
  weekday : Int
  seconds : Int
deriving Repr, Inhabited

/-- The day of a change in a year, by its days since the beginning of 1970. -/
def Change.dayIn (own : Change) (year : Int) : Int :=
  let first := daysOf year own.month 1
  let day := first + (own.weekday - Calendar.weekday first).fmod 7 + 7 * own.week
  if day < daysOf year (own.month + 1) 1 then day else day - 7

/-- Daylight Saving Time (C23 7.29.1p1/3): its name, how many seconds it is before UTC, and when it begins and ends. -/
structure Summer where
  name : String
  offset : Int
  start : Change
  stop : Change
deriving Repr, Inhabited

/-- A time zone: its name, how many seconds its time is before UTC, and its Daylight Saving Time (C23 7.29.1p1/3, 7.29.1p1/4). -/
structure Zone where
  /-- C23 7.29.3.6p7/11 -/
  name : String := "UTC"
  offset : Int := 0
  summer : Option Summer := none
deriving Repr, Inhabited

/-- Whether Daylight Saving Time is in effect at a calendar time (C23 7.29.1p1/3). -/
def Zone.isSummer (zone : Zone) (time : Int) : Bool :=
  match zone.summer with
  | none => false
  | some own =>
    let (year, _, _) := dateOf ((time + zone.offset).fdiv 86400)
    let start := own.start.dayIn year * 86400 + own.start.seconds - zone.offset
    let stop := own.stop.dayIn year * 86400 + own.stop.seconds - own.offset
    if start < stop then start ≤ time && time < stop else !(stop ≤ time && time < start)

/-- How many seconds the local time is before UTC, and its name, with and without Daylight Saving Time (C23 7.29.1p1/3, 7.29.1p1/4). -/
def Zone.during (zone : Zone) (isSummer : Bool) : Int × String :=
  match isSummer, zone.summer with
  | true, some own => (own.offset, own.name)
  | _, _ => (zone.offset, zone.name)

/-- The local time at a calendar time. -/
def Zone.brokenOf (zone : Zone) (time : Int) : Broken :=
  let isSummer := zone.isSummer time
  { Calendar.brokenOf (time + (zone.during isSummer).1) with isdst := if isSummer then 1 else 0 }

/-- The calendar times that a local time can stand for: the one that its member for Daylight Saving Time says (C23 7.29.2.3p2/3), and where that says nothing the one at which the clocks show it (C23 7.29.2.3p2/4). In the hour that the
clocks leave out there is no such one, and in the hour that they show twice there are two: then it can be either. -/
def Zone.timesOf (zone : Zone) (own : Broken) : List Int :=
  let seconds := secondsOf own
  match zone.summer with
  | none => [seconds - zone.offset]
  | some summer =>
    let (inSummer, other) := (seconds - summer.offset, seconds - zone.offset)
    if 0 < own.isdst then [inSummer]
    else if own.isdst = 0 then [other]
    else match zone.isSummer inSummer, zone.isSummer other with
      | true, true => [inSummer]
      | false, false => [other]
      | _, _ => [inSummer, other]

/-- How far a time is before UTC, as `+hhmm` or `-hhmm` (C23 7.29.3.6p3/70). -/
def offsetText (offset : Int) : String :=
  let minutes := offset.natAbs / 60
  let two (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n
  (if offset < 0 then "-" else "+") ++ two (minutes / 60) ++ two (minutes % 60)

end IsoC.Calendar
