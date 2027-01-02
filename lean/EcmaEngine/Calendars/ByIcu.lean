import EcmaEngine.Calendars.Astronomy
import EcmaEngine.Calendars.Published

/-!
# Two calendars by the moon, as ICU reckons them

V8 and JavaScriptCore find the months of the calendars of China and Korea by the sun and the moon in every year, where the proposal "Intl era and monthCode" has published tables. V8 has the calendars `islamic` and `islamic-rgsa` too,
whose months begin on the day behind a new moon. This module was converted on Jan 1 2027 from three files of ICU 78.3, with their names (notice: `spec-data/icu/79.1/LICENSE.md`); the lines that a definition names are those of its file:

* the calendar of China, `chnsecal.cpp`: https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/chnsecal.cpp
* the clock of Korea, `dangical.cpp`: https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/dangical.cpp#L86-L148
* the calendar `islamic`, `islamcal.cpp`: https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/islamcal.cpp

Afterwards the engines were asked for days of the years 1764 to 2175 at noon of UTC: V8 (Node 26.15.1) for 92,858, every seventh one in `chinese` and `dangi` and every third one in `islamic`, and JavaScriptCore 331672 for the 42,858 of the first two. Each has the
date that comes of this module. A day is a number of days from the start of 1970.
-/

namespace EcmaEngine.Calendars.ByIcu

open EcmaEngine.V8.Fdlibm EcmaEngine.Calendars.Astronomy

/-- A day in such a calendar: the year, the number of the month, whether it is a leap month, and the day, which is counted from 1. -/
structure Found where
  year : Int
  month : Nat
  isLeap : Bool
  day : Int
deriving DecidableEq, Repr

/-! ## The calendars of China and Korea -/

/-- How far the clock of the place is ahead of UTC at an instant, in milliseconds. -/
abbrev Clock := Int → Int

/-- `CHINA_OFFSET`: 8 hours. -/
def clockOfChina : Clock := fun _ => 28800000

/-- The clock of `dangical.cpp` (`initAstronomerTimeZone`): 8 hours ahead, 7 in 1897, 8 from 1898 and 9 from 1912 on. Each of these years begins 365 days behind the one before, by the clock until then. -/
def clockOfKorea : Clock := fun time =>
  let start (year ahead : Int) : Int := (year - 1970) * 365 * dayInMilliseconds - ahead * 3600000
  if time < start 1897 8 then 28800000 else if time < start 1898 7 then 25200000 else if time < start 1912 8 then 28800000 else 32400000

/-- `daysToMillis`, lines 544 to 559: the clock is asked for the local time as if it were UTC. -/
def toTime (clock : Clock) (day : Int) : Int := day * dayInMilliseconds - clock (day * dayInMilliseconds)
/-- `millisToDays`, lines 566 to 580. -/
def toDay (clock : Clock) (time : Int) : Int := (time + clock time).fdiv dayInMilliseconds

/-- `winterSolstice`, lines 595 to 637: the day of the winter solstice of a Gregorian year, which is looked for from the first of December on. -/
def winterSolstice (clock : Clock) (year : Int) : Int := toDay clock (nextSolstice (toTime clock (gregory.first (year + 1) - 31)))

/-- `newMoonNear`, lines 649 to 663: the day of the next new moon, or of the last one. -/
def newMoonNear (clock : Clock) (day : Int) (isAfter : Bool) : Int := toDay clock (newMoon isAfter (toTime clock day))

/-- `synodicMonthsBetween`, lines 671 to 675: the nearest number of months between two days. -/
def monthsBetween (first last : Int) : Int :=
  let months := Binary64.div (ofInt (last - first)) SYNODIC_MONTH
  truncate (Binary64.add months (if isNegative months then Binary64.neg half else half))

/-- `majorSolarTerm`, lines 683 to 702: the last solar term at the start of a day, from 1 for 330 degrees to 12 for 300. -/
def solarTerm (clock : Clock) (day : Int) : Int :=
  let term := (truncate (Binary64.div (Binary64.mul (ofInt 6) (sunLongitude (toTime clock day))) PI) + 2) % 12
  if term < 1 then term + 12 else term

/-- `hasNoMajorSolarTerm`, lines 709 to 721: whether the month that begins on a day has no solar term. -/
def hasNoTerm (clock : Clock) (newMoon : Int) : Bool := solarTerm clock newMoon == solarTerm clock (newMoonNear clock (newMoon + 25) true)

/-- `isLeapMonthBetween`, lines 736 to 762: whether one of the months from one new moon to another has no term. A search from winter to winter has at most 14 of them. -/
def isLeapMonthBetween (clock : Clock) (first : Int) : (fuel : Nat) → (last : Int) → Bool
  | 0, _ => false
  | fuel + 1, last => first ≤ last && (hasNoTerm clock last || isLeapMonthBetween clock first fuel (newMoonNear clock (last - 25) false))

/-- `computeMonthInfo`, lines 772 to 866, and what `handleComputeFields` makes of it, lines 887 to 982: the year is that of the Gregorian calendar in which the year of the calendar begins. -/
def chineseDate (clock : Clock) (day : Int) : Found :=
  let civil := gregory.dateOf day
  let own := winterSolstice clock civil.year
  let (before, after) := if day < own then (winterSolstice clock (civil.year - 1), own) else (own, winterSolstice clock (civil.year + 1))
  let (firstMoon, lastMoon) := (newMoonNear clock (before + 1) true, newMoonNear clock (after + 1) false)
  let thisMoon := newMoonNear clock (day + 1) false
  let hasLeap := monthsBetween firstMoon lastMoon == 12
  let month := monthsBetween firstMoon thisMoon - if hasLeap && isLeapMonthBetween clock firstMoon 20 thisMoon then 1 else 0
  let month := if month < 1 then month + 12 else month
  let isLeap := hasLeap && hasNoTerm clock thisMoon && !isLeapMonthBetween clock firstMoon 20 (newMoonNear clock (thisMoon - 25) false)
  { year := if month < 11 || civil.month ≥ 7 then civil.year else civil.year - 1, month := month.toNat, isLeap, day := day - thisMoon + 1 }

/-! ## The calendar `islamic` -/

/-- The day on which the first month began: July 16, 622 of the Julian calendar (`HIJRA_MILLIS`, `CIVIL_EPOC`). -/
def hijra : Int := -492148

/-- `moonAge` of `islamcal.cpp`, lines 398 to 406: in degrees from -180 to 180. -/
def ageInDegrees (time : Int) : Binary64 :=
  let age := Binary64.div (Binary64.mul (moonAge time) (ofInt 180)) PI
  if lt (ofInt 180) age then Binary64.add age (ofInt (-360)) else age

/-- The day, counted from the first one, on which a month with a number begins: `trueMonthStart`, lines 358 to 396. It is the first one at whose start the moon is before the sun, and is looked for from the one that the mean length of a month gives. -/
def monthStart (month : Int) : Int :=
  let isNew (day : Int) : Bool := !lt (ageInDegrees ((hijra + day) * dayInMilliseconds)) (Binary64.zero false)
  let guess := floorOf (Binary64.mul (ofInt month) SYNODIC_MONTH)
  let rec back : (fuel : Nat) → Int → Int
    | 0, day => day
    | fuel + 1, day => if isNew (day - 1) then back fuel (day - 1) else day - 1
  let rec ahead : (fuel : Nat) → Int → Int
    | 0, day => day
    | fuel + 1, day => if isNew (day + 1) then day + 1 else ahead fuel (day + 1)
  (if isNew guess then back 30 guess else ahead 30 guess) + 1

/-- `IslamicCalendar::handleComputeFields`, lines 516 to 575. The month is guessed by the mean length of one, and the next one is tried near its end if the moon is before the sun at the very instant. So one day can have two dates, by the time of day and
by the time zone. -/
def islamicDate (day time : Int) : Found :=
  let days := day - hijra
  let month := floorOf (Binary64.div (ofInt days) SYNODIC_MONTH)
  let guess := floorOf (Binary64.mul (ofInt month) SYNODIC_MONTH)
  let month := if days - guess ≥ 25 && lt (Binary64.zero false) (ageInDegrees time) then month + 1 else month
  let rec settle : (fuel : Nat) → Int → Int
    | 0, month => month
    | fuel + 1, month => if days < monthStart month then settle fuel (month - 1) else month
  let month := settle 5 month
  { year := if month ≥ 0 then month / 12 + 1 else (month + 1).tdiv 12, month := (month % 12).toNat + 1, isLeap := false, day := days - monthStart month + 1 }

end EcmaEngine.Calendars.ByIcu
