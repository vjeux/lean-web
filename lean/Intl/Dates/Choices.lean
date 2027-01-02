import EcmaEngine.Calendars.ByIcu
import EcmaEngine.Calendars.Dates
import EcmaEngine.LocaleChoices
import Intl.Dates.Fields

/-!
# What an engine makes of the calendars of the locale data

ECMA-402 leaves to an implementation which eras a calendar has and how its days are reckoned (§11.5.12), and the three engines do some of it otherwise than Unicode's locale data and the proposal "Intl era and monthCode" have it
(`EcmaEngine.LocaleChoices`; `docs/disagreements.md`, `eras-of-the-japanese-calendar`, `years-before-an-era`, `days-before-1582`, `new-moons-of-a-formatter`, `islamic-calendar-of-a-formatter`).
-/

namespace Intl.Dates

open EcmaEngine (LocaleChoices)
open EcmaEngine.Calendars (Rule)

/-! ## The Julian calendar -/

/-- The Julian calendar, with its years counted from another one: every fourth year has a day more. The first of January of the year 1 is December 30 of the year 0 of ISO 8601, 719,164 days before 1970. -/
def julian (epoch : Int) : Rule where
  first y := 365 * (y + epoch - 1) + (y + epoch - 1).fdiv 4 - 719164
  months y := EcmaEngine.Calendars.common 1 [31, 28 + (if (y + epoch) % 4 == 0 then 1 else 0), 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
  yearOf d := (4 * (d + 719164) + 1464).fdiv 1461 - epoch

/-- The day on which the Gregorian calendar began: October 15, 1582. -/
def firstGregorianDay : Int := -141427

/-- The calendars that have the months of the Gregorian one, and years that are counted from another one of its years. -/
def epochs : List (String × Int) := [("buddhist", -543), ("japanese", 0), ("roc", 1911)]

/-- How an engine reckons a day in a calendar: by the rule of the calendar, or before October 15, 1582 by the Julian one. -/
def ruleFor (choices : LocaleChoices) (calendar : String) (day : Int) (rule : Rule) : Rule :=
  if choices.hasJulianDays && day < firstGregorianDay then ((epochs.lookup calendar).map julian).getD rule else rule

/-! ## The moon -/

/-- The calendars of V8 whose months begin with the new moon of each month, and which have no rule here. -/
def hijriByMoon : List String := ["islamic", "islamic-rgsa"]

/-- The calendar by whose rule the years of another one are counted from an era on: `islamic` begins its first year a day before `islamic-civil`, and both have it on the day of the locale data for that era. -/
def ruleName (calendar : String) : String := if hijriByMoon.contains calendar then "islamic-civil" else calendar

/-- The date of a day where an engine finds it by the sun and the moon, as ICU does, and not by the rule of the calendar. `time` is the instant in milliseconds, which `islamic` needs besides: near the end of a month a day can have two dates there. -/
def byMoon? (choices : LocaleChoices) (calendar : String) (day time : Int) : Option EcmaEngine.Calendars.ByIcu.Found :=
  open EcmaEngine.Calendars.ByIcu in
  if choices.monthsByIcu && calendar == "chinese" then some (chineseDate clockOfChina day)
  else if choices.monthsByIcu && calendar == "dangi" then some (chineseDate clockOfKorea day)
  else if choices.hasHijriByMoon && hijriByMoon.contains calendar then some (islamicDate day time)
  else none

/-- What a formatter needs of a day in a calendar. -/
structure DayIn where
  year : Int
  /-- The place of the month in its year, from 1. -/
  place : Nat
  /-- The number in the code of the month, and whether it is the leap month behind the one with that number. -/
  month : Nat
  isLeap : Bool
  day : Nat
  /-- Whether the year has a leap month; `false` also where the day is found by the moon, for only the Hebrew calendar names a month by it. -/
  isInLeapYear : Bool
deriving DecidableEq, Repr

/-- A day in a calendar, as an engine finds it. Where that is by the moon, the place of a month is its number: no such calendar is written by places. -/
def dayIn (choices : LocaleChoices) (calendar : String) (rule : Rule) (day time : Int) : DayIn := match byMoon? choices calendar day time with
  | some found => { year := found.year, place := found.month, month := found.month, isLeap := found.isLeap, day := found.day.toNat, isInLeapYear := false }
  | none => let p := rule.partsOf day; { year := p.year, place := p.month, month := p.named.number, isLeap := p.named.isLeap, day := p.day, isInLeapYear := p.isInLeapYear }

/-! ## Eras -/

/-- The day from which SpiderMonkey has the era Meiji: the first one of the year 1868, which is before the day of the locale data. -/
def firstDayOfMeiji : Int := -37255

/-- The eras that an engine has for a calendar, from those of the locale data. -/
def erasFor (choices : LocaleChoices) (calendar : String) (eras : List Era) : List Era :=
  if calendar == "japanese" then
    let isOwn (e : Era) : Bool := e.inheritedFrom.isNone
    match choices.japaneseEras with
    | .withGregorian => eras
    | .own => eras.filter isOwn
    | .sinceMeiji => eras.filter fun e => !isOwn e || e.start.any (firstDayOfMeiji ≤ ·)
  -- An era without a beginning is one that counts backwards.
  else if calendar.startsWith "islamic" then match choices.beforeHijra with
    | .named => eras
    | .none => eras.filter fun e => e.start.isSome
    | .inEnglish => eras.map fun e => if e.start.isNone then { e with name := some "Before Hijra" } else e
  else if calendar == "coptic" then
    let before (name : String) : List Era := { number := 0, code := "", start := none, name := some name } :: eras
    match choices.beforeMartyrs with
    | .goOn => eras
    | .noName => before ""
    | .inEnglish => before "Anno Martyrum"
  else eras

end Intl.Dates
