import EcmaEngine.Calendars.Dates
import EcmaEngine.LocaleChoices
import Intl.Dates.Fields

/-!
# What an engine makes of the calendars of the locale data

ECMA-402 leaves to an implementation which eras a calendar has and how its days are reckoned (§11.5.12), and the three engines do some of it otherwise than Unicode's locale data and the proposal "Intl era and monthCode" have it
(`EcmaEngine.LocaleChoices`; `docs/disagreements.md`, `eras-of-the-japanese-calendar`, `years-before-an-era`, `days-before-1582`).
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
