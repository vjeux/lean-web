import EcmaEngine.Profile
import Intl.Implementation

/-!
# Days of calendars that go by the moon

What V8 and JavaScriptCore have from ICU for the calendars of China and Korea, and V8 for `islamic` (`EcmaEngine.Calendars.ByIcu`). Each date here is one that the engines gave. They were asked for many more (`tests/profiles/new-moons-of-a-formatter.js`,
`tests/profiles/islamic-calendar-of-a-formatter.js`, and the comparisons that the commit of this module names), for stock Lean takes about two seconds to find one.
-/

namespace Intl.MoonTest

open EcmaEngine (LocaleChoices)

/-- The date of a day, at noon of UTC where no other instant is given: the year, the number of the month, whether it is a leap month, and the day. -/
def date (choices : LocaleChoices) (calendar : String) (day : Int) (time : Int := day * 86400000 + 43200000) : Option (Int × Nat × Bool × Nat) := (ruleOf? (Dates.ruleName calendar)).map fun rule =>
  let found := Dates.dayIn choices calendar (Dates.ruleFor choices calendar day rule) day time
  (found.year, found.month, found.isLeap, found.day)

/-- spec 017 FR12 (§11.5.12; `docs/disagreements.md`, `new-moons-of-a-formatter`): the months that an engine finds by the sun and the moon. In 1922 the calendar of China had a leap month that Korea's did not have, whose clock was an hour
ahead. SpiderMonkey has the published months, and what has a rule is as before in every profile. -/
def monthsByTheMoon : Bool :=
  let (v8, javascriptcore, spidermonkey) := (EcmaEngine.Profile.v8.locales, EcmaEngine.Profile.javascriptcore.locales, EcmaEngine.Profile.spidermonkey.locales)
  [date v8 "chinese" (-17313), date v8 "dangi" (-17313), date javascriptcore "chinese" (-57871)] == [some (1922, 6, true, 16), some (1922, 6, false, 16), some (1811, 6, false, 4)] &&
    [spidermonkey, {}].map (date · "chinese" (-57871)) == [some (1811, 6, false, 3), some (1811, 6, false, 3)] &&
    ["hebrew", "gregory", "islamic-civil"].all fun calendar => [-57871, 20454].all fun day => date v8 calendar day == date {} calendar day

/-- spec 017 FR12 (§11.5.12; `docs/disagreements.md`, `islamic-calendar-of-a-formatter`): the days of `islamic` in V8. At midnight 14 hours ahead of UTC the moon is not new yet on a day whose noon in UTC is in the next month. Both calendars of V8 are for
its formatters alone, beside the name that every formatter takes for another one. -/
def daysOfIslamic : Bool :=
  let v8 := EcmaEngine.Profile.v8.locales
  [-492150, 20454, -7258].map (date v8 "islamic") == [some (0, 12, false, 30), some (1447, 7, false, 12), some (1369, 5, false, 1)] && date v8 "islamic" (-7258) (-7258 * 86400000 - 14 * 3600000) == some (1369, 4, false, 30) &&
    [v8, EcmaEngine.Profile.javascriptcore.locales].map (fun choices => (calendarsOfFormatters choices).filter (!calendarNames.contains ·)) == [["islamic", "islamic-rgsa"], ["islamic"]]

#guard monthsByTheMoon
#guard daysOfIslamic

end Intl.MoonTest
