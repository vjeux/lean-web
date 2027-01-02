import Intl.BehaviourTest
import Intl.ZonesTest

/-!
# What `lean-web-locales` is asked beside the locales of a release

The laws of ECMA-402 that take too long to be looked at by a `#guard`: each of them is a case of the suite `locales`, `held/<name>`, which the compiled program answers.
-/

namespace Run.LocalesTest

open Intl

/-- spec 017 FR4, spec 005 FR13: a locale without formats breaks the laws about dates, as those about the other services notice what it lacks (`Intl.BehaviourTest.noticed`). -/
def noticed_in_dates (_ : Unit) : Bool := BehaviourTest.I.behaviour.wrongIn isDecimal "DateTimeFormat" "he" == ["locale_data", "formats", "date_time_styles"]

/-- What has to be so, each by its name. No `#guard` asks here: Lean would have to interpret every format of 18 calendars with its ranges, which takes stock Lean two minutes and the program some seconds. Each is a function, for
a program computes every definition without arguments when it starts, whatever it is asked then. -/
def held : List (String × (Unit → Bool)) := [("noticed_in_dates", noticed_in_dates), ("local_times_around_changes", Intl.Zones.everyLocalTime)]

end Run.LocalesTest
