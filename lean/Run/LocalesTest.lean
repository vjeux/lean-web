import Intl.BehaviourTest

/-!
# What `lean-web-locales` is asked beside the locales of a release

The laws of ECMA-402 that take too long to be looked at by a `#guard`: each of them is a case of the suite `locales`, `held/<name>`, which the compiled program answers.
-/

namespace Run.LocalesTest

open Intl

/-- spec 017 FR4, spec 005 FR13: a locale without formats breaks the laws about dates, as those about the other services notice what it lacks (`Intl.BehaviourTest.noticed`). -/
def noticed_in_dates : Bool := BehaviourTest.I.behaviour.wrongIn isDecimal "DateTimeFormat" "he" == ["locale_data", "formats", "date_time_styles"]

/-- What has to be so, each by its name. No `#guard` asks here: Lean would have to interpret every format of 18 calendars with its ranges, which takes stock Lean two minutes and the program less than a second. -/
def held : List (String × (Unit → Bool)) := [("noticed_in_dates", fun _ => noticed_in_dates)]

end Run.LocalesTest
