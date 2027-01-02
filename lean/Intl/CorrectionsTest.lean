import EcmaEngine.ProfileTest
import Intl.Gen.Corrections
import Intl.Gen.Next.Later.Corrections
import Intl.IdentifiersTest
import Intl.Numbers.Samples
import Intl.Syntax.Editions

/-!
# What a profile does otherwise than ECMA-402

The corrections of its steps that some profiles have and others have not, by their names in DIFFERENCES.md.
-/

namespace Intl.CorrectionsTest

/-- spec 002 FR1, spec 012 FR8: `EcmaEngine.ProfileTest` has the list of these corrections, for its library stands below this one. The chapter of Temporal has the same ones, for its steps are those of ECMA-402. -/
theorem corrections_are_those_of_the_profiles :
    Ecma.Gen.Es2026.AnnexB.Intl.corrections = EcmaEngine.ProfileTest.askedByIntl.filter (· != n%"intl-zone-of-a-formatter") ∧ Ecma.Gen.Es2026.AnnexB.Next.Later.Intl.corrections = EcmaEngine.ProfileTest.askedByIntl ∧
      EcmaEngine.ProfileTest.askedByIntl.map (fun c => [EcmaEngine.Profile.v8, .spidermonkey, .javascriptcore, .test262].map (·.corrections.contains c)) =
        [[true, false, true, false], [true, false, false, false], [true, false, true, false], [true, false, false, false], [true, false, false, false], [false, false, false, true], [true, true, false, false],
          [true, false, false, false], [true, false, false, false]] := by
  decide +kernel

/-- Arabic with a region that has its native digits by default, Hindi, which has the default of the root, Tamil with a system for traditional numbers, and a language that says nothing. -/
def I : Locales := Locales.ofRelease { core := Syntax.latest.core, sets := Syntax.latest.sets, numbers := Syntax.latest.numbers } (IdentifiersTest.releaseOf [
  ("main/root", ["0|ldml", "1|numbers", "2|defaultNumberingSystem|\"latn", "2|otherNumberingSystems", "3|native|\"latn"]),
  ("main/ar", ["0|ldml", "1|numbers", "2|defaultNumberingSystem|\"latn", "2|otherNumberingSystems", "3|native|\"arab"]), ("main/ar_SA", ["0|ldml", "1|numbers", "2|defaultNumberingSystem|\"arab"]),
  ("main/hi", ["0|ldml", "1|numbers", "2|otherNumberingSystems", "3|native|\"deva"]), ("main/en", ["0|ldml", "1|identity"]),
  ("main/ta", ["0|ldml", "1|numbers", "2|otherNumberingSystems", "3|native|\"tamldec", "3|traditional|\"taml"])])

/-- spec 017 FR16, spec 002 FR1 (§15.5, `intl-native-numbering-systems`; UTS #35 Part 3, `#otherNumberingSystems`): the native digits of a locale, which it can have from its parent, beside those that it has by default. What a
locale doesn't have for traditional numbers and for amounts of money is its native system and its default one. -/
def nativeDigits : Bool :=
  let of (asked : Option String) : List String := ["ar", "ar_SA", "hi", "en", "ta"].map fun name => Numbers.systemFor I name asked
  of none == ["latn", "arab", "latn", "latn", "latn"] && of (some "native") == ["arab", "arab", "deva", "latn", "tamldec"] && of (some "traditio") == ["arab", "arab", "deva", "latn", "taml"] &&
    of (some "finance") == of none && of (some "thai") == ["thai", "thai", "thai", "thai", "thai"]

#guard nativeDigits

end Intl.CorrectionsTest
