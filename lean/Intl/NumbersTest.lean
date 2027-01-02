import Intl.Answers.Numbers
import Intl.BehaviourTest

/-!
# Numbers by the text, and as ICU writes them

A small release in which UTS #35 and ICU write other texts around the same numbers. What the text says sentence by sentence is in its examples (`spec-data/uts35/49/examples.txt`, the suite `intl-examples`); what every engine does with the whole data is in
`tests/profiles/numbers-as-icu-writes-them.js`.
-/

namespace Intl.NumbersTest

open Numbers

/-- English with a pattern in brackets for negative amounts, a variant of it for a letter next to the number, short forms of thousands, and a range sign without spaces. -/
def release : Data.Release := IdentifiersTest.releaseOf [
  ("main/en", ["0|ldml", "1|numbers", "2|defaultNumberingSystem|\"latn", "2|symbols|@numberSystem=latn", "3|decimal|\".", "3|group|\",", "3|minusSign|\"-", "3|plusSign|\"+", "3|approximatelySign|\"~", "3|percentSign|\"%",
    "2|decimalFormats|@numberSystem=latn", "3|decimalFormatLength", "4|decimalFormat|@type=standard", "5|pattern|@type=standard|\"#,##0.###", "3|decimalFormatLength|@type=long", "4|decimalFormat|@type=standard",
    "5|pattern|@count=other|@type=1000|\"0 thousand", "3|decimalFormatLength|@type=short", "4|decimalFormat|@type=standard", "5|pattern|@count=other|@type=1000|\"0K",
    "2|percentFormats|@numberSystem=latn", "3|percentFormatLength", "4|percentFormat|@type=standard", "5|pattern|@type=standard|\"#,##0%",
    "2|currencyFormats|@numberSystem=latn", "3|currencyFormatLength", "4|currencyFormat|@type=standard", "5|pattern|@type=standard|\"¤#,##0.00;(¤#,##0.00)", "5|pattern|@alt=alphaNextToNumber|@type=standard|\"¤ #,##0.00;(¤ #,##0.00)",
    "3|currencyFormatLength|@type=short", "4|currencyFormat|@type=standard", "5|pattern|@count=other|@type=1000|\"¤0K", "2|currencies", "3|currency|@type=USD", "4|symbol|\"$", "3|currency|@type=CHF", "4|symbol|\"CHF",
    "2|miscPatterns|@numberSystem=latn", "3|pattern|@type=range|\"{0}–{1}", "1|units", "2|unitLength|@type=short", "3|unit|@type=concentr-percent", "4|unitPattern|@count=other|\"{0}%"]),
  ("main/root", ["0|ldml", "1|units", "2|unitLength|@type=short", "3|unit|@type=concentr-percent", "4|unitPattern|@count=other|\"{0}%"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])]

def I (asIcu : Bool) : Implementation :=
  Implementation.ofRelease Syntax.latest release (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "en" id {} asIcu

def view (asIcu : Bool) : View := (I asIcu).numbers "en"

/-- A number of these digits as an implementation has it, with the power of ten that its compact form takes out. -/
def number (v : View) (style : Style) (compact : Option String) (digits : String) (signum : Signum) : Formatted :=
  let exponent := ((compact.map (v.compactFor style)).map (·.exponentOf ((Written.read digits).getD default).magnitude.toNat)).getD 0
  let text := if exponent == 3 then (digits.splitOn "000").headD "" else digits
  { shown := v.shownOf text exponent (signum == .negative) (Written.read digits), signum, digits := [{ type := "integer", text }] }

/-- A number by the text and by ICU. -/
def both (style : Style) (compact : Option String) (digits : String) (signum : Signum := .zero) (isNear : Bool := false) : List String := [false, true].map fun asIcu =>
  let v := view asIcu
  let n := number v style compact digits signum
  ((v.layout? (unitTypes (I asIcu).data) style compact isNear n.shown).map fun l => Numbers.textOf (partsBy (v.textAt l) n.digits (l.strings.of signum))).getD "nothing"

/-- A range by the text and by ICU. -/
def range (style : Style) (compact : Option String) (first last : String) (signs : Signum × Signum := (.zero, .zero)) : List String := [false, true].map fun asIcu =>
  let v := view asIcu
  ((v.range? (unitTypes (I asIcu).data) style compact (number v style compact first signs.1) (number v style compact last signs.2)).map fun r => Numbers.textOf r.before ++ Numbers.textOf r.first ++ r.sign ++ Numbers.textOf r.last ++ Numbers.textOf r.after).getD "nothing"

def dollars : Style := .currency "USD" "symbol" "standard"

/-- spec 017 FR17 (UTS #35 Part 3, `#Explicit_Plus`, `#Approximate_Number_Formatting`, `#Compact_Number_Formats`, `#the-altalphanexttonumber-pattern-variant`; `DIFFERENCES.md`, the section on how every engine reads the locale data): what stands around one number. A sign has its
place where the pattern for negative numbers has a minus sign, and in ICU in front where it has none; a percentage and a long form of an amount have no compact patterns, and in ICU they have those of numbers and the short ones; and a currency that ends in a letter has a pattern of its own. -/
def aroundANumber : Bool :=
  both dollars none "5.00" .positive == ["$5.00", "+$5.00"] && both dollars none "5.00" .negative == ["($5.00)", "($5.00)"] && both dollars none "5.00" (isNear := true) == ["$5.00", "~$5.00"] &&
    both .decimal none "5" .positive == ["+5", "+5"] && both .percent (some "short") "5000" == ["5000%", "5K%"] && both dollars (some "long") "5000" == ["$5000", "$5K"] && both dollars (some "short") "5000" == ["$5K", "$5K"] &&
    both (.currency "CHF" "symbol" "standard") none "5.00" == ["CHF 5.00", "CHF5.00"]

/-- spec 017 FR17 (UTS #35 Part 3, `#Collapsing_Number_Ranges`, `#Range_Pattern_Processing`; `DIFFERENCES.md`, the section on how every engine reads the locale data): what stands around two numbers. By the text a compact form is never left out, and U+00A0 stands beside the sign of the
range where a character next to it is no digit; in ICU what is around the digits is one thing, which is left out where it is the same and has more than one character, and the space is an ordinary one. -/
def aroundARange : Bool :=
  range .decimal none "1" "2" == ["1–2", "1–2"] && range .decimal none "5" "3" (.negative, .zero) == ["-5–3", "-5 – 3"] && range .decimal none "5" "3" (.negative, .negative) == ["-5\u00a0–\u00a0-3", "-5 – -3"] &&
    range .decimal (some "long") "3000" "5000" == ["3 thousand\u00a0–\u00a05 thousand", "3–5 thousand"] && range .decimal (some "short") "3000" "5000" == ["3K\u00a0–\u00a05K", "3K – 5K"] &&
    range dollars none "3" "5" == ["$3\u00a0–\u00a0$5", "$3 – $5"] && range (.currency "CHF" "code" "standard") none "3" "5" == ["CHF 3–5", "CHF3–5"]

#guard aroundANumber
#guard aroundARange

end Intl.NumbersTest
