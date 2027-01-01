import Web.InfraRun

/-!
# The strings of the Infra Standard, run (§4.7)

The kernel runs the algorithms of the text and compares what they give. The rest of the standard is in `InfraTest`. -/

namespace Web.InfraTest

open Ecma Machine Notation

/-- A string of code units, for those that no literal can have. -/
def units (us : List Nat) : V := .s (.ofUnits us)

/-- U+1F47D EXTRATERRESTRIAL ALIEN, the example of §4.7. -/
def alien : V := units [0xD83D, 0xDC7D]

def strings : List (Name × List V × V) := [
  (n%"StringLength", [alien], 2), (n%"CodePointLength", [alien], 1), (n%"CodePointLength", [units [0xDC7D, 0xD83D]], 2), (n%"CodePointWithIndex", [alien, 0], 0x1F47D),
  (n%"IsAnASCIIString", [.s u%"a~"], T), (n%"IsAnASCIIString", [.s u%"é"], F), (n%"IsAnASCIIString", [.s u%""], T),
  (n%"IsAnIsomorphicString", [.s u%"ÿ"], T), (n%"IsAnIsomorphicString", [.s u%"Ā"], F),
  (n%"IsAScalarValueString", [alien], T), (n%"IsAScalarValueString", [units [0xD83D]], F),
  -- What is no string is none of the three: Fetch asks it of a stream and of a Blob (§5.2, extract a body).
  (n%"IsAnASCIIString", [.null], F), (n%"IsAnIsomorphicString", [.bs [0x61]], F), (n%"IsAScalarValueString", [.r n%"Record" []], F),
  (n%"ConvertToScalarValueString", [units [0x61, 0xD83D, 0x62, 0xDC7D]], units [0x61, 0xFFFD, 0x62, 0xFFFD]), (n%"ConvertToScalarValueString", [alien], alien),
  (n%"IsCodeUnitPrefix", [.s u%"", .s u%""], T), (n%"IsCodeUnitPrefix", [.s u%"ab", .s u%"abc"], T), (n%"IsCodeUnitPrefix", [.s u%"abc", .s u%"ab"], F),
  (n%"IsCodeUnitPrefix", [.s u%"ac", .s u%"abc"], F), (n%"StartsWith", [.s u%"!important", .s u%"!"], T),
  (n%"IsCodeUnitSuffix", [.s u%"bc", .s u%"abc"], T), (n%"IsCodeUnitSuffix", [.s u%"abc", .s u%"bc"], F), (n%"IsCodeUnitSuffix", [.s u%"", .s u%"a"], T),
  (n%"IsCodeUnitSuffix", [.s u%"ac", .s u%"abc"], F), (n%"EndsWith", [.s u%"example.com.", .s u%"."], T),
  (n%"IsCodeUnitLessThan", [.s u%"ab", .s u%"ab"], F), (n%"IsCodeUnitLessThan", [.s u%"a", .s u%"aa"], T), (n%"IsCodeUnitLessThan", [.s u%"aa", .s u%"a"], F),
  -- "the code point U+FF5E FULLWIDTH TILDE (～) is obviously less than a code point such as U+1F600 (😀), but the tilde is composed of a single code unit
  -- 0xFF5E, while the smiley is composed of two code units 0xD83D and 0xDE00, so the smiley is code unit less than the tilde"
  (n%"IsCodeUnitLessThan", [units [0xD83D, 0xDE00], units [0xFF5E]], T), (n%"IsCodeUnitLessThan", [units [0xFF5E], units [0xD83D, 0xDE00]], F),
  -- "the code unit substring from 1 with length 3 within "Hello world" is "ell". This can also be expressed as the code unit substring from 1 to 4."
  (n%"CodeUnitSubstring", [.s u%"Hello world", 1, 3], .s u%"ell"), (n%"CodeUnitSubstringByPositions", [.s u%"Hello world", 1, 4], .s u%"ell"),
  (n%"CodeUnitSubstringToTheEnd", [.s u%"Hello world", 6], .s u%"world"),
  -- "the code point substring from 0 with length 1 within "👽" is "👽", whereas the code unit substring … is the string containing the single surrogate U+D83D"
  (n%"CodePointSubstring", [alien, 0, 1], alien), (n%"CodeUnitSubstring", [alien, 0, 1], units [0xD83D]),
  (n%"CodePointsFromTo", [units [0x61, 0xD83D, 0xDC7D, 0x62], 1, 3], units [0xD83D, 0xDC7D, 0x62]),
  (n%"CodePointSubstringToTheEnd", [units [0x61, 0xD83D, 0xDC7D, 0x62], 2], .s u%"b"), (n%"StringWithoutItsStart", [.s u%"data:x", 5], .s u%"x"),
  (n%"WithoutASingleLeading", [.s u%"??a", .s u%"?"], .s u%"?a"), (n%"WithoutASingleLeading", [.s u%"a?", .s u%"?"], .s u%"a?"),
  (n%"AsciiLowercase", [.s u%"@AZ[é"], .s u%"@az[é"), (n%"AsciiUppercase", [.s u%"`az{É"], .s u%"`AZ{É"),
  (n%"IsAnASCIICaseInsensitiveMatch", [.s u%"Utf", .s u%"uTF"], T), (n%"IsAnASCIICaseInsensitiveMatch", [.s u%"é", .s u%"É"], F),
  (n%"StripNewlines", [units [0x61, 0x0D, 0x0A, 0x62, 0x0A, 0x0D]], .s u%"ab")]

/-- spec 020 FR1 (Infra §4.7): strings, with the text's own examples. -/
theorem strings_agree : agree strings = true := by decide +kernel

def newStrings : List (Name × List V × V) := [
  -- CR LF, CR, LF and CR CR LF
  (n%"NormalizeNewlines", [units [0x0D, 0x0A, 0x61, 0x0D, 0x62, 0x0A, 0x63, 0x0D, 0x0D, 0x0A]], units [0x0A, 0x61, 0x0A, 0x62, 0x0A, 0x63, 0x0A, 0x0A]),
  (n%"StripLeadingAndTrailingASCIIWhitespace", [units [0x20, 0x09, 0x61, 0x20, 0x62, 0x0C, 0x0D]], .s u%"a b"), (n%"StripLeadingAndTrailingASCIIWhitespace", [.s u%"  "], .s u%""),
  (n%"StripLeadingAndTrailingASCIIWhitespace", [units [0xA0, 0x61]], units [0xA0, 0x61]),
  (n%"StripAndCollapseASCIIWhitespace", [units [0x20, 0x0A, 0x61, 0x09, 0x20, 0x62, 0x20]], .s u%"a b"),
  (n%"StrictlySplit", [.s u%"a;b;;", 0x3B], .xs [.s u%"a", .s u%"b", .s u%"", .s u%""]), (n%"StrictlySplit", [.s u%"", 0x3B], .xs [.s u%""]),
  (n%"SplitOnASCIIWhitespace", [units [0x20, 0x61, 0x20, 0x09, 0x62, 0x0A]], .xs [.s u%"a", .s u%"b"]), (n%"SplitOnASCIIWhitespace", [.s u%" "], .xs []),
  (n%"SplitOnCommas", [.s u%"a, b ,,c"], .xs [.s u%"a", .s u%"b", .s u%"", .s u%"c"]), (n%"SplitOnCommas", [.s u%""], .xs []),
  (n%"Concatenate", [.xs [.s u%"a", .s u%"b", .s u%"c"], .s u%", "], .s u%"a, b, c"), (n%"Concatenate", [.xs [.s u%"a", .s u%"b"]], .s u%"ab"),
  (n%"Concatenate", [.xs [], .s u%", "], .s u%""),
  (n%"Appended", [.s u%"a", 0x1F47D], units [0x61, 0xD83D, 0xDC7D]), (n%"Prepended", [.s u%"a", .s u%"b"], .s u%"ba"), (n%"Appended", [.bs [1], 2], .bs [1, 2]),
  (n%"Emptied", [.s u%"a"], .s u%""), (n%"Emptied", [.bs [1]], .bs []), (n%"Emptied", [.xs [1, 2]], .xs [])]

/-- spec 020 FR1 (Infra §4.7): strings that are made of others. -/
theorem new_strings_agree : agree newStrings = true := by decide +kernel

end Web.InfraTest
