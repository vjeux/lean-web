import EcmaEngine.Profile
import Intl.Answers.Dates
import Intl.IdentifiersTest
import Intl.Syntax.Editions

/-!
# Numerals that a pattern of a date asks for

A small release with the patterns of four languages that ask for other numerals than their locale has, and the rules for these. What the engines write is in `tests/profiles/numerals-of-patterns.js` and `tests/profiles/first-year-of-a-japanese-era.js`.
-/

namespace Intl.NumeralsTest

open Dates

/-- Rules of a numbering system, as the locale data have them: a line for the name and one for each rule. -/
def ruleset (kind : String) (lines : List String) : List String := [s!"2|rulesetGrouping|@type={kind}", "3|rbnfRules|\"" ++ "\\n".intercalate lines]

/-- A pattern for a date style of a calendar. -/
def dates (calendar style numbers pattern : String) : List String :=
  ["1|dates", "2|calendars", s!"3|calendar|@type={calendar}", "4|dateFormats", s!"5|dateFormatLength|@type={style}", "6|dateFormat|@type=standard", s!"7|pattern|%numbers={numbers}|@type=standard|\"{pattern}"]

/-- The implementation of these locales with the choices of an engine. -/
def implementation (choices : EcmaEngine.LocaleChoices) : Implementation := Implementation.ofRelease Syntax.latest (IdentifiersTest.releaseOf [
  ("main/he", "0|ldml" :: dates "hebrew" "long" "hebr" "d בMMMM y"), ("main/zh", "0|ldml" :: dates "chinese" "long" "d=hanidays" "rU年MMMd"), ("main/haw", "0|ldml" :: dates "gregorian" "short" "M=romanlow" "d/M/yy"),
  ("main/ja", "0|ldml" :: dates "japanese" "long" "y=jpanyear" "Gy年M月d日"), ("main/ja_JP", ["0|ldml"]),
  ("main/root", ["0|ldml", "1|dates", "2|calendars", "3|calendar|@type=gregorian", "3|calendar|@type=japanese", "3|calendar|@type=chinese", "3|calendar|@type=hebrew"]),
  ("rbnf/root", ["0|ldml", "1|rbnf"] ++ ruleset "NumberingSystemRules" ["%hebrew:", "0: =%%item=׳;", "11: י״>%%item>;", "20: כ׳;", "21: כ״>%%item>;", "700: ת״ש;", "701: תש>%%tens>;", "1000: אלף;", "2000: <%%item<׳[>>];", "%%item:", "0: 0;", "1: א;",
    "2: ב;", "3: ג;", "4: ד;", "5: ה;", "6: ו;", "7: ז;", "8: ח;", "9: ט;", "%%tens:", "0: ׳;", "80: ״פ;", "81: פ״>%%item>;", "%roman-lower:", "0: n;", "1: i;", "2: ii;", "3: iii;", "4: iv;", "5: v;", "6: vi;", "9: ix;", "10: x[>>];"]),
  ("rbnf/zh", ["0|ldml", "1|rbnf"] ++ ruleset "SpelloutRules" ["%spellout-numbering-days:", "0: 〇;", "1: 初=%%digit=;", "10: 初十;", "11: 十>%%digit>;", "20: 廿[>%%digit>];", "%%digit:", "0: 〇;", "1: 一;", "2: 二;", "3: 三;"]),
  ("rbnf/ja", ["0|ldml", "1|rbnf"] ++ ruleset "SpelloutRules" ["%spellout-numbering-year-latn:", "0: =0=;", "1: 元;", "2: =0=;"]),
  ("supplemental/numberingSystems", ["0|supplementalData", "1|numberingSystems", "2|numberingSystem|@id=latn|%digits=0123456789|%type=numeric", "2|numberingSystem|@id=hanidec|%digits=〇一二三四五六七八九|%type=numeric",
    "2|numberingSystem|@id=hebr|%rules=hebrew|%type=algorithmic", "2|numberingSystem|@id=romanlow|%rules=roman-lower|%type=algorithmic", "2|numberingSystem|@id=hanidays|%rules=zh/SpelloutRules/spellout-numbering-days|%type=algorithmic",
    "2|numberingSystem|@id=jpanyear|%rules=ja/SpelloutRules/spellout-numbering-year-latn|%type=algorithmic"]),
  ("bcp47/calendar", ["0|ldmlBCP47", "1|keyword", "2|key|%alias=calendar|@name=ca", "3|type|%alias=gregorian|@name=gregory"]), ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])])
  (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "he" id choices (asIcu := true)

/-- What the texts say, and what two engines do. -/
def plain : Implementation := implementation {}
def v8 : Implementation := implementation EcmaEngine.Profile.v8.locales
def javascriptcore : Implementation := implementation EcmaEngine.Profile.javascriptcore.locales

/-- spec 017 FR5, FR12 (§11.5.5; UTS #35 Part 4, `#Date_Format_Patterns`, and Part 3, `#Numbering_Systems`): a number by the rules of a system, or by its digits. For all numbers of a pattern there is one system, or one for a field. A year in Hebrew letters has no
thousands in the sixth millennium, as ICU writes it, and the text says nothing of that. -/
def numbersBySystems : Bool :=
  let all (numbers : String) (letter : Char) (values : List Int) : List (Option String) := values.map (numeral? plain numbers letter · false)
  all "hebr" 'd' [1, 11, 27] == [some "א׳", some "י״א", some "כ״ז"] && all "hebr" 'y' [5787, 5001, 5000, 6001] == [some "תשפ״ז", some "א׳", some "ה׳", some "ו׳א׳"] && all "M=romanlow" 'M' [1, 6, 12] == [some "i", some "vi", some "xii"] &&
    all "d=hanidays" 'd' [1, 12, 23] == [some "初一", some "十二", some "廿三"] && all "y=jpanyear" 'y' [1, 2, 31] == [some "元", some "2", some "31"] && all "d=hanidays" 'y' [1] == [none] && all "d=hanidays;y=hanidec" 'y' [2027, -5, 0] == [some "二〇二七", some "-五", some "〇"] &&
    [5, 31, 2027].map (numeral? plain "hanidec" 'd' · true) == [some "〇五", some "三一", some "二七"] && all "none" 'd' [1] == [none] && all "hebr;y=hanidec" 'y' [12] == [some "一二"] && all "hebr;y=hanidec" 'd' [12] == [some "י״ב"]

/-- spec 017 FR5, FR12 (§11.5.5, `intl-numerals-of-a-pattern`): a date style has the numerals of its pattern where the engine has them, unless another pattern takes its place for hours that the locale has not. In Japanese the first year of an era has its word
wherever the word for a year is beside it, in every engine, and a year without that has none; no other language and no other calendar has it. -/
def whichPatternsHaveThem : Bool :=
  let of (I : Implementation) (name calendar : String) (wanted : Wanted) (isTwelve : Bool := false) : Option String :=
    let f := Format.of (I.calendarData name calendar) wanted
    ((if isTwelve then f.twelve else none).getD f.own).one.numbers
  let first (name calendar pattern : String) : Option String := (Shape.of (plain.calendarData name calendar) [(.shared, readPattern pattern)]).numbers
  [("he", "hebrew", "long"), ("zh", "chinese", "long"), ("haw", "gregory", "short"), ("ja", "japanese", "long"), ("ja_JP", "japanese", "long"), ("he", "gregory", "long")].map (fun (name, calendar, style) =>
      [plain, javascriptcore, v8].map fun I => of I name calendar (.date style)) ==
    [[none, none, some "hebr"], [none, none, some "d=hanidays"], [none, none, some "M=romanlow"], [some "y=jpanyear", some "y=jpanyear", some "y=jpanyear"], [some "y=jpanyear", some "y=jpanyear", some "y=jpanyear"], [none, none, none]] &&
    [false, true].map (fun isTwelve => of v8 "he" "hebrew" (.both "long" "short") isTwelve) == [some "hebr", none] && of v8 "he" "hebrew" (.skeleton (readSkeleton "yMMMMd")) == none &&
    [("ja", "japanese", "Gy年"), ("ja_JP", "japanese", "y年M月"), ("ja", "japanese", "Gy/M"), ("ja", "gregory", "y年"), ("zh", "japanese", "Gy年")].map (fun (name, calendar, pattern) => first name calendar pattern) ==
      [some "y=jpanyear", some "y=jpanyear", none, none, none]


#guard numbersBySystems
#guard whichPatternsHaveThem

end Intl.NumeralsTest
