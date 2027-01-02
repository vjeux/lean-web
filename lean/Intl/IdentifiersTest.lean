import Intl.Lists
import Intl.Numbers.Range
import Intl.Numbers.Unit
import Intl.Regions.Preferences
import Intl.Segments
import Intl.Syntax.Texts

/-!
# Tests of what UTS #35 says of identifiers, lists, units, sets of characters and regions

Examples of our own with data of a few lines, for what does not show in the test files of the locale data. Where an answer is a program's, the program is named: V8 in Node 26.15.1, SpiderMonkey 162.0.2 and
JavaScriptCore 331672 through `Intl`, and ICU 78.3 in Node 26.15.1 through `uset_contains` and `uldn_localeDisplayName`.
-/

namespace Intl.IdentifiersTest

open Locale Numbers Data

/-! ## Identifiers -/

/-- spec 017 FR7 (UTS #35 Part 1, `#Unicode_locale_identifier`, `#Legacy_Variants`): `root` stands for no language, and `posix` is a key of `-u-`, in the names of the locale data alone. -/
def namesOfTheData : Bool :=
  let g := Syntax.latest.core
  let read (s : String) : Option String := (Id.read g (normal s)).map fun id => (withoutPosix id).toString
  LanguageId.read g "root" == some {} && read "root_u_nu_thai" == some "und-u-nu-thai" && read "Thai_TH" == some "und-Thai-TH" && read "en_US_POSIX" == some "en-US-u-va-posix" &&
    read "en_US_POSIX_u_kn" == some "en-US-u-kn-va-posix" && read "en_US_POSIX_u_va_posix" == some "en-US-u-va-posix" &&
    [({} : LanguageId), { language := some "en", region := some "us", variants := ["posix"] }, { script := some "latn" }].map fileName == ["root", "en_US_POSIX", "und_Latn"]

/-! ## Lists -/

/-- Patterns with a word between the last two, as Spanish and Hebrew have them. -/
def withWord (word : String) : Lists.Patterns := { two := "{0}" ++ word ++ "{1}", start := "{0}, {1}", middle := "{0}, {1}", last := "{0}" ++ word ++ "{1}" }

def ofTwo (language type word last : String) (asIcu : Bool := false) : String := Lists.format ((withWord word).before asIcu language type last) ["a", last]

/-- spec 017 FR15 (UTS #35 Part 2, `#ListPatterns`): which word stands before the last element in Spanish, in lists of units too. The answers are SpiderMonkey's and JavaScriptCore's, whether by the text's rule or by
ICU's. -/
def spanishWords : Bool := [false, true].all fun asIcu =>
  let and (type last : String) : String := ofTwo "es" type " y " last asIcu
  ["standard", "standard-short", "unit"].all (fun type => and type "iglesia" == "a e iglesia" && and type "hipo" == "a e hipo" && and type "Hi" == "a e Hi" && and type "hielo" == "a y hielo" && and type "ocho" == "a y ocho") &&
  [("ocho", "u"), ("hoy", "u"), ("8", "u"), ("11 c", "u"), ("110", "o"), ("iglesia", "o")].all fun (last, word) => ofTwo "es" "or" " o " last asIcu == s!"a {word} {last}"

/-- spec 017 FR15 (UTS #35 Part 2, `#ListPatterns`): the hyphen of Hebrew stands before all but Hebrew letters, of which a ligature is one, and before nothing there is none. The answers are SpiderMonkey's and
JavaScriptCore's; before U+05F3, a sign of punctuation, they write no hyphen, as ICU's rule has it, and by the text's rule there is one. -/
def hebrewWords : Bool := [false, true].all fun asIcu =>
  let and (last : String) : String := ofTwo "he" "standard" " ו" last asIcu
  ["\u05D0", "\u05F2", ""].all (fun last => and last == "a ו" ++ last) && ["8", "hoy", "11 c", " "].all (fun last => and last == "a ו-" ++ last) && and "\u05F3" == (if asIcu then "a ו\u05F3" else "a ו-\u05F3") &&
    ofTwo "he" "or" " או " "8" asIcu == "a או 8"

/-- spec 017 FR15 (UTS #35 Part 2, `#ListPatterns`): before which numbers "o" is "u" in Spanish: by the text, and for ICU, whose answers for these are SpiderMonkey's and JavaScriptCore's. -/
def numbersWithEleven : Bool :=
  ["11", "11 000", "11.250.000", "11,5", "11.5 kilos"].all Lists.isElevens && ["111", "1.100", "110.000", "12", "", "once"].all (!Lists.isElevens ·) &&
    ["11", "11 000", "11 c"].all Lists.isEleven && ["11.000", "11,5", "11.5 kilos", "111", "once"].all (!Lists.isEleven ·)

/-! ## Sets and capitals -/

/-- spec 061 FR12 (UTS #35 Part 1, `#Unicode_Properties`; UTS #18 §1.2.7 and "General Category Property"): an age has all characters of earlier versions, and three properties are in no file of the database. The
answers are ICU's; `V6_0`, the long name of an age, it does not know. -/
def setsOfProperties : Bool :=
  let has (pattern : String) (c : Nat) : Option Bool := (Syntax.readSet Syntax.latest.sets { database := Unicode.reference } (pattern.toList.map (·.toNat))).map (·.has c)
  let are (pattern : String) (yes no : List Nat) : Bool := yes.all (has pattern · == some true) && no.all (has pattern · == some false)
  are "[:age=6.0:]" [0x41, 0x20B9, 0xE000, 0xFDD0] [0x378] && are "[:^age=6.0:]" [0x378] [0x41, 0x20B9] && are "[\\p{age=6.1}-\\p{age=6.0}]" [] [0x41, 0x378, 0x20B9] && are "[:Age=V6_0:]" [0x41] [0x378] &&
    are "[:Assigned:]" [0x41, 0xE000] [0x378, 0xFDD0] && are "[:^Assigned:]" [0x378, 0xFDD0] [0x41] && are "[:ASCII:]" [0x41, 0x7F] [0x80, 0x378] && are "\\P{ascii}" [0x80] [0x7F] &&
    are "[:Any:]" [0x41, 0x378, 0x10FFFF] [] && has "[:Any=Yes:]" 0x41 == none

/-- spec 061 FR12 (UTS #18 §1.2.4, §1.2.6 and Annex C, the column "Standard"; UAX #44 §5.9.1): the names of POSIX, numbers by their value, and scripts with and without the characters that several have. Each is held to how many of the
first 2,048 code points ICU 78.3 has in the set and to their sum, with the data of the same version of Unicode. ICU knows neither `word` nor the fraction `1/2`, which the files write. [UAX #44: 5.9.1/prose-2/1, 2, prose-3] -/
def setsOfPosix : Bool :=
  let sum (pattern : String) : Option (Nat × Nat) := (Unicode.edition? "17.0.0").bind fun database =>
    (Syntax.readSet Syntax.latest.sets { database } (s!"[:{pattern}:]".toList.map (·.toNat))).map fun set => (List.range 0x800).foldl (fun (n, sum) c => if set.has c then (n + 1, sum + c) else (n, sum)) (0, 0)
  [("alpha", some (1540, 1604368)), ("lower", some (590, 449554)), ("upper", some (468, 359166)), ("punct", some (76, 76505)), ("digit", some (40, 54580)), ("xdigit", some (52, 55582)), ("alnum", some (1580, 1658948)),
    ("space", some (8, 380)), ("blank", some (3, 201)), ("cntrl", some (65, 5215)), ("graph", some (1924, 2002219)), ("print", some (1926, 2002411)), ("nv=0.5", some (1, 189)), ("nv=7", some (4, 5468)),
    ("Numeric Value=7.0", some (4, 5468)), ("nv=", none), ("nv=x", none), ("sc=Greek", some (117, 111314)), ("scx=Greek", some (127, 118698)), ("blk=Greek", some (144, 137016)), ("nt=De", some (40, 54580)),
    ("gc=LC", some (1042, 797176))].all (fun (name, both) => sum name == both) && sum "nv=1/2" == sum "nv=0.5" &&
    ["01.00", "1", "10/6", "5/3", "-0.5", "-1/2", "0.6666667", "2/3"].map Syntax.readRational == [some 1, some 1, some (mkRat 5 3), some (mkRat 5 3), some (mkRat (-1) 2), some (mkRat (-1) 2), some (mkRat 6666667 10000000), some (mkRat 2 3)] &&
    let has (c : Nat) : Bool := (Syntax.readSet Syntax.latest.sets { database := Unicode.reference } ("[:word:]".toList.map (·.toNat))).any (·.has c)
    [0x41, 0x5F, 0x300, 0x660, 0x200D, 0x4E00].all has && [0x20, 0x2D, 0x2C6F0 + 0x100000].all (!has ·)

/-- spec 017 FR17 (UTS #35 Part 2, `#Context_Transform_Elements`): the first letter of a name gets the capital of its language. The answers are ICU's names of Italian and of the Latin script at the beginning of a
sentence. -/
def capitals : Bool :=
  [("az", "italyan", "İtalyan"), ("az", "latın", "Latın"), ("cs", "italština", "Italština"), ("fr", "italien", "Italien"), ("en", "Italian", "Italian")].all fun (language, name, expected) =>
    titlecaseFirst Unicode.reference language name == expected

/-! ## A small release -/

/-- A release of these documents, each as `cldr data` writes it: a line for each element, with a tab between its fields. -/
def releaseOf (documents : List (String × List String)) : Release :=
  let texts : List (String × String) := documents.map fun (path, lines) => (path, "".intercalate (lines.map fun (line : String) => line.replace "|" "\t" ++ "\n"))
  let index := texts.foldl (init := (s!"cldr\ttest\t{texts.length}\n", 0)) fun (index, first) (path, text) => (index ++ s!"{path}\t{first}\t{text.utf8ByteSize}\n", first + text.utf8ByteSize)
  match Release.read (index.1 ++ "".intercalate (texts.map (·.2))).toUTF8 with
  | .ok release => release
  | .error _ => { version := "", document := fun _ => none, paths := [] }

/-- Likely subtags, regions with their weeks, their hour cycles and their calendars, two subdivisions, and units in Hebrew: what the examples below ask for, as it is in CLDR 48.2. -/
def small : Release := releaseOf [
  ("supplemental/likelySubtags", ["0|supplementalData", "1|likelySubtags", "2|likelySubtag|@from=en|%to=en_Latn_US", "2|likelySubtag|@from=fr|%to=fr_Latn_FR", "2|likelySubtag|@from=he|%to=he_Hebr_IL",
    "2|likelySubtag|@from=und|%to=en_Latn_US"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"]),
  ("supplemental/supplementalData", ["0|supplementalData", "1|weekData", "2|firstDay|@day=mon|%territories=001 GB FR", "2|firstDay|@day=sun|%territories=US CA IL", "2|weekendStart|@day=sat|%territories=001",
    "2|weekendStart|@day=fri|%territories=IL", "2|weekendEnd|@day=sun|%territories=001", "2|weekendEnd|@day=sat|%territories=IL", "1|timeData", "2|hours|%allowed=H h|%preferred=H|%regions=001 GB",
    "2|hours|%allowed=h hb H hB|%preferred=h|%regions=US CA", "2|hours|%allowed=H h hB|%preferred=H|%regions=FR fr_CA", "2|hours|%allowed=H K h|%preferred=H|%regions=JP", "2|hours|%allowed=hB H|%preferred=H|%regions=CD"]),
  ("validity/subdivision", ["0|supplementalData", "1|idValidity", "2|id|@idStatus=regular|@type=subdivision|\"gbsct usca caqc", "2|id|@idStatus=unknown|@type=subdivision|\"cazzzz gbzzzz jpzzzz uszzzz",
    "2|id|@idStatus=deprecated|@type=subdivision|\"gbuold"]),
  ("main/root", ["0|ldml", "1|units", "2|unitLength|@type=short", "3|unit|@type=digital-gigabit", "4|displayName|\"Gb", "3|unit|@type=area-acre", "4|displayName|\"ac"]),
  ("main/he", ["0|ldml", "1|identity", "2|language|@type=he", "1|units", "2|unitLength|@type=short", "3|compoundUnit|@type=per", "4|compoundUnitPattern|\"{0}/{1}", "3|unit|@type=digital-gigabit",
    "4|unitPattern|@count=other|\"{0} Gb\u200F", "3|unit|@type=area-acre", "4|unitPattern|@count=other|\"{0} אקר"])]

def I : Locales := Locales.ofRelease { core := Syntax.latest.core, sets := Syntax.latest.sets, numbers := Syntax.latest.numbers } small

def id (tag : String) : Id := (Id.read I.grammars.core tag).getD default

/-! ## Regions -/

/-- spec 017 FR16 (UTS #35 Part 4, `#First_Day_Overrides`; Part 1, `#Region_Override`): where a week begins, by the keys and by the region that a locale has or is likely to have. The answers are V8's, SpiderMonkey's and
JavaScriptCore's (`getWeekInfo`): a key with a region that does not exist says nothing. For `en-US-u-rg-gbuold`, a subdivision that was given up, they answer as for the United Kingdom, and by `#RG_KEY_VALUE` it is no
value of `rg`. -/
def firstDays : Bool :=
  [("en-US", 7), ("en-GB", 1), ("en", 7), ("en-US-u-fw-mon", 1), ("en-US-u-rg-gbzzzz", 1), ("en-US-u-rg-gbsct", 1), ("en-US-u-rg-xxzzzz", 7), ("en-US-u-rg-zzzzzz", 7), ("en-US-u-rg-qozzzz", 7), ("en-u-sd-gbsct", 1),
    ("en-u-sd-usca", 7), ("en-u-sd-xxzzzz", 7), ("en-US-u-sd-gbsct", 7), ("en-US-u-ca-iso8601", 1), ("en-US-u-ca-iso8601-rg-uszzzz", 7), ("en-US-u-ca-iso8601-rg-xxzzzz", 1), ("en-US-u-rg-gbuold", 7), ("fr", 1), ("zxx", 1)].all
    fun (tag, day) => Regions.firstDayOf I (id tag) == some day

/-- spec 017 FR16 (UTS #35 Part 4, `#Time_Data`): the hour cycles of a language in its region come before those of the region. The answers are SpiderMonkey's (`getHourCycles`). -/
def hourCycles : Bool :=
  [("en-US", ["h12", "h23"]), ("en-GB", ["h23", "h12"]), ("en-CD", ["h23", "h12"]), ("fr-CA", ["h23", "h12"]), ("en-CA", ["h12", "h23"]), ("fr-u-rg-cazzzz", ["h23", "h12"]), ("fr-Latn-CA", ["h23", "h12"]), ("fr-CA-fonipa", ["h23", "h12"]),
    ("en-US-u-rg-gbzzzz", ["h23", "h12"]), ("en-US-u-rg-xxzzzz", ["h12", "h23"]), ("zxx", ["h23", "h12"])].all fun (tag, cycles) => Regions.cyclesOf I (id tag) == cycles

/-! ## Relations of plural rules -/

/-- spec 017 FR18 (UTS #35 Part 3, `#Relations`): what each kind of relation says of 0, 1, 1.5 and 3, as it is and turned around. A number with a fraction is among the integers of a range for no relation but `within`. -/
def relations : Bool :=
  [("n = 0..2", [true, true, false, false]), ("n != 0..2", [false, false, true, true]), ("n in 0..2", [true, true, false, false]), ("n not in 0..2", [false, false, true, true]),
    ("n within 0..2", [true, true, true, false]), ("n not within 0..2", [false, false, false, true]), ("n is 1", [false, true, false, false]), ("n is not 1", [true, false, true, true]),
    ("n mod 3 is 0", [true, false, false, true]), ("n mod 3 is not 0", [false, true, true, false])].all fun (rule, answers) =>
    (readCondition Syntax.latest.numbers rule).map (fun condition => ["0", "1", "1.5", "3"].map fun n => (Written.read n).map fun w => conditionHolds w.operand condition) == some (answers.map some)

/-! ## Units, and which data are taken -/

/-- spec 017 FR17 (UTS #35 Part 2, `#Compound_Units`): the second unit of a quotient keeps its mark of direction. The answer is SpiderMonkey's and JavaScriptCore's, "1 אקר/Gb" with U+200F behind it. -/
def markOfDirection : Bool := (I.numbers "he").unitPattern? (unitTypes small) "acre-per-gigabit" "short" none "other" == some "{0} אקר/Gb\u200F"

/-- spec 017 FR3 (UTS #35 Part 1, `#Attribute_draft`): a value that was not confirmed is not there, unless it says something else of itself than what is around it. -/
def confirmed : Bool :=
  let r := releaseOf [("main/hat", ["0|ldml", "1|names|%draft=unconfirmed", "2|name|@type=a|\"A", "2|name|@type=b|%draft=contributed|\"B", "1|more", "2|name|@type=c|%draft=provisional|\"C", "2|name|@type=d|%draft=approved|\"D"]),
    ("main/lid", ["0|ldml|%draft=unconfirmed", "1|name|@type=a|\"A"])]
  let names := (r.root "main/hat").children.flatMap (·.children.map (·.text))
  names == ["B", "D"] && (r.root "main/lid").children.isEmpty

end Intl.IdentifiersTest

open Intl.IdentifiersTest

#guard namesOfTheData
#guard spanishWords
#guard hebrewWords
#guard numbersWithEleven
#guard setsOfProperties
#guard setsOfPosix
#guard capitals
#guard firstDays
#guard hourCycles
#guard relations
#guard markOfDirection
#guard confirmed
