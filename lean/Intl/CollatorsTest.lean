import EcmaEngine.Profile
import Intl.Answers.Collators
import Intl.Answers.Services
import Intl.IdentifiersTest
import Intl.Syntax.Editions

/-!
# The comparison of strings by the locale data

A small release with a few collations, and what `Intl.Collator` gets from it: which locales there are, which types a program can ask for, and the order of strings. What the engines say of real locales is in `tests/profiles`; here each thing that makes them
differ is by itself.
-/

namespace Intl.CollatorsTest

open Answers (CollatorSlots collatorFor compareUnits)
open Ecma (Utf16.unitsOfString)
open EcmaEngine (LocaleChoices Profile)

/-- German with the order of phone books, Danish, which puts capitals first, Norwegian with a language that has its order, Chinese with a long and a short form of its default order and another one for traditional characters, Thai, which ignores
punctuation, and Russian, whose letters with marks are none of their own by a set with the name of a script. The root has rules for searching, one of them about Korean. -/
def data : Data.Release := { IdentifiersTest.releaseOf ([
  ("collation/root", ["0|ldml", "1|collations", "2|collation|@type=standard", "2|collation|@type=search", "3|cr|\"&a=x &\u1100=\u11A8 &b=y", "2|collation|@type=eor", "3|cr|\"&a<<<<q", "2|collation|@type=private-all", "3|cr|\"&a<b"]),
  ("collation/de", ["0|ldml", "1|collations", "2|collation|@type=phonebook", "3|cr|\"&AE<<ä<<<Ä", "2|collation|@type=search", "3|cr|\"[import und-u-co-search]&c=d"]),
  ("collation/da", ["0|ldml", "1|collations", "2|collation|@type=standard", "3|cr|\"[caseFirst upper]&z<å<<<Å<<aa"]),
  ("collation/no", ["0|ldml", "1|collations", "2|collation|@type=standard", "3|cr|\"&z<å<<<Å"]), ("collation/nb", ["0|ldml", "1|identity"]),
  ("collation/zh", ["0|ldml", "1|collations", "2|defaultCollation|\"pinyin", "2|collation|@type=pinyin", "3|cr|\"&[last regular]<丁<一", "2|collation|@alt=short|@type=pinyin", "3|cr|\"&[last regular]<丁", "2|collation|@type=stroke",
    "3|cr|\"&[last regular]<一<丁"]),
  ("collation/zh_Hant", ["0|ldml", "1|collations", "2|defaultCollation|\"stroke"]), ("collation/th", ["0|ldml", "1|collations", "2|collation|@type=standard", "3|cr|\"[alternate shifted]"]),
  ("collation/vo", ["0|ldml", "1|identity"]), ("collation/ru", ["0|ldml", "1|collations", "2|collation|@type=standard", "3|cr|\"[suppressContractions [:Cyrillic:]]"]),
  ("bcp47/collation", ["0|ldmlBCP47", "1|keyword", "2|key|%alias=collation|@name=co", "3|type|%alias=phonebook|@name=phonebk", "3|type|@name=pinyin", "3|type|@name=stroke"]),
  ("supplemental/supplementalData", ["0|supplementalData", "1|parentLocales", "2|parentLocale|%locales=nb nn|%parent=no"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"]),
  ("supplemental/likelySubtags", ["0|supplementalData", "1|likelySubtags", "2|likelySubtag|@from=zh|%to=zh_Hans_CN", "2|likelySubtag|@from=zh_HK|%to=zh_Hant_HK", "2|likelySubtag|@from=de|%to=de_Latn_DE"])] ++
  ["main/root", "main/en", "main/en_GB", "main/nb_NO", "main/zh_Hant_HK"].map fun path => (path, ["0|ldml", "1|identity"])) with version := "48-2" }

/-- The lists of an ICU for it: one locale that only inherits an order, one that is another name of something else, and none of `vo`, whose data are not complete. -/
def taken : Data.Taken where
  cldr := "48"
  locales := ["da", "de", "en", "nb", "no", "ru", "th", "zh", "zh_Hant"]
  collations := ["root", "da", "de", "nb", "nb_NO", "no", "no_NO", "ru", "th", "zh", "zh_Hant", "zh_HK"]
  aliases := [("no_NO", "no")]
  collationAliases := []

def implementation (choices : LocaleChoices) (taken : Option Data.Taken := some taken) : Implementation :=
  Implementation.ofRelease Syntax.latest data (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "en" id choices (asIcu := true) (taken := taken)

/-- What the texts say, and what each engine chooses. -/
def plain : Implementation := implementation {}
def v8 : Implementation := implementation Profile.v8.locales
def spidermonkey : Implementation := implementation Profile.spidermonkey.locales
def javascriptcore : Implementation := implementation Profile.javascriptcore.locales

/-- spec 017 FR11, FR4, FR5 (§9.1, §10.2.3; UTS #35 Part 5, `#Collation_Types`): the locales are those of ICU's list, also where one only inherits its order, `nb-NO`; a name that is another one for something else, `no_NO`, is none, and `zh_HK` stands for the
one with its likely script. Without the list they are the documents with collations. A type has its name for a tag, and those that are only a part of others can't be asked for. The default type is that of the locale or of a parent. -/
def localesAndTypes : Bool :=
  let locales (I : Implementation) : List String := Answers.availableLocales I "%Intl.Collator%"
  let own (I : Implementation) (locale : String) : Option (String × List String) := (I.collators.bind fun all => (all.nameOf locale).bind all.find?).map fun own => (own.defaultType, own.types)
  locales plain == ["da", "de", "nb", "nb-NO", "no", "ru", "th", "zh", "zh-HK", "zh-Hant", "zh-Hant-HK"] && locales spidermonkey == ["da", "de", "en-GB", "nb", "nb-NO", "no", "ru", "th", "zh", "zh-HK", "zh-Hant", "zh-Hant-HK"] &&
    own plain "de" == some ("standard", ["phonebk", "eor"]) && own plain "zh" == some ("pinyin", ["pinyin", "stroke", "eor"]) && own plain "zh-Hant-HK" == some ("stroke", ["pinyin", "stroke", "eor"]) &&
    own plain "nb-NO" == some ("standard", ["eor"]) && own plain "vo" == none && locales (implementation {} none) == ["da", "de", "nb", "no", "ru", "th", "vo", "zh", "zh-Hant"] && Answers.availableLocales plain "%Intl.NumberFormat%" == ["en", "en-GB", "nb", "nb-NO", "zh", "zh-HK", "zh-Hant-HK"]

/-- What `Intl.Collator` says of two strings. -/
def order (I : Implementation) (asked : CollatorSlots) (a b : String) : Option Ordering := (collatorFor I asked).map fun c => compareUnits I.choices c (Utf16.unitsOfString a) (Utf16.unitsOfString b)

/-- spec 017 FR11, FR5 (§10.3.3.2, Table 4; §10.4): each thing that a program can ask for. A locale that is not there has no order. -/
def eachSlot : Bool :=
  let all := [v8, spidermonkey, javascriptcore, plain]
  let is (asked : CollatorSlots) (a b : String) (expected : Ordering) : Bool := all.all fun I => order I asked a b == some expected
  let sensitive (sensitivity a b : String) : Option Ordering := order plain { locale := "de", sensitivity } a b
  [("a", "b"), ("a", "á"), ("a", "A")].map (fun (a, b) => ["base", "accent", "case", "variant"].map (sensitive · a b)) ==
      [[some .lt, some .lt, some .lt, some .lt], [some .eq, some .lt, some .eq, some .lt], [some .eq, some .eq, some .lt, some .lt]] &&
    is { locale := "de" } "ä" "ad" .lt && is { locale := "de", collation := "phonebk" } "ä" "ad" .gt && is { locale := "de-u-co-phonebk-kn", collation := "phonebk" } "ä" "af" .lt && is { locale := "de", caseFirst := "upper" } "a" "A" .gt &&
    is { locale := "da", caseFirst := "lower" } "a" "A" .lt && is { locale := "de", isNumeric := true } "a10" "a9" .gt && is { locale := "de" } "a10" "a9" .lt && is { locale := "de", ignoresPunctuation := true } "a-b" "ab" .eq &&
    is { locale := "th" } "a-b" "ab" .lt && is { locale := "nb-NO" } "å" "z" .gt && is { locale := "de" } "å" "z" .lt && order plain { locale := "vo" } "a" "b" == none && order plain { locale := "de", collation := "stroke" } "a" "b" == none &&
    is { locale := "de", sensitivity := "base" } "й" "и" .gt && is { locale := "ru", sensitivity := "base" } "й" "и" .eq && is { locale := "ru" } "й" "и" .gt

/-- spec 017 FR11, FR5 (UTS #35 Part 5, `#Collation_Types`, `#Root_Collation`): the short form of an order is taken where there are two, so a character that only the long one has is behind the others. Strings are searched for by the rules of the locale for that, or
by those of the root. SpiderMonkey takes the order of the root as it is then, and leaves out what rules say of parts of Korean syllables. -/
def formsAndSearches : Bool :=
  order plain { locale := "zh" } "丁" "一" == some .lt && order plain { locale := "zh" } "一" "丨" == some .lt && order plain { locale := "zh-Hant-HK" } "丁" "一" == some .gt && order plain { locale := "zh", collation := "stroke" } "丁" "一" == some .gt &&
    [plain, v8, spidermonkey, javascriptcore].map (fun I => [("de", "c", "d"), ("de", "a", "x"), ("de", "ᄀ", "ᆨ"), ("da", "a", "x"), ("da", "b", "y")].map fun (locale, a, b) => order I { locale, usage := "search" } a b == some .eq) ==
      [[true, true, true, true, true], [true, true, true, true, true], [true, true, false, false, false], [true, true, true, true, true]]

/-- spec 017 FR11, FR5: what an engine chooses otherwise than another one, all of it one thing at a time. -/
def choicesOfEngines : Bool :=
  let all := [plain, v8, spidermonkey, javascriptcore]
  let half (c : Nat) : List Nat := [c]
  let units (I : Implementation) (x y : List Nat) : Option Ordering := (collatorFor I { locale := "de" }).map fun c => compareUnits I.choices c x y
  let digits (c : Char) (n : Nat) (rest : String) : String := String.ofList (List.replicate n c) ++ rest
  let long (I : Implementation) (a b : String) : Option Ordering := order I { locale := "de", isNumeric := true } a b
  -- A type of the root that is there by its name alone: `q` is only behind `a` by its rules.
  all.map (order · { locale := "de", collation := "eor" } "q" "b") == [some .lt, some .lt, some .gt, some .lt] &&
  -- Ideographs that no rule is about, half a surrogate pair, and a number that has more than 254 digits.
  all.map (order · { locale := "de" } "㐀" "丨") == [some .lt, some .lt, some .gt, some .lt] && all.map (units · (half 0xD800) (half 0xDC00)) == [some .lt, some .lt, some .eq, some .lt] &&
    all.map (units · (half 0xD800) (half 0xFFFD)) == [some .lt, some .lt, some .eq, some .lt] && all.map (long · ("1" ++ digits '0' 254 "") (digits '9' 254 "")) == [some .gt, some .lt, some .lt, some .lt] &&
    all.map (long · (digits '1' 254 "05") (digits '1' 254 "5")) == [some .gt, some .eq, some .gt, some .eq] && all.map (long · (digits '1' 253 "0") (digits '1' 253 "")) == [some .gt, some .gt, some .gt, some .gt] &&
    all.map (long · (digits '1' 300 "a") (digits '1' 300 "1")) == [some .lt, some .lt, some .lt, some .lt]

#guard localesAndTypes
#guard eachSlot
#guard formsAndSearches
#guard choicesOfEngines

end Intl.CollatorsTest
