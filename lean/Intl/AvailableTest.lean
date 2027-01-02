import Intl.Answers.Zones
import Intl.Gen.Next.Later.Program
import Intl.IdentifiersTest
import Intl.Model
import Intl.Syntax.Editions

/-!
# Which locales there are

A small release with the lists that ICU has of it, and what an implementation with these has for each service. What the engines have of the whole data is in `tests/profiles/locales-of-each-service.js`.
-/

namespace Intl.AvailableTest

open Data (Taken)

/-- The likely scripts of four languages, two locales with a parent of their own, old names, and the rules of plurals, which name a language without a document. -/
def supplement : List (String × List String) := [
  ("supplemental/likelySubtags", ["0|supplementalData", "1|likelySubtags", "2|likelySubtag|@from=zh|%to=zh_Hans_CN", "2|likelySubtag|@from=zh_TW|%to=zh_Hant_TW", "2|likelySubtag|@from=sr|%to=sr_Cyrl_RS",
    "2|likelySubtag|@from=sr_ME|%to=sr_Latn_ME", "2|likelySubtag|@from=az|%to=az_Latn_AZ", "2|likelySubtag|@from=en|%to=en_Latn_US"]),
  ("supplemental/supplementalData", ["0|supplementalData", "1|parentLocales", "2|parentLocale|%locales=nb nn|%parent=no"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias", "3|languageAlias|%replacement=id|%reason=deprecated|@type=in"]),
  ("supplemental/plurals", ["0|supplementalData", "1|plurals|@type=cardinal", "2|pluralRules|%locales=en guw in id", "3|pluralRule|@count=one|\"i = 1", "3|pluralRule|@count=other|\""])]

/-- Documents of eight languages: with the likely script and another one, with a variant, and of a language that ICU doesn't take. -/
def documents : List String :=
  ["root", "ar", "ar_SA", "az", "az_Arab", "az_Arab_IQ", "az_Latn", "az_Latn_AZ", "ca", "ca_ES", "ca_ES_VALENCIA", "en", "en_US_POSIX", "ht", "ht_HT", "id", "id_ID", "nb", "nb_NO", "no", "sr", "sr_Cyrl", "sr_Cyrl_ME", "sr_Latn", "sr_Latn_ME", "zh",
    "zh_Hans", "zh_Hans_CN", "zh_Hant", "zh_Hant_TW"]

/-- What the documents have, as `cldr data` writes it: dates in all but one, numbers and lists in some, and no numbers but the names of currencies in one. -/
def parts : List String := ["0|parts", "1|part|%draft=approved|@name=dates/calendars/calendar|\"ar ar_SA az az_Arab ca en ht no sr sr_Latn zh zh_Hant", "1|part|%draft=approved|@name=numbers/symbols|\"ar en no zh zh_Hant",
  "1|part|%draft=approved|@name=numbers/currencies|\"az id ca sr", "1|part|%draft=approved|@name=numbers/currencyFormats/unitPattern|\"ca", "1|part|%draft=approved|@name=numbers/currencyFormats/currencyFormatLength|\"sr_Latn",
  "1|part|%draft=approved|@name=numbers/currencyFormats|\"ca sr_Latn", "1|part|%draft=approved|@name=listPatterns/listPattern|\"ar en no zh", "1|part|%draft=unconfirmed|@name=listPatterns/listPattern|\"az"]

def release : Data.Release := IdentifiersTest.releaseOf ((documents.map fun name => (s!"main/{name}", ["0|ldml", "1|identity"])) ++ supplement ++ [("parts", parts)])

/-- The lists of an ICU that takes seven of these languages, one of them with a second script. -/
def lists : Taken where
  cldr := "48"
  locales := ["ar", "ars", "az", "ca", "en", "id", "in", "in_ID", "nb", "no", "no_NO", "sr", "sr_Latn", "zh", "zh_Hant"]
  collations := []
  aliases := [("ars", "ar_SA"), ("no_NO", "no")]
  collationAliases := []

def implementation (choices : EcmaEngine.LocaleChoices) (taken : Option Taken) : Implementation :=
  Implementation.ofRelease Syntax.latest release (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "en" id choices (asIcu := true) (taken := taken)

/-- The locales of a service, of all data, with the lists, and as V8 finds them with these. -/
def all : Implementation := implementation {} none
def listed : Implementation := implementation {} (some lists)
def v8 : Implementation := implementation EcmaEngine.Profile.v8.locales (some lists)

def of (I : Implementation) (service : String) : List String := Answers.availableLocales I s!"%Intl.{service}%"

/-- spec 017 FR5 (§9.1, which leaves it open): of all data each document is a locale, but for `root` and one with an extension. ICU takes a language with its likely script and the scripts that its list has beside it, all regions of these, and no
variant; what its list has of old names is no locale. All services but `Intl.Collator` have the same ones. -/
def whatIcuTakes : Bool :=
  of all "NumberFormat" == ["ar", "ar-SA", "az", "az-AZ", "az-Arab", "az-Arab-IQ", "az-IQ", "az-Latn", "az-Latn-AZ", "ca", "ca-ES", "ca-ES-valencia", "en", "ht", "ht-HT", "id", "id-ID", "nb", "nb-NO", "no", "sr", "sr-Cyrl", "sr-Cyrl-ME", "sr-Latn",
      "sr-Latn-ME", "sr-ME", "zh", "zh-CN", "zh-Hans", "zh-Hans-CN", "zh-Hant", "zh-Hant-TW", "zh-TW"] &&
    of listed "NumberFormat" == (of all "NumberFormat").filter (!["az-Arab", "az-Arab-IQ", "az-IQ", "ca-ES-valencia", "ht", "ht-HT"].contains ·) &&
    ["DateTimeFormat", "ListFormat", "PluralRules", "Segmenter"].all (of listed · == of listed "NumberFormat") &&
    -- A region without a script has the document of the likely one.
    ["zh-TW", "zh-CN", "sr-ME", "az-AZ", "ht", "en"].map listed.nameOf == [some "zh_Hant_TW", some "zh_Hans_CN", some "sr_Latn_ME", some "az_Latn_AZ", none, some "en"]

/-- spec 017 FR5 (§9.1, `locales-of-each-service`): V8 has a locale for a service where the data have something of it, for the locale itself or for what its name begins with: the patterns of lists, a calendar for dates, and of numbers
anything but the names of currencies and a pattern for a unit. `nb` has what `no` has, and `nb-NO` isn't there by its name. `ars` and `no-NO` are names of others, and the rules of plurals name their own locales. -/
def asV8FindsThem : Bool :=
  of v8 "Segmenter" == ["ar", "ar-SA", "ars", "az", "az-AZ", "az-Latn", "az-Latn-AZ", "ca", "ca-ES", "en", "id", "id-ID", "nb", "nb-NO", "no", "no-NO", "sr", "sr-Cyrl", "sr-Cyrl-ME", "sr-Latn", "sr-Latn-ME", "sr-ME", "zh", "zh-CN", "zh-Hans", "zh-Hans-CN",
      "zh-Hant", "zh-Hant-TW", "zh-TW"] &&
    of v8 "DateTimeFormat" == (of v8 "Segmenter").filter (!["id", "id-ID", "nb-NO"].contains ·) && of v8 "DisplayNames" == of v8 "DateTimeFormat" &&
    of v8 "NumberFormat" == ["ar", "ar-SA", "en", "nb", "no", "no-NO", "sr", "sr-Latn", "sr-Latn-ME", "sr-ME", "zh", "zh-CN", "zh-Hans", "zh-Hans-CN", "zh-Hant", "zh-Hant-TW", "zh-TW"] && of v8 "DurationFormat" == of v8 "NumberFormat" &&
    of v8 "ListFormat" == ["ar", "ar-SA", "en", "nb", "no", "no-NO", "zh", "zh-CN", "zh-Hans", "zh-Hans-CN", "zh-Hant", "zh-Hant-TW", "zh-TW"] && of v8 "PluralRules" == ["en", "guw", "id"] &&
    ["ars", "no-NO", "guw", "zh-TW"].map v8.nameOf == [some "ars", some "no_NO", some "guw", some "zh_Hant_TW"] && Data.chain v8.source.parents v8.aliases.likely 16 "ars" == ["ars", "ar_SA", "ar", "root"]

/-- spec 017 FR5 (UTS #35 Part 1, `#Parent_Locales`; `DIFFERENCES.md`, the section on how every engine reads the locale data): a locale whose region goes with Latin letters, and whose language alone goes with its script, has the names of a kind of
which it has none from the locale with Latin letters: the currencies of `sr_Cyrl_ME`, and not its regions, of which it has one itself. By the text it has all from its own parent, and so has one whose region goes with its script. -/
def namesApart : Bool :=
  let currency (name : String) : List String := ["0|ldml", "1|numbers", "2|currencies", "3|currency|@type=USD", s!"4|displayName|\"{name}", "1|localeDisplayNames", "2|territories", s!"3|territory|@type=FI|\"{name}"]
  let data := IdentifiersTest.releaseOf ([("main/root", ["0|ldml"]), ("main/sr", currency "долар"), ("main/sr_Latn", currency "dolar"), ("main/sr_Latn_ME", ["0|ldml"]), ("main/sr_Cyrl", ["0|ldml"]),
      ("main/sr_Cyrl_ME", ["0|ldml", "1|localeDisplayNames", "2|territories", "3|territory|@type=DE|\"Њемачка"]), ("main/sr_Cyrl_BA", ["0|ldml"]),
      ("supplemental/supplementalData", ["0|supplementalData", "1|parentLocales|@localeRules=nonlikelyScript", "2|parentLocale|@localeRules=nonlikelyScript|%parent=root"])] ++
    supplement.filter fun p => p.1 != "supplemental/supplementalData")
  let I (taken : Option Taken) : Implementation :=
    Implementation.ofRelease Syntax.latest data (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "sr" id (asIcu := true) (taken := taken)
  let words (taken : Option Taken) (name : String) : List (Option String) :=
    ([["numbers", "currencies", .of "currency" [("type", "USD")], "displayName"], ["localeDisplayNames", "territories", .of "territory" [("type", "FI")]]] : List Data.Path).map ((I taken).text? name)
  let all : Option Taken := some { cldr := "48", locales := ["sr", "sr_Latn"], collations := [], aliases := [], collationAliases := [] }
  ["sr_Cyrl_ME", "sr_Cyrl_BA", "sr_Cyrl", "sr_Latn_ME"].map (words all) == [[some "dolar", some "долар"], [some "долар", some "долар"], [some "долар", some "долар"], [some "dolar", some "dolar"]] &&
    words none "sr_Cyrl_ME" == [some "долар", some "долар"]

#guard namesApart

/-- The same lists for data with the layout of some locales: Arabic has one from right to left, Azerbaijani in Arabic letters one that ICU doesn't take, and the root one from left to right. -/
def withLayouts (taken : Option Taken) : Implementation :=
  let layout (order : String) : List String := ["0|ldml", "1|layout", "2|orientation", s!"3|characterOrder|\"{order}", "3|lineOrder|\"top-to-bottom"]
  let data := IdentifiersTest.releaseOf ([("main/root", layout "left-to-right"), ("main/ar", layout "right-to-left"), ("main/ar_SA", ["0|ldml"]), ("main/az", ["0|ldml"]), ("main/az_Arab", layout "right-to-left"), ("main/id", ["0|ldml"]),
    ("main/zh", ["0|ldml"]), ("main/zh_Hant", ["0|ldml"])] ++ supplement ++ [("parts", parts)])
  Implementation.ofRelease Syntax.latest data (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "en" id EcmaEngine.Profile.javascriptcore.locales (asIcu := true) (taken := taken)

/-- spec 017 FR16 (§15.5.16, `direction-of-a-locale`): which document ICU opens for a locale that need not be an available one: that of a less narrow one, in the script that goes with the region; that of another name in its lists; and none. With it
goes the direction that JavaScriptCore has. -/
def directionOfLayouts : Bool :=
  let opened (I : Implementation) (tag : String) : Option String := (Locale.LanguageId.read Syntax.latest.core (tag.toLower)).bind (Regions.openedFor? I)
  let (I, whole) := (withLayouts (some lists), withLayouts none)
  let isRightToLeft (I : Implementation) (tag : String) : Bool := ((opened I tag).bind (Regions.orientation? I)).any (·.1 == .rightToLeft)
  ["ar", "ar-SA", "ar-XX", "ars", "zh-TW", "zh-HK", "zh-CN", "in", "in-XX", "xx", "und"].map (opened I) ==
      [some "ar", some "ar_SA", some "ar", some "ar_SA", some "zh_Hant", some "zh", some "zh", some "id", some "id", none, none] &&
    opened I "az-Arab" == none && opened whole "az-Arab" == some "az_Arab" && ["ar", "ar-XX", "ars"].all (isRightToLeft I) && !["az-Arab", "zh-TW", "xx"].any (isRightToLeft I) && isRightToLeft whole "az-Arab"

#guard whatIcuTakes
#guard asV8FindsThem
#guard directionOfLayouts

end Intl.AvailableTest
