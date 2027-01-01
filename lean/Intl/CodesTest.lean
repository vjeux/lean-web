import Intl.Locale.Codes
import Intl.Syntax.Texts

/-!
# Tests of language tags as ICU reads and writes them

A few rows of ICU's tables and of the aliases of the locale data. The answers are those of V8 in Node 26.15.1 and of JavaScriptCore 331672 through `Intl.Locale` and `Intl.getCanonicalLocales`.
-/

namespace Intl.Locale.CodesTest

def codes : Codes where
  beginnings := [("art-lojban", "jbo"), ("sgn-us", "ase"), ("zh-cmn-hans", "cmn-hans"), ("ja-latn-hepburn-heploc", "ja-latn-alalc97")]
  languages := [("twi", "tw"), ("mol", "mo"), ("heb", "he")]
  wholes := [("hy-arevela", "hy"), ("hy-arevmda", "hyw"), ("zh-hakka", "hak")]
  writtenLanguages := [("iw", "he"), ("mo", "ro"), ("drh", "khk")]
  writtenRegions := [("fx", "fr"), ("bu", "mm")]
  likelyLanguages := [("cmn", "zh"), ("drh", "mn")]
  likelyRegions := [("su", "ru"), ("bu", "mm")]

/-- Two rules of the locale data for languages and one for a region, the key `tz` and a subdivision, and the likely subtags of Chinese and of Myanmar. -/
def aliases : Aliases where
  rules := sortRules [
    { type := { language := some "tw" }, replacement := { language := some "ak" } }, { type := { language := some "iw" }, replacement := { language := some "he" } },
    { type := { region := some "su" }, replacement := { region := some "ru" } }, { type := { variants := ["arevela"], language := some "hy" }, replacement := { language := some "hy" } }]
  keys := [{ extension := "u", key := "tz", preferred := [("cst6cdt", "uschi"), ("usnavajo", "usden")], names := [] }, { extension := "u", key := "kb", preferred := [], names := [("yes", "true")] }]
  subdivisions := fun s => if s == "cn11" then some "cnbj" else none
  likely := { find := fun s => ([("zh", ("zh", "hans", "cn")), ("zh-tw", ("zh", "hant", "tw")), ("zh-hant", ("zh", "hant", "tw")), ("und-mm", ("my", "mymr", "mm")), ("my", ("my", "mymr", "mm"))].lookup s.toLower).map fun (language, script, region) =>
    { language := some language, script := some script, region := some region } }

def javascriptcore : Tags := { codes, aliases, hasAliases := false }
def v8 : Tags := { codes, aliases, hasAliases := true, keptZones := ["cst6cdt"], notKept? := some ["iw"] }

/-- The identifier of a tag and the tag that is written for it. -/
def both (t : Tags) (tag : String) : Option (String × String) := (t.read Syntax.latest.core fuel tag).map fun id => (id.toString, (t.written id).toString)
where fuel : Nat := 8

/-- spec 017 FR7, FR5: an old code is replaced when a tag is read, as a beginning of it, for one of two letters or as a whole; or when it is written, and then it stays in the identifier; or it is no old one for ICU. What stands between two parts of an old
beginning or behind a whole one makes another tag of it. -/
def oldCodesStay : Bool := [
  ("art-lojban-1994", "jbo-1994", "jbo-1994"), ("sgn-US", "ase", "ase"), ("sgn-Latn-US", "sgn-Latn-US", "sgn-Latn-US"), ("zh-cmn-Hans", "cmn-Hans", "cmn-Hans"), ("JA-Latn-hepburn-heploc", "ja-Latn-alalc97", "ja-Latn-alalc97"),
  ("twi-GH", "tw-GH", "tw-GH"), ("mol", "mo", "ro"), ("iw-FX", "iw-FX", "he-FR"), ("drh", "drh", "khk"), ("en-SU", "en-SU", "en-SU"), ("hy-arevmda-u-nu-latn", "hyw-u-nu-latn", "hyw-u-nu-latn"),
  ("hy-AM-arevela", "hy-AM-arevela", "hy-AM-arevela"), ("hy-1994-arevela", "hy-1994-arevela", "hy-1994-arevela")].all fun (tag, identifier, written) => both javascriptcore tag == some (identifier, written)

/-- spec 017 FR7, FR5: `posix` is a variant in an identifier and a key in a tag, but not beside another variant; a key `va` that the tag has stays. -/
def posixIsAVariant : Bool := [javascriptcore, v8].all fun t => [
  ("en-US-posix", "en-US-posix", "en-US-u-va-posix"), ("en-US-u-nu-thai-va-posix", "en-US-posix-u-nu-thai", "en-US-u-nu-thai-va-posix"), ("en-posix-u-va-foo", "en-posix-u-va-foo", "en-u-va-foo"),
  ("en-1994-posix", "en-1994-posix", "en-1994-posix"), ("en-1994-u-va-posix", "en-1994-u-va-posix", "en-1994-u-va-posix"), ("en-posix-t-it-x-a", "en-posix-t-it-x-a", "en-t-it-u-va-posix-x-a")].all
    fun (tag, identifier, written) => both t tag == some (identifier, written)

/-- spec 017 FR7, FR5: JavaScriptCore leaves subdivisions and what is behind `-t-`, where V8 goes by the aliases, but for some time zones and `yes`, which both take for `true`. -/
def extensionsOfBoth : Bool :=
  let written (t : Tags) (tag : String) : Option String := (both t tag).map (·.2)
  [("en-u-rg-cn11", "en-u-rg-cn11", "en-u-rg-cnbj"), ("en-t-iw-su-m0-true-a0-abc", "en-t-iw-su-m0-true-a0-abc", "en-t-he-ru-a0-abc-m0-true"), ("en-u-tz-cst6cdt", "en-u-tz-uschi", "en-u-tz-cst6cdt"),
    ("en-u-tz-usnavajo", "en-u-tz-usden", "en-u-tz-usden"), ("en-u-kf-yes-kb-yes", "en-u-kb-kf", "en-u-kb-kf"), ("en-b-foo-u-nu-latn-a-bar", "en-a-bar-b-foo-u-nu-latn", "en-a-bar-b-foo-u-nu-latn")].all
      fun (tag, inJavaScriptCore, inV8) => written javascriptcore tag == some inJavaScriptCore && written v8 tag == some inV8

/-- spec 017 FR7, FR5: in a list of locales V8 leaves a tag of two small letters, but for some old ones, and JavaScriptCore none. -/
def shortTagsStay : Bool :=
  let canonical (t : Tags) (tag : String) : Option String := (t.canonical Syntax.latest.core 8 tag).map (·.toString)
  [("tw", "tw", "tw"), ("TW", "tw", "ak"), ("tw-GH", "tw-GH", "ak-GH"), ("iw", "he", "he"), ("fil", "fil", "fil")].all fun (tag, inJavaScriptCore, inV8) => canonical javascriptcore tag == some inJavaScriptCore && canonical v8 tag == some inV8

/-- spec 017 FR7, FR5: likely subtags are those of the code that has taken the place of an old one, which stays where they are removed. -/
def likelyOfOldCodes : Bool :=
  let likely := codes.likely aliases.likely
  let own (tag : String) : LanguageId := ((LanguageId.read Syntax.latest.core tag).getD {})
  [("cmn", "zh-Hans-CN", "cmn"), ("cmn-TW", "zh-Hant-TW", "cmn-TW"), ("cmn-Hant", "zh-Hant-TW", "cmn-TW"), ("zh-SU", "zh-Hans-RU", "zh-SU"), ("und-BU", "my-Mymr-MM", "my-BU")].all fun (tag, most, least) =>
    (addLikely likely (own tag.toLower)).map (·.toString) == some most && (removeLikely likely .region (own tag.toLower)).map (·.toString) == some least

#guard oldCodesStay
#guard posixIsAVariant
#guard extensionsOfBoth
#guard shortTagsStay
#guard likelyOfOldCodes

end Intl.Locale.CodesTest
