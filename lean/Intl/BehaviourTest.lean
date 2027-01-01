import Intl.Behaviour
import Intl.Gen.Next.Later.Program
import Intl.IdentifiersTest
import Intl.Model
import Intl.Syntax.Editions

/-!
# The checks of an implementation notice what is wrong

`Implementation.is_lawful` is worth as much as the checks before it. Here is the small release of `IdentifiersTest`, which has a few locales and nearly nothing else, and what the checks say of it.
-/

namespace Intl.BehaviourTest

open IdentifiersTest (small)

/-- An implementation with the small release and without time zones. -/
def I : Implementation := Implementation.ofRelease Syntax.latest small (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "he" id

/-- The laws that the data of Hebrew break there, by the services but for dates, which are in `Run.LocalesTest.noticed_in_dates`. -/
def ofHebrew : List (String × List String) := (services.filter (· != "DateTimeFormat")).map fun s => (s, I.behaviour.wrongIn isDecimal s "he")

/-- spec 017 FR4, spec 005 FR13: a release without numbering systems, and a locale without patterns and lists, break the laws about them. -/
def noticed : Bool :=
  I.behaviour.wrongInAll == ["numbering_systems"] && ofHebrew == [
    ("DisplayNames", []), ("DurationFormat", ["locale_data", "duration_data"]), ("ListFormat", ["list_data"]), ("NumberFormat", ["locale_data", "number_data", "notation_data"]), ("PluralRules", []),
    ("RelativeTimeFormat", ["locale_data", "relative_time_data"]), ("Segmenter", [])]

/-- spec 017 FR4, spec 005 FR13: where a run gets no answer, the laws don't hold either. A tag that no locale has gets no plural category, and what is no identifier has no canonical form. -/
def withoutAnswers : Bool :=
  (I.behaviour.plural "xx" "cardinal" "standard" "" "1").isNone && I.behaviour.categories "xx" "cardinal" == [] && I.behaviour.pluralOfRange "xx" "cardinal" "" "" "other" "other" == "" && I.behaviour.wrongIn isDecimal "PluralRules" "xx" == ["plural_categories, cardinal", "plural_categories, ordinal"] &&
    I.behaviour.canonical "xx" == "xx" && I.behaviour.canonical "not a tag" == ""

/-- spec 017 FR4: the calendars that the laws speak of are those that the steps give in the program that runs with ECMA-402. -/
def calendarsOfTheProgram : Bool :=
  ((withAnswers Ecma.Gen.Es2026.AnnexB.Next.Later.Intl.program).algs.find? n%"AvailableCalendars").map textsReturnedBy == some I.behaviour.calendars && I.behaviour.calendars.length == 18

/-- spec 017 FR4 (§20.1.2.1): the languages with letters of their own are those that `SpecialCasing.txt` has a mapping for. -/
def languagesOfTheDatabase : Bool := ((Unicode.reference.specialCases.filterMap (·.language)).eraseDups.mergeSort fun a b => a ≤ b) == Answers.caseLocales

/-- spec 017 FR20 (§19.7.1): which pieces are words. A cedilla by itself and the voicing mark of Japanese are among the letters that words are found by, though neither is one by its category, and a mark is none, though U+0345 is
alphabetic. The answers are those of V8, SpiderMonkey and JavaScriptCore. -/
def piecesThatAreWords : Bool :=
  [[0x61], [0x31], [0xB8], [0x309B], [0x4E00], [0x3042], [0x30A2], [0xE01], [0x5D0, 0x22, 0x5D0], [0x61, 0x301], [0x5F, 0x5F]].all (Answers.isWord Unicode.reference) &&
    [[0x20], [0x20, 0x345], [0x345], [0x301], [0xBD], [0x2E], [0x1F600], [0x1F1E6, 0x1F1E7]].all (!Answers.isWord Unicode.reference ·)

/-- Chinese in two scripts, Serbian of Montenegro in both of its own, and Kurdish in one that is not the likely one. -/
def scripts : Implementation := Implementation.ofRelease Syntax.latest (IdentifiersTest.releaseOf (["main/zh", "main/zh_Hans_HK", "main/zh_Hant_HK", "main/sr", "main/sr_Cyrl_ME", "main/sr_Latn_ME", "main/ku", "main/ku_Latn_IQ"].map
    (fun path => (path, ["0|ldml"])) ++ [
  ("supplemental/likelySubtags", ["0|supplementalData", "1|likelySubtags", "2|likelySubtag|@from=zh|%to=zh_Hans_CN", "2|likelySubtag|@from=zh_HK|%to=zh_Hant_HK", "2|likelySubtag|@from=sr|%to=sr_Cyrl_RS",
    "2|likelySubtag|@from=sr_ME|%to=sr_Latn_ME", "2|likelySubtag|@from=ku|%to=ku_Latn_TR", "2|likelySubtag|@from=ku_IQ|%to=ku_Arab_IQ"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])])) (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "zh" id

/-- spec 017 FR4 (§9.1): a tag without its script has the document of the likely script, whichever comes first, or none: `ku-IQ` has that of `ku` by inheritance. -/
def withoutTheirScript : Bool :=
  scripts.locales == [("ku", "ku"), ("ku-IQ", "ku_IQ"), ("ku-Latn-IQ", "ku_Latn_IQ"), ("sr", "sr"), ("sr-Cyrl-ME", "sr_Cyrl_ME"), ("sr-Latn-ME", "sr_Latn_ME"), ("sr-ME", "sr_Latn_ME"),
    ("zh", "zh"), ("zh-HK", "zh_Hant_HK"), ("zh-Hans-HK", "zh_Hans_HK"), ("zh-Hant-HK", "zh_Hant_HK")]

/-- spec 017 FR3, spec 003 FR13: the grammars that a version of the locale data is read by; with another version nothing runs. -/
def versions : Bool :=
  ["48", "48-1", "48-2", "49-1"].all (fun version => (Syntax.textsOf? version).isSome) && ["47", "48-3", "480", "50", ""].all fun version => (Syntax.textsOf? version).isNone

/-- The languages of Norway with the names of two currencies, and a Japanese calendar that has the eras of the Gregorian one before its own. -/
def norway : Implementation := Implementation.ofRelease Syntax.latest (IdentifiersTest.releaseOf [
  ("main/nn", ["0|ldml", "1|numbers", "2|currencies", "3|currency|@type=RUB", "4|displayName|\"russiske rublar", "3|currency|@type=XYZ", "4|displayName|@count=other|\"own others"]),
  ("main/no", ["0|ldml", "1|numbers", "2|currencies", "3|currency|@type=RUB", "4|displayName|\"russiske rubler", "4|displayName|@count=one|\"russisk rubel", "4|displayName|@count=other|\"russiske rubler (other)",
    "3|currency|@type=XYZ", "4|displayName|@count=0|\"none"]),
  ("main/root", ["0|ldml", "1|dates", "2|calendars", "3|calendar|@type=gregorian", "4|eras", "5|eraAbbr", "6|era|@type=0|\"BC", "6|era|@type=1|\"AD", "3|calendar|@type=japanese", "4|eras", "5|eraAbbr",
    "6|era|@type=0|\"Taika", "6|era|@type=1|\"Hakuchi", "6|era|@type=2|\"Meiji"]),
  ("supplemental/supplementalData", ["0|supplementalData", "1|parentLocales", "2|parentLocale|%locales=nn|%parent=no", "1|calendarData", "2|calendar|@type=gregorian", "3|eras", "4|era|@type=0|%code=bce|%end=0-12-31",
    "4|era|@type=1|%code=ce|%start=1-01-01", "2|calendar|@type=japanese", "3|inheritEras|%calendar=gregorian", "3|eras", "4|era|@type=2|%code=meiji|%start=1868-10-23"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])]) (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "nn" id

/-- spec 017 FR17 (UTS #35 Part 3, `#heading-330`): the name of a currency beside a number is that of its category in any parent, before a name for `other`, and that one before the name that no count is said of; the
name for exactly 0 or 1 is before them all. `1 russisk rubel` is what V8, SpiderMonkey and JavaScriptCore write in Nynorsk. -/
def namesOfCurrencies : Bool :=
  let name (code : String) (explicit : Option String) (category : String) : String := (norway.numbers "nn").currencyName code explicit category
  name "RUB" none "one" == "russisk rubel" && name "RUB" none "other" == "russiske rubler (other)" && name "RUB" none "few" == "russiske rubler (other)" && name "RUB" (some "1") "one" == "russisk rubel" &&
    name "XYZ" none "one" == "own others" && name "XYZ" (some "0") "other" == "none" && name "ABC" none "one" == "ABC"

/-- spec 017 FR12 (UTS #35 Part 4, `#Calendar_Data`): an era that a calendar has from another one has its name there, by its number there, and its years are counted as there. SpiderMonkey writes `100 AD` and `2 BC` for
these days of the Japanese calendar. -/
def erasOfAnotherCalendar : Bool :=
  let v := norway.dates "nn" "japanese"
  let w : Dates.Writer := { view := v, manner := { digits := _root_.id, firstDay := 1, minDays := 1, period := fun _ => "" }, daysIn := fun _ => 365, zone := fun _ _ => "" }
  let at_ (y : Int) (m d : Nat) : Option (String × Int) := (ruleOf? "japanese").map fun C =>
    let day := Zones.daysFromCivil y m d
    let (era, year, _) := Answers.eraOf (norway.eras "japanese") C day (C.partsOf day).year
    let (eraOf, number) := Answers.readEra ((era.map Answers.eraText).getD "")
    (w.field { era := number, eraOf, year, extendedYear := year, relatedYear := year, month := 1, day := 1, dayOfYear := 1, weekday := 1, modifiedJulianDay := 0 } 'G' 1, year)
  [at_ 100 6 1, at_ (-1) 6 1, at_ 1868 10 22, at_ 1868 10 23, at_ 1870 1 1] == [some ("AD", 100), some ("BC", -1), some ("AD", 1868), some ("Meiji", 1), some ("Meiji", 3)] &&
    Answers.readEra "BC" == (none, 0) && Answers.readEra "AD" == (none, 1) && Answers.readEra "236" == (none, 236)

/-- The same locales as an engine has them that chooses otherwise, and that finds the data as ICU does. The one with a region has a whole name where its parent has a short one. -/
def chosen (choices : EcmaEngine.LocaleChoices) (asIcu : Bool := true) : Implementation := Implementation.ofRelease Syntax.latest (IdentifiersTest.releaseOf [
  ("main/nn", ["0|ldml", "1|numbers", "2|currencies", "3|currency|@type=NOK", "4|displayName|\"norske kroner", "4|symbol|\"kr", "3|currency|@type=DKK", "4|symbol|@alt=narrow|\"d", "3|currency|@type=SEK", "4|displayName|@count=one|\"svensk krone", "3|currency|@type=ISK", "4|displayName|\"islandske kroner",
    "1|localeDisplayNames", "2|localeDisplayPattern", "3|localePattern|\"{0} ({1})", "3|localeSeparator|\"{0}, {1}", "2|languages", "3|language|@type=root|\"rot", "3|language|@type=und|\"ukjent", "3|language|@type=se|\"nordsamisk",
    "2|territories", "3|territory|@type=RS|\"Serbia", "3|territory|@type=DE|\"Tyskland", "3|territory|@alt=short|@type=DE|\"D",
    "1|contextTransforms", "2|contextTransformUsage|@type=currencyName", "3|contextTransform|@type=stand-alone|\"titlecase-firstword", "2|contextTransformUsage|@type=languages", "3|contextTransform|@type=stand-alone|\"titlecase-firstword"]),
  ("main/nn_NO", ["0|ldml", "1|localeDisplayNames", "2|territories", "3|territory|@type=DE|\"Forbundsrepublikken", "3|territory|@type=RS|\"Republikken"]),
  ("main/root", ["0|ldml", "1|numbers", "2|currencies", "3|currency|@type=USD", "4|symbol|\"US$", "3|currency|@type=CAD", "4|symbol|@alt=narrow|\"$", "3|currency|@type=TRY", "4|symbol|@alt=variant|\"TL"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias", "3|territoryAlias|@type=CS|%replacement=RS ME", "3|territoryAlias|@type=276|%replacement=DE"])])
  (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "nn" id choices asIcu

/-- spec 017 FR8 (§6.4, `currencies-in-use`): the currencies are those with a name in English, in their order. V8 has those of them that ICU lists as common ones in use, without `VEF` and with four others; and one without a name is in
neither list. -/
def currenciesInUse : Bool :=
  let data := IdentifiersTest.releaseOf [
    ("main/en", ["0|ldml", "1|numbers", "2|currencies", "3|currency|@type=VEF", "4|displayName|\"Bolívar", "3|currency|@type=XDR", "4|displayName|\"Special Drawing Rights", "3|currency|@type=EUR", "4|displayName|\"Euro",
      "3|currency|@type=DEM", "4|displayName|\"German Mark", "3|currency|@type=AED", "4|symbol|\"AED"]),
    ("main/root", ["0|ldml"]), ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])]
  let taken : Data.Taken := { cldr := "48", locales := ["en"], collations := [], aliases := [], collationAliases := [], currencies := ["AED", "EUR", "VEF"] }
  let of (hasCurrenciesInUse : Bool) (taken : Option Data.Taken) : List String :=
    Answers.currencies { Implementation.ofRelease Syntax.latest data (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "en" id { hasCurrenciesInUse } with taken }
  of false (some taken) == ["DEM", "EUR", "VEF", "XDR"] && of true (some taken) == ["EUR", "XDR"] && of true none == ["DEM", "EUR", "VEF", "XDR"]

#guard currenciesInUse

/-- spec 017 FR5 (§16.5.1, CurrencyDigits): the digits of an amount by the locale data, which say nothing here but what each currency has by default, and by ISO 4217's list, as each engine has it. An old currency is not in the list. -/
def digitsOfMoney : Bool :=
  let of (choices : EcmaEngine.LocaleChoices) : List Nat := ["JPY", "KWD", "CLF", "HUF", "UYW", "BYR", "ITL", "XAU", "AAA"].map (Answers.digitsOfMoney (chosen choices))
  [({} : EcmaEngine.LocaleChoices), EcmaEngine.Profile.v8.locales, EcmaEngine.Profile.spidermonkey.locales, EcmaEngine.Profile.javascriptcore.locales].map of ==
    [[2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2], [0, 3, 4, 2, 4, 2, 2, 2, 2], [0, 3, 4, 2, 2, 0, 2, 2, 2]]

#guard digitsOfMoney

/-- spec 017 FR5, FR13 (§12.2.3): what Intl.DisplayNames gives for a currency and for an old region, by the engine. V8 has the whole name for every style; the two others have the code of a currency that the data know without what is
asked for, SpiderMonkey only where the locale or a parent has it, and JavaScriptCore where `root` has it. `CS` is Serbia in all of them, and `276` Germany in SpiderMonkey. -/
def choices : Bool :=
  let currency (choices : EcmaEngine.LocaleChoices) (style code : String) : Option String := Answers.currencyName? (chosen choices) "nn" style code
  -- The list of ICU has old regions, and no numbers.
  let taken : Data.Taken := { cldr := "48", locales := ["nn"], collations := [], aliases := [], collationAliases := [], codes := { namedRegions := [("cs", "rs")] } }
  let region (old : EcmaEngine.OldRegions) (code : String) : Option String := let I := { chosen { oldRegions := old } with taken := some taken }; Answers.regionName? I { I, name := "nn", alt := none } code
  let (none_, names, own, inRoot) : EcmaEngine.LocaleChoices × EcmaEngine.LocaleChoices × EcmaEngine.LocaleChoices × EcmaEngine.LocaleChoices :=
    ({}, { currencyNames := .names }, { currencyNames := .orCode false }, { currencyNames := .orCode true })
  [none_, names, own, inRoot].map (currency · "short" "NOK") == [some "kr", some "norske kroner", some "kr", some "kr"] &&
    [none_, names, own, inRoot].map (currency · "short" "ISK") == [none, some "islandske kroner", some "ISK", some "ISK"] && [none_, names, own, inRoot].map (currency · "long" "USD") == [none, none, none, some "USD"] &&
    -- What stands beside a number is no name, and neither is another form of a symbol: `DKK` and `CAD` have a narrow one alone, as the rouble of Belarus in Maltese, and `TRY` one that is a variant.
    ["SEK", "DKK", "CAD", "TRY"].all (fun code => [none_, names, own, inRoot].all fun choices => (currency choices "long" code).isNone) && [own, inRoot].map (currency · "short" "DKK") == [none, none] &&
    [none_, own, inRoot].map (currency · "narrow" "DKK") == [some "d", some "d", some "d"] && [own, inRoot].map (currency · "narrow" "CAD") == [some "$", some "$"] && [own, inRoot].map (currency · "short" "TRY") == [none, none] &&
    [region .none "CS", region .listed "CS", region .all "CS", region .listed "276", region .all "276", region .all "RS"] == [none, some "Serbia", some "Serbia", none, some "Tyskland", some "Serbia"]

/-- spec 017 FR13 (§12.2.3; UTS #35 Part 1, `#Lateral_Inheritance`, Part 2, `#Display_Name_Elements` and `#Context_Transform_Elements`): names in their short form, of a language that nobody knows, and as they stand alone. By the text a
locale has its own whole name before the short one of its parent, and in every engine that one before its own. A language that nobody knows has the name of `root` in every engine, where there is one, and else none. An engine that gives
names as they stand alone has the capital that the data ask for there, but not in front of a currency. -/
def namesInOtherForms : Bool :=
  let I (asIcu isAlone : Bool) : Implementation := chosen { namesStandAlone := isAlone } asIcu
  let name (asIcu isAlone : Bool) (locale type style code : String) : Option String := Answers.displayName? (I asIcu isAlone) locale type "standard" style code
  [name false false "nn_NO" "region" "short" "DE", name true false "nn_NO" "region" "short" "DE", name true false "nn_NO" "region" "long" "DE", name true false "nn_NO" "region" "narrow" "RS"] ==
      [some "Forbundsrepublikken", some "D", some "Forbundsrepublikken", some "Republikken"] &&
    [name false false "nn" "language" "long" "und", name true false "nn" "language" "long" "und", name true true "nn" "language" "long" "und", name true true "nn" "language" "long" "und-DE", name true false "root" "language" "long" "und"] ==
      [some "ukjent", some "rot", some "Rot", some "Rot (Tyskland)", none] &&
    [name true true "nn" "language" "long" "se", name true true "nn" "currency" "long" "NOK", name true false "nn" "currency" "long" "NOK"] == [some "Nordsamisk", some "norske kroner", some "norske kroner"]

/-- spec 017 FR12 (§11.5.12): what the engines have of calendars otherwise. V8 and JavaScriptCore reckon by the Julian calendar before October 15, 1582, so that the day before that one is October 4; and each has its own eras
before the first one of the Japanese, the Islamic and the Coptic calendar. -/
def oldYears : Bool :=
  let julianDays : EcmaEngine.LocaleChoices := { hasJulianDays := true }
  let day (choices : EcmaEngine.LocaleChoices) (calendar : String) (y : Int) (m d : Nat) : Option (Int × Nat × Nat) := (ruleOf? calendar).map fun rule =>
    let days := Zones.daysFromCivil y m d
    let p := (Dates.ruleFor choices calendar days rule).partsOf days
    (p.year, p.month, p.day)
  let names (choices : EcmaEngine.LocaleChoices) (calendar : String) (eras : List Dates.Era) : List (Nat × Option String) := (Dates.erasFor choices calendar eras).map fun e => (e.number, e.name)
  let era (number : Nat) (start : Option Int) (inheritedFrom : Option String := none) : Dates.Era := { number, code := "", start, inheritedFrom }
  let japanese := [era 0 none "gregorian", era 1 (some (-719162)) "gregorian", era 0 (some (-483000)), era 232 (some (-36960)), era 236 (some 18017)]
  let islamic := [era 1 none, era 0 (some (-492148))]
  [day julianDays "japanese" 1582 10 14, day julianDays "japanese" 1582 10 15, day julianDays "buddhist" 1582 10 14, day julianDays "roc" 1582 10 14, day julianDays "japanese" 1 1 1, day {} "japanese" 1582 10 14] ==
      [some (1582, 10, 4), some (1582, 10, 15), some (2125, 10, 4), some (-329, 10, 4), some (1, 1, 3), some (1582, 10, 14)] &&
    -- The Coptic calendar has months of its own, and stays.
    day julianDays "coptic" 1582 10 14 == day {} "coptic" 1582 10 14 &&
    [({} : EcmaEngine.LocaleChoices), { japaneseEras := .own }, { japaneseEras := .sinceMeiji }].map (fun c => (names c "japanese" japanese).map (·.1)) == [[0, 1, 0, 232, 236], [0, 232, 236], [0, 1, 232, 236]] &&
    [({} : EcmaEngine.LocaleChoices), { beforeHijra := .none }, { beforeHijra := .inEnglish }].map (names · "islamic-civil" islamic) == [[(1, none), (0, none)], [(0, none)], [(1, some "Before Hijra"), (0, none)]] &&
    [({} : EcmaEngine.LocaleChoices), { beforeMartyrs := .noName }, { beforeMartyrs := .inEnglish }].map (names · "coptic" [era 1 (some (-615558))]) ==
      [[(1, none)], [(0, some ""), (1, none)], [(0, some "Anno Martyrum"), (1, none)]]

/-- A language with a sign and digits of its own, for the numbers of eras. -/
def withOwnDigits : Implementation := Implementation.ofRelease Syntax.latest (IdentifiersTest.releaseOf [
  ("main/fa", ["0|ldml", "1|numbers", "2|defaultNumberingSystem|\"arabext", "2|symbols|@numberSystem=arabext", "3|minusSign|\"\u200E−"]), ("main/root", ["0|ldml"]),
  ("supplemental/numberingSystems", ["0|supplementalData", "1|numberingSystems", "2|numberingSystem|%digits=۰۱۲۳۴۵۶۷۸۹|@id=arabext|%type=numeric"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])]) (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "fa"

/-- spec 017 FR12 (UTS #35 Part 4, `#Calendar_Data`; `DIFFERENCES.md`, "Unicode's locale data as every engine reads them"): the locale data have one era for all days of the calendars of China and Korea, and in every engine each cycle of
sixty years is one, whose number is written as every number of the locale is. V8, SpiderMonkey and JavaScriptCore write 78 for 1984, in which a cycle began, 77 for the year before it, 1 for -2636 and -1 for -2700. -/
def cyclesAsEras : Bool :=
  let era : Dates.Era := { number := 0, code := "", start := some (-1682600) }
  let ofYear (asIcu : Bool) (calendar : String) (year : Int) : String := Answers.eraOfDay asIcu calendar (some era) year
  [1984, 1983, 1924, 1923, 1, -2636, -2637, -2696, -2697].map (ofYear true "chinese") == ["78", "77", "77", "76", "44", "1", "0", "0", "-1"] && ofYear true "dangi" 1985 == "78" &&
    ["chinese", "dangi"].all (fun calendar => ofYear false calendar 1984 == "0") && ofYear true "indian" 1984 == "0" &&
    -- A cycle begins with the first of the sixty names.
    [1984, 1924, -2636].all (fun year => Answers.cyclicYear year == 1 && Answers.cycleOf (year - 1) == Answers.cycleOf year - 1) &&
    [78, 0, -1, -1456].map (withOwnDigits.numbers "fa").wholeNumber == ["۷۸", "۰", "\u200E−۱", "\u200E−۱۴۵۶"] && ((withOwnDigits.numbers "fa" (some "latn")).wholeNumber (-12)) == "-12"

/-- spec 017 FR12: the Julian calendar that some engines have is one: a year has the days between its first one and that of the next, for a cycle of four years before and behind each epoch. -/
def julianYears : Bool :=
  Dates.epochs.all fun (_, epoch) => (List.range 12).all fun k =>
    let y : Int := (k : Int) * 137 - 800
    let rule := Dates.julian epoch
    let length := rule.first (y + 1) - rule.first y
    rule.yearOf (rule.first y) == y && rule.yearOf (rule.first (y + 1) - 1) == y && (length == 366) == ((y + epoch) % 4 == 0) && (length == 365 || length == 366)

/-- Turkish as the text has it and as ICU finds it, with a sign for per cent in front of a number, and with a unit of the same kind. -/
def turkish (asIcu : Bool) : Implementation := Implementation.ofRelease Syntax.latest (IdentifiersTest.releaseOf [
  ("main/tr", ["0|ldml", "1|numbers", "2|defaultNumberingSystem|\"latn", "2|symbols|@numberSystem=latn", "3|minusSign|\"-", "3|percentSign|\"%", "2|decimalFormats|@numberSystem=latn", "3|decimalFormatLength",
    "4|decimalFormat|@type=standard", "5|pattern|@type=standard|\"#,##0.###", "2|percentFormats|@numberSystem=latn", "3|percentFormatLength", "4|percentFormat|@type=standard", "5|pattern|@type=standard|\"%#,##0",
    "1|units", "2|unitLength|@type=long", "3|unit|@type=concentr-percent", "4|unitPattern|@count=other|\"yüzde {0}", "2|unitLength|@type=short", "3|unit|@type=concentr-percent", "4|unitPattern|@count=other|\"%{0}"]),
  ("main/root", ["0|ldml", "1|units", "2|unitLength|@type=short", "3|unit|@type=concentr-percent", "4|displayName|\"%"]),
  ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])])
  (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "tr" id {} asIcu

/-- spec 017 FR17 (UTS #35 Part 2, `#Unit_Elements`; `DIFFERENCES.md`, "Unicode's locale data as every engine reads them"): a unit of per cent is the pattern of the unit around the number, sign and all, and in every
engine a percentage, with the sign of the number in front of both: `%-3` and `-%3`. By its whole name and beside a compact form it is a unit there, too. The strings are those of a number without a sign, with a plus sign and with a minus
sign; V8, SpiderMonkey and JavaScriptCore write `%3`, `+%3` and `-%3`, and `%3`, `%+3` and `%-3` beside a compact form. -/
def percentAsAUnit : Bool :=
  let signs (asIcu : Bool) (length : String) (compact : Option String) : Option (List String) :=
    let v := (turkish asIcu).numbers "tr"
    (v.layout? (Numbers.unitTypes (turkish asIcu).data) (.unit "percent" length) compact false { written := Numbers.Written.read "3" }).map fun l => [l.strings.zero, l.strings.positive, l.strings.negative]
  let asInTheText := some ["{unitPrefix}{number}", "{unitPrefix}{plusSign}{number}", "{unitPrefix}{minusSign}{number}"]
  signs false "short" none == asInTheText && signs true "short" none == some ["{unitPrefix}{number}", "{plusSign}{unitPrefix}{number}", "{minusSign}{unitPrefix}{number}"] &&
    signs true "short" (some "short") == asInTheText &&
    [false, true].all fun asIcu => signs asIcu "long" none == some ["{unitPrefix} {number}", "{unitPrefix} {plusSign}{number}", "{unitPrefix} {minusSign}{number}"]

/-- A language with a hyphen in a compact name, as Nheengatu has it, and one with a name on both sides of the number, of which the one behind it has two hyphens. -/
def hyphens : Implementation :=
  let numbers (pattern : String) : List String := ["0|ldml", "1|numbers", "2|defaultNumberingSystem|\"latn", "2|symbols|@numberSystem=latn", "3|minusSign|\"−", "3|plusSign|\"+", "2|decimalFormats|@numberSystem=latn", "3|decimalFormatLength",
    "4|decimalFormat|@type=standard", "5|pattern|@type=standard|\"#,##0.###", "3|decimalFormatLength|@type=long", "4|decimalFormat|@type=standard", s!"5|pattern|@count=other|@type=1000000|\"{pattern}"]
  Implementation.ofRelease Syntax.latest (IdentifiersTest.releaseOf [("main/yrl", numbers "0 miliãu-ita"), ("main/my", numbers "a 0 b-c-d"), ("main/root", ["0|ldml"]), ("supplemental/supplementalMetadata", ["0|supplementalData", "1|metadata", "2|alias"])])
    (Zones.Database.of { version := "", main := [], backzone := "", zoneTab := "" } { countryOf := fun _ => none }) "yrl"

/-- spec 017 FR17 (UTS #35 Part 3, `#Special_Pattern_Characters`, table 1, `#Compact_Number_Formats`): a hyphen that is not quoted is the minus sign of the locale, also inside of a compact name, and each part of the name stands where the pattern
has it. V8, SpiderMonkey and JavaScriptCore write `-99 miliãu-ita`; the two last ones call the sign in the name of a number that is not negative a plus sign, and write a minus sign. -/
def compactNamesWithASign : Bool :=
  let parts (locale : String) (isNegative : Bool) : Option (List (String × String)) :=
    let v := hyphens.numbers locale
    let s : Numbers.Shown := { written := Numbers.Written.read "99", exponent := 6, isNegative }
    (v.layout? {} .decimal (some "long") false s).map fun l =>
      (Numbers.partsBy (v.textAt .decimal (some "long") l s) [{ type := "integer", text := "99" }] (if isNegative then l.strings.negative else l.strings.zero)).map fun p => (p.type, p.text)
  let named (byNumber isNegative : Bool) : List String := (Answers.namedParts (chosen { signsByNumber := byNumber }) isNegative [{ type := "minusSign", text := "-" }, { type := "compact", text := "ita" }]).map (·.type)
  parts "yrl" true == some [("minusSign", "−"), ("integer", "99"), ("literal", " "), ("compact", "miliãu"), ("minusSign", "−"), ("compact", "ita")] &&
    parts "yrl" false == some [("integer", "99"), ("literal", " "), ("compact", "miliãu"), ("minusSign", "−"), ("compact", "ita")] &&
    parts "my" false == some [("compact", "a"), ("literal", " "), ("integer", "99"), ("literal", " "), ("compact", "b"), ("minusSign", "−"), ("compact", "c"), ("minusSign", "−"), ("compact", "d")] &&
    [named false false, named false true, named true false, named true true] == [["minusSign", "compact"], ["minusSign", "compact"], ["plusSign", "compact"], ["minusSign", "compact"]]

end Intl.BehaviourTest

open Intl.BehaviourTest

#guard noticed
#guard withoutAnswers
#guard calendarsOfTheProgram
#guard languagesOfTheDatabase
#guard piecesThatAreWords
#guard versions
#guard namesOfCurrencies
#guard erasOfAnotherCalendar
#guard withoutTheirScript
#guard choices
#guard namesInOtherForms
#guard oldYears
#guard cyclesAsEras
#guard julianYears
#guard percentAsAUnit
#guard compactNamesWithASign
