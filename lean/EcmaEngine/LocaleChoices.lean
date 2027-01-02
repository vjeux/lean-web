import Ecma.Ops

/-!
# What an engine makes of Unicode's locale data

ECMA-402 leaves to an implementation what a locale writes. All three engines take Unicode's locale data for it, with the same library, and still differ in how they ask that: here is what one of them does and another one does not
(spec 017 FR5). It was found by calling Intl in Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 with CLDR 48; the rows of `docs/disagreements.md` have it, and `cargo xtask differential locales` asks for more of it than
anybody wrote down. What all three do is no choice, and stands in `Run/Profiles.lean`.
-/

namespace EcmaEngine

/-- What Intl.DisplayNames gives for a currency (§12.2.3). -/
inductive CurrencyNames where
  /-- The symbol where a short or a narrow name is asked for, and nothing where the locale data have none. -/
  | symbols
  /-- The whole name, whatever is asked for. -/
  | names
  /-- As `symbols`, and the code where the data have the currency with a name or an ordinary symbol, but without what is asked for; `inRoot` says whether it is enough that `root` has it, from which every locale inherits. -/
  | orCode (inRoot : Bool)
deriving DecidableEq, Repr

/-- Which codes of regions have a name that are not in use any more: that of the region that has taken the place of one. -/
inductive OldRegions where
  | none
  /-- Those in a list of the library that is older than the aliases of the locale data. -/
  | listed
  /-- All for which the locale data have an alias. -/
  | all
deriving DecidableEq, Repr

/-- The eras of the Japanese calendar. -/
inductive JapaneseEras where
  /-- Those of the locale data, and before the first of them the ones of the Gregorian calendar, which it inherits. -/
  | withGregorian
  /-- Those of the locale data alone. The years before the first one go on below 1. -/
  | own
  /-- Those since Meiji, which began in 1868, and before that the ones of the Gregorian calendar. -/
  | sinceMeiji
deriving DecidableEq, Repr

/-- The Islamic era before the Hijra, which counts backwards. -/
inductive BeforeHijra where
  /-- As the locale data have it. -/
  | named
  /-- There is none, and the years before the first one go on below 1. -/
  | none
  /-- With an English name in every language, "Before Hijra". -/
  | inEnglish
deriving DecidableEq, Repr

/-- The years of the Coptic calendar before its first one. -/
inductive BeforeMartyrs where
  /-- They go on below 1 in the only era that the locale data have. -/
  | goOn
  /-- They count backwards in an era without a name. -/
  | noName
  /-- They count backwards in one with an English name in every language, "Anno Martyrum". -/
  | inEnglish
deriving DecidableEq, Repr

/-- By which name Intl.DisplayNames knows a script: the locale data have one for a script that stands alone, "Simplified Han", and one beside a language, "Simplified". -/
inductive ScriptNames where
  /-- As it stands alone. -/
  | alone
  /-- So where a long name is asked for, and else as it stands beside a language. -/
  | longAlone
  /-- As it stands beside a language. -/
  | beside
deriving DecidableEq, Repr

/-- How many digits an amount of money has behind its point (§16.5.1, CurrencyDigits). -/
inductive MoneyDigits where
  /-- As the locale data have it: none for the forint. -/
  | ofLocaleData
  /-- As ISO 4217's list of currencies in use has it, with what its editions of some years ago have had for these currencies besides; every other one has 2, also an old one. -/
  | ofList (also : List (String × Nat))
deriving DecidableEq, Repr

/-- What becomes of a number of more than 254 digits where numbers are sorted by their value (`long-numbers`). -/
inductive LongNumbers where
  /-- It is one number, as others are. -/
  | whole
  /-- After 254 digits, without the zeros in front, another number begins. -/
  | cut
  /-- The same, but where two strings begin with the same digits and then differ, only what is behind these counts. The last of them that is not 0 stands in front of it if a 0 or the end of a number is next. -/
  | cutBehindEqualDigits
deriving DecidableEq, Repr

/-- How the canonical form of a language tag is made, and what an Intl.Locale keeps (`old-codes-of-icu`). -/
inductive LanguageTags where
  /-- By the aliases of UTS #35 alone. -/
  | byAliases
  /-- By ICU, which reads a tag and writes one from what it has read, each by its own tables of old codes. -/
  | byIcu
  /-- By ICU and the aliases in between. A tag of two small letters in a list of locales stays as it is, but for these. -/
  | byBoth (notKept : List String)
deriving DecidableEq, Repr

/-- Which name a formatter has for its time zone, where the texts of Temporal let it keep the one that it was given. -/
inductive ZoneNames where
  /-- The given one, in the letters of the time zone database. -/
  | given
  /-- The primary one. -/
  | primary
  /-- That of ICU, which has names of its own, and calls a zone by the name that the locale data have for it. -/
  | byIcu
deriving DecidableEq, Repr

/-- What an engine chooses where ECMA-402 leaves the texts of a locale to it. ECMA-262 alone reads nothing of it. What a field has by default is what the texts say. -/
structure LocaleChoices where
  /-- Whether a service has only the locales for which the locale data have something of it, with two that are other names, `ars` and `no-NO`, and not all that ICU takes (`locales-of-each-service`). -/
  hasLocalesByData : Bool := false
  /-- Whether Intl.DisplayNames gives names as they stand alone, with a capital where the language has one then (`names-that-stand-alone`). Those of currencies have none in any engine. -/
  namesStandAlone : Bool := false
  scriptNames : ScriptNames := .alone
  /-- Whether brackets inside of the brackets of a language's name get their other form by a rule of the engine, and not by what the locale data have for them since CLDR 48.2 (`brackets-inside-of-names`). -/
  hasFixedBrackets : Bool := false
  currencyNames : CurrencyNames := .symbols
  oldRegions : OldRegions := .none
  japaneseEras : JapaneseEras := .withGregorian
  beforeHijra : BeforeHijra := .named
  beforeMartyrs : BeforeMartyrs := .goOn
  /-- Whether the calendars that have their months from the Gregorian one, but other years, are Julian before October 15, 1582 (`days-before-1582`). -/
  hasJulianDays : Bool := false
  /-- Whether a formatter finds the months of the calendars of China and Korea by the sun and the moon, as ICU does, and not in the tables that were published (`new-moons-of-a-formatter`). -/
  monthsByIcu : Bool := false
  /-- Whether a formatter keeps the calendar `islamic`, and has `islamic-rgsa` too: both begin a month on the day behind a new moon (`islamic-calendar-of-a-formatter`). -/
  hasHijriByMoon : Bool := false
  /-- Whether the patterns for ranges are looked for by the fields that a program asked for, and not by those of the pattern for one date (`ranges-by-other-fields`). -/
  rangesByRequest : Bool := false
  /-- Whether a date style beside a time style has a pattern of its own for the hours that the locale has not: one that is looked for by the fields of both (`long-dates-with-another-hour-cycle`). -/
  stylesByFields : Bool := false
  /-- Whether the hour of such a pattern is as wide as in the locale's own one, and not as in the pattern that is found (`twelve-hours-of-a-style`). -/
  keepsWidthOfHours : Bool := true
  /-- Whether the numbers of a date style are written in the numbering systems that its pattern asks for (`numerals-of-patterns`). -/
  numeralsOfStyles : Bool := false
  /-- What puts a field behind a pattern, `{1}` with its name `{2}` behind `{0}`, if the locale data have nothing for that: a period of the day without its hour, and a fraction of a second without its second (`fields-without-a-pattern`). -/
  appendElse : String := "{0} ({2}: {1})"
  /-- The name of a fraction there, which has none in the locale data; `none` for that of a second. -/
  nameOfFraction : Option String := none
  /-- Whether a thin space of the locale data, U+2009, is written as one in dates (`spaces-in-ranges-of-dates`). -/
  hasThinSpaces : Bool := true
  /-- Whether `getHourCycles` gives the most common one alone, and `getCalendars` also those that ECMA-402 does not have (`preferences-of-a-region`). -/
  regionsAsData : Bool := false
  /-- Whether a sign in the pattern of a number has its type from the number, which is not negative or is, and not from the pattern (`signs-inside-of-names`). -/
  signsByNumber : Bool := false
  moneyDigits : MoneyDigits := .ofLocaleData
  /-- Whether ideographs that no rule is about are sorted by their code points, and not by radical and stroke (`order-of-ideographs`). -/
  sortsHanByCodePoint : Bool := false
  /-- Whether half a surrogate pair is sorted as U+FFFD, and not as a code point that is not assigned (`order-of-surrogates`). -/
  sortsSurrogatesAsUnknown : Bool := false
  /-- Whether a collator takes `false` for the order of cases where nobody asks for one, whatever the locale has (`cases-of-a-locale`). -/
  asksForNoCaseFirst : Bool := false
  /-- The locales of `Intl.Collator` that this engine has beside those of the others, and those that it lacks (`locales-of-collators`). -/
  collatorAlso : List String := []
  collatorWithout : List String := []
  /-- Whether a name for another locale in ICU's list of its collations holds also where the locale data have another one for it: that is `sr-ME` alone, in Cyrillic letters and not in the likely Latin ones (`order-of-serbian-in-montenegro`). -/
  hasCollationAliases : Bool := false
  /-- Types of collations that it does not know. -/
  withoutCollations : List String := []
  /-- Whether a string is searched for by the order of the root where neither the locale nor its parents have a collation for that, and without the rules for parts of Korean syllables (`collations-for-searching`). The parents are then those that a locale
  has for everything else: `bs-Cyrl` doesn't search as `bs` does. -/
  searchesByOwnRules : Bool := false
  /-- Types of collations that it names and has no rules for, so that it sorts by the order of the root (`collations-of-the-root`). -/
  collationsByName : List String := []
  longNumbers : LongNumbers := .whole
  languageTags : LanguageTags := .byAliases
  /-- Values of the key `tz` that stay, although the locale data have another one for them (`old-codes-of-icu`). -/
  keptZones : List String := []
  /-- Whether Intl.DisplayNames puts the code of a script or a calendar into its canonical form before it looks for its name (`names-of-canonical-codes`). -/
  namesOfCanonicalCodes : Bool := false
  /-- Whether `Intl.supportedValuesOf` has only the currencies that ICU has as common ones in use, and not all that have a name (`currencies-in-use`). -/
  hasCurrenciesInUse : Bool := false
  /-- How a formatter names its time zone (`names-of-a-time-zone`). -/
  zoneNames : ZoneNames := .given
  /-- Whether the cities of time zones have their names from the locale data, and not by the names of the zones alone (`cities-of-time-zones`). -/
  hasCitiesOfZones : Bool := true
  /-- Whether `getTimeZones` gives the zones of a region by the names that ICU has for them, and not by the primary ones (`zones-of-a-region`). -/
  zonesOfRegionByIcu : Bool := false
  /-- Whether the direction of a locale is that of the layout in its data, and not that of its script, for an engine that has it from ICU (`direction-of-a-locale`). -/
  hasDirectionOfLayout : Bool := false
  /-- Whether `maximize` leaves an identifier whose maximal form is as long as it is (`likely-subtags-of-the-same-length`). -/
  addsByLength : Bool := false
deriving DecidableEq, Repr

end EcmaEngine
