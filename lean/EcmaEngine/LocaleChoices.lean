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

/-- The list that V8 and JavaScriptCore go by. -/
def OldRegions.list : List String := ["AN", "BU", "CS", "DD", "DY", "FX", "HV", "NH", "RH", "SU", "TP", "UK", "VD", "YD", "YU", "ZR"]

def OldRegions.has : OldRegions → String → Bool
  | .none, _ => false
  | .listed, code => list.contains code
  | .all, _ => true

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

/-- What an engine chooses where ECMA-402 leaves the texts of a locale to it. ECMA-262 alone reads nothing of it. What a field has by default is what the texts say. -/
structure LocaleChoices where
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
  /-- Whether the patterns for ranges are looked for by the fields that a program asked for, and not by those of the pattern for one date (`ranges-by-other-fields`). -/
  rangesByRequest : Bool := false
  /-- Whether a date style beside a time style has a pattern of its own for the hours that the locale has not: one that is looked for by the fields of both (`long-dates-with-another-hour-cycle`). -/
  stylesByFields : Bool := false
  /-- Whether the hour of such a pattern is as wide as in the locale's own one, and not as in the pattern that is found (`twelve-hours-of-a-style`). -/
  keepsWidthOfHours : Bool := true
  /-- Whether a thin space of the locale data, U+2009, is written as one in dates (`spaces-in-ranges-of-dates`). -/
  hasThinSpaces : Bool := true
  /-- Whether `getHourCycles` gives the most common one alone, and `getCalendars` also those that ECMA-402 does not have (`preferences-of-a-region`). -/
  regionsAsData : Bool := false
  /-- Whether a sign in the pattern of a number has its type from the number, which is not negative or is, and not from the pattern (`signs-inside-of-names`). -/
  signsByNumber : Bool := false
  moneyDigits : MoneyDigits := .ofLocaleData
deriving DecidableEq, Repr

end EcmaEngine
