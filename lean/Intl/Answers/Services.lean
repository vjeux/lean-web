import Intl.Answers.Collators
import Intl.Answers.Dates
import Intl.Answers.Texts

/-!
# Answers about the services

What each service constructor has data for (§9.1), and which currencies, numbering systems, collations and calendars there are (clause 6).
-/

namespace Intl.Answers

open Ecma

variable {O : Ops}

/-- Texts in the order of their code units, each once. -/
def sorted (texts : List String) : List String := (texts.mergeSort fun a b => a ≤ b).eraseReps

/-- What V8 has beside ICU's list of common currencies in use, and what it leaves out of that. Seen in V8's `intl-objects.cc` on Jan 1 2027 and confirmed by asking: these five codes are the whole difference between its list and ICU's. -/
def currenciesOfV8 : List String × List String := (["SVC", "XDR", "XSU", "ZWL"], ["VEF"])

/-- `AvailableCanonicalCurrencies ( )` (§6.4): the currencies that have a name in English, the language in which the data is complete, or those of them that ICU has in use (`currencies-in-use`). -/
def currencies (I : Implementation) : List String :=
  let named := (((I.data.root "main/en").path ["numbers", "currencies", "currency"]).filter fun e => !(e.all "displayName").isEmpty).filterMap (·.attribute? "type")
  sorted (match I.taken, I.choices.hasCurrenciesInUse with
    | some taken, true => named.filter fun code => currenciesOfV8.1.contains code || taken.currencies.contains code && !currenciesOfV8.2.contains code
    | _, _ => named)

/-- `AvailableCanonicalNumberingSystems ( )` (§6.7): those with digits, by the locale data. -/
def systems (I : Implementation) : List String := sorted ((Numbers.digitSystems I.data).map (·.1))

/-- The canonical names of the values of a key of `-u-` in the files of `bcp47/`. -/
def typesOf (I : Implementation) (key : String) : List String :=
  let keys := (I.data.paths.filter (·.startsWith "bcp47/")).flatMap fun path => (I.data.root path).path ["keyword", "key"]
  ((keys.filter fun e => e.attribute? "name" == some key).flatMap (·.all "type")).filterMap fun e =>
    if e.attribute? "deprecated" == some "true" || (e.attribute? "preferred").isSome then none else e.attribute? "name"

/-- `AvailableCanonicalCollations ( )` (§6.8): those that a locale has a tailoring for, by their names for `-u-co-`, without what the engine does not know. -/
def collations (I : Implementation) : List String :=
  let used := ((I.data.paths.filter (·.startsWith "collation/")).flatMap fun path => (I.data.root path).path ["collations", "collation"]).filterMap
    (·.attribute? "type")
  let names := typesOf I "co"
  let canonical (type : String) : Option String :=
    if names.contains type then some type
    else (I.aliases.keys.find? fun k => k.key == "co" && k.extension == "u").bind fun k => k.names.lookup type
  -- "standard" and "search" are no choices (§10.2.3).
  sorted ((used.eraseDups.filterMap canonical).filter fun name => name != "standard" && name != "search" && !I.choices.withoutCollations.contains name)

/-- The services that have a List of locales and data for them. -/
def services : List String :=
  ["%Intl.Collator%", "%Intl.DateTimeFormat%", "%Intl.DisplayNames%", "%Intl.DurationFormat%", "%Intl.ListFormat%", "%Intl.NumberFormat%",
    "%Intl.PluralRules%", "%Intl.RelativeTimeFormat%", "%Intl.Segmenter%"]

/-- The fields of the [[LocaleData]] of a service. -/
def localeData (I : Implementation) (service locale : String) (path : List String) : Answer O :=
  match I.nameOf locale with
  | none => .absent
  | some name => match service with
    | "%Intl.DateTimeFormat%" => dateTimeFormatField I locale name path
    | "%Intl.DisplayNames%" => displayNamesField I locale name path
    | "%Intl.DurationFormat%" => durationFormatField I locale name path
    | "%Intl.ListFormat%" => listFormatField I name path
    | "%Intl.RelativeTimeFormat%" => relativeTimeField I locale name path
    | "%Intl.NumberFormat%" => numberFormatField I locale name path
    | "%Intl.PluralRules%" | "%Intl.Segmenter%" => .record n%"Record" []
    | _ => .missing (token service ("LocaleData" :: locale :: path))

/-- The [[AvailableLocales]] of a service constructor (§9.1): for Intl.Collator the locales with a collation, and for all others the same ones, unless the engine has some for each service. -/
def availableLocales (I : Implementation) (service : String) : List String := match service, I.collators with
  | "%Intl.Collator%", some all => all.locales.map (·.1)
  | _, _ => (((I.localesOfService.lookup service).map Thunk.get).getD I.locales).map (·.1)

/-- What a slot of a service constructor has: its value when it is asked for, and a field of it. -/
def slot (I : Implementation) (service : String) (path : List String) (field : Option String) : Option (Answer O) :=
  match path, field with
  | ["AvailableLocales"], none => some (.texts (availableLocales I service))
  | "LocaleData" :: path, some field => match path ++ [field] with
    | locale :: rest => some (localeData I service locale rest)
    | [] => none
  -- The two slots of `Intl.Collator` are each a Record with a field for each locale (§10.2.3).
  | ["SortLocaleData"], none | ["SearchLocaleData"], none => if service == "%Intl.Collator%" then some (.asked service path) else none
  | ["SortLocaleData"], some locale | ["SearchLocaleData"], some locale =>
    if service == "%Intl.Collator%" then some (((I.collators.bind fun all => (all.nameOf locale).bind all.find?).map (collatorField I (path == ["SearchLocaleData"]))).getD .absent) else none
  | _, _ => none

def ofServices (I : Implementation) : List (Name × Operation O) :=
  [(n%"AvailableCanonicalCurrencies", fun _ => .texts (currencies I)),
    (n%"AvailableCanonicalNumberingSystems", fun _ => .texts (systems I)),
    (n%"AvailableCanonicalCollations", fun _ => .texts (collations I)),
    -- "at least as good as" the other matcher: the same (§9.2.4), as in every engine.
    (n%"LookupMatchingLocaleByBestFit", fun _ => .same n%"LookupMatchingLocaleByPrefix")]

end Intl.Answers
