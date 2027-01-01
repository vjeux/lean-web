import EcmaEngine.LocaleChoices
import Intl.Locales
import Std.Data.HashSet

/-!
# Which locales each service has

ECMA-402 leaves open which locales a service constructor has (§9.1). SpiderMonkey and JavaScriptCore have those of ICU's data for all of them but `Intl.Collator`. V8 looks for each locale whether the data have something of the service,
so here is what it finds then (`locales-of-each-service`). The locales of `Intl.Collator` are in `Intl.Collation.Collators`.
-/

namespace Intl

open Data (Release)

/-- Whether something below this path in a document makes V8 take its locale for a service: an element of a calendar for dates, for names and for times from now, a pattern for lists, and for numbers and durations whatever is said of
numbers but the names of currencies and how a unit stands behind a number. -/
def countsFor (service part : String) : Bool := match service with
  | "%Intl.ListFormat%" => part == "listPatterns/listPattern"
  | "%Intl.NumberFormat%" | "%Intl.DurationFormat%" => match part.splitOn "/" with
    | ["numbers", "currencies"] | ["numbers", "currencyFormats"] => false
    | ["numbers", "currencyFormats", inner] => inner != "unitPattern"
    | ["numbers", _] => true
    | _ => false
  | _ => part == "dates/calendars/calendar"

/-- The document that is none of the release: which locales have which parts, by `cldr data`. -/
def partsPath : String := "parts"

/-- The documents that have such a part of their own. -/
def documentsFor (r : Release) (service : String) : Std.HashSet String :=
  (((r.root partsPath).all "part").filter fun e => (e.attribute? "name").any (countsFor service)).foldl (init := ∅) fun all e => all.insertMany (Locale.words e.text)

/-- The names that a name of the data begins with, itself first: `zh_Hant_HK`, `zh_Hant`, `zh`. -/
def beginnings (name : String) : List String :=
  let parts := name.splitOn "_"
  (List.range parts.length).map fun n => "_".intercalate (parts.take (parts.length - n))

/-- The locales that V8 has for a service, each with its name in the data. A document counts for a service with what it has itself or what one has that its name begins with, and a language alone with what its parent has, as `nb` with
what `no` has. Two names that ICU has for other locales are some, too, `ars` with all that `ar_SA` has and `no-NO` with that of `no`. `Intl.Segmenter` has all, and `Intl.PluralRules` those that the rules name, also where there is no
document, as `guw`. -/
def localesByData (L : Locales) (service : String) : List (String × String) :=
  let read (name : String) : Option Locale.LanguageId := identifierOf? L.grammars.core L.aliases name
  let all : List (String × String) := match service with
    | "%Intl.PluralRules%" =>
      let named := ((L.data.root "supplemental/plurals").path ["plurals", "pluralRules"]).flatMap fun e => Locale.words ((e.attribute? "locales").getD "")
      -- An old name is another one for a program, `id` for `in`.
      named.filterMap fun name => (read name).bind fun id => if Data.fileName id == name then some (id.toString, name) else none
    | _ =>
      let own := documentsFor L.data service
      let has (name : String) : Bool := service == "%Intl.Segmenter%" || own.contains name
      let documents := L.documents.filter fun (_, name) => (beginnings name).any has || !name.contains '_' && (L.source.parents.given name).any has
      let others := ((L.taken.map (·.aliases)).getD []).filterMap fun (name, other) => if has other then (read name).map fun id => (id.toString, name) else none
      localesOf L.aliases.likely documents ++ others
  all.mergeSort fun a b => a.1 ≤ b.1

/-- The services whose locales are found so. -/
def servicesByData : List String :=
  ["DateTimeFormat", "DisplayNames", "DurationFormat", "ListFormat", "NumberFormat", "PluralRules", "RelativeTimeFormat", "Segmenter"].map fun name => s!"%Intl.{name}%"

end Intl
