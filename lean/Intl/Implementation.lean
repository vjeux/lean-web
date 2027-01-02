import EcmaEngine.Calendars.Dates
import Intl.Available
import Intl.Collation.Collators
import Intl.Dates.Choices
import Intl.Dates.Fields
import Intl.Dates.Formats
import Intl.Numbers.Range
import Intl.Regions.Preferences
import Intl.Segments
import Intl.Syntax.Texts
import Intl.Zones.Names

/-!
# What an implementation of ECMA-402 brings

Everything that ECMA-402 leaves to implementations (its Annex A), as one value (spec 017 FR4, FR5): the locale data, the time zones, and what an engine or a profile chooses. Two implementations differ in this
value and in nothing else.
-/

namespace Intl

structure Implementation extends Locales where
  /-- The host environment's current locale (§6.2.3). -/
  defaultLocale : String
  /-- What an engine makes of the locale data where the texts leave it to an implementation. -/
  choices : EcmaEngine.LocaleChoices := {}
  /-- What a locale of the data has for a calendar, and the formats of §11.2.3 that are made from it, computed when they are asked for the first time. -/
  calendarData : (name calendar : String) → Dates.CalendarData
  formats : (name calendar : String) → List Dates.Format
  /-- The eras of a calendar, by its name for `-u-ca-`. -/
  eras : (calendar : String) → List Dates.Era
  /-- The time zones that it knows, and what the locale data says of them. -/
  zones : Zones.Database
  directory : Thunk Zones.Directory
  zoneChoices : Zones.Choices := {}
  /-- The rules of a locale for `GraphemeClusterBreak`, `WordBreak` or `SentenceBreak`. -/
  segments : (name kind : String) → Segments.Rules
  /-- The collators of the locales, where the root collation of the release is known. -/
  collators : Option Collation.Collators := none
  /-- The locales of a service constructor, by `%Intl.NumberFormat%`, where it has others than `locales` has; those of `Intl.Collator` are with its collators. -/
  localesOfService : List (String × Thunk (List (String × String))) := []
  /-- How it reads language tags and writes them, where it does not go by UTS #35 alone. -/
  tags? : Option Locale.Tags := none

instance : CoeOut Implementation Locales := ⟨Implementation.toLocales⟩

/-- The calendars whose rules are known here, by their names for `-u-ca-` in the order of these: those of `EcmaEngine.Calendars`, and that of ISO 8601. -/
def calendarNames : List String :=
  ("iso8601" :: EcmaEngine.Calendars.ruleOf.table.map fun (name, _) => String.ofList (name.units.map Char.ofNat)).mergeSort fun a b => a ≤ b

/-- The calendars that a formatter can be asked for: these, `islamic`, for which an object takes another one (§11.1.2, as "Intl era and monthCode" has it), and those that an engine has by the moon. -/
def calendarsOfFormatters (choices : EcmaEngine.LocaleChoices) : List String := "islamic" :: calendarNames ++ if choices.hasHijriByMoon then ["islamic-rgsa"] else []

/-- The rule of a calendar. That of ISO 8601 has the years and the months of the Gregorian one. -/
def ruleOf? (calendar : String) : Option EcmaEngine.Calendars.Rule :=
  EcmaEngine.Calendars.ruleOf ((if calendar == "iso8601" then "gregory" else calendar).toList.map (·.toNat))

/-- An implementation with the locale data of a release, read by the grammars of its version (`Syntax.textsOf?`), and some time zones. `written` is what it writes for a character of a pattern of dates: some have an ordinary space
for the narrow ones that came with CLDR 42. `choices` are those of its engine, and `asIcu` says whether it finds the data as ICU does. -/
def Implementation.ofRelease (texts : Syntax.Texts) (data : Data.Release) (zones : Zones.Database) (defaultLocale : String) (written : Char → Char := id) (choices : EcmaEngine.LocaleChoices := {}) (asIcu : Bool := false)
    (taken : Option Data.Taken := none) (namesOfZones : Option (Thunk Zones.Directory) := none) : Implementation :=
  let I := { Locales.ofRelease { core := texts.core, sets := texts.sets, numbers := texts.numbers } data taken with asIcu }
  let localesOfService := if choices.hasLocalesByData then servicesByData.map fun service => (service, Thunk.mk fun _ => localesByData I service) else []
  -- Some of these are in no other list, and have a name in the data, too.
  let more := Thunk.mk fun _ => Std.HashMap.ofList (localesOfService.flatMap fun (_, all) => all.get)
  let I := if localesOfService.isEmpty then I else { I with nameOf := fun tag => I.nameOf tag <|> more.get[tag]? }
  let directory := namesOfZones.getD (Thunk.mk fun _ => Zones.directoryOf I.data)
  let names := "root" :: I.locales.map (·.2) ++ if localesOfService.isEmpty then [] else ((taken.map (·.aliases)).getD []).map (·.1)
  let calendars := names.flatMap fun name => (calendarsOfFormatters choices).map (name, ·)
  let ofCalendar (name calendar : String) : Dates.CalendarData :=
    let d := (I.dates name calendar).data written
    let nameOf (k : Dates.Kind) : String := if k == .fraction then choices.nameOfFraction.getD (d.generator.nameOf k) else d.generator.nameOf k
    let generator := if asIcu then { d.generator with appendElse := some choices.appendElse, nameOf } else d.generator
    { d with generator, keepsWidthOfHours := choices.keepsWidthOfHours, hasNumerals := choices.numeralsOfStyles }
  let all := Std.HashMap.ofList (calendars.map fun (name, calendar) => ((name, calendar), Thunk.mk fun _ => ofCalendar name calendar))
  let calendarData (name calendar : String) : Dates.CalendarData := (all[(name, calendar)]?).elim (ofCalendar name calendar) Thunk.get
  let formats := Std.HashMap.ofList (calendars.map fun (name, calendar) => ((name, calendar), Thunk.mk fun _ => Dates.requiredFormats (calendarData name calendar)))
  let eras := (calendarsOfFormatters choices).map fun calendar => (calendar, Thunk.mk fun _ =>
    -- The calendar of ISO 8601 has the eras of the Gregorian one, and the data has a calendar by its name for `-u-ca-` or an older one.
    let name := if calendar == "iso8601" then "gregory" else calendar
    Dates.erasFor choices calendar (((name :: I.oldNames name).map (Dates.erasOf I.data 4)).find? (!·.isEmpty) |>.getD []))
  let source : Segments.Source := {
    document := fun name => I.data.document s!"segments/{name}", parents := Data.parentsOf data "segmentations", likely := I.aliases.likely
    known := { sets := texts.sets, database := Unicode.reference } }
  let rules := Std.HashMap.ofList (names.flatMap fun name => ["GraphemeClusterBreak", "WordBreak", "SentenceBreak"].map fun kind => ((name, kind), Thunk.mk fun _ => source.rules name kind))
  let codes := (taken.map (·.codes)).getD {}
  let tags (notKept? : Option (List String)) : Locale.Tags := { codes, aliases := I.aliases, hasAliases := notKept?.isSome, notKept?, keptZones := choices.keptZones }
  let tags? := match choices.languageTags with
    | .byAliases => none
    | .byIcu => some (tags none)
    | .byBoth notKept => some (tags (some notKept))
  { I with
    -- All three engines add likely subtags by ICU, which takes old codes, too. A canonical tag has none but `jaw`.
    aliases := { I.aliases with likely := codes.likely I.aliases.likely }
    tags?, defaultLocale, choices, directory, calendarData, zones, localesOfService
    formats := fun name calendar => (formats[(name, calendar)]?).elim (Dates.requiredFormats (calendarData name calendar)) Thunk.get
    eras := fun calendar => (eras.lookup calendar).elim [] Thunk.get
    segments := fun name kind => (rules[(name, kind)]?).elim (source.rules name kind) Thunk.get
    collators := Collation.Collators.of I choices }

end Intl
