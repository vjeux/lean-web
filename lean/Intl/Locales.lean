import Intl.Data.Lookup
import Intl.Data.Taken
import Intl.Locale.Valid
import Intl.Numbers.Plural
import Intl.Numbers.PluralByIcu

/-!
# The locales of a release

Unicode's locale data with what a lookup in it needs (spec 017 FR3): the grammars that say what an identifier and a plural rule are, the aliases, the parents
and the forms of words.
-/

namespace Intl

open Data (Path Release Source)
open Syntax (Grammar)

/-- The grammars of UTS #35 that something is read by, of the version that belongs to the data. -/
structure Grammars where
  /-- Part 1: identifiers. -/
  core : Grammar
  /-- Part 1: sets of characters. -/
  sets : Grammar
  /-- Part 3: plural rules. -/
  numbers : Grammar

/-- A release, and what is computed from it once. -/
structure Locales where
  grammars : Grammars
  /-- Unicode's locale data. -/
  data : Release
  /-- What ICU takes from these data, where the implementation has the locales that ICU has, and not all of the data. -/
  taken : Option Data.Taken := none
  /-- Whether what the data says is found as ICU finds it, which every engine has, where UTS #35 has another way: the symbol and the spaces of a currency, the category of a range that the data does not have, the
  region in a key, and the words of lists in Spanish and Hebrew (`docs/disagreements.md`). -/
  asIcu : Bool := false
  aliases : Locale.Aliases
  /-- What a lookup of a value asks. -/
  source : Source
  /-- The plural rules of a locale of the data, for ordinals or for cardinals. -/
  pluralRules : (ordinal : Bool) → String → Numbers.Rules
  /-- The locales that there is data for (§9.1, [[AvailableLocales]]), each with its name in the data. -/
  locales : List (String × String)
  /-- The name in the data of one of these locales. -/
  nameOf : String → Option String
  /-- What the data says of a subdivision such as `gbsct`, if there is one. -/
  subdivision : String → Option Locale.Status
  /-- Whether the data has a region that is in use, `GB`. -/
  hasRegion : String → Bool

/-! ## What the data says of all locales -/

/-- What a table says of a locale or of the first of its parents that it has: the parents of the component `component`. -/
def firstOfChain {α : Type} (parents : Data.Parents) (likely : Locale.LikelySubtags) (find : String → Option α) (locale : String) : Option α :=
  (Data.chain parents likely 16 locale).findSome? find

/-- What some elements of a release say of locales, each of those in its `locales`, and the parents by which a locale without one has another's. It is a table and no function: a definition that gives a function computes
all that stands before that function with each call. -/
structure OfLocales (α : Type) where
  table : Std.HashMap String (Thunk α)
  parents : Data.Parents

/-- What it says of a locale, or of the first of its parents that it has. -/
def OfLocales.find? {α : Type} (all : OfLocales α) (likely : Locale.LikelySubtags) (locale : String) : Option α :=
  (firstOfChain all.parents likely (fun name => all.table[name]?) locale).map Thunk.get

/-- A table from the names of locales to what the first of some elements with this name in its `locales` gives. -/
def tableOfLocales {α : Type} (elements : List Data.Element) (read : Data.Element → α) : Std.HashMap String (Thunk α) :=
  elements.foldl (init := ∅) fun all e =>
    let value : Thunk α := Thunk.mk fun _ => read e
    (Locale.words ((e.attribute? "locales").getD "")).foldl (init := all) fun all locale => all.insertIfNew locale value

/-- The plural rules of a release: those for cardinals of `plurals.xml`, or those for ordinals of `ordinals.xml`. [Plural_rules_syntax/prose-2/1; Plural_rules_syntax/prose-3/1, 2; Language_Plural_Rules/prose-26/1] -/
def pluralRulesOf (numbers : Grammar) (r : Release) (isOrdinal : Bool) : OfLocales Numbers.Rules :=
  let (file, type) := if isOrdinal then ("supplemental/ordinals", "ordinal") else ("supplemental/plurals", "cardinal")
  { table := tableOfLocales ((((r.root file).all "plurals").filter fun e => e.attribute? "type" == some type).flatMap (·.all "pluralRules")) (Numbers.readRules numbers)
    parents := Data.parentsOf r "plurals" }

/-- The gender that stands for the others in a locale (`#Lateral_Inheritance`), for those that have any: the neuter one where there is one, and else the masculine one. -/
def gendersOf (r : Release) : OfLocales String :=
  let nominal := ((r.root "supplemental/grammaticalFeatures").path ["grammaticalData", "grammaticalFeatures"]).filter fun e =>
    e.attribute? "targets" == some "nominal"
  { table := tableOfLocales nominal fun e =>
      if (e.all "grammaticalGender").any fun g => (Locale.words ((g.attribute? "values").getD "")).contains "neuter" then "neuter" else "masculine"
    parents := Data.parentsOf r "grammaticalFeatures" }

/-- The less narrow identifiers that go with one in a List of available locales (§9.1): the language alone, and the one without the script. -/
def lessNarrow (id : Locale.LanguageId) : List Locale.LanguageId :=
  (if id.script.isSome && id.region.isSome then [{ id with script := none }] else []) ++ [{ language := id.language }]

/-- The canonical identifier of a document. `root` has none, and neither has `en_US_POSIX`, which is `en-US-u-va-posix`: only V8 has that among its locales, and by §9.1 none has an extension. -/
def identifierOf? (g : Grammar) (aliases : Locale.Aliases) (name : String) : Option Locale.LanguageId := do
  let id ← Locale.canonical aliases Locale.fuel (Locale.withoutPosix (← Locale.Id.read g (Locale.normal name)))
  if name == "root" || !id.extensions.isEmpty then none else some id.language

/-- The names of the documents in a directory. -/
def documentsIn (r : Release) (directory : String) : List String := (r.paths.filter (·.startsWith directory)).map (·.drop directory.length |>.toString)

/-- The locales that some documents make, each by its identifier, with the less narrow ones that §9.1 asks for. One without its script has the document of the likely script, and any other one what it inherits: `ku-IQ` that of `ku`,
which is in Latin letters, although the likely ones are Arabic. -/
def localesOf (likely : Locale.LikelySubtags) (documents : List (Locale.LanguageId × String)) : List (String × String) :=
  let more := documents.flatMap fun (id, name) => (lessNarrow id).map fun short =>
    (short, if short.region.isSome && (Locale.addLikely likely short).any (fun full => full.script == id.script) then some name else none)
  -- The document of the likely script comes first: `zh-HK` has one in either script, and is written in `Hant`.
  let own := more.filterMap fun (short, name) => name.map (short.toString, ·)
  let all := (documents.map fun (id, name) => (id.toString, name)) ++ own ++ more.map fun (short, _) => (short.toString, Data.fileName short)
  (all.foldl (init := (∅ : Std.HashMap String String)) fun known (tag, name) => known.insertIfNew tag name).toList.mergeSort fun a b => a.1 ≤ b.1

/-- The locale from which ICU has names that a locale lacks. It keeps the names of currencies, units, time zones, regions and languages in files of their own. Where a locale has no such file, ICU looks for the one of the same locale without its
script, if that is the script that its table has for the language and the region. The table says nothing of Latin letters, and gives the script of the language alone then. So `sr_Cyrl_ME` comes to `sr_ME`, which is only another name for the
locale with the likely script, `sr_Latn_ME`: the names of currencies, units and zones are in Latin letters there, and all else in Cyrillic ones. No other locale of CLDR 48.2 or 49.1 has names from another one in this way.

After `getParentLocaleID` and `getDefaultScript` of `uresbund.cpp` in ICU 78.3:
https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/common/uresbund.cpp#L138-L290
All three engines gave the same when they were asked (Jan 1 2027). -/
def apart? (likely : Locale.LikelySubtags) (name : String) : Option String := match name.splitOn "_" with
  | [language, script, region] =>
    let scriptOf (region : Option String) : Option String := (Locale.addLikely likely { language := some language, region }).bind (·.script)
    if script.length == 4 && script != "Latn" && scriptOf (some region.toLower) == some "latn" && scriptOf none == some script.toLower then some s!"{language}_Latn_{region}" else none
  | _ => none

/-- Whether a document has something of the names that a path leads to, of those for which ICU has files of their own; `none` where it leads to something else. -/
def hasNames? (root : Data.Element) (path : Path) : Option Bool := match path.map (·.name) with
  | "numbers" :: "currencies" :: _ => some (root.find? ["numbers", "currencies"]).isSome
  | "units" :: _ => some (root.find? ["units"]).isSome
  | "dates" :: "timeZoneNames" :: _ => some (root.find? ["dates", "timeZoneNames"]).isSome
  | "localeDisplayNames" :: "territories" :: _ => some (root.find? ["localeDisplayNames", "territories"]).isSome
  | "localeDisplayNames" :: _ => some ((root.find? ["localeDisplayNames"]).any fun e => e.children.any (·.name != "territories"))
  | _ => none

/-- The parents of locales. A name that ICU has for another locale has all from that one: `ars` has no document, and `ar_SA` is its parent. -/
def parentsWith (data : Release) (likely : Locale.LikelySubtags) (taken : Option Data.Taken) : Data.Parents :=
  let own := Data.parentsOf data ""
  let given (name : String) : Option String := own.given name <|> taken.bind (·.aliases.lookup name)
  if taken.isNone then { own with given } else
    let others := Thunk.mk fun _ => Std.HashMap.ofList ((documentsIn data "main/").filterMap fun name => (apart? likely name).map (name, ·))
    { own with given, apart := fun name path => others.get[name]?.filter fun _ => (data.document s!"main/{name}").any fun root => hasNames? root path == some false }

/-- The documents that the locales of a release have: all in `main/`, or those that ICU takes. -/
def Locales.documents (I : Locales) : List (Locale.LanguageId × String) :=
  ((documentsIn I.data "main/").filterMap fun name => (identifierOf? I.grammars.core I.aliases name).map (·, name)).filter fun (id, _) => I.taken.all (·.hasDocument I.aliases.likely id)

/-- The locales of a release, with the grammars of its UTS #35; `taken` where they are those of ICU. -/
def Locales.ofRelease (grammars : Grammars) (data : Release) (taken : Option Data.Taken := none) : Locales :=
  let aliases := Locale.aliases grammars.core data
  let cardinals := Thunk.mk fun _ => pluralRulesOf grammars.numbers data false
  let ordinals := Thunk.mk fun _ => pluralRulesOf grammars.numbers data true
  let pluralRules (isOrdinal : Bool) (locale : String) : Numbers.Rules := ((if isOrdinal then ordinals else cardinals).get.find? aliases.likely locale).getD []
  let genders := Thunk.mk fun _ => gendersOf data
  let subdivisions := Thunk.mk fun _ => Locale.subdivisionsOf data
  let regions := Thunk.mk fun _ => Locale.regionsOf data
  let I : Locales := {
    grammars, data, taken, aliases, pluralRules
    locales := []
    nameOf := fun _ => none
    subdivision := fun code => subdivisions.get[code.toLower]?
    hasRegion := fun code => regions.get.contains code
    source := {
      document := data.document
      parents := parentsWith data aliases.likely taken
      likely := aliases.likely
      forms := fun locale => {
        category := fun ordinal number => match Numbers.Written.read number with
          | some w => (pluralRules ordinal locale).select w
          | none => "other"
        gender := (genders.get.find? aliases.likely locale).getD "masculine" } } }
  let locales := localesOf aliases.likely I.documents
  let names := Std.HashMap.ofList locales
  { I with locales, nameOf := fun tag => names[tag]? }

/-- The text that a locale of the data has at a path below `ldml`. -/
def Locales.text? (I : Locales) (name : String) (path : Path) : Option String := I.source.text? name path

/-- The plural category of a number in a locale of the data. UTS #35 asks the rules in the order of `Numbers.categories`, and ICU in that of the alphabet: a number with a negative exponent is `many` in French then, and not
`one`. Its operands have 18 digits or 19. [Language_Plural_Rules/prose-11/1 to 4] -/
def Locales.categoryOf (I : Locales) (isOrdinal : Bool) (name : String) (w : Numbers.Written) : String :=
  let rules := I.pluralRules isOrdinal name
  if I.asIcu then rules.selectByIcu w else rules.select w

end Intl
