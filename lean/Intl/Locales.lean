import Intl.Data.Lookup
import Intl.Locale.Valid
import Intl.Numbers.Plural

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

/-- A table from the names of locales to what the first of some elements with this name in its `locales` gives. -/
def tableOfLocales {α : Type} (elements : List Data.Element) (read : Data.Element → α) : Std.HashMap String (Thunk α) :=
  elements.foldl (init := ∅) fun all e =>
    let value : Thunk α := Thunk.mk fun _ => read e
    (Locale.words ((e.attribute? "locales").getD "")).foldl (init := all) fun all locale => all.insertIfNew locale value

/-- The plural rules of a release (`plurals.xml`, `ordinals.xml`). -/
def pluralRulesOf (numbers : Grammar) (r : Release) (likely : Locale.LikelySubtags) : (ordinal : Bool) → String → Numbers.Rules :=
  let read (file type : String) := tableOfLocales
    ((((r.root file).all "plurals").filter fun e => e.attribute? "type" == some type).flatMap (·.all "pluralRules")) (Numbers.readRules numbers)
  let cardinals := read "supplemental/plurals" "cardinal"
  let ordinals := read "supplemental/ordinals" "ordinal"
  let parents := Data.parentsOf r "plurals"
  fun ordinal locale => match firstOfChain parents likely (fun name => (if ordinal then ordinals else cardinals)[name]?) locale with
    | some rules => rules.get
    | none => []

/-- The gender that stands for the others in a locale (`#Lateral_Inheritance`): the neuter one where there is one, and the masculine one elsewhere. -/
def genderOf (r : Release) (likely : Locale.LikelySubtags) : String → String :=
  let nominal := ((r.root "supplemental/grammaticalFeatures").path ["grammaticalData", "grammaticalFeatures"]).filter fun e =>
    e.attribute? "targets" == some "nominal"
  let genders := tableOfLocales nominal fun e => (e.all "grammaticalGender").flatMap fun g => Locale.words ((g.attribute? "values").getD "")
  let parents := Data.parentsOf r "grammaticalFeatures"
  fun locale => match firstOfChain parents likely (fun name => genders[name]?) locale with
    | some genders => if genders.get.contains "neuter" then "neuter" else "masculine"
    | none => "masculine"

/-- The less narrow identifiers that go with one in a List of available locales (§9.1): the language alone, and the one without the script. -/
def lessNarrow (id : Locale.LanguageId) : List Locale.LanguageId :=
  (if id.script.isSome && id.region.isSome then [{ id with script := none }] else []) ++ [{ language := id.language }]

/-- The locales of a release: the documents of `main/`, each by its canonical identifier, and the less narrow ones that §9.1 asks for with them. One without its script has the data of that script where it is the likely one,
and any other has what it inherits: `ku-IQ` that of `ku`, which is in Latin letters, although the likely ones are Arabic. `en_US_POSIX` is `en-US-u-va-posix`, which only V8 has among its locales: by §9.1 none has an
extension. -/
def localesOf (g : Grammar) (r : Release) (aliases : Locale.Aliases) (directory : String := "main/") : List (String × String) :=
  let names := (r.paths.filter (·.startsWith directory)).map (·.drop directory.length |>.toString)
  let read := names.filterMap fun name => do
    let id ← Locale.canonical aliases Locale.fuel (Locale.withoutPosix (← Locale.Id.read g (Locale.normal name)))
    if name == "root" || !id.extensions.isEmpty then none else some (id.language, name)
  let more := read.flatMap fun (id, name) => (lessNarrow id).map fun short =>
    (short, if short.region.isSome && (Locale.addLikely aliases.likely short).any (fun full => full.script == id.script) then some name else none)
  -- The document of the likely script comes first: `zh-HK` has one in either script, and is written in `Hant`.
  let own := more.filterMap fun (short, name) => name.map (short.toString, ·)
  let all := (read.map fun (id, name) => (id.toString, name)) ++ own ++ more.map fun (short, _) => (short.toString, Data.fileName short)
  (all.foldl (init := (∅ : Std.HashMap String String)) fun known (tag, name) => known.insertIfNew tag name).toList.mergeSort fun a b => a.1 ≤ b.1

/-- The locales of a release, with the grammars of its UTS #35. -/
def Locales.ofRelease (grammars : Grammars) (data : Release) : Locales :=
  let aliases := Locale.aliases grammars.core data
  let pluralRules := pluralRulesOf grammars.numbers data aliases.likely
  let gender := genderOf data aliases.likely
  let locales := localesOf grammars.core data aliases
  let names := locales.foldl (init := (∅ : Std.HashMap String String)) fun all (tag, name) => all.insert tag name
  let subdivisions := Thunk.mk fun _ => Locale.subdivisionsOf data
  let regions := Thunk.mk fun _ => Locale.regionsOf data
  { grammars, data, aliases, pluralRules, locales
    nameOf := fun tag => names[tag]?
    subdivision := fun code => subdivisions.get[code.toLower]?
    hasRegion := fun code => regions.get.contains code
    source := {
      document := data.document
      parents := Data.parentsOf data ""
      likely := aliases.likely
      forms := fun locale => {
        category := fun ordinal number => match Numbers.Written.read number with
          | some w => (pluralRules ordinal locale).select w
          | none => "other"
        gender := gender locale } } }

/-- The text that a locale of the data has at a path below `ldml`. -/
def Locales.text? (I : Locales) (name : String) (path : Path) : Option String := I.source.text? name path

/-- The plural category of a number in a locale of the data. UTS #35 asks the rules in the order of `Numbers.categories`, and ICU in that of the alphabet: a number with a negative exponent is `many` in French then, and not
`one`. Its operands have 18 digits or 19. -/
def Locales.categoryOf (I : Locales) (isOrdinal : Bool) (name : String) (w : Numbers.Written) : String :=
  let rules := I.pluralRules isOrdinal name
  Numbers.Rules.select (if I.asIcu then rules.mergeSort fun a b => a.1 ≤ b.1 else rules) w I.asIcu

end Intl
