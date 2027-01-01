import EcmaEngine.LocaleChoices
import Intl.Collation.Tailored
import Intl.Locales
import Unicode.Gen.Roots

/-!
# The collators of an implementation

What `Intl.Collator` asks of the collations (ECMA-402 §10.2.3, §10.3.3.2): the locales that have one, the types that a locale has, and a collator for a locale and a type, which is made when somebody asks for it for the first time.
-/

namespace Intl.Collation

open EcmaEngine (LocaleChoices)
open Unicode.Collation

/-- The locales without a collation of their own in the locale data that ICU has one for, and those with one that it has none for. All three engines have these. -/
def alsoInIcu : List String :=
  ["ar-SA", "he-IL", "id-ID", "nb-NO", "pa-Guru", "pa-Guru-IN", "pa-IN", "sr-BA", "sr-Cyrl", "sr-Cyrl-BA", "sr-Cyrl-ME", "sr-Cyrl-RS", "sr-Latn-BA", "sr-Latn-RS", "sr-ME", "sr-RS", "zh-CN", "zh-HK", "zh-Hans", "zh-Hans-CN", "zh-Hans-SG", "zh-Hant-HK",
    "zh-Hant-MO", "zh-Hant-TW", "zh-MO", "zh-SG", "zh-TW"]
def notInIcu : List String := ["aa", "bal", "bal-Latn", "cu", "sgs", "ssy", "vo"]

/-- What a locale of the data has: each type by its name for `-u-co-`. -/
structure OfLocale where
  defaultType : String
  /-- The types that a program can ask for: all but `standard` and `search`. -/
  types : List String
  /-- The collators for these, for the default one and for `search`. -/
  collators : List (String × Thunk (Except String TailoredCollator))

/-- The collator for a type. -/
def OfLocale.collator? (own : OfLocale) (type : String) : Option TailoredCollator := (own.collators.lookup type).bind fun collator => collator.get.toOption

/-- What an implementation has for the comparison of strings. -/
structure Collators where
  /-- The locales, each with its name in the data (§9.1, [[AvailableLocales]]). -/
  locales : List (String × String)
  nameOf : String → Option String
  /-- What one of these has, by its name in the data. -/
  find? : (name : String) → Option OfLocale

/-- The collators of a release, if its root collation is known. -/
def Collators.of (L : Locales) (choices : LocaleChoices) : Option Collators := (roots.find? (·.release == L.data.version)).map fun root =>
  let paths := L.data.paths.filter (·.startsWith "collation/")
  let nameOfPath (path : String) : String := (path.drop 10).toString
  -- A document is read when it is asked for, and stays.
  let read := paths.foldl (init := (∅ : Std.HashMap String (Thunk (Option Data.Element)))) fun all path => all.insert (nameOfPath path) (Thunk.mk fun _ => L.data.document path)
  let document (name : String) : Option Data.Element := (read[name]?).bind Thunk.get
  let own := Source.of L.data L.aliases.likely L.aliases.keys
  let common := Data.parentsOf L.data ""
  -- The parents for collations say nothing of `nb` and `nn`, which have no order of their own. ICU takes that of `no`, which is their parent for everything else.
  let d := { own with document, parents := { own.parents with given := fun name => own.parents.given name <|> if L.asIcu && !name.contains '_' then common.given name else none } }
  let byCommonParents := { d with parents := common }
  let isByRadical := !choices.sortsHanByCodePoint
  let make (own : Option Data.Element) : Except String TailoredCollator :=
    let isSearch := (own.bind (·.attribute? "type")) == some "search"
    d.collator L.grammars.sets root isByRadical own (if choices.searchesByOwnRules && isSearch then withoutJamo else fun _ rules => rules)
  let whole := Thunk.mk fun _ => make none
  -- So does each of its collators.
  let documents := paths.foldl (init := (∅ : Std.HashMap String (Thunk (List (String × Thunk (Except String TailoredCollator)))))) fun all path =>
    let name := nameOfPath path
    all.insert name (Thunk.mk fun _ => match d.document name with
      | none => []
      | some e => ((e.path ["collations", "collation"]).filterMap (·.attribute? "type")).eraseDups.filterMap fun type => (collationIn? e type).map fun own => (type, Thunk.mk fun _ => make (some own)))
  let keys := ((L.aliases.keys.find? fun k => k.extension == "u" && k.key == "co").map (·.names)).getD []
  let tagName (type : String) : String := (keys.lookup type).getD type
  let collator (name type : String) : Except String TailoredCollator :=
    let found := if choices.searchesByOwnRules && type == "search" then (byCommonParents.find? name type).bind fun (document, _) => if document == "root" then none else some (document, type)
      else if choices.collationsByName.contains type then none
      else (d.collation? name (some type)).map fun (document, type, _) => (document, type)
    match found with
    | some (document, type) => match (documents[document]?).bind fun all => all.get.lookup type with
      | some collator => collator.get
      | none => .error s!"no collation {type} of {document}"
    | none => whole.get
  let own := (localesOf L.grammars.core L.data L.aliases "collation/").filter fun (tag, _) => !(notInIcu ++ choices.collatorWithout).contains tag
  let more := (alsoInIcu ++ choices.collatorAlso).filterMap fun tag => (L.nameOf tag).map (tag, ·)
  let locales := (own ++ more.filter fun (tag, _) => (own.lookup tag).isNone).mergeSort fun a b => a.1 ≤ b.1
  let names := Std.HashMap.ofList locales
  let found := locales.foldl (init := (∅ : Std.HashMap String (Thunk OfLocale))) fun all (_, name) => all.insertIfNew name (Thunk.mk fun _ =>
    let types := ((d.types name).map tagName).filter fun type => type != "standard" && type != "search" && !choices.withoutCollations.contains type
    let default_ := tagName (d.defaultType name)
    { defaultType := default_, types, collators := (default_ :: "search" :: types).eraseDups.map fun type => (type, Thunk.mk fun _ => collator name type) })
  { locales
    nameOf := fun tag => names[tag]?
    find? := fun name => (found[name]?).map Thunk.get }

end Intl.Collation
