import Intl.Data.Element
import Intl.Locale.Canonical

/-!
# What a release says of locale identifiers

The aliases and the likely subtags of a release of Unicode's locale data, for `Intl.Locale.canonical` and `addLikely`.
-/

namespace Intl.Locale

open Intl.Data
open Syntax (Grammar)

/-- The data writes `_` where identifiers have `-`, and cases do not matter: every subtag is in small letters here. -/
def normal (s : String) : String := replaceAll s.toLower "_" "-"

/-- The parts of a text between white space of XML: spaces, tabs and line ends. -/
def words (s : String) : List String := (s.splitToList fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r').filter (· != "")

/-- An identifier of the locale data with the variant `posix` as one with the key `va` (`#Legacy_Variants`). The other old variants are among the aliases of the data. -/
def withoutPosix (id : Id) : Id :=
  if !id.language.variants.contains "posix" then id
  else
    let language := { id.language with variants := id.language.variants.filter (· != "posix") }
    let add (fields : List (String × String)) : List (String × String) :=
      if (fields.lookup "va").isSome then fields else sortFields (("va", "posix") :: fields)
    if id.extensions.any (·.singleton == "u") then
      { id with language, extensions := id.extensions.map fun
          | .unicode attributes fields => .unicode attributes (add fields)
          | other => other }
    else { id with language, extensions := .unicode [] (add []) :: id.extensions }

/-- spec 017 FR7: no identifier has the old variant when it has been converted. -/
theorem withoutPosix_has_none (id : Id) : "posix" ∉ (withoutPosix id).language.variants := by
  unfold withoutPosix
  split
  · rename_i h; simpa using h
  · split <;> simp

/-- The outermost element of a document, or an empty one where the release has none of that name. -/
def _root_.Intl.Data.Release.root (r : Release) (path : String) : Element := (r.document path).getD (.mk "" [] [] "" [])

/-- Likely subtags, from `likelySubtags.xml`. -/
def likelySubtags (g : Grammar) (r : Release) : LikelySubtags :=
  let all := ((r.root "supplemental/likelySubtags").path ["likelySubtags", "likelySubtag"]).foldl (init := (∅ : Std.HashMap String LanguageId))
    fun all e => match (e.attribute? "to").bind fun s => LanguageId.read g (normal s) with
      | some to => all.insert (normal ((e.attribute? "from").getD "")) to
      | none => all
  { find := fun s => all[normal s]? }

/-- The rules of one kind of alias in `supplementalMetadata.xml` (Annex C, definition 2 and Preprocessing, steps 1 to 4). What stands
for a script, a region or a variant is a languageId behind `und-`. A type that is no languageId gives no rule. -/
def rulesOf (g : Grammar) (alias_ : Element) (element before : String) : List Rule :=
  (alias_.all element).filterMap fun e => do
    let type ← LanguageId.read g (before ++ normal (← e.attribute? "type"))
    let replacements := (words (← e.attribute? "replacement")).filterMap fun s => LanguageId.read g (before ++ normal s)
    some { type, replacement := ← replacements.head?, regions := if before == "" then [] else replacements.filterMap (·.region) }

/-- What the values of a key are called otherwise, from the files of `bcp47/`. -/
def keyAliases (key : Element) : KeyAliases :=
  let types := key.all "type"
  let name (e : Element) := (e.attribute? "name").getD ""
  let preferred := types.filterMap fun e => (e.attribute? "preferred").map fun p => (name e, p)
  -- [RFC 6497: 2.9/8]
  { extension := (key.attribute? "extension").getD "u"
    -- [RFC 6497: 2.9/8, 9]
    key := name key
    dataName := key.attribute? "alias"
    preferred
    -- [RFC 6497: 2.9/9 to 11]
    names := types.flatMap fun e =>
      -- Another name of a value that was given up is one of what is preferred to it, and a name that is a value stands for itself.
      let to := (preferred.lookup (name e)).getD (name e)
      -- [RFC 6497: 2.9/11]
      ((words ((e.attribute? "alias").getD "")).filter fun s => !types.any fun t => name t == s).map fun s => (normal s, to) }

/-- Everything that a release says about aliases. -/
def aliases (g : Grammar) (r : Release) : Aliases :=
  let alias_ := (((r.root "supplemental/supplementalMetadata").path ["metadata", "alias"]).head?).getD (.mk "" [] [] "" [])
  let replaced (element : String) (to : String → String) : Std.HashMap String String :=
    (alias_.all element).foldl (init := (∅ : Std.HashMap String String)) fun all e => match e.attribute? "type", (e.attribute? "replacement").bind fun s => (words s).head? with
      | some type, some other => all.insert (to type) (to other)
      | _, _ => all
  let (subdivisions, regions) := (replaced "subdivisionAlias" normal, replaced "territoryAlias" id)
  { rules := sortRules (rulesOf g alias_ "languageAlias" "" ++ rulesOf g alias_ "scriptAlias" "und-" ++
      rulesOf g alias_ "territoryAlias" "und-" ++ rulesOf g alias_ "variantAlias" "und-")
    keys := (r.paths.filter (·.startsWith "bcp47/")).flatMap fun path => ((r.root path).path ["keyword", "key"]).map keyAliases
    subdivisions := fun s => subdivisions[s]?
    region? := fun s => regions[s]?
    likely := likelySubtags g r }

/-- How many rules one identifier can meet: far more than any does. -/
def fuel : Nat := 64

end Intl.Locale
