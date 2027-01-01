import Intl.Locale.Canonical

/-!
# Language tags as ICU reads and writes them

Two engines have the canonical form of a tag from ICU. That library reads a tag into an identifier of its own, and writes a tag from one again, and replaces some old codes at either step, by tables in its sources (`Codes`):
some of a registry of 2018, and some of its own. UTS #35 has another list of aliases (Part 1, Annex C), by which V8 goes in between, and JavaScriptCore not at all. So this is what is done in place of `canonical` for these two
(`old-codes-of-icu`).

An identifier in ICU's form is an `Id` here, and is written as a tag that need not be canonical: its language and region can be old ones, and `posix` is a variant there.
-/

namespace Intl.Locale

open Syntax (Grammar)

/-- The tables of a release of ICU, all in lower case. -/
structure Codes where
  /-- What a tag can begin with, and what it is read as then, in the order in which they are tried. -/
  beginnings : List (String × String) := []
  /-- Codes of three letters for which there is one of two. -/
  languages : List (String × String) := []
  /-- Identifiers that are another one as a whole, when nothing but extensions stands behind them. -/
  wholes : List (String × String) := []
  /-- What is written for a language or a region. -/
  writtenLanguages : List (String × String) := []
  writtenRegions : List (String × String) := []
  /-- What takes the place of a language or a region before likely subtags are added. -/
  likelyLanguages : List (String × String) := []
  likelyRegions : List (String × String) := []
  /-- The regions whose name one has that has none of its own. -/
  namedRegions : List (String × String) := []
deriving Repr, Inhabited, DecidableEq

/-- How one of the two engines goes from a tag to an identifier, and back. -/
structure Tags where
  codes : Codes
  aliases : Aliases
  /-- Whether it goes by the aliases of UTS #35, too. -/
  hasAliases : Bool
  /-- The values of `tz` that it keeps, although the locale data have another one for them. -/
  keptZones : List String := []
  /-- Where a tag of two small letters stays as it is in a list of locales, as `fil` does too, the ones that do not. -/
  notKept? : Option (List String) := none

/-! ## Reading -/

/-- A tag with another beginning, if one of the table is its own: the subtags of it, and not only its letters. -/
def Codes.withoutOldBeginning (codes : Codes) (subtags : List String) : List String :=
  (codes.beginnings.findSome? fun (old, new) =>
    if (old.splitOn "-").isPrefixOf subtags then some (new.splitOn "-" ++ subtags.drop (old.splitOn "-").length) else none).getD subtags

/-- What `posix` is in ICU: a variant, which the key `va` stands for when an identifier has no other variant. -/
def withPosix (id : Id) : Id :=
  let isPosix (field : String × String) : Bool := field == ("va", "posix")
  let has := id.extensions.any fun e => match e with
    | .unicode _ fields => fields.any isPosix
    | _ => false
  if !has || !id.language.variants.isEmpty then id
  else
    let extensions := id.extensions.filterMap fun e => match e with
      | .unicode attributes fields =>
        let fields := fields.filter (!isPosix ·)
        if attributes.isEmpty && fields.isEmpty then none else some (.unicode attributes fields)
      | e => some e
    { id with language := { id.language with variants := ["posix"] }, extensions }

/-- The values of the keys of `-u-` in their canonical form, with two things that ICU does otherwise: some zones stay, and `yes` is `true` for every key. Without the aliases of UTS #35 a subdivision stays as it is, and so does everything
in `-t-`. -/
def Tags.extension (t : Tags) (fuel : Nat) (e : Extension) : Option Extension :=
  let isYes (value : String) : String := if value == "yes" then "true" else value
  let value (key value : String) : String :=
    if key == "tz" && t.keptZones.contains value || !t.hasAliases && subdivisionKeys.contains key then value else isYes (canonicalValue t.aliases "u" key value)
  match e, t.hasAliases with
  | .unicode attributes fields, true => match canonicalExtension t.aliases fuel e with
    | some (.unicode _ canonical) => some (.unicode attributes ((fields.zip canonical).map fun ((key, own), (_, other)) => (key, if subdivisionKeys.contains key then other else value key own)))
    | _ => none
  | .unicode attributes fields, false => some (.unicode attributes (fields.map fun (key, own) => (key, value key own)))
  | e, true => canonicalExtension t.aliases fuel e
  | e, false => some e

/-- The identifier of what a tag was taken apart into, by the tables and, for V8, by the aliases of UTS #35. A code of three letters becomes the one of two that there is for it. -/
def Tags.identifierOf (t : Tags) (g : Grammar) (fuel : Nat) (id : Id) : Option Id := do
  let id := withPosix { id with language := { id.language with language := id.language.language.map fun l => (t.codes.languages.lookup l).getD l } }
  let language ← match t.hasAliases with
    | true => canonicalLanguage t.aliases fuel id.language
    | false => some (((t.codes.wholes.lookup id.language.toString.toLower).bind (LanguageId.read g)).getD id.language)
  return { id with language, extensions := ← id.extensions.mapM (t.extension fuel) }

/-- The identifier that is made of a tag. -/
def Tags.read (t : Tags) (g : Grammar) (fuel : Nat) (tag : String) : Option Id :=
  (Id.read g ("-".intercalate (t.codes.withoutOldBeginning (tag.toLower.splitOn "-")))).bind (t.identifierOf g fuel)

/-! ## Writing -/

/-- An extension with its parts in their order; those of `-t-` stay as they are where the aliases of UTS #35 don't count, and two values of one key have an order where they do. -/
def Tags.inOrder (t : Tags) : Extension → Extension
  | .transformed language fields => .transformed language (if t.hasAliases then fields.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2 else fields)
  | e => e.canonicalSyntax

/-- An identifier with its parts in their order. -/
def Tags.ordered (t : Tags) (id : Id) : Id := { id with extensions := (id.extensions.map t.inOrder).mergeSort fun a b => a.singleton ≤ b.singleton }

/-- The tag that is written for an identifier: without the old codes of ICU's table, and with `posix` as a key where it is the only variant. -/
def Tags.written (t : Tags) (id : Id) : Id :=
  let isPosix := id.language.variants == ["posix"]
  let language : LanguageId := { id.language with
    language := id.language.language.map fun l => (t.codes.writtenLanguages.lookup l).getD l
    region := id.language.region.map fun r => (t.codes.writtenRegions.lookup r.toLower).getD r
    variants := if isPosix then [] else id.language.variants }
  let isUnicode : Extension → Bool
    | .unicode .. => true
    | _ => false
  let extensions : List Extension := match isPosix, id.extensions.any isUnicode with
    | false, _ => id.extensions
    | true, false => Extension.unicode [] [("va", "posix")] :: id.extensions
    | true, true => id.extensions.map fun e => match e with
      | .unicode attributes fields => .unicode attributes (if (fields.lookup "va").isSome then fields else ("va", "posix") :: fields)
      | e => e
  t.ordered { id with language, extensions }

/-- Whether a list of locales has a tag as it is, without asking ICU. -/
def Tags.keeps (t : Tags) (tag : String) : Bool := match t.notKept? with
  | none => false
  | some others => tag.length == 2 && tag.toList.all (·.isLower) && !others.contains tag || tag == "fil"

/-- The canonical form of a tag in a list of locales. -/
def Tags.canonical (t : Tags) (g : Grammar) (fuel : Nat) (tag : String) : Option Id := if t.keeps tag then Id.read g tag else (t.read g fuel tag).map t.written

/-! ## Likely subtags -/

/-- The likely subtags as ICU has them: an old code stands for the one in its place before any are added. Where nobody replaces it first, its table has what that one has for an old language, too, so that `cmn` suffices for `cmn-CN`; and for an
old region, but only where no language is given: `und-SU` is Russian, and `zh-UK` has not the script of `zh-GB`. -/
def Codes.likely (codes : Codes) (likely : LikelySubtags) : LikelySubtags :=
  let language (l : String) : String := (codes.likelyLanguages.lookup l).getD l
  let region (r : String) : String := (codes.likelyRegions.lookup r.toLower).getD r
  let ofOther (s : String) : Option LanguageId := match s.splitOn "-" with
    | "und" :: rest => likely.find ("-".intercalate ("und" :: rest.map region))
    | own :: rest => likely.find ("-".intercalate (language own :: rest))
    | [] => none
  { find := fun s => likely.find s <|> ofOther s
    current := fun id => { id with
      language := id.language.map fun l => language ((codes.languages.lookup l).getD l)
      region := id.region.map region } }

end Intl.Locale
