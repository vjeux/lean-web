import Intl.Syntax.Accepts
import Intl.Text

/-!
# Locale identifiers

A Unicode locale identifier taken apart into its fields, and put together again in canonical syntax (UTS #35 Part 1,
`#Unicode_locale_identifier`; Annex C, definitions 1 and 5). What a subtag can be is asked of the grammar of the text.
-/

namespace Intl.Locale

open Ecma (Name)
open Syntax (Grammar)

/-- A languageId as fields with their values, where `und` is no value (Annex C, definition 1). -/
structure LanguageId where
  language : Option String := none
  script : Option String := none
  region : Option String := none
  /-- In alphabetical order. -/
  variants : List String := []
deriving DecidableEq, Repr, Inhabited

/-- An extension: its singleton and what stands behind it. -/
inductive Extension where
  /-- `-u-`: the attributes, and each key with its value, whose subtags are joined with `-`; `""` where there is none. -/
  | unicode (attributes : List String) (fields : List (String × String))
  /-- `-t-`: the language, and each key with its value. -/
  | transformed (language : Option LanguageId) (fields : List (String × String))
  | other (singleton : String) (subtags : List String)
deriving DecidableEq, Repr

/-- A locale identifier. -/
structure Id where
  language : LanguageId
  extensions : List Extension := []
  /-- What is behind `-x-`; nothing where there is no private use. -/
  privateUse : List String := []
deriving DecidableEq, Repr, Inhabited

/-! ## Taking one apart -/

/-- Is a subtag what a production of the grammar says? -/
def isA (g : Grammar) (n : Name) (subtag : String) : Bool := g.matchesText n subtag

/-- The field that comes next, if the next subtag can be one. -/
def field (g : Grammar) (n : Name) : List String → Option String × List String
  | s :: rest => if isA g n s then (some s, rest) else (none, s :: rest)
  | [] => (none, [])

/-- The subtags of a languageId at the beginning of a list, in the case of the list, and those behind it. `none` when it does not begin with a
language, and then not with a script either. -/
def takeLanguage (g : Grammar) (subtags : List String) : Option (LanguageId × List String) :=
  let (language, rest) := field g n%"unicode_language_subtag" subtags
  let (script, rest) := field g n%"unicode_script_subtag" rest
  if language.isNone && script.isNone then none
  else
    let (region, rest) := field g n%"unicode_region_subtag" rest
    let variants := rest.takeWhile (isA g n%"unicode_variant_subtag")
    some ({ language := language.filter (· != "und"), script, region, variants := variants.mergeSort }, rest.drop variants.length)

/-- A languageId and what stands behind it at the beginning of an identifier. `root` stands there alone and says that no language is given, as `und` does. -/
def takeLanguageId (g : Grammar) : List String → Option (LanguageId × List String)
  | "root" :: rest => some ({}, rest)
  | subtags => takeLanguage g subtags

/-- A languageId and nothing else; `none` for a text that is not one, such as `i-mingo`. -/
def LanguageId.read (g : Grammar) (s : String) : Option LanguageId :=
  match takeLanguageId g (s.splitOn "-") with
  | some (id, []) => some id
  | _ => none

/-- Keys with their values: a key is followed by the subtags of its value, up to the next key. -/
def takeFields (isKey : String → Bool) : List String → List (String × String)
  | [] => []
  | s :: rest =>
    -- [RFC 6067: 2.1/9; RFC 6497: 2.1/18]
    if isKey s then
      -- [RFC 6067: 2.1/6, 10, 11; RFC 6497: 2.2/12; 2.5/10]
      let value := rest.takeWhile fun s => !isKey s
      -- [RFC 6067: 2.1/6; RFC 6497: 2.2/12; 2.5/10]
      (s, "-".intercalate value) :: takeFields isKey (rest.drop value.length)
    else takeFields isKey rest
termination_by subtags => subtags.length

/-- An extension from its singleton and the subtags behind it. [RFC 6067: 2.1/13; RFC 6497: 2.1/2, 7] -/
def Extension.read (g : Grammar) (singleton : String) (subtags : List String) : Extension :=
  -- [RFC 6067: 2.1/1, 2, 15]
  if singleton == "u" then
    -- [RFC 6067: 2.1/4, 16]
    let attributes := subtags.takeWhile (isA g n%"uattribute")
    -- [RFC 6067: 2.1/17]
    .unicode attributes (takeFields (isA g n%"ukey") (subtags.drop attributes.length))
  else if singleton == "t" then
    -- [RFC 6497: 2.1/8]
    match takeLanguage g subtags with
    -- [RFC 6497: 2.1/8, 17, 19 to 22]
    | some (language, rest) => .transformed (some language) (takeFields (isA g n%"tkey") rest)
    -- [RFC 6497: 2.2/11]
    | none => .transformed none (takeFields (isA g n%"tkey") subtags)
  else .other singleton subtags

/-- Of keys with their values the first one of each key. -/
def firstOfEach : (fuel : Nat) → List (String × String) → List (String × String)
  -- [RFC 6067: 2.1/18]
  | fuel + 1, (key, value) :: rest => (key, value) :: firstOfEach fuel (rest.filter (·.1 != key))
  | _, _ => []

/-- What an extension means. Of an attribute or a key that `-u-` has twice only the first one counts; the tag keeps both, for ECMA-402 writes them as they are. -/
def Extension.meant : Extension → Extension
  -- [RFC 6067: 2.1/18, 19]
  | .unicode attributes fields => .unicode attributes.eraseDups (firstOfEach fields.length fields)
  | extension => extension

/-- What another key has is no matter for a key. -/
theorem lookup_filter_ne {key other : String} (ne : (key == other) = false) (fields : List (String × String)) : (fields.filter (·.1 != other)).lookup key = fields.lookup key := by
  induction fields with
  | nil => rfl
  | cons own rest ih =>
    obtain ⟨k, value⟩ := own
    cases e : k == other with
    | true =>
      have : (key == k) = false := by rw [beq_iff_eq.1 e]; exact ne
      rw [List.filter_cons_of_neg (by simp [bne, e]), ih, List.lookup_cons, this]
    | false => rw [List.filter_cons_of_pos (by simp [bne, e]), List.lookup_cons, List.lookup_cons, ih]

/-- spec 017 FR10 (RFC 6067 §2.1): what a key means is its first value in the tag, whoever asks for it. -/
theorem lookup_firstOfEach (key : String) : ∀ (fuel : Nat) (fields : List (String × String)), fields.length ≤ fuel → (firstOfEach fuel fields).lookup key = fields.lookup key
  | _, [], _ => by cases ‹Nat› <;> rfl
  | 0, _ :: _, h => absurd h (by simp)
  | fuel + 1, (k, value) :: rest, h => by
    have shorter : (rest.filter (·.1 != k)).length ≤ fuel := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)
    rw [firstOfEach, List.lookup_cons, List.lookup_cons]
    cases e : key == k with
    | true => rfl
    | false => exact (lookup_firstOfEach key fuel _ shorter).trans (lookup_filter_ne e rest)

/-- The extensions and the private use in a list of subtags that begins with a singleton. -/
def takeExtensions (g : Grammar) : List String → List Extension × List String
  | [] => ([], [])
  -- [RFC 6497: 2.1/4]
  | "x" :: rest => ([], rest)
  | singleton :: rest =>
    -- [RFC 6497: 2.1/9 to 11]
    let own := rest.takeWhile fun s => s.length != 1
    let (extensions, privateUse) := takeExtensions g (rest.drop own.length)
    (.read g singleton own :: extensions, privateUse)
termination_by subtags => subtags.length

/-- A text that is a Unicode locale identifier (`unicode_locale_id`), taken apart. Its case does not matter; `none` when it does not begin with a
languageId. [RFC 6067: 2/9] -/
def Id.read (g : Grammar) (s : String) : Option Id :=
  -- [RFC 6067: 2.1/14; 2.1.1/1, 2; RFC 6497: 2.3/1]
  match takeLanguageId g ((replaceAll s.toLower "_" "-").splitOn "-") with
  | none => none
  | some (language, rest) =>
    let (extensions, privateUse) := takeExtensions g rest
    some { language, extensions, privateUse }

/-- Whether a tag has the syntax that the text keeps for older data alone (`#BCP_47_Conformance`): `_` between its subtags, `root` for no language, or a script at its beginning. ECMA-402 takes no such tag
(§6.2.1). -/
def usesOldSyntax (g : Grammar) (s : String) : Bool := s.toList.contains '_' || !isA g n%"unicode_language_subtag" ((s.splitOn "-").headD "")

/-! ## Canonical syntax (Annex C, definition 5) -/

/-- Puts keys into alphabetical order. Two values of one key keep their order: ECMA-402 lets a tag have both, and takes the first. [RFC 6067: 2.1.1/4; RFC 6497: 2.2/14] -/
def sortFields (fields : List (String × String)) : List (String × String) := fields.mergeSort fun a b => a.1 ≤ b.1

def Extension.singleton : Extension → String
  | .unicode .. => "u"
  | .transformed .. => "t"
  | .other s _ => s

/-- An extension with its parts in their order, and without a value `true` of `-u-`. [RFC 6067: 2/11] -/
def Extension.canonicalSyntax : Extension → Extension
  -- [RFC 6067: 2.1/8, 12; 2.1.1/3, 5, 6]
  | .unicode attributes fields =>
    .unicode attributes.mergeSort ((sortFields fields).map fun (key, value) => (key, if value == "true" then "" else value))
  -- [RFC 6497: 2.2/15; 2.3/2, 3]
  | .transformed language fields => .transformed language (sortFields fields)
  | .other singleton subtags => .other singleton subtags

/-- An identifier with everything in its order. Its fields have no case of their own: `Id.toString` writes them in theirs. -/
def Id.canonicalSyntax (id : Id) : Id :=
  { id with extensions := (id.extensions.map (·.canonicalSyntax)).mergeSort fun a b => a.singleton ≤ b.singleton }

/-- A script in title case. -/
def titleCase (s : String) : String := s.toLower.capitalize

/-- The subtags of a languageId, as they are written at the beginning of an identifier. -/
def LanguageId.subtags (id : LanguageId) : List String :=
  id.language.getD "und" :: (id.script.map titleCase).toList ++ (id.region.map (·.toUpper)).toList ++ id.variants

def LanguageId.toString (id : LanguageId) : String := "-".intercalate id.subtags

/-- The subtags of keys with their values. -/
def fieldSubtags (fields : List (String × String)) : List String :=
  fields.flatMap fun (key, value) => if value == "" then [key] else [key, value]

def Extension.subtags : Extension → List String
  | .unicode attributes fields => "u" :: attributes ++ fieldSubtags fields
  -- The case of a script or a region is only another one at the beginning of an identifier.
  | .transformed language fields => "t" :: (language.map fun l => l.subtags.map (·.toLower)).getD [] ++ fieldSubtags fields
  | .other singleton subtags => singleton :: subtags

def Id.toString (id : Id) : String :=
  "-".intercalate (id.language.subtags ++ id.extensions.flatMap (·.subtags) ++ if id.privateUse.isEmpty then [] else "x" :: id.privateUse)

instance : ToString LanguageId := ⟨LanguageId.toString⟩
instance : ToString Id := ⟨Id.toString⟩

end Intl.Locale
