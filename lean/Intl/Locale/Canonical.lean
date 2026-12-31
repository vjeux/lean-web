import Intl.Locale.Likely

/-!
# Canonical locale identifiers

UTS #35 Part 1, Annex C (`#LocaleId_Canonicalization`): the alias rules of the supplemental metadata, how they are ordered, and
how they and the aliases of keys and values change an identifier until no rule matches.
-/

namespace Intl.Locale

/-- A rule for languageIds: what it matches, and what it puts there (definitions 2 and 4). -/
structure Rule where
  type : LanguageId
  replacement : LanguageId
  /-- All regions that a region was replaced by, where they are several. -/
  regions : List String := []
deriving DecidableEq, Repr

/-- A key of `-u-` or `-t-`, with what its values are called otherwise. -/
structure KeyAliases where
  /-- `u` or `t`. -/
  extension : String
  key : String
  /-- What the data of names and of collations calls the key: `ca` is `calendar` there. -/
  dataName : Option String := none
  /-- The values that have been given up for others. -/
  preferred : List (String × String)
  /-- What is no value itself, and the value that it is another name of. -/
  names : List (String × String)
deriving DecidableEq, Repr

/-- Everything that a release says about aliases. -/
structure Aliases where
  /-- In the order in which they are tried. -/
  rules : List Rule
  keys : List KeyAliases
  /-- What each subdivision is replaced by: another one, or a region of two letters. -/
  subdivisions : String → Option String
  /-- The region that has taken the place of one that is not in use any more; where several have, the largest of them, which is the first. Both are in capitals. -/
  region? : String → Option String := fun _ => none
  likely : LikelySubtags

/-! ## The order of the rules (Preprocessing, step 5) -/

/-- The values of each field, in the order language, script, region, variants. -/
def LanguageId.fields (id : LanguageId) : List (List String) := [id.language.toList, id.script.toList, id.region.toList, id.variants]

/-- How many values it has in all. -/
def LanguageId.count (id : LanguageId) : Nat := (id.fields.map (·.length)).sum

/-- The first of two lists of texts by code points; the shorter one where one begins with the other. -/
def compareAll : List String → List String → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => match compare a b with
    | .eq => compareAll as bs
    | o => o

/-- Which of two rules is tried first: the one with more values; then the one that has a value for the first field that only one of them has; then
by the values themselves. -/
def compareRules (a b : LanguageId) : Ordering :=
  let presence : List (List String × List String) → Ordering := fun fields =>
    fields.foldl (fun o (x, y) => o.then (compare x.isEmpty y.isEmpty)) .eq
  let fields := a.fields.zip b.fields
  (compare b.count a.count).then <| (presence fields).then <| fields.foldl (fun o (x, y) => o.then (compareAll x y)) .eq

def sortRules (rules : List Rule) : List Rule := rules.mergeSort fun a b => (compareRules a.type b.type).isLE

/-! ## Matching and replacing (definitions 3 and 4) -/

/-- Does a field of an identifier have all that a rule asks for? -/
def includesOne (source type : Option String) : Bool := type.isNone || source == type

/-- A rule matches when each field of the source has all values of its type. -/
def Rule.matches (r : Rule) (source : LanguageId) : Bool :=
  includesOne source.language r.type.language && includesOne source.script r.type.script &&
    includesOne source.region r.type.region && r.type.variants.all source.variants.contains

/-- A field with one value after a rule. -/
def replaceOne (source type replacement : Option String) : Option String :=
  match type with
  | some _ => replacement
  | none => source <|> replacement

/-- The variants after a rule. -/
def replaceVariants (source type replacement : List String) : List String :=
  if !type.isEmpty then ((source.filter fun v => !type.contains v) ++ replacement).mergeSort.eraseDups
  else if source.isEmpty then replacement
  else source

/-- The region that a rule with several puts there (`#Territory_Exception`): the most likely one of the language, with its script if it has one, when it
is among them, and else the first. -/
def chooseRegion (likely : LikelySubtags) (source : LanguageId) (regions : List String) : Option String :=
  let own := (addLikely likely { language := source.language, script := source.script }).bind (·.region)
  match own with
  | some region => if regions.contains region then some region else regions.head?
  | none => regions.head?

/-- An identifier after a rule that matches it. -/
def Rule.apply (r : Rule) (likely : LikelySubtags) (source : LanguageId) : LanguageId :=
  let region := if r.regions.length > 1 then chooseRegion likely source r.regions else r.replacement.region
  { language := replaceOne source.language r.type.language r.replacement.language,
    script := replaceOne source.script r.type.script r.replacement.script,
    region := replaceOne source.region r.type.region region,
    variants := replaceVariants source.variants r.type.variants r.replacement.variants }

/-- Processing LanguageIds, steps 3 to 5: the first rule that matches, until none does. `none` when that takes more than `fuel` rules. -/
def canonicalLanguage (d : Aliases) : (fuel : Nat) → LanguageId → Option LanguageId
  | 0, _ => none
  | fuel + 1, source => match d.rules.find? (·.matches source) with
    | none => some source
    | some rule => canonicalLanguage d fuel (rule.apply d.likely source)

/-! ## Extensions (Processing LocaleIds) -/

/-- A value of a key in its canonical form: a value that was given up is what is preferred to it, and another name is the value that it names. -/
def canonicalValue (d : Aliases) (extension key value : String) : String :=
  match d.keys.find? fun k => k.extension == extension && k.key == key with
  | none => value
  | some k => match k.preferred.lookup value with
    | some preferred => preferred
    | none => (k.names.lookup value).getD value

/-- A subdivision in its canonical form. A region of two letters gets `zzzz` behind it, for the result to be a subdivision too. -/
def canonicalSubdivision (d : Aliases) (value : String) : String :=
  match d.subdivisions value with
  | none => value
  | some other => if other.length == 2 then other ++ "zzzz" else other

/-- The keys whose values are subdivisions. -/
def subdivisionKeys : List String := ["rg", "sd"]

def canonicalExtension (d : Aliases) (fuel : Nat) : Extension → Option Extension
  | .unicode attributes fields => some <| .unicode attributes <| fields.map fun (key, value) =>
    let value := canonicalValue d "u" key value
    (key, if subdivisionKeys.contains key then canonicalSubdivision d value else value)
  | .transformed language fields =>
    let fields := fields.map fun (key, value) => (key, canonicalValue d "t" key value)
    match language with
    | none => some (.transformed none fields)
    | some language => (canonicalLanguage d fuel language).map fun language => .transformed (some language) fields
  | .other singleton subtags => some (.other singleton subtags)

/-- A locale identifier in canonical form: canonical syntax, and no alias in it. Annex C puts it into canonical syntax first; a value `true` that another
name stood for (`-u-kb-yes`) goes only when it is done again. `none` when the rules do not come to an end within `fuel`. -/
def canonical (d : Aliases) (fuel : Nat) (id : Id) : Option Id :=
  let id := id.canonicalSyntax
  match canonicalLanguage d fuel id.language, id.extensions.mapM (canonicalExtension d fuel) with
  | some language, some extensions => some ({ id with language, extensions } : Id).canonicalSyntax
  | _, _ => none

end Intl.Locale
