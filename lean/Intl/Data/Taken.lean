import Intl.Locale.Codes

/-!
# What ICU takes from the locale data

ECMA-402 leaves open which locales there are (§9.1). All three engines have their locale data from ICU, which makes its own files from those of Unicode's CLDR, and not from all: a list of its tools says which locales it takes, and
another one which of these have collations (`Intl.Data.Gen.Icu`, by `cldr gen`). Here is what such a list means.
-/

namespace Intl.Data

/-- The lists of a release of ICU, with the names that the locale data have. -/
structure Taken where
  /-- The version of the locale data that they are for: `48`. -/
  cldr : String
  /-- Languages, and with a script where that is not the likely one. Of each all regions are taken that the data have. What has a region here is another name of something else, `in_ID`. -/
  locales : List String
  /-- The locales with collations, each by its whole name. -/
  collations : List String
  /-- Names that stand for another one everywhere, and those that do for collations. -/
  aliases : List (String × String)
  collationAliases : List (String × String)
  /-- How it reads language tags and writes them. -/
  codes : Locale.Codes := {}
  /-- The currencies that it has as common ones in use. -/
  currencies : List String := []
deriving Repr, Inhabited

/-- Whether a document of the data is taken: that of a listed language, with its likely script or without a script, or that of a language with a listed script. None that has a variant is, as `ca_ES_VALENCIA`. -/
def Taken.hasDocument (taken : Taken) (likely : Locale.LikelySubtags) (id : Locale.LanguageId) : Bool :=
  let language := id.language.getD "und"
  id.variants.isEmpty && match id.script with
    | none => taken.locales.contains language
    | some script => taken.locales.contains (language ++ "_" ++ Locale.titleCase script) ||
      taken.locales.contains language && (Locale.addLikely likely { language := id.language }).any fun full => full.script == some script

end Intl.Data
