import Intl.Data.Lookup

/-!
# Which collation a locale has

The collation that a request gets (UTS #35 Part 5, `#Collation_Type_Fallback`, and Part 1, `#Keyword_and_Default_Resolution`): the type that somebody asks for, the default one of the locale, and what
stands for a type that is not there.
-/

namespace Intl.Collation

open Data (Release Element Parents)

/-- What a lookup of a collation asks: the documents of `collation/`, and the parents of locales for them. -/
structure Source where
  document : String → Option Element
  parents : Parents
  likely : Locale.LikelySubtags
  /-- What the data calls a type, by its name for `-u-co-`: `phonebk` is `phonebook` there. -/
  dataName : String → String
  /-- The grammar of identifiers, for the tags that rules name. -/
  core : Syntax.Grammar

def Source.of (r : Release) (likely : Locale.LikelySubtags) (keys : List Locale.KeyAliases) (core : Syntax.Grammar) : Source :=
  let names := ((keys.find? fun k => k.extension == "u" && k.key == "co").map (·.names)).getD []
  { document := fun name => r.document s!"collation/{name}", parents := Data.parentsOf r "collations", likely, core
    -- The first other name is the one of the data.
    dataName := fun type => ((names.find? fun (_, to) => to == type).map (·.1)).getD type }

/-- The locales in which a collation is looked for. -/
def Source.chain (d : Source) (locale : String) : List String := Data.chain d.parents d.likely 16 locale

/-- The default type of a locale: that of the first of its parents that says one, by the name that the data have for it, and `standard`. [Collation_Type_Fallback/1/item-1/1, 2; Collation_Types/requirement-1/1 to 3] -/
def Source.defaultType (d : Source) (locale : String) : String :=
  ((d.chain locale).findSome? fun name => (d.document name).bind fun e =>
    ((e.path ["collations", "defaultCollation"]).head?).map fun own => d.dataName own.text).getD "standard"

/-- The collation of a type in a document. Chinese has two forms of each, a long one with every ideograph and a short one with those that are in use (`#Collation_Types`). Which one is taken is left to the implementation, and all three engines have the
short one. [Collation_Types/prose-4/1, 2] -/
def collationIn? (document : Element) (type : String) : Option Element :=
  let own := (document.path ["collations", "collation"]).filter fun c => c.attribute? "type" == some type
  own.find? (·.attribute? "alt" == some "short") <|> own.head?

/-- The locale that has a collation of a type, the locale itself or one of its parents, with the collation. -/
def Source.find? (d : Source) (locale type : String) : Option (String × Element) :=
  (d.chain locale).findSome? fun name => (d.document name).bind fun e => (collationIn? e type).map (name, ·)

/-- Which types are tried for a request, in this order. A type can be there twice: the second time finds nothing new. [Collation_Type_Fallback/1/item-2/2; Collation_Type_Fallback/1/item-4/1, 2; Collation_Type_Fallback/1/item-5; Collation_Type_Fallback/1/item-6] -/
def typesFor (default_ : String) (requested : Option String) : List String :=
  let type := requested.getD default_
  let search := if type.startsWith "search" && type.length > 6 then ["search"] else []
  type :: (search ++ [default_, "standard"])

/-- Is a type for users? One that begins with `private-` is only a part of others (`#Visibility`). [Collation_Types/requirement-2/1, 2; Visibility/requirement-1/2 to 4] -/
def isVisible (type : String) : Bool := !type.startsWith "private-"

/-- The collation for a locale and a type, with the locale and the type that it is of; `none` is the root collation as it is, without a tailoring. Nobody gets one that is only a part of others. [Collation_Type_Fallback/1/item-2/1; Collation_Type_Fallback/1/item-3; Collation_Type_Fallback/1/item-7; Collation_Type_Fallback/table-1; Collation_Types/requirement-2/3; Collation_Tailorings/prose-1/1] -/
def Source.collation? (d : Source) (locale : String) (requested : Option String) : Option (String × String × Element) :=
  ((typesFor (d.defaultType locale) (requested.map d.dataName)).filter isVisible).findSome? fun type => (d.find? locale type).map fun (name, e) => (name, type, e)

/-- The types that a locale has, its own and those of its parents. [Collation_Types/requirement-2/3; Visibility/requirement-1/1, 2] -/
def Source.types (d : Source) (locale : String) : List String :=
  ((d.chain locale).flatMap fun name => match d.document name with
    | some e => (e.path ["collations", "collation"]).filterMap (·.attribute? "type")
    | none => []).eraseDups.filter isVisible

/-- spec 017 FR5: a request for a type that a locale has and that is for users gets this one. -/
theorem Source.collation?_of_find? {d : Source} {locale type : String} {found : String × Element} (h : d.find? locale (d.dataName type) = some found) (visible : isVisible (d.dataName type) = true) :
    d.collation? locale (some type) = some (found.1, d.dataName type, found.2) := by
  simp [Source.collation?, typesFor, h, visible]

end Intl.Collation
