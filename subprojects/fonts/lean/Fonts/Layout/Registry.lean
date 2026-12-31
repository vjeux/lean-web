import Fonts.Shape

/-!
# What the registries of OpenType's tags and the pages about scripts list

The types of the rows that `Fonts.Gen.Registry` and `Fonts.Gen.Scripts` have: the registered features, and for each script the features in
their order, the classes of its characters, where these are put, and its languages.
-/

namespace Fonts

/-- When a feature is on, as its page suggests it to applications. -/
inductive Activation where
  /-- Wherever the text needs it, and not for the user to say. -/
  | always
  /-- Unless the user turns it off. -/
  | on
  /-- Only when the user turns it on. -/
  | off
  /-- As the application likes: the page suggests none of these. -/
  | free
deriving DecidableEq, Repr, Inhabited

/-- A registered feature. -/
structure RegisteredFeature where
  /-- Its tag, or the first and the last one of a row. -/
  tags : List String
  name : String
  activation : Activation := .free
  /-- The types of the lookups that it is made with, in each of the two tables. -/
  gsub : List Nat := []
  gpos : List Nat := []
  /-- The features that are turned off for a text for which it is on. `*` stands for all others, and `GSUB` for all others of that table. -/
  excludes : List String := []
  /-- Those that `*` doesn't stand for. -/
  exceptions : List String := []
deriving Repr, Inhabited

/-- Whether a script needs a feature. -/
inductive Need where
  /-- It is always applied. -/
  | required
  /-- It is applied unless somebody turns it off. -/
  | on
  /-- It is applied only when somebody turns it on. -/
  | off
  /-- The page has no mark for it: an application can leave it out. -/
  | optional
deriving DecidableEq, Repr, Inhabited

/-- A feature of a script, in the order in which they are applied. -/
structure ScriptFeature where
  tag : String
  isPositioning : Bool
  need : Need
deriving DecidableEq, Repr, Inhabited

/-- Characters as the first and the last code point of each range. -/
abbrev CodeRanges := List (Nat × Nat)

def CodeRanges.has (r : CodeRanges) (c : Nat) : Bool := r.any fun (first, last) => first ≤ c ∧ c ≤ last

/-- Classes of characters by their names on the page of a script. -/
abbrev NamedClasses := List (String × CodeRanges)

/-- The names of the classes that have a character. Some pages have one in two classes. -/
def NamedClasses.of (classes : NamedClasses) (c : Nat) : List String := (classes.filter (·.2.has c)).map (·.1)

/-- Where a mark is put in a syllable of an Indic script, from the first place to the last one, as the pages name them
(`script-bengali#character-reordering-classes-for-bengali` and the same of the other scripts). -/
inductive SyllablePlace where
  | BeforeHalf | BeforeMain | AfterMain | BeforeSubscript | AfterSubscript | BeforePostscript | AfterPostscript
deriving DecidableEq, Repr, Inhabited, Ord

/-- Some characters of a script and where they are put. The row for reph names the letter that becomes one. -/
structure Reordered where
  place : SyllablePlace
  characters : CodeRanges
  isReph : Bool := false
deriving Repr, Inhabited

/-- What a class of characters follows from (`script-use#character-classification`): every list that is not empty has the value that the
character has for that property, by the names of Unicode. -/
structure Condition where
  syllabic : List String := []
  positional : List String := []
  category : List String := []
  notCategory : List String := []
  joining : List String := []
  characters : CodeRanges := []
  except_ : CodeRanges := []
deriving Repr, Inhabited

end Fonts
