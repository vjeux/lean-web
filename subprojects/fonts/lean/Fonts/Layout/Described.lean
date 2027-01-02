import Fonts.Gen.Common
import Fonts.Layout.Shape

/-!
# What a font says of its features

The parameters of a feature (`chapter2#feature-table/12`): for which sizes a font is made (`features_pt#tag-size`), and what the stylistic sets and the variants of characters are called, which are for the menus of a program
(`features_pt#tag-ss01---ss20`, `features_ae#tag-cv01--cv99`). A name is its number in the table `name`.
-/

namespace Fonts.Layout

open Common

/-- What one feature says of itself.
[`features_ae#tag-cv01--cv99/25,27,29,32`] -/
inductive Described where
  | size (range : SizeRange)
  /-- A stylistic set and its name. -/
  | set (name : Nat)
  /-- A variant of characters: its name, that of its explanation, that of a text that shows it, those of its forms, and the characters that it is about. Numbers are 0 where nothing is said. -/
  | character (name explanation sample : Nat) (forms : List Nat) (characters : List Nat)
deriving Repr, DecidableEq, Inhabited

/-- The parameters of the feature with a tag, at their place in the font. Those of a version that is not known, and of a size that makes no sense, say nothing.
[`chapter2#feature-table/5,7-10`, `features_ae#tag-cv01--cv99/22,26,28,31,33,34,37,54`, `features_pt#tag-size/38`] -/
def Described.read (tag : String) (b : Bytes) : Read (Option Described) := do
  if tag = "size" then
    let s ← SizeParams.read b
    return (SizeRange.of s.designSize s.subfamilyIdentifier s.subfamilyNameID s.rangeStart s.rangeEnd).map .size
  else if tag.startsWith "ss" && ofRow tag then
    let s ← StylisticSetParams.read b
    return if s.version = 0 then some (.set s.uiLabelNameID) else none
  else if ofCharacters tag then
    let c ← CharacterVariantParams.read b
    return some (.character c.featUiLabelNameId c.featUiTooltipTextNameId c.sampleTextNameId
      (if c.numNamedParameters = 0 then [] else List.range' c.firstParamUiLabelNameId c.numNamedParameters) (← c.character.toArray).toList)
  else return none
where
  ofRow (tag : String) : Bool := (registered? tag).any (·.tags.length = 2)

/-- What a table says of the features of a text, each once: those of its script and its language.
[`features_ae#tag-cv01--cv99/53`, `features_pt#tag-ss01---ss20/25`] -/
def Choices.described (c : Choices) (l : Language) : Read (List (String × Described)) := do
  let all ← l.features.filterMapM fun k => do
    let some (tag, feature) ← c.feature? [] k | return none
    return (← feature.featureParamsOffset.read? (Described.read tag.toString)).join.map (tag.toString, ·)
  return all.foldl (fun out x => if out.any (·.1 = x.1) then out else out ++ [x]) []

/-! ## Lines and carets -/

/-- What a font says of the lines of a script: its baselines, those that OpenType knows (`baselinetags#`), and how far its glyphs reach from the lowest to the highest place (`base#baseline-data`,
`base#minmax-extents`), at an instance. -/
structure ScriptLines where
  baselines : Base.Baselines := {}
  extent : Base.Extent := {}
deriving Inhabited

/-- Whether a baseline is one of the registry. -/
def isKnownBaseline (tag : Tag) : Bool := Registry.baselines.any (Tag.of · = tag)

/-- `scripts` and `languages` are the tags that the font is asked for, and `features` those whose glyphs count, too. -/
def _root_.Fonts.Font.linesOf (f : Font) (instance_ : Coordinates) (isVertical : Bool) (scripts languages features : List Tag) : Read ScriptLines := do
  let some (axis, variations?) ← f.baseAxis? isVertical | return {}
  let s : Setting := { definitions := { variations? }, instance_, unitsPerEm := (← f.head).unitsPerEm }
  let own ← axis.baselines s isVertical scripts
  return { baselines := { own with places := own.places.filter fun (tag, _) => isKnownBaseline tag }, extent := ← axis.extent s isVertical scripts languages features }

/-- The places inside of a ligature where a caret can stand (`gdef#ligature-caret-list-table`), at an instance. A font that says none leaves it to a program to part the width evenly. -/
def _root_.Fonts.Font.caretsOf (f : Font) (instance_ : Coordinates) (isVertical : Bool) (glyph : Nat) : Read (List Rat) := do
  let some (_, h) ← f.known? (.of "GDEF") Gdef.Header.read | return []
  let some list ← h.ligCaretListOffset.get? | return []
  let d ← definitionsOf f
  carets { definitions := d, direction := if isVertical then .topToBottom else .leftToRight, instance_, unitsPerEm := (← f.head).unitsPerEm } list glyph

/-! ## Scripts -/

/-- The name of a script by OpenType's list of tags (`ttoreg#`), for a menu that shows which ones a font has. -/
def scriptName? (tag : Tag) : Option String := (Registry.scripts.find? fun (own, _, _) => Tag.of own = tag).map (·.2.1)

end Fonts.Layout
