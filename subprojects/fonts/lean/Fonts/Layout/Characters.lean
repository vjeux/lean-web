import Fonts.Characters
import Fonts.Layout.Match

/-!
# A text as glyphs

The first step of `ttochap1#text-processing-with-opentype-layout`: each character has the glyph of `cmap`, and a character with a variation selector behind it that of their sequence.
-/

namespace Fonts

open Layout

/-- A text as glyphs (`ttochap1#text-processing-with-opentype-layout`): each character with its place. A character and the selector behind it
are one glyph where the font has their sequence; a selector that it does not have stands for itself.
[`features_ae#tag-aalt/17`, `script-arabic#shaping-with-otls/1`, `script-bengali#shape-glyph-sequences-gsub-processing/1`, `script-devanagari#shape-glyph-sequences-gsub-processing/1`,
`script-gujarati#shape-glyph-sequences-gsub-processing/1`, `script-gurmukhi#shape-glyph-sequences-gsub-processing/1`, `script-hangul#shaping-with-otls/1`, `script-hebrew#shaping-with-otls/1`,
`script-kannada#shape-glyph-sequences-gsub-processing/1`, `script-malayalam#shape-glyph-sequences-gsub-processing/1`, `script-oriya#shape-glyph-sequences-gsub-processing/1`,
`script-syriac#shape-glyphs-with-otls/1`, `script-tamil#shape-glyph-sequences-gsub-processing/1`, `script-telugu#shape-glyph-sequences-gsub-processing/1`,
`script-thai#shape-glyphs-with-otls/1`, `script-tibetan#reordering-characters/3`, `script-tibetan#shaping-engine/8`, `script-tibetan#shaping-with-otls/1`,
`ttochap1#characters-versus-glyphs/5`] -/
def Cmap.Mapping.glyphs (m : Cmap.Mapping) (d : Definitions) (isMark : Nat → Bool) (characters : List Nat) : Read (List Item) :=
  go characters.length 0 characters
where
  item (c place glyph : Nat) (count : Nat := 1) : Item := { glyph, char := c, origin := place, cluster := place, last := place + count - 1, class_ := d.classOf glyph (isMark c) false }
  /-- The glyph of the sequence that begins here, if the font has it. -/
  sequence? (c : Nat) (rest : List Nat) : Read (Option Nat) := match rest, m.variations? with
    | s :: _, some t => do
      match ← t.find c s with
      | some (some glyph) => return some glyph
      | some none => some <$> m.glyph c
      | none => return none
    | _, _ => return none
  go : (left place : Nat) → List Nat → Read (List Item)
    | 0, _, _ | _, _, [] => return []
    | left + 1, place, c :: rest => do
      match ← sequence? c rest with
      | some glyph => return item c place glyph 2 :: (← go left (place + 2) (rest.drop 1))
      | none => return item c place (← m.glyph c) :: (← go left (place + 1) rest)

end Fonts
