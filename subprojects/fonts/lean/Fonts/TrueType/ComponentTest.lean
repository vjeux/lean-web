import Fonts.TrueType.Test

/-!
# How the parts of a glyph are placed

Small fonts with composite glyphs: scales, offsets, and points that come together.
-/

namespace Fonts.TrueType.Test

open Fonts.FileTest Fonts.VariationsTest

def scaledOffset := 0x0800
def unscaledOffset := 0x1000

/-- spec 064 FR2: the three forms of scale: one number, one for each axis, and four. -/
theorem scales_of_components :
    points (made [(offsets, 0, [3, 4])]) = some [(3, 4), (13, 4), (3, 24)] ∧
    points (made [(offsets + oneScale, 0, [3, 4, 0x2000])]) = some [(3, 4), (8, 4), (3, 14)] ∧
    points (made [(offsets + twoScales, 0, [3, 4, 0x2000, -0x4000])]) = some [(3, 4), (8, 4), (3, -16)] ∧
    -- a quarter turn
    points (made [(offsets + fourScales, 0, [3, 4, 0, 0x4000, -0x4000, 0])]) = some [(3, 4), (3, 14), (-17, 4)] := by
  decide +kernel

/-- spec 064 FR2: offsets are scaled with the component or not. Both flags at once are invalid, and mean what neither does. -/
theorem offsets_of_components :
    points (made [(offsets + oneScale + scaledOffset, 0, [3, 4, 0x2000])]) = some [(3/2, 2), (13/2, 2), (3/2, 12)] ∧
    points (made [(offsets + oneScale + unscaledOffset, 0, [3, 4, 0x2000])]) = some [(3, 4), (8, 4), (3, 14)] ∧
    points (made [(offsets + oneScale + scaledOffset + unscaledOffset, 0, [3, 4, 0x2000])]) =
      some [(3, 4), (8, 4), (3, 14)] := by
  decide +kernel

/-- spec 064 FR2: what FreeType and skrifa make of an offset that is scaled: whole units, a half away from 0, and with a matrix that turns they scale it by how long its rows are, which skrifa only guesses.
FreeType scales it with both flags too. -/
theorem offsets_of_engines :
    let at_ (rounding : Rounding) (flags : Nat) (all : List Int) := (points (made [(offsets + flags, 0, all)] 1 { rounding })).bind (·.head?)
    at_ .freeType (oneScale + scaledOffset) [3, -5, 0x2000] = some (2, -3) ∧ at_ .skrifa (oneScale + scaledOffset) [3, -5, 0x2000] = some (2, -3) ∧
    at_ .freeType (oneScale + scaledOffset + unscaledOffset) [3, 4, 0x2000] = some (2, 2) ∧ at_ .skrifa (oneScale + scaledOffset + unscaledOffset) [3, 4, 0x2000] = some (3, 4) ∧
    at_ .freeType (oneScale + unscaledOffset) [3, 4, 0x2000] = some (3, 4) ∧ at_ .freeType scaledOffset [3, 4] = some (3, 4) ∧
    at_ .freeType (twoScales + scaledOffset) [10, 10, 0x2000, -0x4000] = some (5, 10) ∧ at_ .freeType (oneScale + scaledOffset) [32000, 0, 0x7FFF] = some (63998, 0) ∧
    at_ .freeType (fourScales + scaledOffset) [100, 200, 0x2666, 0x3333, -0x3333, 0x2666] = some (100, 200) ∧
    at_ .skrifa (fourScales + scaledOffset) [100, 200, 0x2666, 0x3333, -0x3333, 0x2666] = some (102, 205) := by
  decide +kernel

/-- spec 064 FR2: a component can be placed by two points that come to lie on each other: one of the glyph so far and one of its
own. The four phantom points have the numbers after the others in both. -/
theorem components_by_points :
    -- the point 0 of the second triangle comes to the point 2 of the first one
    points (made [(offsets, 0, [0, 0]), (0, 0, [2, 0])]) = some [(0, 0), (10, 0), (0, 20), (0, 20), (10, 20), (0, 40)] ∧
    -- the point 1 of the component comes to where the next glyph starts, at 101
    points (made [(offsets, 0, [0, 0]), (0, 0, [4, 1])]) = some [(0, 0), (10, 0), (0, 20), (91, 0), (101, 0), (91, 20)] ∧
    -- where the component's next glyph would start, at 100, comes to the point 1
    points (made [(offsets, 0, [0, 0]), (0, 0, [1, 4])]) = some [(0, 0), (10, 0), (0, 20), (-90, 0), (-80, 0), (-90, 20)] ∧
    fault (made [(offsets, 0, [0, 0]), (0, 0, [7, 0])]) = some (.broken "a component is placed by a point that is not there") := by
  decide +kernel

/-- spec 064 FR2: a composite glyph has instructions when its last component says so, whatever the others say. -/
theorem instructions_of_composites :
    let read (first last : Nat) (after : List UInt8) := do
      let glyph := words [-1, 0, 0, 10, 20, 0x0022 + first, 0, 0, 0x0002 + last, 0, 0] ++ after
      let some g ← readGlyph (window glyph) | throw "no glyph"
      let .composite g := g.shape | throw "no composite glyph"
      return (g.components.size, g.instructions.toByteArray.data.toList)
    (read 0 0x0100 [0, 2, 7, 8]).toOption = some (2, [7, 8]) ∧ (read 0x0100 0 [0, 2, 7, 8]).toOption = some (2, []) ∧
    fault (read 0 0x0100 [0, 2, 7]) = some (.broken "a part reaches beyond the end") := by
  decide +kernel

end Fonts.TrueType.Test
