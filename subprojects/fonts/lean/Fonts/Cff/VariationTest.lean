import Fonts.Cff.Test

/-!
# `CFF2` at an instance
-/

namespace Fonts.Cff.Test

open Fonts.FileTest

/-- spec 064 FR2, FR3, FR24: `blend` adds the deltas of a region by its scalar. The default instance has none of them, with a
coordinate of 0 and without coordinates, also where a region has its peak at the default and is everywhere. -/
theorem blended_outlines :
    points (cff2 [[], longer]) = some [(10, 20), (110, 20), (110, 70)] ∧
    points (cff2 [[], longer]) #[0] = some [(10, 20), (110, 20), (110, 70)] ∧
    points (cff2 [[], longer]) #[0x2000] = some [(10, 20), (130, 20), (130, 70)] ∧
    points (cff2 [[], longer]) #[0x4000] = some [(10, 20), (150, 20), (150, 70)] ∧
    points (cff2 [[], longer] (peak := 0)) = some [(10, 20), (110, 20), (110, 70)] ∧
    points (cff2 [[], longer] (peak := 0)) #[0] = some [(10, 20), (110, 20), (110, 70)] ∧
    points (cff2 [[], longer] (peak := 0)) #[1] = some [(10, 20), (150, 20), (150, 70)] := by
  decide +kernel

/-- spec 064 FR2, FR3: the glyph of the standard's example of a table `CFF2` (`cff2#example-cff2-table`), a rectangle, whose axis goes from the default to -1.
One region has its peak halfway and the other one at the end, so between them both count. -/
theorem rectangle_of_the_standard :
    let blended (value first second : Int) := number value ++ number first ++ number second ++ [n 1, 16]
    let glyph := blended 50 50 100 ++ [n 0, 21] ++ blended 500 (-100) (-200) ++ [6] ++ number 500 ++ [7] ++
      blended (-500) 100 200 ++ [6]
    let font := cff2 [[], glyph] (regions := [[-0x4000, -0x2000, 0], [-0x4000, -0x4000, -0x2000]])
    let get (coordinate : Int) := points font #[coordinate]
    let rectangle (left right : Rat) : Option (List (Rat × Rat)) := some [(left, 0), (right, 0), (right, 500), (left, 500)]
    get 0 = rectangle 50 550 ∧ get (-0x2000) = rectangle 100 500 ∧ get (-0x4000) = rectangle 150 450 ∧
    get (-0x3000) = rectangle 125 475 ∧ get 0x4000 = rectangle 50 550 := by
  decide +kernel

/-- spec 064 FR3: a store goes as far as its own parts do, whatever length it says (`cff2#variationstore`, `docs/open-points.md`). This one has 30 bytes. -/
theorem lengths_of_stores :
    let get (length : Nat) := points (cff2 [[], longer] (length? := some length)) #[0x2000]
    ∀ length ∈ [30, 0, 12, 29, 31, 0xFFFF], get length = some [(10, 20), (130, 20), (130, 70)] := by
  decide +kernel

/-- spec 064 FR3: the Private DICT says which part of the store `blend` uses, unless the charstring does. This store has the part 0
alone. -/
theorem parts_of_the_store :
    let get (privateDict charString : List UInt8) := glyphAt (cff2 [[], charString] (privateDict := privateDict)) #[0x4000] 1
    (get [n 0, 22] longer).toOption.isSome ∧ (get [n 1, 22] ([n 0, 15] ++ longer)).toOption.isSome ∧
    fault (get [n 1, 22] longer) = some (.broken "no such part of an item variation store") ∧
    fault (get [] ([n 1, 15] ++ longer)) = some (.broken "no such part of an item variation store") := by
  decide +kernel

/-- spec 064 FR1: the store has regions for as many axes as `fvar` has, and `maxp` counts as many glyphs as there are charstrings.
A font whose `fvar` has no axes is one without variations. -/
theorem tables_agree :
    fault (glyphAt (cff2 [[], longer] (axisCount := 2)) #[] 1) = some (.broken "a table for another number of axes than fvar has") ∧
    points (cff2 [[], longer] (axisCount := 0)) = some [(10, 20), (110, 20), (110, 70)] ∧
    fault (glyphAt (cff [[14], triangle] (glyphCount := 3)) #[] 1) = some (.broken "CFF has another number of glyphs than maxp") ∧
    fault (glyphAt (cff [[14], triangle]) #[] 1) = none := by
  decide +kernel

end Fonts.Cff.Test
