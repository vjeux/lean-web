import Fonts.TrueType.Test

/-!
# Tables that need each other
-/

namespace Fonts.TrueType.Test

open Fonts.FileTest Fonts.VariationsTest

/-- spec 064 FR1: of `glyf` and `CFF ` in one font its version says which one counts, and one that is alone counts whatever the
version is. One whose major version is not known is as if it were missing. -/
theorem outlines_by_the_version :
    let get (others : List (String × List UInt8)) (version : String) :=
      get (font [triangle] others (if version = "1.0" then 0x00010000 else (Tag.of version).code)) 0
    let all := some [(0, 0), (10, 0), (0, 20)]
    points (get [("CFF ", [])] "1.0") = all ∧ points (get [("CFF ", [])] "true") = all ∧ points (get [] "OTTO") = all ∧
    fault (get [("CFF ", [])] "OTTO") = some (.broken "a read beyond the end") ∧
    points (get [("CFF ", [2, 0, 4, 1]), ("CFF2", [1, 0, 5, 0, 0])] "OTTO") = all := by
  decide +kernel

def avar (axisCount : Int) : String × List UInt8 := ("avar", words ([1, 0, 0, axisCount] ++ List.replicate axisCount.toNat 0))

/-- Why the triangle of a font with some more tables has no outline. -/
def refused (others : List (String × List UInt8)) : Option Fault := fault do
  let f ← Font.ofFile (font [triangle] others)
  f.outline (← f.instance []) 0

/-- spec 064 FR1, FR3: `gvar` and `avar` have as many axes as `fvar`, and `gvar` as many glyphs as `maxp`. -/
theorem outlines_and_axes_agree :
    refused [("fvar", axes 2), avar 2, gvar 2 1] = none ∧ refused [("fvar", axes 2), gvar 1 1] = some otherAxes ∧
    refused [("fvar", axes 2), avar 3] = some otherAxes ∧
    refused [("fvar", axes 2), gvar 2 2] = some (.broken "gvar has another number of glyphs than maxp") := by
  decide +kernel

/-- spec 064 FR1: a font whose `fvar` has a major version that is not known is one without `fvar`: it has no axes, and nothing varies. A
`gvar` for another number of axes says nothing then. -/
theorem unknown_fvar :
    let unknown := [("fvar", words [2] ++ (axes 1).drop 2), gvar 3 1]
    refused unknown = none ∧ points (get (font [triangle] unknown) 0) = some [(0, 0), (10, 0), (0, 20)] ∧
    refused [("fvar", axes 1), gvar 3 1] = some otherAxes := by
  decide +kernel

/-- spec 064 FR3: a font whose `fvar` has no axes is none that varies, and nothing that is about variations counts (`fvar#fvar-header/11`).
It is in a font without `fvar`, too. -/
theorem variations_without_axes :
    refused [("fvar", axes 0), avar 3, gvar 1 2] = none ∧ refused [avar 3, gvar 1 2] = none := by
  decide +kernel

end Fonts.TrueType.Test
