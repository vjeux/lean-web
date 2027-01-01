import Fonts.TrueType.Test

/-!
# Phantom points

Where a glyph begins and where the next one does, as points that a component can be placed by.
-/

namespace Fonts.TrueType.Test

open Fonts.FileTest Fonts.VariationsTest

/-- spec 064 FR2: a component is scaled before it is placed by one of its own phantom points: at half its size its next glyph would
start at 50. -/
theorem phantom_points_that_are_scaled :
    points (made [(offsets, 0, [0, 0]), (oneScale, 0, [1, 4, 0x2000])]) =
      some [(0, 0), (10, 0), (0, 20), (-40, 0), (-35, 0), (-40, 10)] := by
  decide +kernel

/-- spec 064 FR2, FR14: the glyph begins 7 above its highest point, at 27, and the next one 300 below that. -/
theorem vertical_phantom_points :
    let get (parent : Nat) := points (get (font [triangle, composite [(offsets, 0, [0, 0]), (0, 0, [parent, 0])]] vertical) 1)
    (get 5).map (·.drop 3) = some [(0, 27), (10, 27), (0, 47)] ∧ (get 6).map (·.drop 3) = some [(0, -273), (10, -273), (0, -253)] := by
  decide +kernel

/-- spec 064 FR2, FR14: a component that is placed by where the glyph below it would begin, and by the top of a glyph without points, which is 7 above 0. -/
theorem vertical_phantom_points_of_components :
    (points (get (font [triangle, composite [(offsets, 0, [0, 0]), (0, 0, [0, 6])]] vertical) 1)).map (·.drop 3) = some [(0, 273), (10, 273), (0, 293)] ∧
    points (get (font [triangle, [], composite [(offsets + 0x0200, 1, [0, 0]), (0, 0, [2, 0])]] [("vhea", metricsHeader 2), ("vmtx", words [300, 7, 300, 7, 7])]) 2) =
      some [(0, 7), (10, 7), (0, 27)] := by
  decide +kernel

/-- spec 064 FR2: what the vertical phantom points of a font without vertical metrics are, the standard leaves open: they are at 0. -/
theorem phantom_points_without_vertical_metrics :
    ∀ point ∈ [5, 6], points (made [(offsets, 0, [0, 0]), (0, 0, [point, 2])]) =
      some [(0, 0), (10, 0), (0, 20), (0, -20), (10, -20), (0, 0)] := by
  decide +kernel

end Fonts.TrueType.Test
