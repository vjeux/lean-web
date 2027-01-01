import Fonts.TrueType.Test

/-!
# Whose metrics a composite glyph has
-/

namespace Fonts.TrueType.Test

open Fonts.FileTest Fonts.VariationsTest

def useMyMetrics := 0x0200
/-- spec 064 FR2: with USE_MY_METRICS a glyph has the phantom points of the component. By the metrics of the glyph the next one
starts at 101, and by those of the component at 100. -/
theorem metrics_of_a_component :
    points (made [(offsets, 0, [0, 0]), (0, 0, [4, 1])]) = some [(0, 0), (10, 0), (0, 20), (91, 0), (101, 0), (91, 20)] ∧
    points (made [(offsets + useMyMetrics, 0, [0, 0]), (0, 0, [4, 1])]) =
      some [(0, 0), (10, 0), (0, 20), (90, 0), (100, 0), (90, 20)] := by
  decide +kernel

/-- spec 064 FR2: of two components with USE_MY_METRICS the last one counts (`glyf`). The glyph 0 has an advance of 100, and the
glyph 1 one of 101. -/
theorem metrics_of_the_last_component :
    let get (first second : Nat) := points (get (font [triangle, triangle, composite [
      (offsets + useMyMetrics, first, [0, 0]), (offsets + useMyMetrics, second, [0, 0]), (0, 0, [7, 0])]]) 2)
    (get 0 1).map (·.drop 6) = some [(101, 0), (111, 0), (101, 20)] ∧
    (get 1 0).map (·.drop 6) = some [(100, 0), (110, 0), (100, 20)] := by
  decide +kernel

/-- spec 064 FR2, FR14: a glyph is moved until its lowest x is its left side bearing, here 4, and its phantom points go with it. -/
theorem left_bearings :
    let get (components : List (Nat × Nat × List Int)) (glyph : Nat) := points
      (get (font [triangle, composite components] [("hmtx", words [100, 4, 101, 4])]) glyph)
    get [] 0 = some [(4, 0), (14, 0), (4, 20)] ∧
    get [(offsets, 0, [0, 0]), (0, 0, [4, 1])] 1 = some [(4, 0), (14, 0), (4, 20), (91, 0), (101, 0), (91, 20)] := by
  decide +kernel

/-- spec 064 FR2: what USE_MY_METRICS does is not defined for a component that is turned, so it is refused. One that is only mirrored has not
been turned. -/
theorem metrics_of_a_turned_component :
    points (made [(offsets + useMyMetrics + twoScales, 0, [0, 0, -0x4000, 0x4000])]) = some [(0, 0), (-10, 0), (0, 20)] ∧
    -- with nothing left of one direction it isn't turned
    (∀ scales ∈ [[0, -0x4000], [-0x4000, 0], [0, 0], [-0x4000, 1]], (points (made [(offsets + useMyMetrics + twoScales, 0, [0, 0] ++ scales)])).isSome) ∧
    ∀ scale ∈ [[0, 0x4000, -0x4000, 0], [-0x4000, 0, 0, -0x4000], [0x4000, 1, 0, 0x4000]],
      fault (made [(offsets + useMyMetrics + fourScales, 0, [0, 0] ++ scale)]) =
        some (.broken "the metrics of a component that is turned") := by
  decide +kernel

end Fonts.TrueType.Test
