import Raster.Signals

/-!
# Tests of what samples mean

Light and the samples for it by the formulas of H.273, 8.3 (spec 065 FR5), which are those of H.264 §E.2.1, too (spec 068 FR9). The suites `raster/examples` and `codecs/examples` have more, whose answers come from a second program with floating-point
numbers.
-/

namespace Raster.SignalsTest

open Raster.Signals

/-- Every matrix with a function and primaries that go with it. -/
def all (luma chroma : Nat) (isFull : Bool) : List Meaning :=
  [(0, 1, 1), (1, 1, 1), (4, 4, 4), (5, 5, 5), (6, 6, 6), (7, 7, 7), (8, 1, 1), (9, 9, 14), (10, 9, 14), (11, 10, 16), (12, 9, 14), (13, 1, 1), (14, 9, 16), (14, 9, 18), (15, 12, 16), (16, 1, 1), (17, 1, 1)].map
    fun (matrix, primaries, transfer) => { lumaDepth := luma, chromaDepth := chroma, isFull, primaries, transfer, matrix }

/-- spec 065 FR5, spec 068 FR9: black and white have the least and the most luma, and no color: with 10 bits 64 and 940 of 1,023 values, and 512 for both of chroma (equations 30 to 32). The numbers of colors for
the matrices 16 and 17 have two bits less than luma and one (24 and 25), 0 has no chroma at all, and with the factors of 11 white is not quite gray (76 to 78). -/
def black_and_white_have_no_color : Bool :=
  (all 10 10 false).all fun m => (m.samples? (0, 0, 0), m.samples? (1, 1, 1)) == match m.matrix with
    | 0 => (some (64, 64, 64), some (940, 940, 940))
    | 11 => (some (64, 512, 512), some (940, 506, 516))
    | 16 => (some (16, 512, 512), some (235, 512, 512))
    | 17 => (some (32, 512, 512), some (470, 512, 512))
    | _ => (some (64, 512, 512), some (940, 512, 512))
#guard black_and_white_have_no_color

/-- spec 065 FR5, spec 068 FR9: luma and chroma each have a depth of their own (equations 30 to 32 and 36 to 38): the middle of chroma is 128 with 8 bits and 512 with 10, whatever luma has. -/
def planes_have_depths_of_their_own : Bool :=
  let gray (luma chroma : Nat) := ({ lumaDepth := luma, chromaDepth := chroma, isFull := true, primaries := 1, transfer := 1, matrix := 1 } : Meaning).samples? (1, 1, 1)
  gray 8 10 == some (255, 512, 512) && gray 10 8 == some (1023, 128, 128)
#guard planes_have_depths_of_their_own

/-- spec 065 FR5, spec 068 FR9: samples go back to the light that they were made of, to within the step between two of them: for each matrix, in both ranges, with 10 bits and a color of its own. -/
def colors_come_back : Bool :=
  let light : Rat × Rat × Rat := (1 / 4, 1 / 2, 1 / 8)
  let isNear (a : Raster.Real.Interval) (b : Rat) : Bool := a.low.toRat - b ≤ 1 / 64 && b - a.high.toRat ≤ 1 / 64
  [true, false].all fun isFull => (all 10 10 isFull).all fun m => (m.samples? light).any fun (y, cb, cr) =>
    (m.color? y cb cr).any fun (r, g, b) => isNear r light.1 && isNear g light.2.1 && isNear b light.2.2
#guard colors_come_back

/-- spec 065 FR5, spec 068 FR9: with the matrices 16 and 17, and with 8 where chroma has a bit more, nothing is lost: samples of light whose samples are made once more are the same (equations 58 to 65). -/
def whole_numbers_come_back : Bool :=
  let of (matrix luma chroma : Nat) : Meaning := { lumaDepth := luma, chromaDepth := chroma, isFull := true, primaries := 1, transfer := 8, matrix }
  let middle (a : Raster.Real.Interval) : Rat := (a.low.toRat + a.high.toRat) / 2
  [of 16 10 10, of 17 10 10, of 8 10 11].all fun m => [(1 / 4, 1 / 2, 1 / 8), (1, 0, 1 / 2), (1 / 100, 2 / 100, 3 / 100)].all fun light => (m.samples? light).any fun (y, cb, cr) =>
    (m.color? y cb cr).any fun (r, g, b) => m.samples? (middle r, middle g, middle b) == some (y, cb, cr)
#guard whole_numbers_come_back

/-- spec 065 FR5, spec 068 FR9: where a function has a number above 1 for light above full, there are samples only when the signals may be above 1: with the matrices 14 and 15, and not for red, green and blue
themselves (H.273, 8.3, behind equation 13). The function of cinemas reaches 1 at 52.37 parts of 48. -/
def signals_end_at_one : Bool :=
  let of (transfer matrix : Nat) (light : Rat) := (({ lumaDepth := 10, chromaDepth := 10, isFull := true, primaries := 9, transfer, matrix } : Meaning).samples? (light, 1 / 2, 1 / 2)).isSome
  of 16 0 1 && !of 16 0 (101 / 100) && !of 16 9 (101 / 100) && of 16 14 (101 / 100) && of 17 0 (109 / 100) && !of 17 0 (110 / 100) && of 11 0 (101 / 100) && !of 4 0 (101 / 100)
#guard signals_end_at_one

/-- spec 065 FR5, spec 068 FR9: a function has numbers for the light that Table 3 gives it: below none and above full light some have one, and others have none. -/
def light_outside_has_its_number : Bool :=
  let of (transfer matrix : Nat) (light : Rat) := ({ lumaDepth := 10, chromaDepth := 10, isFull := false, primaries := 1, transfer, matrix } : Meaning).hasNumber light
  !of 1 1 (-1 / 100) && !of 1 1 (101 / 100) && of 11 1 (-1 / 100) && of 11 1 2 && of 12 1 (-1 / 4) && !of 12 1 (-26 / 100) && !of 13 0 (-1 / 100) && of 13 5 (-1 / 100) && of 16 9 2
#guard light_outside_has_its_number

end Raster.SignalsTest
