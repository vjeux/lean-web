import Shaders.Glsl.Function
import Shaders.Glsl.Link

/-!
# Tests of GLSL ES 3.00's numbers

Values that §4.5.1, §5.9 and §8 have, worked out by hand from their sentences. What a whole shader does is in the examples of the text, `spec-data/khronos-gles/2026-10-06/examples.txt`.
-/

namespace Shaders.Test.Glsl.Numbers

open Shaders.Glsl
open Raster.Real

/-- The bounds of a number, if it has some. -/
def bounds : Approx → Option (Dyadic × Dyadic)
  | .float _ (some i) _ => some (i.low, i.high)
  | .int _ low high => some (low, high)
  | _ => none

/-- An integer between two others. -/
def between (low high : Int) : Option (Dyadic × Dyadic) := some (low, high)

def float (x : Dyadic) : Approx := .ofFloat x

/-- spec 067 FR4: a product or a sum of two numbers that is no number of `highp` is one of its two neighbors, for nobody knows the rounding mode (GLSL ES 3.00 §4.5.1), and one that is a number is that one. -/
def sums_are_rounded_either_way : Bool :=
  bounds (operation .highp "+" [float (twoTo 24), float 1]) = some (twoTo 24, twoTo 24 + 2) &&
  bounds (operation .highp "+" [float 3, float 4]) = some (7, 7) &&
  bounds (operation .highp "*" [float 3, float (twoTo (-1))]) = some (twoTo (-1) * 3, twoTo (-1) * 3)

#guard sums_are_rounded_either_way

/-- spec 067 FR4: what is not 0 divided by 0 is an infinity with its sign, and no other number (GLSL ES 3.00 §4.5.1). 0 divided by 0 can be anything. -/
def quotients_by_zero_are_infinite : Bool :=
  infinityOf (operation .highp "/" [float 1, float 0]) = some (false, true) &&
  infinityOf (operation .highp "/" [float (-1), float 0]) = some (true, false) &&
  (infinityOf (operation .highp "/" [float 0, float 0])).isNone && (bounds (operation .highp "/" [float 0, float 0])).isNone

#guard quotients_by_zero_are_infinite

/-- spec 067 FR4: each precision has its own bounds (GLSL ES 3.00 §4.5.1). 1 + 2^-12 can be 1 in `mediump`, which has 10 digits behind the first one at least, and also itself, for it can have as many as `highp`. A
number of `lowp` is 2^-8 away at most, and one from 2 on can be anything there. -/
def precisions_have_their_bounds : Bool :=
  let sum (p : Precision) (a b : Dyadic) := bounds (operation p "+" [float a, float b])
  sum .highp 1 (twoTo (-12)) = some (1 + twoTo (-12), 1 + twoTo (-12)) &&
  sum .mediump 1 (twoTo (-12)) = some (1, 1 + twoTo (-10)) &&
  sum .lowp 1 (twoTo (-12)) = some (1 + twoTo (-12) - twoTo (-8), 1 + twoTo (-12) + twoTo (-8)) &&
  sum .lowp 1 1 = none

#guard precisions_have_their_bounds

/-- spec 067 FR4: the operators of integers (GLSL ES 3.00 §4.1.3, §5.9): what leaves the range comes round, the quotient of a negative number is rounded either way, the least one divided by -1 is itself or the greatest
one, and a remainder, a shift or a quotient that the text leaves undefined can be any integer. -/
def integers_come_round : Bool :=
  let (least, greatest) : Int × Int := (-2 ^ 31, 2 ^ 31 - 1)
  let all := between least greatest
  let op (name : String) (a b : Int) := bounds (binaryScalar .int .highp name (.ofInt a) (.ofInt b))
  op "+" greatest 1 = between least least && op "/" 7 2 = between 3 3 && op "/" (-7) 2 = between (-4) (-3) && op "/" least (-1) = all &&
  op "%" 7 2 = between 1 1 && op "%" (-7) 2 = all && op "/" 7 0 = all && op "<<" 1 31 = between least least && op "<<" 1 32 = all && op ">>" (-8) 1 = between (-4) (-4) &&
  bounds (binaryScalar .uint .highp ">>" (.ofInt (2 ^ 32 - 8)) (.ofInt 1)) = between (2 ^ 31 - 4) (2 ^ 31 - 4)

#guard integers_come_round

/-- spec 067 FR4: 0.5 goes to either side with `round`, and to the even one with `roundEven` (GLSL ES 3.00 §8.3). -/
def halves_go_either_way : Bool :=
  let of (name : String) (x : Dyadic) := bounds (numberFunction .highp name [float x])
  let half := twoTo (-1)
  of "round" (2 + half) = some (2, 3) && of "roundEven" (2 + half) = some (2, 2) && of "roundEven" (3 + half) = some (4, 4) && of "round" (2 + half * half) = some (2, 2)

#guard halves_go_either_way

/-- spec 067 FR4: of the example of chapter 11 `a`, `b` and `c` have seven rows, and `d` needs six more, for its first one is on the left. Then `e` has the last four on the right, and all others find a place: 13 rows are
enough, and 12 are not. With another vector of four components it is one more. -/
def the_example_of_packing_fits : Bool :=
  let arrays : List Ty := [.array (.vec .float 2) 6, .array (.vec .float 2) 4, .vec .float 2, .array (.scalar .float) 3, .array (.scalar .float) 2, .scalar .float]
  let all : List Ty := [.vec .float 4, .mat 3 3, .mat 2 3] ++ arrays
  let smooth (all : List Ty) := all.map (·, false)
  fits 13 (smooth all) && !fits 12 (smooth all) && !fits 13 (smooth (.vec .float 4 :: all)) && fits 14 (smooth (.vec .float 4 :: all)) &&
  -- What is flat shares no row with what is not.
  fits 1 [(.vec .float 2, false), (.vec .float 2, false)] && !fits 1 [(.vec .float 2, false), (.vec .int 2, true)]

#guard the_example_of_packing_fits

end Shaders.Test.Glsl.Numbers
