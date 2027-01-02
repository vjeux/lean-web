import Codecs.H264.Grain

/-!
# Tests of the grain of a film

The text leaves the random numbers open, so each test gives its own, and what comes out is worked out by hand (spec 068 FR9).
-/

namespace Codecs.H264.GrainTest

open FilmGrain

/-- A plane whose samples go up by 5 from left to right and by 20 from line to line. -/
def plane (width height : Nat) : Plane := { width, height, samples := (Array.range (width * height)).map fun k => (5 * (k % width) + 20 * (k / width)).toUInt16 }

def frame (planes : Array Plane) : Frame := { bitDepth := 8, subX := 0, subY := 0, planes, signals := default }

def message (model blending scale : Nat) (components : List (List GrainInterval)) : Grain :=
  { model, lumaDepth := 8, chromaDepth := 8, isFull := false, primaries := 2, transfer := 2, matrix := 2, blending, scale, components, period := 0 }

/-- spec 068 FR9: the transform of a block with one number in its corner is that number divided by 16 everywhere, for the first line of its matrix is a quarter (D-25). -/
def one_frequency_is_even : Bool :=
  let block := (Array.range 16).map fun x => (Array.range 16).map fun y => if x = 0 && y = 0 then (32 : Rat) else 0
  (transform block).all fun line => line.all (· == 2)
#guard one_frequency_is_even

/-- spec 068 FR9: the cosines are near enough to what they are: each line of the matrix times itself is 1, and times another one is 0, up to a millionth. -/
def the_matrix_is_orthogonal : Bool :=
  let product (i k : Nat) : Rat := (List.range 16).foldl (fun all j => all + (matrix[i]!)[j]! * (matrix[k]!)[j]!) 0
  (List.range 16).all fun i => (List.range 16).all fun k => let v := product i k - (if i = k then 1 else 0); -1 / 1000000 < v && v < 1 / 1000000
#guard the_matrix_is_orthogonal

/-- spec 068 FR9: in the model with frequencies, noise in the corner of a block alone makes every sample of it brighter by as much, divided by the scale; blocks of 8x8 whose mean is in no
interval stay, and one in two intervals has the grain of both (D-21, D-23, H.264 §D.2.21, units 82 to 84). -/
def frequencies_make_grain : Bool :=
  let noise (_ _ place : Nat) : Rat := if place = 0 then 64 else 0
  let of (all : List GrainInterval) := (synthesize (message 0 0 2 [all]) noise (frame #[plane 16 8])).map fun f => (f.planes[0]!).samples.toList.map (·.toNat)
  let before := (plane 16 8).samples.toList.map (·.toNat)
  let isRight (n : Nat) : Bool := n % 16 ≥ 8
  let more (l r : Nat) : Option (List Nat) := some (before.zipIdx.map fun (v, n) => min 255 (v + if isRight n then r else l))
  -- The mean of the left 64 samples is 87 or 88, and that of the right ones 40 more. 64 / 16 is 4, times 12 and shifted by 2 is 12.
  of [{ lowest := 0, highest := 100, values := [12] }] == more 12 0
    && of [{ lowest := 101, highest := 255, values := [12] }] == more 0 12
    && of [{ lowest := 0, highest := 255, values := [12] }, { lowest := 101, highest := 255, values := [8] }] == more 12 20
    -- A lower cut takes the corner away, unless it is for the other direction alone.
    && of [{ lowest := 0, highest := 255, values := [12, 8, 8, 1, 1] }] == more 0 0
    && of [{ lowest := 0, highest := 255, values := [12, 8, 8, 1, 0] }] == more 12 12
#guard frequencies_make_grain

/-- spec 068 FR9: in the other model each sample goes by its own noise, by those to the left and above, by the two beside the one above, by those two further, and by the component before it (D-26). -/
def samples_make_grain : Bool :=
  let noise (_ y x : Nat) : Rat := if x = 0 && y = 0 then 1 else 0
  let gray : Plane := { width := 4, height := 3, samples := Array.replicate 12 100 }
  let of (all : List (List Int)) := (synthesize (message 1 0 1 (all.map fun v => [{ lowest := 0, highest := 255, values := v }])) noise (frame (Array.replicate all.length gray))).map fun f =>
    f.planes.toList.map fun p => p.samples.toList.map fun v => (v.toNat : Int) - 100
  -- Only the noise: 16 / 2. Then half of the one to the left and above, with a ratio of 2, which is 1 after the shift.
  of [[16]] == some [[8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
    && of [[16, 1, 0, 0, 2]] == some [[8, 4, 2, 1, 4, 4, 3, 2, 2, 3, 3, 2]]
    && of [[16, 0, 0, 1, 2]] == some [[8, 0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 0]]
    && of [[16, 0, 0, 0, 2, 1]] == some [[8, 0, 4, 0, 0, 0, 0, 0, 4, 0, 4, 0]]
    && of [[16], [0, 0, 1]] == some [[8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
#guard samples_make_grain

/-- spec 068 FR9: grain in proportion to a sample is a share of it, a half away from zero; grain that is added stops at the ends (D-16, D-17, 5-18). -/
def grain_is_blended : Bool :=
  let (added, scaled) := (message 0 0 0 [], message 0 1 0 [])
  blended added 8 250 10 == 255 && blended added 8 5 (-10) == 0 && blended scaled 8 51 5 == 52 && blended scaled 8 51 2 == 51 && blended scaled 8 51 (-5) == 50
    && round (5 / 2) == 3 && round (-5 / 2) == -3 && round (-12 / 5) == -2
#guard grain_is_blended

/-- spec 068 FR9: a random number with the normal distribution from two that are spread evenly (D-22): √(-2 ln ½) is 1.17741, and the cosine of half a turn is -1. -/
def normal_numbers_are_near : Bool :=
  let (a, b, c) := (normal (.ofIntWithPrec 1 1) 1, normal (.ofIntWithPrec 1 1) (.ofIntWithPrec 1 1), normal (.ofIntWithPrec 1 1) (.ofIntWithPrec 1 2))
  (117741 / 100000 : Rat) < a + 1 / 100000 && a < 117742 / 100000 && a + b < 1 / 1000000 && a + b > -1 / 1000000 && c < 1 / 1000000 && c > -1 / 1000000
#guard normal_numbers_are_near

/-- spec 068 FR9: a message about grain holds for its picture alone, or until another one is said, one takes it back, or a sequence begins (H.264 §D.2.21, units 13 and 150 to 158). -/
def messages_hold_for_a_while : Bool :=
  let (now, later) := (message 0 0 2 [], { message 0 0 3 [] with period := 1 })
  persisting none false [.grain (some now)] == (some now, none) && persisting none false [.grain (some later)] == (some later, some later)
    && persisting (some later) false [] == (some later, some later) && persisting (some later) true [] == (none, none)
    && persisting (some later) false [.grain none] == (none, none) && persisting (some later) false [.grain (some now)] == (some now, none)
#guard messages_hold_for_a_while

end Codecs.H264.GrainTest
