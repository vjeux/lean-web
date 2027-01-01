import Shaders.Wgsl.Pure

/-!
# Tests of the bits of values
-/

namespace Shaders.Test.Wgsl.Pack

open Shaders.Wgsl Raster.Real

/-- Whether some bits can be a number. -/
def allows (f : Bits) (n : Nat) : Bool := f.within.any fun (a, b) => a ≤ n ∧ n ≤ b

/-- Whether two lists have the same numbers. -/
def isSame (a b : List Nat) : Bool := a.all b.contains ∧ b.all a.contains

/-- spec 067 FR2, FR13: the last bits of the integers between two others are those that are said, and no others. -/
def bits_of_integers_are_all_there : Bool :=
  (List.range 20).all fun i => (List.range 40).all fun size =>
    let low : Int := 3 * i - 40
    let f := Bits.ofInt 4 low low (low + size)
    isSame ((List.range 16).filter (allows f)) ((List.range (size + 1)).map fun (n : Nat) => ((low + n) % 16).toNat) ∧
      -- The first bit is the same for all numbers of a pair.
      f.within.all fun (a, b) => a ≤ b ∧ a / 8 = b / 8

#guard bits_of_integers_are_all_there

/-- spec 067 FR2, FR13: bits that are put behind each other and taken apart again have every number that they had. -/
def bits_go_around : Bool :=
  let all : List Bits := [.ofInt 4 3 3 3, .ofInt 4 5 2 9, .ofInt 4 (-1) (-3) 1, .ofInt 4 15 (-5) 20]
  all.all fun a => all.all fun b =>
    let joined := Bits.join [a, b]
    joined.width = 8 ∧ joined.value = a.value + 16 * b.value ∧ (joined.split 4).map (·.value) = [a.value, b.value] ∧
    (List.range 16).all fun x => (List.range 16).all fun y =>
      !(allows a x && allows b y) || (allows joined (x + 16 * y) && ((joined.split 4).zip [x, y]).all fun (f, n) => allows f n)

#guard bits_go_around

/-- The bounds of the integer or the number that a scalar is. -/
def rangeOf : Approx → Option (Rat × Rat)
  | .int _ low high => some (low, high)
  | .float _ (some i) _ => some (i.low.toRat, i.high.toRat)
  | _ => none

/-- What `bitcast` makes of some scalars of a type: the value and the bounds of each component. -/
def cast (s : Scalar) (all : List Approx) (to : Scalar) (count : Option Nat) : Option (List (Option (Rat × Rat))) :=
  let v : Value := match all with
    | [x] => .scalar s x
    | all => .vec s all
  match bitcast false (match count with | some n => .vec (.is n) (.is to) | none => .scalar to) v with
  | .ok (.scalar _ x) => some [rangeOf x]
  | .ok (.vec _ all) => some (all.map rangeOf)
  | _ => none

private def point (n : Rat) : Option (Rat × Rat) := some (n, n)
private def float (x : Dyadic) : Approx := .ofFloat x

/-- spec 067 FR2: `bitcast` gives the bits of §14.4.4, those of the first component last, and nobody knows the sign of a zero. -/
def bits_are_those_of_memory : Bool :=
  [ (cast .f32 [float 1] .u32 none, [point 0x3F800000]),
    (cast .f32 [float (-2)] .i32 none, [point (-0x40000000)]),
    (cast .u32 [.ofInt 0x40490FDB] .f32 none, [point (13176795 / 4194304)]),
    (cast .u32 [.ofInt 0xFFFFFFFF] .i32 none, [point (-1)]),
    (cast .f16 [float 1, float (-2)] .u32 none, [point 0xC0003C00]),
    (cast .u32 [.ofInt 0xC0003C00, .ofInt 0x00013C00] .f16 (some 4), [point 1, point (-2), point 1, some (0, 1 / 2 ^ 24)]),
    (cast .f16 [float 1, float 2, float 1, float 1] .i32 (some 2), [point 0x40003C00, point 0x3C003C00]),
    (cast .f32 [float 0] .u32 none, [some (0, 0x80000000)]),
    (cast .f32 [float 0] .i32 none, [some (-0x80000000, 0)]),
    -- A number that is not known well, one that nobody knows, and bits that can be those of an infinity.
    (cast .f32 [.float (.finite 1) (some ⟨1, 2⟩) none] .u32 none, [some (0x3F800000, 0x40000000)]),
    (cast .f32 [.float (.finite 1) none none] .i32 none, [some (-0x80000000, 0x7FFFFFFF)]),
    (cast .u32 [.int 0x3F800000 0x3F800000 0x7F800000] .f32 none, [none]),
    -- Components that are as wide are cast one by one.
    (cast .f32 [float 1, float 0] .u32 (some 2), [point 0x3F800000, some (0, 0x80000000)])
  ].all fun (found, asked) => found == some asked

#guard bits_are_those_of_memory

/-- spec 067 FR2: “Reinterpretation of bits as T” keeps those of a NaN too, for a value goes on with them: the bits of two `f32` as four `f16`, and back. -/
def bits_of_a_nan_are_kept : Bool :=
  let bitsIn (s : Scalar) (v : Evaluated Value) : List Nat := match v with
    | .ok (.vec _ all) => all.map fun x => (bitsOf s x).value
    | _ => []
  let nans : Value := .vec .f32 [scalarOf .f32 (.ofInt 32 0x7FCCCCCD 0x7FCCCCCD 0x7FCCCCCD), scalarOf .f32 (.ofInt 32 0x7FD9999A 0x7FD9999A 0x7FD9999A)]
  let halves := bitcast false (.vec (.is 4) (.is .f16)) nans
  bitsIn .f16 halves = [0xCCCD, 0x7FCC, 0x999A, 0x7FD9] ∧ bitsIn .f32 (halves.bind (bitcast false (.vec (.is 2) (.is .f32)))) = [0x7FCCCCCD, 0x7FD9999A] ∧
  bitsIn .u32 (bitcast false (.vec (.is 2) (.is .u32)) nans) = [0x7FCCCCCD, 0x7FD9999A]

#guard bits_of_a_nan_are_kept

/-- What a function of §17.9 or §17.10 gives: its value and the bounds of its scalars. -/
def packedAs (name : String) (v : Value) : Option (List (Option (Rat × Rat))) := match packing false name [v] with
  | .ok (.scalar _ x) => some [rangeOf x]
  | .ok (.vec _ all) => some (all.map rangeOf)
  | _ => none

/-- spec 067 FR2, FR13: numbers that are not known well stay in their own bits. -/
def fields_keep_their_place : Bool :=
  let unsure (a b : Dyadic) : Approx := .float (.finite a) (some ⟨a, b⟩) none
  [ ("pack4x8unorm", Value.vec .f32 [float 1, float 1, float 1, unsure 0 (twoTo (-1))], [some (0x00FFFFFF, 0x80FFFFFF)]),
    ("pack4xU8", .vec .u32 [.int 1 1 3, .ofInt 2, .ofInt 3, .ofInt 4], [some (0x04030201, 0x04030203)]),
    ("unpack4xU8", .scalar .u32 (.int 0x04030201 0x04030201 0x04030203), [some (1, 3), point 2, point 3, point 4]),
    ("unpack4xI8", .scalar .u32 (.int 0x7F 0x7E 0x81), [some (-128, 127), point 0, point 0, point 0]),
    ("unpack2x16float", .scalar .u32 (.int 0x3C00 0x3C00 0x4000), [some (1, 2), point 0]),
    ("pack2x16float", .vec .f32 [float 1000000, float 1], [some (0, 0xFFFFFFFF)]),
    -- One component can be too great for 16 bits, and then the whole result can be any number.
    ("pack2x16float", .vec .f32 [unsure 65000 66000, float 1], [some (0, 0xFFFFFFFF)]),
    ("pack2x16float", .vec .f32 [unsure 1 2, float 1], [some (0x3C003C00, 0x3C004000)])
  ].all fun (name, v, asked) => packedAs name v == some asked

#guard fields_keep_their_place

/-- spec 067 FR11: a half between two negative numbers goes up by the text, and down in both browsers while a shader runs, but not before. What is no half is the same everywhere. -/
def halves_go_down_in_browsers : Bool :=
  let of (isEarly isLower : Bool) (name : String) (all : List Dyadic) : List (Option (Rat × Rat)) :=
    match callBuiltin { isEarly, profile := if isLower then .chromium else .standard } name (.scalar .u32) [.vec .f32 (all.map float)] with
    | .ok (.scalar _ x) => [rangeOf x]
    | _ => []
  let half := twoTo (-1)
  let quarter := twoTo (-2)
  of false false "pack4x8snorm" [-half, half, -quarter, -1] == [point 0x81E040C1] && of false true "pack4x8snorm" [-half, half, -quarter, -1] == [point 0x81E040C0] &&
    of true true "pack4x8snorm" [-half, half, -quarter, -1] == [point 0x81E040C1] && of false false "pack2x16snorm" [-half, half] == [point 0x4000C001] &&
    of false true "pack2x16snorm" [-half, half] == [point 0x4000C000] && of false true "pack4x8unorm" [half, half, 0, 1] == [point 0xFF008080]

#guard halves_go_down_in_browsers

end Shaders.Test.Wgsl.Pack
