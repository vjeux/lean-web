import Shaders.Wgsl.Numeric
import Shaders.Wgsl.Pack

/-!
# Tests of operators and numeric functions

Expressions are written as in a module and worked out without the rules for types: every number in them has the type that stands beside them, but for one that
is only a number of bits, which `u32` has too.
-/

namespace Shaders.Test.Wgsl.Numeric

open Shaders.Wgsl Raster.Real

/-- An integer literal in the type of the others. -/
def typed (s : Scalar) : Value → Evaluated Value
  | .scalar .abstractInt x => (convertScalar true .abstractInt s x).map (.scalar s)
  | v => .ok v

/-- A vector or a matrix of some values, or what a function makes of them. -/
def call (own : Scalar) (isEarly : Bool) (name : String) (all : List Value) : Evaluated Value := do
  -- The second argument of `ldexp` is an integer whatever the first one is.
  -- What is only negated can be the exponent of `ldexp`, which is an integer whatever the first argument is.
  if let ("neg", [.scalar .abstractInt (.int n _ _)]) := (name, all) then return .scalar .abstractInt (.ofInt (-n))
  let types := if name = "ldexp" then [own, .i32] else all.map fun _ => own
  let all ← (types.zip all).mapM fun (s, v) => typed s v
  let scalars : List Approx := all.flatMap fun
    | .scalar _ x => [x]
    | .vec _ all => all
    | _ => []
  let s := (all.findSome? Value.scalarType?).getD .bool
  if name ∈ ["vec2", "vec3", "vec4"] then return .vec s scalars
  else if name = "mat2x2" then return .mat s (columnsOf 2 scalars)
  else if name.startsWith "pack" ∨ name.startsWith "unpack" ∨ name.startsWith "dot4" then packing isEarly name all
  else evaluate { isEarly } name all

/-- What an expression is. -/
def valueOf (s : Scalar) (text : String) (isEarly : Bool := true) : Evaluated Value := match parseFormula text with
  | some (_, e) => evalFormula s (call s isEarly) [("true", .scalar .bool (.ofBool true)), ("false", .scalar .bool (.ofBool false))] e
  | none => .error (.unsupported text)

/-- The scalars of a value. -/
def scalarsOf : Value → List Approx
  | .scalar _ x => [x]
  | .vec _ all => all
  | .mat _ columns => columns.flatten
  | .struct members => members.flatMap fun
    | (_, .scalar _ x) => [x]
    | (_, .vec _ all) => all
    | _ => []
  | .array _ => []

/-- Whether a value has these numbers, and no other ones can be in their place. -/
def isExactly (v : Evaluated Value) (all : List Dyadic) : Bool := match v with
  | .ok v => (scalarsOf v).map (fun
      | .int n low high => if low = high then some (n : Dyadic) else none
      | .float (.finite x) range _ => if range = some (.point x) then some x else none
      | .bool b isSure => if isSure then some (if b then 1 else 0) else none
      | _ => none) = all.map some
  | _ => false

private def half : Dyadic := twoTo (-1)
private def quarter : Dyadic := twoTo (-2)

/-- Expressions with the only result that they can have, most of them from the descriptions of §8.7 to §8.10, §17.3, §17.5, §17.9 and §17.10. -/
def results : List (Scalar × String × List Dyadic) := [
    (.i32, "7 / 2", [3]), (.i32, "-7 / 2", [-3]), (.i32, "-7 % 2", [-1]), (.i32, "7 % -2", [1]), (.u32, "4294967295 + 1", [0]), (.u32, "0 - 1", [4294967295]),
    (.i32, "2147483647 + 1", [-2147483648]), (.i32, "-(-2147483647 - 1)", [-2147483648]), (.i32, "~5", [-6]), (.u32, "~0", [4294967295]),
    (.u32, "6 & 3", [2]), (.u32, "6 | 3", [7]), (.u32, "6 ^ 3", [5]), (.i32, "(-8) >> 1", [-4]), (.u32, "4294967288 >> 1", [2147483644]), (.u32, "1 << 31", [2147483648]),
    (.f32, "7.5 % 2.0", [1 + half]), (.f32, "-7.5 % 2.0", [-1 - half]), (.f32, "1.5 + 2.25", [3 + half + quarter]), (.f32, "0.5 * 0.5", [quarter]),
    (.f32, "1.0 < 2.0", [1]), (.f32, "2.0 <= 1.0", [0]), (.f32, "0.0 == -0.0", [1]), (.i32, "-1 < 1", [1]), (.u32, "4294967295 > 1", [1]), (.f32, "!(1.0 != 1.0)", [1]),
    (.f32, "vec2(1.0, 2.0) + 1.0", [2, 3]), (.f32, "2.0 * vec3(1.0, 2.0, 3.0)", [2, 4, 6]), (.f32, "vec2(1.0, 5.0) < vec2(2.0, 3.0)", [1, 0]),
    (.f32, "mat2x2(1.0, 2.0, 3.0, 4.0) * vec2(1.0, 1.0)", [4, 6]), (.f32, "vec2(1.0, 1.0) * mat2x2(1.0, 2.0, 3.0, 4.0)", [3, 7]),
    (.f32, "mat2x2(1.0, 2.0, 3.0, 4.0) * mat2x2(1.0, 2.0, 3.0, 4.0)", [7, 10, 15, 22]), (.f32, "transpose(mat2x2(1.0, 2.0, 3.0, 4.0))", [1, 3, 2, 4]),
    (.i32, "abs(-3)", [3]), (.i32, "abs(-2147483647 - 1)", [-2147483648]), (.i32, "sign(-5)", [-1]), (.i32, "clamp(5, 1, 3)", [3]), (.i32, "min(-1, 1)", [-1]),
    (.f32, "abs(-1.5)", [1 + half]), (.f32, "sign(-2.5)", [-1]), (.f32, "sign(0.0)", [0]), (.f32, "max(1.0, 2.5)", [2 + half]), (.f32, "clamp(0.5, 1.0, 2.0)", [1]),
    (.f32, "saturate(1.5)", [1]), (.f32, "saturate(-1.5)", [0]), (.f32, "floor(-1.5)", [-2]), (.f32, "ceil(-1.5)", [-1]), (.f32, "trunc(-1.5)", [-1]),
    (.f32, "round(2.5)", [2]), (.f32, "round(3.5)", [4]), (.f32, "round(-2.5)", [-2]), (.f32, "fract(1.75)", [half + quarter]), (.f32, "step(1.0, 2.0)", [1]),
    (.f32, "step(2.0, 1.0)", [0]), (.f32, "step(1.0, 1.0)", [1]), (.f32, "fma(2.0, 3.0, 4.0)", [10]), (.f32, "ldexp(1.5, 3)", [12]),
    (.f32, "frexp(1.5)", [half + quarter, 1]), (.f32, "frexp(0.0)", [0, 0]), (.f32, "modf(-1.5)", [-half, -1]), (.f32, "quantizeToF16(1.5)", [1 + half]),
    (.i32, "dot(vec3(1, 2, 3), vec3(4, 5, 6))", [32]), (.f32, "dot(vec3(1.0, 2.0, 3.0), vec3(4.0, 5.0, 6.0))", [32]),
    (.f32, "cross(vec3(1.0, 0.0, 0.0), vec3(0.0, 1.0, 0.0))", [0, 0, 1]), (.f32, "faceForward(vec2(1.0, 2.0), vec2(1.0, 0.0), vec2(-1.0, 0.0))", [1, 2]),
    (.f32, "reflect(vec2(1.0, -1.0), vec2(0.0, 1.0))", [1, 1]), (.f32, "refract(vec2(1.0, 0.0), vec2(0.0, 1.0), 2.0)", [0, 0]),
    (.f32, "select(1.0, 2.0, true)", [2]), (.f32, "all(vec2(1.0, 1.0) < vec2(2.0, 1.0))", [0]), (.f32, "any(vec2(1.0, 1.0) < vec2(2.0, 1.0))", [1]),
    (.u32, "countLeadingZeros(1)", [31]), (.u32, "countLeadingZeros(0)", [32]), (.i32, "countTrailingZeros(8)", [3]), (.i32, "countTrailingZeros(0)", [32]),
    (.u32, "countOneBits(255)", [8]), (.i32, "firstLeadingBit(-1)", [-1]), (.i32, "firstLeadingBit(-8)", [2]), (.u32, "firstLeadingBit(0)", [4294967295]),
    (.u32, "firstTrailingBit(8)", [3]), (.i32, "extractBits(240, 4, 4)", [-1]), (.u32, "extractBits(240, 4, 4)", [15]), (.u32, "extractBits(240, 4, 0)", [0]),
    (.u32, "insertBits(0, 255, 4, 4)", [240]), (.u32, "insertBits(7, 255, 4, 0)", [7]), (.u32, "reverseBits(1)", [2147483648]), (.i32, "reverseBits(1)", [-2147483648]),
    (.u32, "dot4I8Packed(4294967295, 16909060)", [-10]), (.u32, "dot4U8Packed(16843009, 16909060)", [10]),
    (.u32, "pack4xU8(vec4(1, 2, 3, 260))", [0x04030201]), (.i32, "pack4xI8(vec4(-1, 2, 3, 4))", [0x040302FF]), (.i32, "pack4xI8Clamp(vec4(200, -200, 0, 1))", [0x0100807F]),
    (.u32, "pack4xU8Clamp(vec4(300, 2, 0, 1))", [0x010002FF]), (.u32, "unpack4xI8(65281)", [1, -1, 0, 0]), (.u32, "unpack4xU8(65281)", [1, 255, 0, 0]),
    (.f32, "pack4x8unorm(vec4(1.0, 0.0, 0.0, 1.0))", [0xFF0000FF]), (.f32, "pack4x8snorm(vec4(1.0, -1.0, 0.0, 2.0))", [0x7F00817F]),
    (.f32, "pack2x16float(vec2(1.0, -2.0))", [0xC0003C00]), (.f32, "pack2x16unorm(vec2(1.0, 0.0))", [0xFFFF]), (.u32, "unpack2x16float(1006682112)", [-2, 1])
  ]

/-- spec 067 FR2: what is exact has one result, and it is the one of the text, before a shader runs and while it does. -/
def exact_results_are_the_only_ones : Bool := results.all fun (s, text, all) => isExactly (valueOf s text) all ∧ isExactly (valueOf s text false) all

#guard exact_results_are_the_only_ones

/-! ## Bounds (§15.7.4) -/

/-- The bounds of a result, if it has some. -/
def boundsOf (s : Scalar) (text : String) : Option Interval := match valueOf s text false with
  | .ok (.scalar _ (.float _ range _)) => range
  | _ => none

/-- An expression of one type with a number that is close to its exact result, and how far a result can be from it: so many units in the last place of 1, or as
many times 2^-23. None if any result is allowed. -/
def distances : List (String × Rat × Option Rat) := [
    -- “Correctly rounded”: the two numbers beside 0.1 + 0.2, which are those beside 0.3 and one more on each side, for 0.1 and 0.2 are rounded too.
    ("1.0 / 3.0", 1 / 3, some (5 / 8)), ("sqrt(2.0)", 14142135623730951 / 10000000000000000, some (9 / 2)),
    -- “Absolute error at most 2^-11 when x is in the interval [-π, π]”
    ("sin(1.0)", 8414709848078965 / 10000000000000000, some 4096), ("cos(1.0)", 5403023058681398 / 10000000000000000, some 4096), ("sin(4.0)", 0, none),
    -- “3 + 2 * |x| ULP”, where a unit of e is 2 of those of 1.
    ("exp(1.0)", 27182818284590452 / 10000000000000000, some 10), ("exp2(0.5)", 14142135623730951 / 10000000000000000, some 4),
    -- “Absolute error 2^-21 when x is in the interval [0.5, 2.0]. 3 ULP when x is outside the interval [0.5, 2.0].”
    ("log(1.5)", 4054651081081644 / 10000000000000000, some 4), ("log(8.0)", 20794415416798357 / 10000000000000000, some 6),
    -- “4096 ULP when |y| is in the range [2^-126, 2^126]”, and y is finite and normal; “4096 ULP”.
    ("atan2(1.0, 1.0)", 7853981633974483 / 10000000000000000, some 2048), ("atan(1.0)", 7853981633974483 / 10000000000000000, some 2048)
  ]

/-- spec 067 FR2, FR13: the bounds have the exact result, and are as wide as §15.7.4.1 says and not wider than one unit more on each side. -/
def bounds_are_those_of_the_table : Bool := distances.all fun (text, near, distance) => match boundsOf .f32 text, distance with
  | none, none => true
  | some i, some d =>
    let unit : Rat := 1 / 2 ^ 23
    let d := d * unit
    i.low.toRat ≤ near ∧ near ≤ i.high.toRat ∧ near - i.low.toRat ≤ d ∧ i.high.toRat - near ≤ d ∧ d - (near - i.low.toRat) ≤ 2 * unit ∧
      d - (i.high.toRat - near) ≤ 2 * unit
  | _, _ => false

#guard bounds_are_those_of_the_table

/-- Expressions with subnormal numbers and powers far below 0, and the bounds that they have. -/
def ends : List (Scalar × String × Rat × Rat) := [
    -- “If x and either low or high are subnormal, the result may be any of the subnormal values.” “If both x and y are subnormal, the result may be either input.”
    (.f16, "clamp(-0x1fbp-24, 0x1p-24, 0x351p-20)", -0x1fb / 2 ^ 24, 1 / 2 ^ 24), (.f16, "clamp(0x1p-24, 0.0, 0x3p-24)", 0, 3 / 2 ^ 24), (.f16, "clamp(0x1p-24, 1.0, 2.0)", 1, 1),
    (.f16, "max(0x1p-24, 0x5p-24)", 0, 5 / 2 ^ 24),
    -- The table has `transpose`, whose results “may be flushed to zero”. A conversion is not in it: “Other operations are required to preserve subnormal numbers.”
    (.f32, "transpose(mat2x2(0x1p-140, 1.0, 1.0, 1.0))[0][0]", 0, 1 / 2 ^ 140), (.f16, "0x3p-24", 3 / 2 ^ 24, 3 / 2 ^ 24)
  ]

/-- spec 067 FR2, FR13: where a subnormal number may become 0 the bounds have both, and where it may not they have it alone. -/
def subnormal_numbers_have_both_ends : Bool := ends.all fun (s, text, low, high) => match boundsOf s text with
  | some i => i.low.toRat = low ∧ i.high.toRat = high
  | none => false

#guard subnormal_numbers_have_both_ends

/-- spec 067 FR2: a power far below 0 is close to 0, a determinant that is too great is an error where it has to be known, and a number that is converted stays what it is. -/
def ends_are_reached : Bool :=
  -- Each may be off by “3 + 2 * |x| ULP”, which are the smallest ones there, so a little below 0 is allowed too.
  let isClose (text : String) : Bool := (boundsOf .f32 text).any fun (i : Interval) => i.has 0 && i.abs.high ≤ binary32.leastNormal
  let isTooGreat : Bool := match valueOf .f32 "determinant(mat2x2(0x1p100, 0.0, 0.0, 0x1p100))" true with
    | .error .floatOverflow => true
    | _ => false
  let isTheSame : Bool := match convertScalar false .abstractFloat .f32 (.ofFloat (twoTo (-140))) with
    | .ok x => x = .ofFloat (twoTo (-140))
    | _ => false
  isClose "exp(-2000000.0)" && isClose "exp2(-2000000.0)" && isTooGreat && isTheSame

#guard ends_are_reached

/-- spec 067 FR13, FR15: a subnormal number is true, and can be false where the shader runs, as the conformance suite takes both and browsers give the other one (`docs/spec-issues/wgsl-subnormal-numbers-as-truth-values.md`). What is no
such number, and what is known before, is as the text says (§17.1.2.2). -/
def subnormal_numbers_can_be_false : Bool :=
  let of (isEarly : Bool) (s : Scalar) (n : Int) (places : Nat) : Option Approx := (convertScalar isEarly s .bool (.ofFloat ((n : Dyadic) * twoTo (-places)))).toOption
  of false .f32 1 140 = some (.bool true false) ∧ of false .f32 (-1) 149 = some (.bool true false) ∧ of false .f16 1 20 = some (.bool true false) ∧ of true .f32 1 140 = some (.bool true true) ∧
  of false .f32 1 126 = some (.bool true true) ∧ of false .f16 (-1) 14 = some (.bool true true) ∧ of false .f32 0 0 = some (.bool false true)

#guard subnormal_numbers_can_be_false

/-- What each of these is where it has to be known before the shader runs: a number, or an error because something overflows, first for functions that IEEE 754 has and then for others (§15.7.2, §15.7.4). -/
def earlyResults : List (Scalar × String × Option Fault) := [
    -- By the formula of the table the first two overflow, and the third one is `log(0)`.
    (.f32, "asinh(1e30)", none), (.f32, "acosh(1e30)", none), (.f32, "asinh(-10000.0)", none), (.abstractFloat, "asinh(-1e200)", none), (.abstractFloat, "acosh(1e200)", none),
    (.f32, "tan(1.5)", none), (.f32, "atan2(1.0, 0.0)", none), (.f32, "sinh(80.0)", none), (.f32, "sinh(100.0)", some .floatOverflow), (.f32, "cosh(-100.0)", some .floatOverflow),
    (.f32, "acosh(0.5)", some .floatOverflow), (.f32, "sqrt(-1.0)", some .floatOverflow), (.f32, "pow(1e20, 2.0)", some .floatOverflow), (.f32, "pow(1e20, -1e38)", none),
    (.f32, "pow(0.0, 0.0)", none), (.f32, "pow(0.0, 0.5)", none), (.f32, "pow(0.0, -0.5)", some .floatOverflow), (.f32, "pow(-1.0, 2.0)", some .floatOverflow), (.f32, "pow(1.0, 1e38)", none),
    (.f32, "pow(0.5, -1e38)", some .floatOverflow), (.f32, "pow(0.5, 1e38)", none),
    -- The result of each would be a number, and a product or a quotient on the way to it is none. Another implementation can take it.
    (.f32, "normalize(vec2(1e20, 1e20))", some .formulaOverflow), (.f32, "length(vec2(1e20, 1e20))", some .formulaOverflow),
    (.f32, "faceForward(vec2(1.0, 2.0), vec2(1e20, 0.0), vec2(1e20, 0.0))", some .formulaOverflow), (.f32, "refract(vec2(1e20, 0.0), vec2(1e20, 0.0), 1.0)", some .formulaOverflow),
    (.f32, "1e38 % 1e-5", some .formulaOverflow), (.f32, "normalize(vec2(3.0, 4.0))", none), (.f32, "faceForward(vec2(1.0, 2.0), vec2(1.0, 0.0), vec2(1.0, 0.0))", none),
    (.f32, "1e30 % 1e-5", none),
    -- The sum and the quotient of the formula are 1 for a number close to 0, and `atanh` of it is still greater than 0.
    (.f32, "log(atanh(1e-10))", none), (.f32, "atanh(1.0)", some .floatOverflow), (.f32, "atanh(-1.5)", some .floatOverflow)
  ]

/-- spec 067 FR1, FR2: whether a function of IEEE 754 is an error is a matter of its result, and that of another one also of what its formula goes through. -/
def errors_are_those_of_the_function : Bool := earlyResults.all fun (s, text, fault) => match valueOf s text true, fault with
  | .ok _, none => true
  | .error f, some g => f = g
  | _, _ => false

#guard errors_are_those_of_the_function

/-- spec 067 FR2: the hyperbolic functions and their inverses are what they are for numbers close to 0 and far from it, by values that were worked out with 60 digits. -/
def hyperbolic_functions_have_their_values : Bool :=
  let isNear (name : String) (x y : Rat) : Bool := match operation binary32 name with
    | some o => match o.bounds [.point (Rat.toDyadic x 200)] with
      | some i => let error := (y.abs + 1 / 10 ^ 30) / 10 ^ 14; y - error ≤ i.low.toRat ∧ i.high.toRat ≤ y + error ∧ i.low.toRat ≤ y + error ∧ y - error ≤ i.high.toRat
      | none => false
    | none => false
  isNear "asinh" 1 (881373587019543025 / 10 ^ 18) ∧ isNear "asinh" (-1) (-881373587019543025 / 10 ^ 18) ∧ isNear "asinh" (1 / 10 ^ 25) (1 / 10 ^ 25) ∧
  isNear "asinh" (10 ^ 30) (697706999703813158 / 10 ^ 16) ∧ isNear "acosh" 2 (1316957896924816709 / 10 ^ 18) ∧ isNear "acosh" (10 ^ 30) (697706999703813158 / 10 ^ 16) ∧
  isNear "sinh" 1 (1175201193643801457 / 10 ^ 18) ∧ isNear "sinh" (-1) (-1175201193643801457 / 10 ^ 18) ∧ isNear "sinh" (1 / 10 ^ 25) (1 / 10 ^ 25) ∧
  isNear "cosh" 1 (1543080634815243778 / 10 ^ 18) ∧ isNear "cosh" (-1) (1543080634815243778 / 10 ^ 18) ∧ isNear "tanh" (1 / 10 ^ 25) (1 / 10 ^ 25) ∧
  isNear "sin" (1 / 10 ^ 25) (1 / 10 ^ 25) ∧ isNear "asin" (1 / 10 ^ 25) (1 / 10 ^ 25) ∧ isNear "atan" (-1 / 10 ^ 25) (-1 / 10 ^ 25) ∧
  isNear "atanh" (1 / 2) (549306144334054846 / 10 ^ 18) ∧ isNear "atanh" (-1 / 2) (-549306144334054846 / 10 ^ 18) ∧ isNear "atanh" (1 / 10 ^ 25) (1 / 10 ^ 25)

#guard hyperbolic_functions_have_their_values

/-- spec 067 FR2, FR13: 0 has an exponent of its own, and where a number is 0 and can be another one, nothing is known of its parts. -/
def parts_of_a_doubtful_zero_are_unknown : Bool :=
  let isSure (text : String) : Option Bool := match valueOf .f32 text false with
    | .ok (.struct members) => some (members.all fun (_, v) => v.isSure)
    | _ => none
  isSure "frexp(0.0)" = some true ∧ isSure "frexp(1.5)" = some true ∧ isSure "frexp(sin(0.0))" = some false

#guard parts_of_a_doubtful_zero_are_unknown

/-- What Chromium 159.0.8154.112 and Firefox 162.0.2 both gave for these expressions in a compute shader on SwiftShader (Dec 30 2026), where each number came from a buffer,
by its bits. -/
def ofBrowsers : List (String × Nat) := [
    ("mix(1.0, 0x1p-30, 1.0)", 0), ("mix(1.0, 0x5.555558p-4, 1.0)", 0x3EAAAAAC), ("ldexp(0x1p-140, 100)", 0), ("exp(1.0)", 0x402DF856), ("sqrt(2.0)", 0x3FB504F3),
    ("sin(1.0)", 0x3F576BE4), ("cos(1.0)", 0x3F0A51DA), ("log(3.0)", 0x3F8C9F54), ("pow(2.0, 0.5)", 0x3FB504F5), ("atan2(1.0, 2.0)", 0x3EED6338),
    ("length(vec2(1.0, 2.0))", 0x400F1BBD), ("1.0 / 3.0", 0x3EAAAAAB), ("tan(1.0)", 0x3FC7596D), ("acosh(2.0)", 0x3FA89214), ("tanh(0.5)", 0x3EEC9A9E),
    ("exp2(0.5)", 0x3FB504F5), ("normalize(vec2(1.0, 2.0))[0]", 0x3EE4F92E), ("7.0 % 0x5.555558p-4", 0x3EAAAAA4)
  ]

/-- spec 067 FR11, FR13: what browsers compute is allowed, also where it isn't what the formula of the text gives. -/
def browsers_are_inside : Bool := ofBrowsers.all fun (text, bits) => match valueOf .f32 text false, binary32.ofBits bits with
  | .ok (.scalar _ (.float _ (some i) _)), some y => i.has y
  | _, _ => false

#guard browsers_are_inside

end Shaders.Test.Wgsl.Numeric
