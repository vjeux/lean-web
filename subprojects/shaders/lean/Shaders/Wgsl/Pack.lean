import Shaders.Wgsl.Accuracy
import Shaders.Wgsl.Convert

/-!
# Bits of values

`bitcast` (WGSL §17.2), the functions that pack several numbers into the bits of one (§17.9) and those that take them out again (§17.10), and the dot
products of packed vectors (§17.5.21, §17.5.22).
-/

namespace Shaders.Wgsl

open Raster.Real

/-! ## Some bits, and all that they can be -/

/-- Some bits, as a number, with what else they can be: the numbers of some pairs and all between them. The first bit is the same for all of a pair, so the integers
and the floating point numbers that they stand for never rise in one part of it and fall in another. -/
structure Bits where
  width : Nat
  value : Nat
  within : List (Nat × Nat)
deriving Repr, Inhabited

namespace Bits

/-- What integers between two others are modulo `2 ^ width`. -/
def modulo (width : Nat) (low high : Int) : List (Nat × Nat) :=
  let half := 2 ^ (width - 1)
  let last : Nat := 2 ^ width - 1
  let of (n : Int) : Nat := (n % 2 ^ width).toNat
  let pairs (a b : Nat) : List (Nat × Nat) := if a < half ∧ half ≤ b then [(a, half - 1), (half, b)] else [(a, b)]
  if high - low ≥ last then pairs 0 last
  else if of low ≤ of high then pairs (of low) (of high)
  else pairs (of low) last ++ pairs 0 (of high)

/-- The last bits of an integer between two others: “It uses the two’s complement representation, with the sign bit in the most significant bit position.” -/
def ofInt (width : Nat) (n low high : Int) : Bits := { width, value := (n % 2 ^ width).toNat, within := modulo width low high }

/-- The bits of a floating point number that is taken. -/
def valueOfFloat (f : Format) (x : Extended) : Nat :=
  let infinity := (2 ^ f.exponentBits - 1) * 2 ^ f.fractionBits
  match x with
  | .finite x => f.bitsOf x
  | .infinity isNegative => if isNegative then 2 ^ (f.exponentBits + f.fractionBits) + infinity else infinity
  | .nan bits => bits.getD (infinity + 2 ^ (f.fractionBits - 1))

/-- The bits of a floating point number. §15.7.2: “Implementations may ignore the sign field of a floating point zero value. That is, a zero with a positive sign may
behave like a zero a with a negative sign, and vice versa.” So a zero can have either sign here. -/
def ofFloat (f : Format) (x : Extended) (range : Option Interval) : Bits :=
  let width := 1 + f.exponentBits + f.fractionBits
  let half := 2 ^ (width - 1)
  { width
    value := valueOfFloat f x
    within := match range with
      | none => modulo width 0 (2 ^ width - 1)
      -- Without their first bit, the bits of a number that is further from 0 are a greater number.
      | some i =>
        (if 0 ≤ i.high then [(f.bitsOf (greatest i.low 0), f.bitsOf i.high)] else []) ++
        (if i.low ≤ 0 then [(half + f.bitsOf (Raster.Real.abs (least i.high 0)), half + f.bitsOf (Raster.Real.abs i.low))] else []) }

/-- The bits of several behind each other: those of the first one are the last. -/
def join : List Bits → Bits
  | [] => { width := 0, value := 0, within := [(0, 0)] }
  | [f] => f
  | f :: rest =>
    let front := join rest
    let low := (f.within.map (·.1)).foldl min f.value
    let high := (f.within.map (·.2)).foldl max f.value
    { width := f.width + front.width, value := f.value + front.value <<< f.width
      within := front.within.map fun (a, b) => (low + a <<< f.width, high + b <<< f.width) }

/-- The parts with so many bits that some are made of, the last bits first. -/
def split (width : Nat) (f : Bits) : List Bits := (List.range (f.width / width)).map fun i =>
  { width, value := f.value >>> (i * width) % 2 ^ width
    within := f.within.flatMap fun (a, b) => modulo width (a >>> (i * width) : Nat) (b >>> (i * width) : Nat) }

/-- The integer that the bits are, and the least and the greatest that they can be: “the interpretation of bits 8×i through 8×i + 7 of e as a twos-complement signed
integer”, or as an unsigned one. -/
def toInt (isSigned : Bool) (f : Bits) : Int × Int × Int :=
  let of (n : Nat) : Int := if isSigned ∧ n ≥ 2 ^ (f.width - 1) then n - 2 ^ f.width else n
  let ends := f.within.flatMap fun (a, b) => [of a, of b]
  (of f.value, ends.foldl min (of f.value), ends.foldl max (of f.value))

/-- The floating point number that the bits are. §15.7.1: “The result F = +∞ when Sign = 0 and T = 0. The result F = −∞ when Sign = 1 and T = 0. The result F is a NaN
when T ≠ 0.” -/
def toFloat (format : Format) (f : Bits) : Approx :=
  let value : Extended := match format.ofBits f.value with
    | some x => .finite x
    | none => if f.value % 2 ^ format.fractionBits = 0 then .infinity (f.value ≥ 2 ^ (f.width - 1)) else .nan (some f.value)
  let ends := (f.within.flatMap fun (a, b) => [a, b]).mapM format.ofBits
  .float value (ends.bind fun all => all.foldl (init := none) fun (i : Option Interval) x => match i with
    | some i => some (i.hull (.point x))
    | none => some (.point x)) none

end Bits

/-- The bits of a scalar in memory (§14.4.4): an integer in two's complement, and a floating point number “represented in IEEE-754 binary32 format”
or “in IEEE-754 binary16 format”. A truth value has no bits that the text says. -/
def bitsOf (s : Scalar) : Approx → Bits
  | .int n low high => .ofInt 32 n low high
  | .float x range _ => .ofFloat (s.format?.getD binary32) x range
  | .bool b isSure => .ofInt 32 (if b then 1 else 0) (if isSure ∧ b then 1 else 0) (if isSure ∧ !b then 0 else 1)

/-- The scalar of a type that some bits are. -/
def scalarOf (s : Scalar) (f : Bits) : Approx := match s, s.format? with
  | _, some format => f.toFloat format
  | .bool, _ => let (n, low, high) := f.toInt false; .bool (n ≠ 0) (low = high ∨ 0 < low)
  | s, none => let (n, low, high) := f.toInt (s = .i32); .int n low high

/-! ## Reinterpretation of bits (§17.2) -/

/-- “Additionally, intermediate result values of operations listed in § 17.2 Bit Reinterpretation Built-in Functions, § 17.9 Data Packing Built-in Functions, or § 17.10
Data Unpacking Built-in Functions may be flushed to zero.” -/
private def flushedAs (s : Scalar) : Approx → Approx
  | .float x (some i) made => .float x (some (flushed (s.format?.getD binary32) i)) made
  | x => x

/-- “The result is the reintepretation of bits in e as a T value”, “following the internal layout rules.” The bits of the components are put behind each other, those of the
first one last, and are divided into the components of the result. -/
def bitcast (isEarly : Bool) (to : Ty) (v : Value) (takesNegative : Bool := false) : Evaluated Value := do
  let (s, all, target, isVector) ← match v, to with
    | .scalar s x, .scalar t => pure (s, [x], t, false)
    | .scalar s x, .vec _ (.is t) => pure (s, [x], t, true)
    | .vec s all, .scalar t => pure (s, all, t, false)
    | .vec s all, .vec _ (.is t) => pure (s, all, t, true)
    | _, _ => throw (.unsupported "bitcast")
  -- “The identity operation if e can be represented as u32, otherwise it produces a shader-creation error.”
  -- docs/disagreements.md, `wgsl/bits-of-a-negative-number`.
  let isNegative := takesNegative && all.any fun | .int n _ _ => n < 0 | _ => false
  let own : Scalar := if isNegative then .i32 else .u32
  let (s, all) ← if s = .abstractInt then (all.mapM (convertScalar true .abstractInt own)).map (own, ·) else pure (s, all)
  let own := all.map (bitsOf s)
  let width := if target = .f16 then 16 else 32
  -- Where components have the same width, each is made of one.
  let parts := (if own.all (·.width = width) then own else (Bits.join own).split width).map fun f => flushedAs target (scalarOf target f)
  if isEarly ∧ parts.any (fun | .float (.finite _) _ _ => false | .float _ _ _ => true | _ => false) then throw .floatOverflow
  match isVector, parts with
  | false, [x] => return .scalar target x
  | true, parts => return .vec target parts
  | _, _ => throw (.unsupported "bitcast")

/-! ## Packing and unpacking (§17.9, §17.10) -/

/-- “Component e[i] of the input is converted to an 8-bit twos complement integer value ⌊ 0.5 + 127 × min(1, max(-1, e[i])) ⌋”: that integer, with those that are allowed when
what is in the brackets is rounded up or down. With `isLower` a half between two negative numbers goes to the lower one (docs/disagreements.md, `wgsl/halves-of-bytes`). -/
private def normalized (width scale : Nat) (low : Int) (isLower : Bool := false) : Approx → Bits
  | .float x range _ =>
    let isDown (x : Dyadic) : Bool := isLower && x < 0
    let of (x : Dyadic) : Dyadic := (if isDown x then -twoTo (-1) else twoTo (-1)) + (scale : Dyadic) * least 1 (greatest (low : Dyadic) x)
    let whole (x y : Dyadic) : Int := if isDown x then ceil y else floor y
    let n := match x with
      | .finite x => whole x (of x)
      | .infinity isNegative => if isNegative then low * scale else scale
      | .nan _ => 0
    match range.bind fun i => (roundedRange binary32 ⟨of i.low, of i.high⟩).map (i, ·) with
    | some (i, r) => .ofInt width n (whole i.low r.low) (whole i.high r.high)
    | none => .ofInt width n (low * scale) scale
  | _ => .ofInt width 0 (low * scale) scale

/-- The functions of §17.2, §17.9 and §17.10 but for `bitcast`, and the two dot products. `isLower` is for `normalized`. -/
def packing (isEarly : Bool) (name : String) (v : List Value) (isLower : Bool := false) : Evaluated Value :=
  -- “which is then placed in bits 8 × i through 8 × i + 7 of the result.”
  let packed (all : List Bits) : Evaluated Value := .ok (.scalar .u32 (scalarOf .u32 (.join all)))
  let integers (width : Nat) (clamp : Int → Int) (all : List Approx) : Evaluated Value := packed (all.map fun
    | .int n low high => .ofInt width (clamp n) (clamp low) (clamp high)
    | _ => .ofInt width 0 0 (2 ^ width - 1))
  -- “Component i of the result is max(v ÷ 127, -1)”, within three units in the last place.
  let unpack (width scale : Nat) (isSigned : Bool) (x : Approx) : Evaluated Value := do
    let of (n : Int) : Interval := (quotient 64 (n : Dyadic) (scale : Dyadic)).rising (greatest · (-1))
    let all ← ((bitsOf .u32 x).split width).mapM fun f =>
      let (n, low, high) := f.toInt isSigned
      let i := (of low).hull (of high)
      finish isEarly (roundNearest binary32 (of n).middle) (withinError binary32 (3 * ulpIn binary32 i) i)
    return .vec .f32 all
  let spread (isSigned : Bool) (s : Scalar) (x : Approx) : Evaluated Value :=
    .ok (.vec s (((bitsOf .u32 x).split 8).map fun f => let (n, low, high) := f.toInt isSigned; .int n low high))
  match name, v with
  | "pack4x8snorm", [.vec _ all] => packed (all.map (normalized 8 127 (-1) isLower))
  | "pack4x8unorm", [.vec _ all] => packed (all.map (normalized 8 255 0))
  | "pack2x16snorm", [.vec _ all] => packed (all.map (normalized 16 32767 (-1) isLower))
  | "pack2x16unorm", [.vec _ all] => packed (all.map (normalized 16 65535 0))
  -- “Pack the lower 8 bits of each component of e into a u32 value and drop all the unused bits.”
  | "pack4xI8", [.vec _ all] | "pack4xU8", [.vec _ all] => integers 8 id all
  -- “Clamp each component of e in the range [-128, 127] and then pack the lower 8 bits of each component into a u32 value.”
  | "pack4xI8Clamp", [.vec _ all] => integers 8 (fun n => max (-128) (min n 127)) all
  -- “Clamp each component of e in the range of [0, 255] and then pack the lower 8 bits of each component into a u32 value.”
  | "pack4xU8Clamp", [.vec _ all] => integers 8 (min · 255) all
  -- “Component e[i] of the input is converted to a IEEE-754 binary16 value, which is then placed in bits 16 × i through 16 × i + 15 of the result.” “If
  -- either e[0] or e[1] is outside the finite range of binary16 then: It is a shader-creation error if e is a const-expression. It is a
  -- pipeline-creation error if e is an override-expression. Otherwise the result is an indeterminate value for u32.”
  | "pack2x16float", [.vec _ all] =>
    let isOutside : Approx → Bool := fun | .float (.finite x) _ _ => abs x > binary16.greatest | _ => true
    if all.any isOutside then if isEarly then .error (.argumentsOf name) else .ok (.scalar .u32 (.any .u32))
    else
      let bits : Approx → Bits := fun
        | .float x range _ => .ofFloat binary16 (x.exact.nearest binary16) (range.bind (roundedRange binary16))
        | _ => .ofFloat binary16 (.nan none) none
      -- Where one component can be outside, the whole result can be any number, not only its half of the bits.
      let canBeOutside : Approx → Bool := fun | .float _ (some i) _ => i.low < -binary16.greatest || binary16.greatest < i.high | _ => true
      if !isEarly && all.any canBeOutside then match scalarOf .u32 (.join (all.map bits)) with
        | .int n _ _ => .ok (.scalar .u32 (.int n Scalar.u32.range.1 Scalar.u32.range.2))
        | _ => .ok (.scalar .u32 (.any .u32))
      else packed (all.map bits)
  | "unpack4x8snorm", [.scalar _ x] => unpack 8 127 true x
  | "unpack4x8unorm", [.scalar _ x] => unpack 8 255 false x
  | "unpack2x16snorm", [.scalar _ x] => unpack 16 32767 true x
  | "unpack2x16unorm", [.scalar _ x] => unpack 16 65535 false x
  -- “Unpack e into a vec4<i32> with sign extension.” “Unpack e into a vec4<u32> with zero extension.”
  | "unpack4xI8", [.scalar _ x] => spread true .i32 x
  | "unpack4xU8", [.scalar _ x] => spread false .u32 x
  -- “Component i of the result is the f32 representation of v, where v is the interpretation of bits 16×i through 16×i + 15 of e as an IEEE-754
  -- binary16 value.”
  | "unpack2x16float", [.scalar _ x] => do
    let all ← ((bitsOf .u32 x).split 16).mapM fun f => match f.toFloat binary16 with
      | .float v range _ => finish isEarly v (range.map (flushed binary16))
      | x => .ok x
    return .vec .f32 all
  -- “e1 and e2 are interpreted as vectors with four 8-bit unsigned integer components. Return the unsigned integer dot product of these two
  -- vectors.” “Each component is sign-extended to i32 before performing the multiply, and then the add operations are done in WGSL i32”.
  | "dot4U8Packed", [.scalar _ a, .scalar _ b] => .ok (.scalar .u32 (dot false a b))
  | "dot4I8Packed", [.scalar _ a, .scalar _ b] => .ok (.scalar .i32 (dot true a b))
  | _, _ => .error (.unsupported s!"the function {name}")
where
  dot (isSigned : Bool) (a b : Approx) : Approx :=
    let all (x : Approx) := ((bitsOf .u32 x).split 8).map (·.toInt isSigned)
    -- No sum of four such products is outside of the type.
    let (n, low, high) := ((all a).zip (all b)).foldl (init := ((0, 0, 0) : Int × Int × Int)) fun sum ((x, a, b), (y, c, d)) =>
      let ends := [a * c, a * d, b * c, b * d]
      (sum.1 + x * y, sum.2.1 + ends.foldl min (a * c), sum.2.2 + ends.foldl max (a * c))
    .int n low high

end Shaders.Wgsl
