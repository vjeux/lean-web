import Shaders.Wgsl.Float
import Shaders.Wgsl.Gen.Grammar
import Shaders.Wgsl.Profile

/-!
# Literals and conversions

What a literal stands for (WGSL §3.5), and what becomes of a scalar in another type (§15.7.6, §17.1.2).
-/

namespace Shaders.Wgsl

open Raster.Real

/-! ## Numeric literals (§3.5.2) -/

/-- Some digits of a base, without their point, and how many of them are behind it. -/
private def digitsAndPlaces (base : Nat) (text : List Char) : Nat × Nat × Nat :=
  let (before, after) := text.span (· ≠ '.')
  let all := (before ++ after.drop 1).map fun c =>
    if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  (all.foldl (fun n d => n * base + d) 0, after.length - 1, (all.dropWhile (· = 0)).length)

/-- An exponent, with its sign if it has one. -/
private def exponentOf (text : List Char) : Int := match text with
  | '-' :: rest => -digits rest
  | '+' :: rest => digits rest
  | rest => digits rest
where
  digits (text : List Char) : Int := text.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat : Nat)) 0

/-- The significands that a literal can stand for: “Let truncated_significand be the same as significand except each digit to the right of the 20th
significant digit is replaced with 0. Let truncated_significand_next be the same as significand except: the 20th significant digit is
incremented by 1, and carries are propagated to the left as needed needed to ensure each digit remains in the range 0 through 9, and each digit
to the right of the 20th significant digit is replaced with 0. Set effective_significand to either truncated_significand or
truncated_significand_next. This is an implementation choice.” The digits behind the last one that is not 0 do not count. -/
private def effective (base kept count n : Nat) : Nat × Nat :=
  let unit := base ^ (count - kept)
  if count ≤ kept ∨ n % unit = 0 then (n, n) else (n / unit * unit, (n / unit + 1) * unit)

/-- Bounds of a floating point literal without its suffix; none if it is greater than any number of a type. -/
private def literalBounds (text : List Char) : Option Interval :=
  let isHex := (text.drop 1).head?.any (· ∈ ['x', 'X'])
  let mark := if isHex then ['p', 'P'] else ['e', 'E']
  let (significand, exponent) := (if isHex then text.drop 2 else text).span (· ∉ mark)
  let base := if isHex then 16 else 10
  let (n, places, count) := digitsAndPlaces base significand
  let e := exponentOf (exponent.drop 1)
  let (low, high) := effective base (if isHex then 16 else 20) count n
  if n = 0 then some (.point 0)
  else if isHex then
    -- “multiplied by 2 to the power of the exponent”
    if e > 100000 then none else if e < -100000 then some ⟨0, twoTo (-2000)⟩
    else some ⟨scaled low (e - 4 * places), scaled high (e - 4 * places)⟩
  else
    -- “multiplied by 10 to the power of the exponent”
    let e := e - places
    if e + count > 5000 then none
    else if e + count < -5000 then some ⟨0, twoTo (-2000)⟩
    else if e ≥ 0 then some ⟨(low * 10 ^ e.toNat : Nat), (high * 10 ^ e.toNat : Nat)⟩
    else
      let power : Dyadic := (10 ^ (-e).toNat : Nat)
      some ((quotient 256 (low : Dyadic) power).hull (quotient 256 (high : Dyadic) power))

/-- How many bits a hexadecimal number needs behind its first 1: those of its whole part, and those behind the point up to the last 1. -/
private def bitsBehindFirst (significand : List Char) : Nat :=
  let (before, after) := significand.span (· ≠ '.')
  let bits (text : List Char) : List Bool := text.flatMap fun c =>
    let d := if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
    [3, 2, 1, 0].map d.testBit
  let whole := (bits before).dropWhile (!·)
  let part := ((bits (after.drop 1)).reverse.dropWhile (!·)).reverse
  (whole.length + (if whole.isEmpty then part.dropWhile (!·) else part).length) - 1

/-! ## Conversions (§15.7.6) -/

/-- “Numeric scalar conversion to floating point”: “If X is exactly representable in the destination type T, then XOut is the value in T equal to X.”
“If X lies between two adjacent finite values in T, then XOut is one of those two values.” “Otherwise, X lies outside the finite range of the
destination type: A shader-creation error results if the expression for X is a const-expression. A pipeline-creation error results if the
expression for X is an override-expression.” “Otherwise, set XOut to the infinity value of destination type T, with the same sign as X'.” -/
def toFloat (f : Format) (isEarly : Bool) (value : Exact) (range : Option Interval) : Evaluated Approx := match value with
  | .between i =>
    if isEarly ∧ (i.high < -f.greatest ∨ f.greatest < i.low) then .error .notRepresentable
    else finish isEarly (value.nearest f) (range.bind (preserved f))
  | _ => finish isEarly (value.nearest f) none

/-- “Scalar floating point to integral conversion”: “If X is a NaN, the result is an indeterminate value in T. If X is exactly representable in the
target type T, then the result is that value. Otherwise, the result is the value in T closest to truncate(X) and also exactly representable in
the original floating point type.” -/
def toInteger (f : Format) (to : Scalar) (value : Extended) (range : Option Interval) : Approx :=
  let least := ceil (f.up (to.range.1 : Dyadic))
  let greatest := floor (f.down (to.range.2 : Dyadic))
  let of (x : Dyadic) : Int := max least (min greatest (truncate x))
  let n := match value with
    | .finite x => of x
    | .infinity isNegative => if isNegative then least else greatest
    | .nan _ => 0
  match range with
  | some i => .int n (of i.low) (of i.high)
  | none => .int n to.range.1 to.range.2

/-- What a scalar is in another type, as the constructors of §17.1.2 make it, and as an automatic conversion does. -/
def convertScalar (isEarly : Bool) (from_ to : Scalar) (x : Approx) : Evaluated Approx :=
  if from_ = to then .ok x
  else match x, to.format? with
    -- “If T is bool, the result is 1.0f if e is true and 0.0f otherwise.” “If T is bool, the result is 1u if e is true and 0u otherwise.”
    | .bool b isSure, some _ => .ok (.float (.finite (if b then 1 else 0)) (some (if isSure then .point (if b then 1 else 0) else ⟨0, 1⟩)) none)
    | .bool b isSure, none =>
      let n : Int := if b then 1 else 0
      .ok (if isSure then .ofInt n else .int n 0 1)
    | .int n low high, some f => toFloat f isEarly (.between (.point (n : Dyadic))) (some ⟨(low : Dyadic), (high : Dyadic)⟩)
    | .int n low high, none => match to with
      -- “Otherwise this is a boolean coercion. The result is false if e is a zero value (or -0.0 for floating point types) and true otherwise.”
      | .bool => .ok (.bool (n ≠ 0) (low = high ∨ 0 < low ∨ high < 0))
      | _ =>
        if from_ = .abstractInt then
          if to.range.1 ≤ n ∧ n ≤ to.range.2 then .ok (.int n (max low to.range.1) (min high to.range.2)) else .error .notRepresentable
        -- “this is a reinterpretation of bits (i.e. the result is the unique value in u32 that has the same bit pattern as e)”
        else if to.range.1 ≤ low ∧ high ≤ to.range.2 then .ok (.int n low high)
        else if low = high then .ok (.ofInt (wrap to n))
        else .ok (.int (wrap to n) to.range.1 to.range.2)
    | .float x range _, some f => toFloat f isEarly x.exact range
    | .float x range _, none => match to with
      -- Where the shader runs a subnormal number can count as 0, as the conformance suite has it (`docs/spec-issues/wgsl-subnormal-numbers-as-truth-values.md`).
      | .bool => .ok (.bool (!x.isZero) ((if isEarly then range else range.map (flushed (from_.format?.getD binary32))).any fun i => i = .point 0 ∨ !i.has 0))
      | _ => .ok (toInteger (from_.format?.getD binary32) to x range)

/-- The scalar that a numeric literal stands for, with its type. “When a numeric literal has a suffix, the literal denotes a value in a specific
concrete scalar type. Otherwise, the literal denotes a value one of the abstract numeric types defined below. In either case, the value denoted
by the literal is its mathematical value after conversion to the target type”. -/
def literalValue (token : Token) (text : String) (profile : Profile := .standard) : Evaluated (Scalar × Approx) :=
  let all := text.toList
  let last := all.getLast?.getD ' '
  let own := all.dropLast
  match token with
  | .true => .ok (.bool, .ofBool true)
  | .false => .ok (.bool, .ofBool false)
  | .decimal_int_literal_1 | .decimal_int_literal_2 | .hex_int_literal =>
    let (s, digits) := if last = 'i' then (Scalar.i32, own) else if last = 'u' then (.u32, own) else (.abstractInt, all)
    let isHex := (digits.drop 1).head?.any (· ∈ ['x', 'X'])
    let n : Int := (digitsAndPlaces (if isHex then 16 else 10) (if isHex then digits.drop 2 else digits)).1
    -- “An integer literal with a i or u suffix cannot be represented by the target type.”
    if n ≤ s.range.2 then .ok (s, .ofInt n) else .error (if s = .abstractInt then .abstractOverflow else .notRepresentable)
  | .decimal_float_literal_1 | .decimal_float_literal_2 | .decimal_float_literal_3 | .decimal_float_literal_4 | .decimal_float_literal_5 =>
    let (s, digits) := if last = 'f' then (Scalar.f32, own) else if last = 'h' then (.f16, own) else (.abstractFloat, all)
    match literalBounds digits, s.format? with
    -- “A decimal floating point literal with a f or h suffix overflows the target type.” But one whose nearest `f64` is the greatest number of the type is that number: WebGPU's suite writes the
    -- greatest `f32` as JavaScript does, `3.4028234663852886e+38f` (`docs/spec-issues/wgsl-greatest-literal.md`).
    | some i, some f =>
      let i : Interval := if f.greatest < i.low ∧ roundNearest binary64 i.middle = .finite f.greatest then .point f.greatest else i
      (toFloat f true (.between i) (some i)).map (s, ·)
    | _, _ => .error .notRepresentable
  | .hex_float_literal_1 | .hex_float_literal_2 | .hex_float_literal_3 =>
    -- An `f` is a digit where there is no exponent.
    let hasExponent := all.any (· ∈ ['p', 'P'])
    let (s, digits) := if hasExponent ∧ last = 'f' then (Scalar.f32, own) else if hasExponent ∧ last = 'h' then (.f16, own)
      else (.abstractFloat, all)
    match literalBounds digits, s.format? with
    | some i, some f =>
      -- docs/disagreements.md, `wgsl/small-hexadecimal-numbers`.
      if profile.cutsHexadecimals ∧ 64 < bitsBehindFirst ((digits.drop 2).takeWhile (· ∉ ['p', 'P'])) then .error .notRepresentable else
      let i : Interval := if profile.cutsHexadecimals then .point (binary64.down i.low) else i
      -- “A hexadecimal floating point literal with a f or h suffix overflows or cannot be exactly represented by the target type.”
      if (s ≠ .abstractFloat ∨ profile.exactHexadecimals) ∧ !(i.isPoint && f.has i.low) then .error .notRepresentable
      else (toFloat f true (.between i) (some i)).map (s, ·)
    | _, _ => .error .notRepresentable
  | _ => .error (.unsupported "a literal")

/-! ## Values of composite types -/

namespace Value

/-- The zero value of a type (§17.1.1): “Each concrete, constructible T has a unique zero value”. `structure?` gives the members of a structure. -/
def zeroWith (members : String → Option (List (String × Ty))) : (fuel : Nat) → Ty → Option Value
  | 0, _ => none
  | fuel + 1, t => match t with
    | .scalar s => some (.scalar s (.zero s))
    | .vec (.is n) (.is s) => some (.vec s (List.replicate n (.zero s)))
    | .mat (.is c) (.is r) (.is s) => some (.mat s (List.replicate c (List.replicate r (.zero s))))
    -- §7.3: “If the store type is an atomic type, the zero value is that of the underlying type (concrete integer scalar).”
    | .atomic of => zeroWith members fuel of
    | .array of (some (.is n)) => (zeroWith members fuel of).map fun v => .array (List.replicate n v)
    | .struct name => do
      let all ← members name
      return .struct (← all.mapM fun (m, t) => (zeroWith members fuel t).map (m, ·))
    | _ => none

/-- A value in the type that a feasible automatic conversion gives it (§6.1.2): “Such conversions are value-preserving, subject to limitations
described in § 15.7 Floating Point Evaluation.” -/
def convert (isEarly : Bool) : Ty → Value → Evaluated Value
  | .scalar to, .scalar s x => (convertScalar isEarly s to x).map (.scalar to)
  | .vec _ (.is to), .vec s all => (all.mapM (convertScalar isEarly s to)).map (.vec to)
  | .mat _ _ (.is to), .mat s columns => (columns.mapM fun (column : List Approx) => column.mapM (convertScalar isEarly s to)).map (.mat to)
  | .array of _, .array all => (all.mapM (convert isEarly of)).map .array
  -- The results of `frexp` and `modf` are structures of a type of its own for each type of their parts.
  | _, v => .ok v

/-- What the elements of a value are if it is indexed: components, columns, elements. -/
def elements : Value → List Value
  | .vec s all => all.map (.scalar s)
  | .mat s columns => columns.map (.vec s)
  | .array all => all
  | _ => []

/-- Whether all of its scalars are sure. -/
def isSure : Value → Bool
  | .scalar _ x => x.isSure
  | .vec _ all => all.all (·.isSure)
  | .mat _ columns => columns.all (·.all (·.isSure))
  | .array all => allSure all
  | .struct members => membersSure members
where
  allSure : List Value → Bool
    | [] => true
    | v :: rest => isSure v && allSure rest
  membersSure : List (String × Value) → Bool
    | [] => true
    | (_, v) :: rest => isSure v && membersSure rest

end Value

end Shaders.Wgsl
