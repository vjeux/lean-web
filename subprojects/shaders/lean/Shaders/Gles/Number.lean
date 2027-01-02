import Shaders.Gles.Table
import Shaders.Wgsl.Texel

/-!
# Numbers of components

What the bits of a component stand for, and which bits a number becomes (OpenGL ES 3.0, §2.1.1 to §2.1.6). A number in brackets is that of a sentence of OpenGL ES 3.0.
-/

namespace Shaders.Gles

open Raster.Real
open Shaders.Wgsl (Approx Extended Code roundNearest roundedRange)

/-- The format of a number of so many bits: 32 and 16 with a sign, 11 and 10 without one [2.1.2/1; 2.1.3/1; 2.1.4/1]. -/
def floatFormat (bits : Nat) : Format := match bits with
  | 16 => binary16
  | 11 => ⟨5, 6⟩
  | 10 => ⟨5, 5⟩
  | _ => binary32

/-- Whether floating point numbers of so many bits have a sign. -/
def hasSign (bits : Nat) : Bool := bits = 32 ∨ bits = 16

/-- A number on its way between memory and a texel, with the least and the greatest one that it can be. What is a quotient stays one, so that nothing is lost where the text loses nothing. -/
inductive Number where
  | over (n low high : Int) (d : Nat)
  | finite (x low high : Dyadic)
  | integer (n low high : Int)
  | infinity (isNegative : Bool)
  | nan
  /-- Nobody has given it. -/
  | anything
deriving DecidableEq, Repr, Inhabited

/-- The greatest integer of a normalized component, which stands for 1. -/
def Kind.most (k : Kind) (bits : Nat) : Nat := if k = .signedNormalized then 2 ^ (bits - 1) - 1 else 2 ^ bits - 1

/-- The least number of a normalized component. -/
def Kind.least (k : Kind) : Int := if k = .signedNormalized then -1 else 0

/-- The integer that some bits are, in two's complement if it has a sign [2.1.6/8]. -/
def ofTwos (isSigned : Bool) (bits n : Nat) : Int := if isSigned ∧ n ≥ 2 ^ (bits - 1) then (n : Int) - 2 ^ bits else n

/-- The number that some bits stand for. An integer that is normalized is a part of the greatest one, and the least one of those with a sign is -1 as the one behind it [2.1.6/1 to 9; 2.1.6.1/1 to 10]. Those of
a floating point number [2.1.2/2, 3, 6 to 10; 2.1.3/2 to 4, 7 to 9, 15; 2.1.4/2, 3, 6 to 8, 14] can be an infinity or none [2.1.1/10; 2.1.2/4, 5; 2.1.3/5, 6; 2.1.4/4, 5]; one that is subnormal is kept or becomes
0 [2.1.1/14; 2.1.2/12; 2.1.3/17; 2.1.4/16]. -/
def Number.ofBits (k : Kind) (bits n : Nat) : Number := match k with
  | .unsignedInteger => .integer n n n
  | .signedInteger => let i := ofTwos true bits n; .integer i i i
  | .unsignedNormalized => .over n n n (k.most bits)
  | .signedNormalized => let i := max (ofTwos true bits n) (-(k.most bits : Int)); .over i i i (k.most bits)
  | .float =>
    let f := floatFormat bits
    match f.ofBits n with
    | some x => if f.isSubnormal x then .finite x (Raster.Real.least 0 x) (greatest 0 x) else .finite x x x
    | none => if n % 2 ^ f.fractionBits = 0 then .infinity (hasSign bits && n.testBit (bits - 1)) else .nan

/-- The integers for floating point numbers, in the order of the numbers: their bits, and those of a negative one without the sign and negated. -/
private def codeOf (bits : Nat) (x : Dyadic) : Int :=
  let n := (floatFormat bits).bitsOf x
  if hasSign bits ∧ n ≥ 2 ^ (bits - 1) then -((n : Int) - 2 ^ (bits - 1)) else n

private def infinite (bits : Nat) : Int := let f := floatFormat bits; (2 ^ f.exponentBits - 1) * 2 ^ f.fractionBits

/-- Equations 2.3 and 2.4: of the two integers beside a number the nearer one, or the other one [2.1.6.2/1, 2, 5 to 9]. -/
private def toNormalized (k : Kind) (bits : Nat) (x : Number) : Code :=
  let most : Int := k.most bits
  match x with
  | .over n low high d =>
    let of (n : Int) : Int := max (k.least * d) (min d n) * most
    ⟨(2 * of n + d) / (2 * d), of low / d, -(-(of high) / d)⟩
  | .finite x low high =>
    let of (x : Dyadic) : Dyadic := greatest (k.least : Dyadic) (Raster.Real.least 1 x) * (most : Dyadic)
    ⟨roundEven (of x), floor (of low), ceil (of high)⟩
  | .integer n low high => let of (n : Int) : Int := max k.least (min 1 n) * most; ⟨of n, of low, of high⟩
  | .infinity isNegative => .point (if isNegative then k.least * most else most)
  | .nan | .anything => ⟨0, k.least * most, most⟩

/-- A number in a shorter floating point format [3.8.3.2/1]. Of one without a sign, what is less than 0 becomes 0, and what is greater than its greatest finite number becomes that [2.1.3/12 to 14; 2.1.4/11 to 13]; it is
the nearest one, or the one before it on the way to 0 [2.1.3/10, 11; 2.1.4/9, 10]. Of those with a sign the text says no rounding: a number between two becomes one of them, and one that is too great the
greatest, or an infinity. -/
private def toFloat (bits : Nat) (x : Number) : Code :=
  let f := floatFormat bits
  let limited (x : Dyadic) : Dyadic := if hasSign bits then x else greatest 0 x
  let code := codeOf bits
  let below (x : Dyadic) : Int := let y := f.down (limited x); if y < -f.greatest then -infinite bits else code (Raster.Real.least y f.greatest)
  let above (x : Dyadic) : Int := let y := f.up (limited x); if y > f.greatest then if hasSign bits then infinite bits else code f.greatest else code (greatest y (-f.greatest))
  let within (x : Dyadic) : Int := code (greatest (-f.greatest) (Raster.Real.least f.greatest (f.nearest (limited x))))
  match x with
  | .finite x low high => ⟨within x, below low, above high⟩
  | .integer n low high => ⟨within n, below low, above high⟩
  | .over n low high d => let of (n : Int) := quotient 64 (n : Dyadic) (d : Dyadic); ⟨within (of n).middle, below (of low).low, above (of high).high⟩
  | .infinity isNegative => .point (if !isNegative then infinite bits else if hasSign bits then -infinite bits else 0)
  | .nan | .anything => ⟨0, if hasSign bits then -infinite bits else 0, infinite bits⟩

/-- A number as a component keeps it, as an integer between two others: it is brought between the least and the greatest one that the component can have [3.8.3/12 to 14, 16; 3.8.3.2/45, 46]. -/
def Component.store (c : Component) (x : Number) : Code := match c.kind with
  | .unsignedNormalized | .signedNormalized => toNormalized c.kind c.bits x
  | .float => toFloat c.bits x
  | k =>
    let (least, most) : Int × Int := if k = .signedInteger then (-2 ^ (c.bits - 1), 2 ^ (c.bits - 1) - 1) else (0, 2 ^ c.bits - 1)
    match x with
    | .integer n low high => let of (n : Int) : Int := max least (min most n); ⟨of n, of low, of high⟩
    | _ => ⟨0, least, most⟩

/-- How many bits a component really has: as many as its format says, in a profile; at least as many [3.8.3.1/2]; or any number of them, where only a base format was asked for [3.8.3/27]. Which of these it is hangs on nothing but the
format of an image [3.8.3.2/30, 31]. -/
inductive Allocation where
  | exactly
  | atLeast
  | any
deriving DecidableEq, Repr, Inhabited

/-- A number that is known to be between two, as a shader gets it. -/
def nearly (x : Dyadic) (range : Interval) : Approx := .float (roundNearest binary32 x) (roundedRange binary32 range) none

/-- The number that a component has [2.1.6.1/3, 6]. With more bits than its format has, one that is neither at the end nor 0 is one of its two neighbors there [2.1.6.2/5, 8]. The farthest of these has one more bit: `n` of `most` is at
`2 * n + n / most` of the `2 * most + 1` steps that there are then. -/
def Component.read (c : Component) (a : Allocation) (code : Code) : Approx := match c.kind with
  | .unsignedInteger | .signedInteger => .int code.value code.low code.high
  | .float =>
    let number (n : Int) : Option Dyadic := (floatFormat c.bits).ofBits (if n < 0 then 2 ^ (c.bits - 1) + n.natAbs else n.toNat)
    match number code.value, number code.low, number code.high with
    | some x, some low, some high =>
      let f := floatFormat c.bits
      let low := if f.isSubnormal low then least 0 low else low
      let high := if f.isSubnormal high then greatest 0 high else high
      .float (.finite x) (some ⟨low, high⟩) none
    | some x, _, _ => .float (.finite x) none none
    -- An infinity or a NaN that somebody has given: what comes of it the text leaves open [2.1.1/11, 13; 2.1.2/11; 2.1.3/16; 2.1.4/15].
    | none, _, _ => .float (if code.value.natAbs % 2 ^ (floatFormat c.bits).fractionBits = 0 then .infinity (code.value < 0) else .nan none) none none
  | k =>
    let most := k.most c.bits
    let of (n : Int) : Interval := quotient 64 (n : Dyadic) (most : Dyadic)
    let isEnd : Bool := code.low = code.high ∧ (code.value = 0 ∨ code.value = most ∨ code.value = -most)
    let range : Interval :=
      if isEnd ∨ a = .exactly then (of code.low).hull (of code.high)
      else if a = .any then ⟨k.least, 1⟩
      else
        let n := code.value.natAbs
        let far : Nat := if code.low = code.high then max n (most - n) else most
        let step := (quotient 64 (far : Dyadic) ((most * (2 * most + 1) : Nat) : Dyadic)).high
        ⟨greatest k.least ((of code.low).low - step), least 1 ((of code.high).high + step)⟩
    nearly (of code.value).middle range

/-! ## A shared exponent -/

/-- The number of bits of a mantissa, the bias, and the greatest exponent [3.8.3.2/9]. -/
def mantissaBits : Nat := 9
def exponentBias : Int := 15
def mostExponent : Int := 31

/-- The greatest number with a shared exponent [3.8.3.2/8]. -/
def sharedMost : Dyadic := scaled (2 ^ mantissaBits - 1) (mostExponent - exponentBias - mantissaBits)

/-- The number of a mantissa with an exponent [3.7.2.2/61 to 69; 3.8.17/1 to 5]. -/
def ofShared (mantissa exponent : Nat) : Dyadic := scaled mantissa (exponent - exponentBias - mantissaBits)

/-- Three numbers as they are with one exponent: three mantissas and the exponent by the steps of the text, and then the numbers of these [3.8.3.2/2 to 7, 10 to 22]. What is given in this form stays [3.8.3.2/23]. -/
def toShared (numbers : List Number) : List Number :=
  let taken : Number → Option Dyadic
    | .finite x _ _ => some x
    | .nan => some 0
    | .infinity isNegative => some (if isNegative then 0 else sharedMost)
    | _ => none
  match numbers.mapM taken with
  | none => numbers.map fun _ => .anything
  | some all =>
    let clamped := all.map fun x => greatest 0 (least sharedMost x)
    -- `exponent` is the whole part of the logarithm.
    let preliminary : Int := max (-exponentBias - 1) ((exponent (clamped.foldl greatest 0)).getD (-exponentBias - 1)) + 1 + exponentBias
    let share (x : Dyadic) (e : Int) : Int := floor (x * twoTo (-(e - exponentBias - mantissaBits)) + twoTo (-1))
    let refined := if share (clamped.foldl greatest 0) preliminary < 2 ^ mantissaBits then preliminary else preliminary + 1
    clamped.map fun x => let y := ofShared (share x refined).toNat refined.toNat; .finite y y y

end Shaders.Gles
