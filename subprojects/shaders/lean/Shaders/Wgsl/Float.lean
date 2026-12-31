import Raster.Real.Elementary
import Shaders.Wgsl.Value

/-!
# The exact results of floating point operations

WGSL §15.7.1: “When evaluated inside its domain, an operation is defined in terms of an infinitely precise extended real intermediate result, which
is then converted to a floating point result, via rounding.” Here are the intermediate results, as close bounds of a real number, and the way
from there to a value of the type (§15.7.3).
-/

namespace Shaders.Wgsl

open Raster.Real

/-- An intermediate result. -/
inductive Exact where
  /-- A real number between two bounds. -/
  | between (is : Interval)
  | infinity (isNegative : Bool)
  /-- §15.7.1: “This occurs when an operation is evaluated on extended real inputs outside its domain. Such operations yield a NaN.” -/
  | nan
deriving Repr

namespace Extended

def exact : Extended → Exact
  | finite x => .between (.point x)
  | infinity isNegative => .infinity isNegative
  | nan _ => .nan

def neg : Extended → Extended
  | finite x => finite (-x)
  | infinity isNegative => infinity (!isNegative)
  | nan _ => nan none

def isNegative : Extended → Bool
  | finite x => x < 0
  | infinity isNegative => isNegative
  | nan _ => false

def isZero : Extended → Bool
  | finite x => x = 0
  | _ => false

end Extended

/-- An operation on real numbers. -/
structure Operation where
  /-- Bounds of its results for all numbers between bounds, if it is defined for each of them. -/
  bounds : List Interval → Option Interval
  /-- Its result where there are no such bounds: for infinities, for a NaN, and where a finite number has an infinite result or none. -/
  special : List Extended → Exact := fun _ => .nan

/-- How many binary digits behind the point the results of elementary functions have, which is far more than any type keeps. -/
def digits (f : Format) : Nat := if f.exponentBits ≤ 8 then 288 else 640

/-- Whether an infinite number is among some, and none is a NaN. -/
private def signs (all : List Extended) : Option (List Bool) := all.mapM fun
  | .nan _ => none
  | x => some x.isNegative

/-- `trunc(x ÷ y)`, as an integer. -/
private def truncatedQuotient (x y : Dyadic) : Int :=
  let q := x.toRat / y.toRat
  q.num.tdiv q.den

/-- `√(1 - x²)` for `x` from -1 to 1. -/
private def coside (p : Nat) (x : Dyadic) : Option Interval := sqrt p (1 - x * x)

/-- Bounds of a function that is nearly `x` around 0, where it is no further from `x` than `|x|³`: with a number of digits behind the point that is always the same, nothing
would be left of a small number. -/
private def nearZero (g : Dyadic → Option Interval) (x : Dyadic) : Option Interval :=
  if abs x < twoTo (-64) then let cube := abs (x * x * x); some ⟨x - cube, x + cube⟩ else g x

/-- So many digits that `√(x² + 1)` is more than `x` in them. -/
private def digitsOfRoot (p : Nat) (x : Dyadic) : Nat := p + 2 * ((exponent x).getD 0).toNat

/-- The operations whose exact results are needed: those of which §15.7.4.1 says more than an expression that is as accurate. Operators are called by
their signs, and the negation `neg`. -/
def operation (f : Format) (name : String) : Option Operation :=
  let p := digits f
  let count := f.fractionBits + 40
  match name with
  | "+" => some {
      bounds := fun | [a, b] => some (a.add b) | _ => none
      special := fun
        | [.infinity a, .infinity b] => if a = b then .infinity a else .nan
        | [.infinity a, .finite _] | [.finite _, .infinity a] => .infinity a
        | _ => .nan }
  | "-" => some {
      bounds := fun | [a, b] => some (a.sub b) | _ => none
      special := fun
        | [.infinity a, .infinity b] => if a ≠ b then .infinity a else .nan
        | [.infinity a, .finite _] => .infinity a
        | [.finite _, .infinity a] => .infinity (!a)
        | _ => .nan }
  | "*" => some {
      bounds := fun | [a, b] => some (a.mul b) | _ => none
      special := fun
        | [a, b] => match signs [a, b] with
          | some [m, n] => if a.isZero ∨ b.isZero then .nan else .infinity (m != n)
          | _ => .nan
        | _ => .nan }
  -- §15.7.1: “Division by zero. This occurs when an operation on finite operands is defined as having an exact infinite result.”
  | "/" => some {
      bounds := fun | [a, b] => if b.has 0 then none else some (a.div count b) | _ => none
      special := fun
        | [.nan _, _] | [_, .nan _] | [.infinity _, .infinity _] => .nan
        | [.finite _, .infinity _] => .between (.point 0)
        | [a, b] => if a.isZero then .nan else .infinity (a.isNegative != b.isNegative)
        | _ => .nan }
  -- “If T is a floating point type: Result equals: e1 - e2 * trunc(e1 ÷ e2)”
  | "%" => some {
      bounds := fun
        | [⟨a, b⟩, ⟨c, d⟩] => if a = b ∧ c = d ∧ c ≠ 0 then some (.point (a - c * (truncatedQuotient a c : Dyadic))) else none
        | _ => none }
  | "neg" => some {
      bounds := fun | [a] => some a.neg | _ => none
      special := fun | [a] => a.neg.exact | _ => .nan }
  | "abs" => some {
      bounds := fun | [a] => some a.abs | _ => none
      special := fun | [.infinity _] => .infinity false | _ => .nan }
  | "ceil" => some (whole ceil)
  | "floor" => some (whole floor)
  | "trunc" => some (whole truncate)
  -- “Result is the integer k nearest to e, as a floating point value. When e lies halfway between integers k and k + 1, the result is k when k is
  -- even, and k + 1 when k is odd.”
  | "round" => some (whole roundEven)
  -- “Result is: 1 when e > 0; 0 when e = 0; -1 when e < 0”
  | "sign" => some {
      bounds := fun | [a] => some (a.rising fun x => if 0 < x then 1 else if x < 0 then -1 else 0) | _ => none
      special := fun | [.infinity a] => .between (.point (if a then -1 else 1)) | _ => .nan }
  -- “Returns clamp(e, 0.0, 1.0).”
  | "saturate" => some {
      bounds := fun | [a] => some (a.rising fun x => least (greatest x 0) 1) | _ => none
      special := fun | [.infinity a] => .between (.point (if a then 0 else 1)) | _ => .nan }
  -- “Returns 1.0 if edge ≤ x, and 0.0 otherwise.”
  | "step" => some {
      bounds := fun
        | [edge, x] => some (if edge.high ≤ x.low then .point 1 else if x.high < edge.low then .point 0 else ⟨0, 1⟩)
        | _ => none
      special := fun
        | [edge, x] => .between (.point (if compareBy "<=" (edge.compare x) then 1 else 0))
        | _ => .nan }
  -- “Returns e2 if e1 is less than e2, and e1 otherwise.” “Returns e2 if e2 is less than e1, and e1 otherwise.”
  | "max" => some {
      bounds := fun | [a, b] => some ⟨greatest a.low b.low, greatest a.high b.high⟩ | _ => none
      special := fun | [a, b] => (if a.compare b = some .lt then b else a).exact | _ => .nan }
  | "min" => some {
      bounds := fun | [a, b] => some ⟨least a.low b.low, least a.high b.high⟩ | _ => none
      special := fun | [a, b] => (if b.compare a = some .lt then b else a).exact | _ => .nan }
  -- “If T is a floating-point type, then the result is either min(max(e, low), high), or the median of the three values e, low, high.”
  | "clamp" => some {
      bounds := fun
        | [e, low, high] => some ⟨least (greatest e.low low.low) high.low, least (greatest e.high low.high) high.high⟩
        | _ => none
      special := fun
        | [e, low, high] =>
          let above := if e.compare low = some .lt then low else e
          (if high.compare above = some .lt then high else above).exact
        | _ => .nan }
  -- “Returns the reciprocal of sqrt(e).”
  | "inverseSqrt" => some {
      bounds := fun
        | [a] => if a.low ≤ 0 then none else
          a.fallingBounds fun x => (sqrt p x).map fun root => (Interval.point 1).div count root
        | _ => none
      special := fun
        | [.infinity false] => .between (.point 0)
        | [.finite x] => if x = 0 then .infinity false else .nan
        | _ => .nan }
  | "sqrt" => some {
      bounds := fun | [a] => a.sqrt p | _ => none
      special := fun | [.infinity false] => .infinity false | _ => .nan }
  -- “Returns the natural exponentiation of e1 (e.g. e^e1).” “Returns 2 raised to the power e (e.g. 2^e).”
  | "exp" => some (power (exp p))
  | "exp2" => some (power (exp2 p))
  -- “Returns the natural logarithm of e.” “Returns the base-2 logarithm of e.”
  | "log" => some (logarithm (ln p))
  | "log2" => some (logarithm (log2 p))
  -- “Returns e1 raised to the power e2.” The domain of §17.5.46 leaves out a negative number, a power of 1 that is infinite and an infinite number to the power of 0: “This rule arises from the fact the result may
  -- be computed as exp2(y * log2(x)).” It has the pair of 0 and 0, where that formula has none, and IEEE 754-2019 says in clause 9.2.1 that a power of 0 is 1 for every number, without an exception.
  | "pow" => some {
      bounds := fun
        | [x, y] => if x.low < 0 then none else if y.low = 0 ∧ y.high = 0 then some (.point 1) else if x.low = 0 then none else do
          -- Of so great a power nothing is left but whether it is far more or far less than any number.
          let e := y.mul (← x.log2 p)
          let far : Dyadic := twoTo 20
          Interval.exp2 p ⟨greatest (-far) (least far e.low), greatest (-far) (least far e.high)⟩
        | _ => none
      special := fun
        | [.nan _, _] | [_, .nan _] => .nan
        | [x, y] =>
          let zeroIf (is : Bool) : Exact := if is then .between (.point 0) else .infinity false
          if x.isNegative then .nan
          -- 0 to a positive power is 0, and to a negative one a division by zero.
          else if x.isZero then zeroIf !y.isNegative
          else match x with
            -- One of the two is infinite.
            | .finite a => if a = 1 then .nan else zeroIf (decide (1 < a) == y.isNegative)
            | _ => if y.isZero then .nan else zeroIf y.isNegative
        | _ => .nan }
  -- “Returns the sine of e, where e is in radians.” “Returns the cosine of e, where e is in radians.”
  | "sin" => some { bounds := fun | [a] => if a.abs.high < twoTo (-64) then a.risingBounds (nearZero fun _ => none) else a.sin p | _ => none }
  | "cos" => some { bounds := fun | [a] => a.cos p | _ => none }
  | "atan" => some {
      bounds := fun | [a] => a.risingBounds (nearZero fun x => some (arctan p x)) | _ => none
      special := fun
        | [.infinity a] => .between (let half := ((pi p).overNat 2).interval p; if a then half.neg else half)
        | _ => .nan }
  -- “Returns an angle, in radians, in the interval [-π, π] whose tangent is y÷x. The quadrant selected by the result depends on the signs of y and
  -- x.” At the origin, where “The error in the result is unbounded”, it is 0 here.
  | "atan2" => some {
      bounds := fun | [y, x] => Interval.arctan2 p y x | _ => none
      special := fun
        | [.finite _, .finite _] => .between (.point 0)
        | [.nan _, _] | [_, .nan _] => .nan
        -- An infinity is further than every finite number, and as far as another one.
        | [y, x] =>
          let side : Extended → Dyadic
            | .infinity a => if a then -1 else 1
            | _ => 0
          match arctan2 p (side y) (side x) with
          | some angle => .between angle
          | none => .nan
        | _ => .nan }
  -- “approximates x with -π/2 ≤ x ≤ π/2, such that sin(x) = e.” “approximates x with 0 ≤ x ≤ π, such that cos(x) = e.”
  | "asin" => some {
      bounds := fun
        | [a] => if a.low < -1 ∨ 1 < a.high then none else
          a.risingBounds <| nearZero fun x => (coside p x).bind fun side => Interval.arctan2 p (.point x) side
        | _ => none }
  | "acos" => some {
      bounds := fun
        | [a] => if a.low < -1 ∨ 1 < a.high then none else
          a.fallingBounds fun x => (coside p x).bind fun side => Interval.arctan2 p side (.point x)
        | _ => none }
  -- “Returns the inverse hyperbolic sine (sinh⁻¹) of y, as a hyperbolic angle.” It is ln (y + √(y² + 1)), and of a negative number the same with the other sign.
  | "asinh" => some {
      bounds := fun
        | [a] => a.risingBounds <| nearZero fun x =>
          let of (x : Dyadic) : Option Interval := (sqrt (digitsOfRoot p x) (x * x + 1)).bind fun root => ((Interval.point x).add root).ln p
          if x < 0 then (of (-x)).map (·.neg) else of x
        | _ => none
      special := fun | [.infinity a] => .infinity a | _ => .nan }
  -- “Returns the inverse hyperbolic cosine (cosh⁻¹) of x, as a hyperbolic angle.” “Interval [1, +∞]”. It is ln (x + √(x² - 1)).
  | "acosh" => some {
      bounds := fun
        | [a] => if a.low < 1 then none else
          a.risingBounds fun x => (sqrt (digitsOfRoot p x) (x * x - 1)).bind fun root => ((Interval.point x).add root).ln p
        | _ => none
      special := fun | [.infinity false] => .infinity false | _ => .nan }
  -- “approximates x such that tanh(y) = t”, which is ln ((1 + x) / (1 - x)) / 2, and infinite at the ends of its domain.
  | "atanh" => some {
      bounds := fun
        | [a] => if a.low ≤ -1 ∨ 1 ≤ a.high then none else
          a.risingBounds <| nearZero fun x => (((Interval.point (1 + x)).div p (.point (1 - x))).ln p).map fun i => i.mul (.point (twoTo (-1)))
        | _ => none
      special := fun
        | [.finite x] => if x = 1 then .infinity false else if x = -1 then .infinity true else .nan
        | _ => .nan }
  -- “Approximates the pure mathematical function (e^a − e^−a)÷2, but not necessarily computed that way.” “Approximates the pure mathematical function (e^a + e^−a)÷2, but
  -- not necessarily computed that way.”
  | "sinh" => some {
      bounds := fun | [a] => a.risingBounds <| nearZero fun x => do return ((← exp p x).sub (← exp p (-x))).mul (.point (twoTo (-1))) | _ => none
      special := fun
        | [.infinity a] => .infinity a
        | [.finite x] => .infinity (x < 0)
        | _ => .nan }
  | "cosh" => some {
      bounds := fun
        | [a] =>
          let of (x : Dyadic) : Option Interval := do return ((← exp p x).add (← exp p (-x))).mul (.point (twoTo (-1)))
          a.abs.risingBounds of
        | _ => none
      special := fun | [.nan _] => .nan | [_] => .infinity false | _ => .nan }
  -- “Approximates the pure mathematical function (e^a − e^−a) ÷ (e^a + e^−a)”, which is (1 - q) / (1 + q) for q = e^(-2a).
  | "tanh" => some {
      bounds := fun
        | [a] => a.risingBounds <| nearZero fun x =>
          let of (x : Dyadic) : Interval := match exp p (-2 * x) with
            | some q => ((Interval.point 1).sub q).div p ((Interval.point 1).add q)
            | none => .point 1
          some (if x < 0 then (of (-x)).neg else of x)
        | _ => none
      special := fun | [.infinity a] => .between (.point (if a then -1 else 1)) | _ => .nan }
  | _ => none
where
  /-- A function that makes an integer of a number, and never falls. -/
  whole (g : Dyadic → Int) : Operation := {
    bounds := fun | [a] => some (a.rising fun x => (g x : Dyadic)) | _ => none
    special := fun | [a] => a.exact | _ => .nan }
  power (g : Dyadic → Option Interval) : Operation := {
    -- Far below 0, where `g` says nothing, it is above 0 and less than any number of the type.
    bounds := fun
      | [a] => (a.risingBounds g).or (if a.low < 0 then (if a.high < 0 ∧ isTooGreat a.high then some (.point 0) else g a.high).map fun i => ⟨0, greatest i.high (twoTo (-2000))⟩ else none)
      | _ => none
    -- Of a number that is as great as this, the power is greater than any of the type, or less than any but 0.
    special := fun
      | [.nan _] => .nan
      | [x] => if x.isNegative then .between (.point 0) else .infinity false
      | _ => .nan }
  logarithm (g : Dyadic → Option Interval) : Operation := {
    bounds := fun | [a] => a.risingBounds g | _ => none
    special := fun
      | [.infinity false] => .infinity false
      | [x] => if x.isZero then .infinity true else .nan
      | _ => .nan }

/-! ## From the exact result to a value (§15.7.3) -/

/-- “Any inputs or outputs of operations listed in § 15.7.4 Floating Point Accuracy may be flushed to zero”, where “To flush to zero is to replace a
subnormal value for a floating point type with a zero value of that type.” -/
def flushed (f : Format) (i : Interval) : Interval :=
  if 0 < i.low ∧ i.low < f.leastNormal then ⟨0, i.high⟩
  else if i.high < 0 ∧ -f.leastNormal < i.high then ⟨i.low, 0⟩
  else i

/-- The nearest value of a type, as IEEE 754 rounds: “If 2^(EMAX(T)+1) ≤ X, then X' = +∞”, and “If MAX(T) < X < 2^(EMAX(T)+1), then either rounding
direction is used: X' is MAX(T) or +∞.” -/
def roundNearest (f : Format) (x : Dyadic) : Extended :=
  let y := f.nearest x
  if abs y > f.greatest then .infinity (y < 0) else .finite y

/-- Bounds of the values that numbers can be rounded to, and none if they can overflow. §15.7.4: “the smallest value in T greater than x, or the
largest value in T less than x. That is, the result may be rounded up or down”. “Other operations are
required to preserve subnormal numbers.” -/
def preserved (f : Format) (i : Interval) : Option Interval :=
  let r : Interval := ⟨f.down i.low, f.up i.high⟩
  if abs r.low > f.greatest ∨ abs r.high > f.greatest then none else some r

/-- The same for the operations of §15.7.4, whose results “may be flushed to zero”. -/
def roundedRange (f : Format) (i : Interval) : Option Interval := (preserved f i).map (flushed f)

/-- Bounds of the values of a type that are not further than an error from some numbers. -/
def withinError (f : Format) (error : Dyadic) (i : Interval) : Option Interval :=
  let r : Interval := ⟨f.up (i.low - error), f.down (i.high + error)⟩
  if r.high < r.low then roundedRange f i
  else if abs r.low > f.greatest ∨ abs r.high > f.greatest then none
  else some (flushed f r)

/-- “From X', compute the final value of the expression, X'', or detect a program error: If X' is an infinity or NaN, then by the Finite Math
Assumption: If the expression is a const-expression, generate a shader-creation error. If the expression is a override-expression, generate a
pipeline-creation error. Otherwise the expression is a runtime expression and X'' is an indeterminate value. Otherwise X'' = X'.” An
infinity and a NaN go on while a shader runs, as one of the values that are allowed. -/
def finish (isEarly : Bool) (value : Extended) (range : Option Interval) : Evaluated Approx := match value with
  | .finite _ => .ok (.float value range none)
  | _ => if isEarly then .error .floatOverflow else .ok (.float value none none)

/-- The value that is nearest to an exact result. -/
def Exact.nearest (f : Format) : Exact → Extended
  | .between i => roundNearest f i.middle
  | .infinity isNegative => .infinity isNegative
  | .nan => .nan none

/-- The exact result of an operation for some numbers. -/
def Operation.exact (o : Operation) (all : List Extended) : Exact :=
  match all.mapM fun | .finite x => some (Interval.point x) | _ => none with
  | some points => match o.bounds points with
    | some i => .between i
    | none => o.special all
  | none => o.special all

end Shaders.Wgsl
