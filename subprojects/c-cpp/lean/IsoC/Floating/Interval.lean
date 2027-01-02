import IsoC.Floating.Number

/-!
# Real numbers between bounds

What a mathematical function of C should give is a real number, of which one needs as many digits as it takes to round it. Here a real number is held between two whole numbers that count units of 2⁻ⁿ: every operation gives bounds that hold, whatever `n`
is, and a greater `n` gives closer ones. The series have a bound for what is left out of them.
-/

namespace IsoC.Floating

/-- All that lies between two bounds, both in units of 2⁻ⁿ for the `n` that an operation has. -/
structure Interval where
  lo : Int
  hi : Int
deriving Repr, Inhabited

namespace Interval

/-- A whole number divided by a power of two, upwards. -/
def ceilShift (x : Int) (k : Nat) : Int := -((-x) >>> k)

/-- The interval that a fraction is in. -/
def ofRatio (n : Nat) (numerator : Int) (denominator : Nat) : Interval :=
  let scaled := numerator * 2 ^ n
  ⟨scaled.fdiv denominator, -((-scaled).fdiv denominator)⟩

/-- An integer, exactly. -/
def ofInt (n : Nat) (x : Int) : Interval := ⟨x * 2 ^ n, x * 2 ^ n⟩

/-- A sum, the other sign, and a difference. -/
def add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Interval) : Interval := ⟨-a.hi, -a.lo⟩
def sub (a b : Interval) : Interval := ⟨a.lo - b.hi, a.hi - b.lo⟩

instance : Add Interval := ⟨add⟩
instance : Sub Interval := ⟨sub⟩
instance : Neg Interval := ⟨neg⟩

/-- All products of a number of the one and a number of the other, before the scale is set right. -/
def products (a b : Interval) : Int × Int :=
  let (p, q, r, s) := (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
  (min (min p q) (min r s), max (max p q) (max r s))

/-- A product, between the least and the greatest one that the ends have. -/
def mul (n : Nat) (a b : Interval) : Interval :=
  let (least, greatest) := products a b
  ⟨least >>> n, ceilShift greatest n⟩

/-- The quotient, where the second one is above zero or below it as a whole. -/
def div (n : Nat) (a b : Interval) : Interval :=
  let (a, b) := if b.hi < 0 then (a.neg, b.neg) else (a, b)
  if b.lo ≤ 0 then ⟨0, 0⟩
  else
    let down (x : Int) : Int := min ((x * 2 ^ n).fdiv b.lo) ((x * 2 ^ n).fdiv b.hi)
    let up (x : Int) : Int := max (-((-(x * 2 ^ n)).fdiv b.lo)) (-((-(x * 2 ^ n)).fdiv b.hi))
    ⟨down a.lo, up a.hi⟩

/-- Times a whole number. -/
def times (a : Interval) (k : Int) : Interval := if 0 ≤ k then ⟨a.lo * k, a.hi * k⟩ else ⟨a.hi * k, a.lo * k⟩

/-- Divided by a whole number. -/
def over (a : Interval) (k : Nat) : Interval := ⟨a.lo.fdiv k, -((-a.hi).fdiv k)⟩

/-- The same number with fewer digits, and with more. -/
def lower (a : Interval) (k : Nat) : Interval := ⟨a.lo >>> k, ceilShift a.hi k⟩
def raise (a : Interval) (k : Nat) : Interval := ⟨a.lo * 2 ^ k, a.hi * 2 ^ k⟩

/-- So many units more on both sides. -/
def widen (a : Interval) (k : Nat) : Interval := ⟨a.lo - k, a.hi + k⟩

/-- The square root of something that isn't negative. -/
def sqrt (n : Nat) (a : Interval) : Interval :=
  ⟨rootOf (a.lo.toNat * 2 ^ n), rootOf (a.hi.toNat * 2 ^ n) + 1⟩

/-- The greatest distance from zero. -/
def size (a : Interval) : Nat := max a.lo.natAbs a.hi.natAbs

/-! ## Series -/

/-- Σ xᵏ/k! from `k` on, for |x| ≤ 1: when a term is below a unit, twice as much is more than all that follow. -/
def expSeries (n : Nat) (x : Interval) : Interval :=
  let rec go : Nat → Nat → Interval → Interval → Interval
    | 0, _, _, sum => sum
    | fuel + 1, k, term, sum =>
      let term := (term.mul n x).over k
      let sum := sum + term
      if term.size ≤ 2 then sum.widen 4 else go fuel (k + 1) term sum
  go (n + 10) 1 (.ofInt n 1) (.ofInt n 1)

/-- eˣ for |x| ≤ 1. The argument is made small first, and the result is squared as often. -/
def expSmall (n : Nat) (x : Interval) : Interval :=
  let halvings := 4 + Nat.log2 (n + 1)
  let more := halvings + 10
  let w := n + more
  let small := expSeries w ((x.raise more).lower halvings)
  let whole := (List.range halvings).foldl (fun (own : Interval) _ => own.mul w own) small
  whole.lower more

/-- Σ ±x^(2k+1)/(2k+1) for |x| < 1/2, with changing signs for the arc tangent and without for the area tangent. -/
def tangentSeries (n : Nat) (isAlternating : Bool) (x : Interval) : Interval :=
  let square := x.mul n x
  let rec go : Nat → Nat → Interval → Interval → Interval
    | 0, _, _, sum => sum
    | fuel + 1, k, power, sum =>
      let power := power.mul n square
      let term := power.over (2 * k + 1)
      let sum := if isAlternating && k % 2 = 1 then sum - term else sum + term
      if power.size ≤ 2 then sum.widen 4 else go fuel (k + 1) power sum
  go (n + 10) 1 x x

/-- The area tangent and the arc tangent of 1/k. -/
def tangentOf (n : Nat) (isAlternating : Bool) (k : Nat) : Interval := tangentSeries n isAlternating (.ofRatio n 1 k)

/-- ln 2, by three area tangents. -/
def ln2 (n : Nat) : Interval :=
  let w := n + 8
  ((tangentOf w false 26).times 18 - (tangentOf w false 4801).times 2 + (tangentOf w false 8749).times 8).lower 8

/-- π, by two arc tangents. -/
def pi (n : Nat) : Interval :=
  let w := n + 8
  ((tangentOf w true 5).times 16 - (tangentOf w true 239).times 4).lower 8

/-- The natural logarithm of a fraction above zero. -/
def log (n : Nat) (numerator denominator : Nat) : Interval :=
  let k : Int := (Nat.log2 numerator : Int) - Nat.log2 denominator
  let shifted (k : Int) : Nat × Nat := if 0 ≤ k then (numerator, denominator * 2 ^ k.toNat) else (numerator * 2 ^ (-k).toNat, denominator)
  let (a, b) := shifted k
  -- Between about 0.7 and 1.4, so that a number near 1 is no difference of two others.
  let k := if 10 * a < 7 * b then k - 1 else if 14 * b < 10 * a then k + 1 else k
  let (a, b) := shifted k
  let series := (tangentSeries n false (.ofRatio n ((a : Int) - b) (a + b))).times 2
  if k = 0 then series
  else
    let more := Nat.log2 k.natAbs + 2
    series + ((ln2 (n + more)).times k).lower more

/-- The logarithm of everything between two bounds above zero. -/
def logOf (n : Nat) (a : Interval) : Interval := ⟨(log n a.lo.toNat (2 ^ n)).lo, (log n a.hi.toNat (2 ^ n)).hi⟩

/-- The arc tangent of something that isn't negative. -/
def atan (n : Nat) (x : Interval) : Interval :=
  let w := n + 8
  let x := x.raise 8
  let one := ofInt w 1
  let isGreat := one.lo < x.lo
  let x := if isGreat then one.div w x else x
  -- Three times the half of the angle.
  let x := (List.range 3).foldl (fun (x : Interval) _ => x.div w (one + (one + x.mul w x).sqrt w)) x
  let own := (tangentSeries w true x).times 8
  (if isGreat then (pi w).over 2 - own else own).lower 8

/-- Sine and cosine for |x| ≤ 2. -/
def sinCos (n : Nat) (x : Interval) : Interval × Interval :=
  let square := x.mul n x
  let rec go : Nat → Nat → Interval → Interval → Interval
    | 0, _, _, sum => sum
    | fuel + 1, k, term, sum =>
      let term := ((term.mul n square).over (k * (k + 1))).neg
      let sum := sum + term
      if term.size ≤ 2 then sum.widen 4 else go fuel (k + 2) term sum
  (go (n + 10) 2 x x, go (n + 10) 1 (.ofInt n 1) (.ofInt n 1))

/-- A number without the whole quarters of a turn in it: how many these are, and the rest, which is at most an eighth. -/
def quarters (n : Nat) (numerator : Int) (denominator : Nat) : Int × Interval :=
  let length := Nat.log2 (numerator.natAbs / denominator + 1) + 4
  let w := n + length
  let quarter := (pi w).over 2
  let x := ofRatio w numerator denominator
  let count := (2 * x.lo + quarter.lo).fdiv (2 * quarter.lo)
  (count, (x - quarter.times count).lower length)

/-- Sine and cosine of a fraction. -/
def sinCosOf (n : Nat) (numerator : Int) (denominator : Nat) : Interval × Interval :=
  let (count, rest) := quarters n numerator denominator
  let (s, c) := sinCos n rest
  match count.fmod 4 with
  | 0 => (s, c)
  | 1 => (c, s.neg)
  | 2 => (s.neg, c.neg)
  | _ => (c.neg, s)

/-- The same of π times a fraction. -/
def sinCosPi (n : Nat) (numerator : Int) (denominator : Nat) : Interval × Interval :=
  -- Half turns go by pairs, and quarters by themselves.
  let count := (4 * numerator + denominator).fdiv (2 * denominator)
  let rest := 2 * numerator - count * denominator
  let (s, c) := sinCos n ((pi n).mul n (.ofRatio n rest (2 * denominator)))
  match count.fmod 4 with
  | 0 => (s, c)
  | 1 => (c, s.neg)
  | 2 => (s.neg, c.neg)
  | _ => (c.neg, s)

end Interval

/-- Bounds with an exponent of their own: everything between `lo` and `hi` times 2 to it. -/
structure Bounds where
  interval : Interval
  exponent : Int
deriving Repr, Inhabited

namespace Bounds

/-- Bounds that are an interval as it is. -/
def of (n : Nat) (interval : Interval) : Bounds := ⟨interval, -n⟩

/-- eˣ for any x: the exponent takes what there is of ln 2 in it. -/
def exp (n : Nat) (x : Nat → Interval) : Bounds :=
  -- How great the argument is says how many digits more it has to have.
  let size := Nat.log2 ((x 4).size / 16 + 1) + 4
  let w := n + size
  let x := x w
  let unit := Interval.ln2 w
  let count := (2 * x.lo + unit.lo).fdiv (2 * unit.lo)
  ⟨Interval.expSmall n ((x - unit.times count).lower size), count - n⟩

end Bounds

/-! ## Rounding -/

/-- A bound in a format, as a number that isn't quite there: what lies behind it is never nothing. -/
def roundBound (format : Format) (mode : Mode) (isNegative : Bool) (magnitude : Nat) (exponent : Int) : Number × Exceptions :=
  if format.base = 2 then
    -- What is far below every number of the format need not be written out.
    let lowest := format.leastQuantum - 8
    if exponent + Nat.log2 magnitude + 1 < lowest then round format mode 0 ⟨isNegative, 1, lowest, true⟩
    else round format mode 0 ⟨isNegative, magnitude, exponent, true⟩
  else
    let limit : Int := 4 * (format.greatest - format.least) + 100
    let exponent := max (-limit - Nat.log2 magnitude) (min limit exponent)
    let (numerator, denominator) := fraction 2 magnitude exponent
    round format mode format.leastQuantum { ofFraction format.base format.precision isNegative numerator denominator with hasMore := true }

/-- The number that everything between two bounds is rounded to, if it is one. -/
def decided (format : Format) (mode : Mode) (own : Bounds) : Option (Number × Exceptions) :=
  let (lo, hi) := (own.interval.lo, own.interval.hi)
  let both (isNegative : Bool) (low high : Nat) : Option (Number × Exceptions) :=
    if high ≤ low then none
    else
      let a := roundBound format mode isNegative low own.exponent
      let b := roundBound format mode isNegative (high - 1) own.exponent
      if a.1 = b.1 then some a else none
  if 0 < lo then both false lo.toNat hi.toNat else if hi < 0 then both true hi.natAbs lo.natAbs else none

/-- A real number that is no number of a format, and not in the middle of two either: its bounds come closer until they say which one it is rounded to. Where that is never known, as it is a number of the format after all, this is the one that is
nearest. -/
def settled (format : Format) (mode : Mode) (bounds : Nat → Bounds) (rounds : Nat := 8) : Number × Exceptions :=
  let bits := if format.base = 2 then format.precision else 4 * format.precision
  let rec go : Nat → Nat → Number × Exceptions
    | 0, n =>
      let own := bounds n
      let middle := own.interval.lo + own.interval.hi
      if own.interval.lo ≤ 0 && 0 ≤ own.interval.hi then (.zero format, {})
      else ((roundBound format {} (middle < 0) middle.natAbs (own.exponent - 1)).1, {})
    | fuel + 1, n =>
      match decided format mode (bounds n) with
      | some found => found
      | none => go fuel (2 * n)
  go rounds (bits + 24)

/-- A number that is a little less or more than a given one, which has as many digits as the format at most (C23 F.10.1p9): a function that near zero differs from its argument only by the third power of it. -/
def besides (format : Format) (mode : Mode) (x : Number) (isLess : Bool) : Number × Exceptions :=
  match x with
  | .finite s c q =>
    let more := format.precision + 4
    let great := c * format.base ^ more
    round format mode 0 ⟨s, if isLess then great - 1 else great, q - more, true⟩
  | _ => (x, {})

end IsoC.Floating
