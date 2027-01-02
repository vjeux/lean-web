import Raster.Color.Icc.Curve

/-!
# Curves of several segments (ICC.1:2022, 10.16.2.2)

A curve of a Curve Set element has a value for every number, from −∞ to +∞. Break-points cut these into segments, and a segment has a formula, or samples with lines between them. `Raster.Color.Icc.Many` reads them from a tag.
-/

namespace Raster.Icc

open Real (Interval)

/-- A segment (Tables 59 to 61). -/
inductive Piece where
  /-- `(a * X + b) ^ γ + c` -/
  | power (g a b c : Rat)
  /-- `a * log10 (b * X ^ γ + c) + d` -/
  | logarithm (g a b c d : Rat)
  /-- `a * b ^ (c * X + d) + e` -/
  | exponential (a b c d e : Rat)
  /-- Samples at even distances, of which the last one is at the end. What is at the beginning comes from the segment in front. -/
  | sampled (values : Numbers)
deriving DecidableEq

/-- A curve: its segments, and the break-points between them, one less than these. [ICC.1:2022: 10.16.2.2/20, 25, 28] -/
structure Pieces where
  breaks : List Rat
  pieces : List Piece
deriving DecidableEq

namespace Piece

/-- The value of a formula (Table 60), for any number that a `float32Number` can be. None where it has none: the text asks for a formula that has one everywhere in its segment. [ICC.1:2022: 10.16.2.2/38, 39] -/
def formulaAt (p : Nat) (x : Interval) : Piece → Option Interval
  | .power g a b c => (Curve.raised p (((Real.ofRat p a).mul x).add (Real.ofRat p b)) g).map (·.add (Real.ofRat p c))
  | .logarithm g a b c d => do
    let inside := ((Real.ofRat p b).mul (← Curve.raised p x g)).add (Real.ofRat p c)
    guard (0 < inside.low)
    return ((Real.ofRat p a).mul ((← inside.ln p).div p (← (Interval.point 10).ln p))).add (Real.ofRat p d)
  | .exponential a b c d e => do
    guard (0 < b)
    return ((Real.ofRat p a).mul (← (((Real.ofRat p c).mul x).add (Real.ofRat p d)).mul (← (Real.ofRat p b).ln p) |>.exp p)).add (Real.ofRat p e)
  | .sampled _ => none

/-- The value of samples for numbers between `low` and `high`. The sample `j` of `n` stands at `low + j * (high - low) / n`, and `first` is what is at `low` itself. Between two of them the value is on a line. -/
def sampledAt (p : Nat) (values : Numbers) (first : Interval) (low high : Rat) (x : Interval) : Interval :=
  let n := values.count
  -- [ICC.1:2022: 10.16.2.2/48]
  let sample (j : Nat) : Interval := if j = 0 then first else .point (values.scaled (j - 1))
  -- How many of these steps a number is behind the beginning.
  -- [ICC.1:2022: 10.16.2.2/46, 47]
  let steps (x : Dyadic) : Rat := max 0 (min n ((x.toRat - low) * n / (high - low)))
  let at_ (x : Dyadic) : Interval :=
    let j := min (n - 1) (steps x).floor.toNat
    -- [ICC.1:2022: 10.16.2.2/50]
    (sample j).add (((sample (j + 1)).sub (sample j)).mul (Real.ofRat p (steps x - j)))
  -- What is between the values at both ends has its corners at samples.
  let (from_, to) := ((steps x.low).ceil.toNat, (steps x.high).floor.toNat)
  ((List.range (to + 1 - from_)).foldl (fun i k => i.hull (sample (from_ + k))) ((at_ x.low).hull (at_ x.high))).round (p + 32)

/-- What a segment gives at its end. [ICC.1:2022: 10.16.2.2/47, 49] -/
def atEnd? (p : Nat) (own : Piece) (end_ : Rat) : Option Interval := match own with
  | .sampled values => some (.point (values.scaled (values.count - 1)))
  | own => own.formulaAt p (Real.ofRat p end_)

end Piece

namespace Pieces

/-- What segments give for the numbers of an interval, each for those that it has. `low` is where the first of them begins, −∞ without one, and `before` what the one in front of it gives there. A segment has the numbers behind its beginning, up to
its end, which is one of them. [ICC.1:2022: 10.16.2.2/29 to 31] -/
def valuesFrom (p : Nat) (x : Interval) : (low : Option Rat) → (before : Option Interval) → (pieces : List Piece) → (breaks : List Rat) → Option (List Interval)
  | _, _, [], _ => some []
  | low, before, own :: pieces, breaks => do
    let high := breaks.head?
    -- [ICC.1:2022: 10.16.2.2/49]
    let rest ← valuesFrom p x high (high.bind (own.atEnd? p)) pieces breaks.tail
    -- Two break-points at one place have no number between them (10.16.2.2/11 allows them).
    let isIn := low.all (· < x.high.toRat) && high.all (x.low.toRat ≤ ·) && (low.isNone || low ≠ high)
    if !isIn then return rest
    let inside : Interval := ⟨low.elim x.low fun low => Real.greatest x.low (Real.ofRat p low).low, high.elim x.high fun high => Real.least x.high (Real.ofRat p high).high⟩
    let value ← match own, low, high with
      | .sampled values, some low, some high => before.map (Piece.sampledAt p values · low high inside)
      | own, _, _ => own.formulaAt p inside
    return value.round (p + 32) :: rest

/-- The value of a curve: that of the first segment that has the number. For an interval it is all that its segments give. [ICC.1:2022: 10.16.2.2/10, 21] -/
def at_ (own : Pieces) (p : Nat) (x : Interval) : Option Interval := do
  let first :: rest ← valuesFrom p x none none own.pieces own.breaks | none
  return rest.foldl Interval.hull first

end Pieces

end Raster.Icc
