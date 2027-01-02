import Raster.Luma
import Raster.Real.Elementary

/-!
# The code points of colors (ITU-T H.273, 8)

A picture says what its numbers mean by three numbers of this text: its primaries (Table 2), its transfer function (Table 3) and its matrix (Table 4, which is `Raster.Luma`), and besides whether it uses
all values. Videos, AVIF, PNG and profiles of ICC have them.

`Primaries.ofCode?` has the chromaticities, and `Primaries.toXyz` the matrix that they stand for, so that a color goes from one set of primaries to another by `Primaries.between`. `Curve.ofCode?` has the
function; `Coded.number` gives the number for some light, and `Coded.light` the light for a number. Both are real numbers, so what comes out are two bounds, as close as the digits that somebody asks for
(`Raster.Real.Interval`). `Coding.light` and `Coding.numbers` do it for a color, by the light of a display.
-/

namespace Raster

open Real (Interval)

/-! ## Primaries (8.1) -/

/-- White D65 and C, as Table 2 has them. -/
def d65 : Chromaticity := ⟨3127 / 10000, 3290 / 10000⟩
def illuminantC : Chromaticity := ⟨310 / 1000, 316 / 1000⟩

/-- The chromaticities for a number (Table 2): none for 2, which says nothing, and for those that are reserved. [H.264: E.2.1/30/1 to 3] [H.273: 8.1/2] -/
def Primaries.ofCode? (number : Nat) : Option Primaries := match number with
  -- [H.273: 8.1/4]
  | 1 => some { white := d65, green := ⟨300 / 1000, 600 / 1000⟩, blue := ⟨150 / 1000, 60 / 1000⟩, red := ⟨640 / 1000, 330 / 1000⟩ }
  -- [H.273: 8.1/4]
  | 4 => some { white := illuminantC, green := ⟨21 / 100, 71 / 100⟩, blue := ⟨14 / 100, 8 / 100⟩, red := ⟨67 / 100, 33 / 100⟩ }
  -- [H.273: 8.1/4]
  | 5 => some { white := d65, green := ⟨29 / 100, 60 / 100⟩, blue := ⟨15 / 100, 6 / 100⟩, red := ⟨64 / 100, 33 / 100⟩ }
  -- [H.273: 8.1/4]
  | 6 | 7 => some { white := d65, green := ⟨310 / 1000, 595 / 1000⟩, blue := ⟨155 / 1000, 70 / 1000⟩, red := ⟨630 / 1000, 340 / 1000⟩ }
  -- [H.273: 8.1/4]
  | 8 => some { white := illuminantC, green := ⟨243 / 1000, 692 / 1000⟩, blue := ⟨145 / 1000, 49 / 1000⟩, red := ⟨681 / 1000, 319 / 1000⟩ }
  -- [H.273: 8.1/5]
  | 9 => some { white := d65, green := ⟨170 / 1000, 797 / 1000⟩, blue := ⟨131 / 1000, 46 / 1000⟩, red := ⟨708 / 1000, 292 / 1000⟩ }
  -- X, Y and Z of CIE 1931 themselves.
  -- [H.273: 8.1/5]
  | 10 => some { white := ⟨1 / 3, 1 / 3⟩, green := ⟨0, 1⟩, blue := ⟨0, 0⟩, red := ⟨1, 0⟩ }
  -- [H.273: 8.1/5]
  | 11 => some { white := ⟨314 / 1000, 351 / 1000⟩, green := ⟨265 / 1000, 690 / 1000⟩, blue := ⟨150 / 1000, 60 / 1000⟩, red := ⟨680 / 1000, 320 / 1000⟩ }
  -- [H.273: 8.1/5]
  | 12 => some { white := d65, green := ⟨265 / 1000, 690 / 1000⟩, blue := ⟨150 / 1000, 60 / 1000⟩, red := ⟨680 / 1000, 320 / 1000⟩ }
  -- [H.273: 8.1/5]
  | 22 => some { white := d65, green := ⟨295 / 1000, 605 / 1000⟩, blue := ⟨155 / 1000, 77 / 1000⟩, red := ⟨630 / 1000, 340 / 1000⟩ }
  | _ => none

/-- Three rows of three numbers. -/
structure Matrix3 where
  rows : (Rat × Rat × Rat) × (Rat × Rat × Rat) × (Rat × Rat × Rat)
deriving Repr, DecidableEq, Inhabited

namespace Matrix3

/-- The sum of three products. -/
def dot (a b : Rat × Rat × Rat) : Rat := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def apply (m : Matrix3) (v : Rat × Rat × Rat) : Rat × Rat × Rat := (dot m.rows.1 v, dot m.rows.2.1 v, dot m.rows.2.2 v)

/-- The columns as rows. -/
def flipped (m : Matrix3) : Matrix3 :=
  let ((a, b, c), (d, e, f), (g, h, i)) := m.rows
  ⟨((a, d, g), (b, e, h), (c, f, i))⟩

/-- First the second one, and then the first one. -/
def times (m n : Matrix3) : Matrix3 :=
  let columns := n.flipped.rows
  let row (r : Rat × Rat × Rat) : Rat × Rat × Rat := (dot r columns.1, dot r columns.2.1, dot r columns.2.2)
  ⟨(row m.rows.1, row m.rows.2.1, row m.rows.2.2)⟩

/-- What is perpendicular to two rows. -/
def cross (a b : Rat × Rat × Rat) : Rat × Rat × Rat := (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

def determinant (m : Matrix3) : Rat := dot m.rows.1 (cross m.rows.2.1 m.rows.2.2)

/-- The matrix that undoes this one; none when nothing does. -/
def inverse? (m : Matrix3) : Option Matrix3 :=
  let d := m.determinant
  if d = 0 then none else
    let over (v : Rat × Rat × Rat) : Rat × Rat × Rat := (v.1 / d, v.2.1 / d, v.2.2 / d)
    some (Matrix3.flipped ⟨(over (cross m.rows.2.1 m.rows.2.2), over (cross m.rows.2.2 m.rows.1), over (cross m.rows.1 m.rows.2.1))⟩)

/-- spec 065 FR5: what a matrix does is undone by its inverse. -/
theorem apply_inverse {m n : Matrix3} (h : m.inverse? = some n) (v : Rat × Rat × Rat) : n.apply (m.apply v) = v := by
  obtain ⟨⟨⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, i, j⟩⟩⟩ := m
  obtain ⟨x, y, z⟩ := v
  unfold inverse? at h
  simp only at h
  split at h
  · cases h
  · rename_i hd
    cases h
    have key (p : Rat) : p / (Matrix3.determinant ⟨((a, b, c), (d, e, f), (g, i, j))⟩) = p * (Matrix3.determinant ⟨((a, b, c), (d, e, f), (g, i, j))⟩)⁻¹ := Rat.div_def p _
    have one := Rat.mul_inv_cancel _ hd
    generalize hk : (Matrix3.determinant ⟨((a, b, c), (d, e, f), (g, i, j))⟩)⁻¹ = k at key one
    simp only [apply, flipped, cross, dot, key]
    simp only [determinant, cross, dot] at one
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> grind

end Matrix3

namespace Primaries

/-- The point of a chromaticity with a sum of 1: x, y and z = 1 - x - y (ITU-T H.273, equations 41 to 44). -/
def pointOf (c : Chromaticity) : Rat × Rat × Rat := (c.x, c.y, 1 - (c.x + c.y))

/-- From light of red, green and blue to X, Y and Z, where white has the luminance 1: each column is a primary, as much of it as makes white of all three. None when the primaries make no white. -/
def toXyz? (p : Primaries) : Option Matrix3 := do
  guard (p.white.y ≠ 0)
  let plain := Matrix3.flipped ⟨(pointOf p.red, pointOf p.green, pointOf p.blue)⟩
  let (x, _, z) := pointOf p.white
  let (r, g, b) := (← plain.inverse?).apply (x / p.white.y, 1, z / p.white.y)
  let ((a, b', c), (d, e, f), (g', h, i)) := plain.rows
  return ⟨((r * a, g * b', b * c), (r * d, g * e, b * f), (r * g', g * h, b * i))⟩

/-- The matrix that ICC.1:2022 recommends for one white in the place of another one (Annex E.3, equation E.1). [ICC.1:2022: E.3/3; ICC.1:2001-04: E.1.2/4, 5] -/
def bradford : Matrix3 := ⟨((8951 / 10000, 2664 / 10000, -1614 / 10000), (-7502 / 10000, 17135 / 10000, 367 / 10000), (389 / 10000, -685 / 10000, 10296 / 10000))⟩

/-- X, Y and Z that look under one white as others do under another one (equation E.2): the same when the two are the same. -/
def adapted? (from_ to : Chromaticity) : Option Matrix3 := do
  if from_ = to then return ⟨((1, 0, 0), (0, 1, 0), (0, 0, 1))⟩
  guard (from_.y ≠ 0 && to.y ≠ 0)
  -- [ICC.1:2022: E.3/2, 7; ICC.1:2001-04: 6.4.11/9; E.1.2/10, 11]
  let cone (c : Chromaticity) : Rat × Rat × Rat := let (x, y, z) := pointOf c; bradford.apply (x / y, 1, z / y)
  -- [ICC.1:2022: E.3/8]
  let (a, b) := (cone from_, cone to)
  guard (a.1 ≠ 0 && a.2.1 ≠ 0 && a.2.2 ≠ 0)
  -- [ICC.1:2022: E.2/8, 10; E.3/1, 4, 5; ICC.1:2001-04: 6.4.11/8, 10, 11; E.1.2/6 to 8]
  return (← bradford.inverse?).times (Matrix3.times ⟨((b.1 / a.1, 0, 0), (0, b.2.1 / a.2.1, 0), (0, 0, b.2.2 / a.2.2))⟩ bradford)

/-- From light of one set of primaries to light of another. White stays white: `adapted?` changes the whites if they are not the same. -/
def between? (from_ to : Primaries) : Option Matrix3 := do
  if from_ = to then return ⟨((1, 0, 0), (0, 1, 0), (0, 0, 1))⟩
  return (← (← to.toXyz?).inverse?).times ((← adapted? from_.white to.white).times (← from_.toXyz?))

end Primaries

/-! ## Transfer functions (8.2) -/

/-- A function between light and the number that stands for it (Table 3). -/
inductive Curve where
  /-- Up to a small number `β` a line, and from there on a power, `α * Lc ^ exponent - (α - 1)`. `isOdd` says that light below 0 has a number, too: the same function on the other side. -/
  | line (slope exponent : Rat) (isOdd : Bool := false)
  /-- The function of a display: the light is the number to this power, times something. -/
  | power (exponent : Rat) (scale : Rat := 1)
  /-- `1 + Log10 Lc ÷ divisor`, and 0 where that would be below. -/
  | logarithm (divisor : Rat)
  /-- As a line and a power, and below 0 a quarter of the function for four times as much. -/
  | extended (slope exponent : Rat)
  /-- The perceptual quantizer of SMPTE ST 2084, for which 1 is 10,000 cd/m². -/
  | quantizer
  /-- The hybrid function of ARIB STD-B67. -/
  | hybrid
deriving Repr, DecidableEq, Inhabited

/-- The function for a number (Table 3): none for 2, which says nothing, and for those that are reserved. The number 13 has two, and the one for all other matrices than 0 goes below 0.
[H.264: E.2.1/31; E.2.1/41/1, 2] -/
def Curve.ofCode? (number : Nat) (matrix : Nat := 0) : Option Curve := match number with
  -- [H.273: 8.2/8, 9]
  | 1 | 6 | 14 | 15 => some (.line (45 / 10) (45 / 100))
  -- [H.273: 8.2/8]
  | 4 => some (.power (22 / 10))
  -- [H.273: 8.2/8]
  | 5 => some (.power (28 / 10))
  -- [H.273: 8.2/8]
  | 7 => some (.line 4 (45 / 100))
  -- [H.273: 8.2/8]
  | 8 => some (.power 1)
  -- [H.273: 8.2/8]
  | 9 => some (.logarithm 2)
  -- [H.273: 8.2/8]
  | 10 => some (.logarithm (25 / 10))
  -- [H.273: 8.2/8]
  | 11 => some (.line (45 / 10) (45 / 100) true)
  -- [H.273: 8.2/8]
  | 12 => some (.extended (45 / 10) (45 / 100))
  -- [H.273: 8.2/8]
  | 13 => some (.line (1292 / 100) (10 / 24) (matrix != 0))
  -- [H.273: 8.2/9]
  | 16 => some .quantizer
  -- [H.273: 8.2/9]
  | 17 => some (.power (26 / 10) (5237 / 4800))
  -- [H.273: 8.2/9]
  | 18 => some .hybrid
  | _ => none

namespace Curve

/-- The numbers of the hybrid function (Table 3). -/
def hybridA : Rat := 17883277 / 100000000
def hybridB : Rat := 28466892 / 100000000
def hybridC : Rat := 55991073 / 100000000

/-- Those of the quantizer: `c1`, `c2`, `c3`, `m` and `n`. -/
def quantizerC1 : Rat := 107 / 128
def quantizerC2 : Rat := 2413 / 128
def quantizerC3 : Rat := 2392 / 128
def quantizerM : Rat := 2523 / 32
def quantizerN : Rat := 1305 / 8192

end Curve

/-- `α` of the line and the power that meet at a number `β` with one value and one slope (8.2). The slopes are the same when `slope = α * exponent * β ^ (exponent - 1)`, and the values when
`slope * β = α * β ^ exponent - (α - 1)`; the two together say `α = 1 + slope * (1 ÷ exponent - 1) * β`, which for the numbers 1, 6, 14 and 15 is `1 + 5.5 * β`. [H.273: 8.2/3] -/
def Curve.alphaOf (p : Nat) (slope exponent : Rat) (beta : Interval) : Interval := (Interval.point 1).add ((Real.ofRat p (slope * (1 / exponent - 1))).mul beta)

/-- A function with the numbers of its joint worked out, so that nobody does that again for each pixel. All that it gives is right to about so many binary digits behind the point. -/
structure Coded where
  curve : Curve
  digits : Nat
  /-- `β` and `α` of a line and a power. -/
  beta : Interval := .point 0
  alpha : Interval := .point 1
deriving Inhabited

namespace Coded

/-- `xʸ` for numbers from 0 on and a power above 0. -/
def power (p : Nat) (x : Interval) (y : Rat) : Option Interval :=
  if x.low < 0 || y ≤ 0 then none
  else if y = 1 then some x
  else
    let y := Real.ofRat p y
    let at_ (x : Dyadic) : Option Interval := if x = 0 then some (.point 0) else (Interval.pow p (.point x) y).map (·.round (p + 32))
    if x.isPoint then at_ x.low else do return ⟨(← at_ x.low).low, (← at_ x.high).high⟩

/-- Where a line and a power meet: `β` is where `slope * β ^ (1 - exponent) = α * exponent`. The left side is below the right one for all smaller numbers, so halving finds it. [H.264:
E.2.1/32] -/
def joint (p : Nat) (slope exponent : Rat) : Interval :=
  -- [H.273: 8.2/3]
  let isBelow (b : Dyadic) : Option Bool := do ((Real.ofRat p slope).mul (← power p (.point b) (1 - exponent))).less ((Curve.alphaOf p slope exponent (.point b)).mul (Real.ofRat p exponent))
  let rec go : (fuel : Nat) → (low high : Dyadic) → Interval
    | 0, low, high => ⟨low, high⟩
    | fuel + 1, low, high =>
      let middle := (low + high) * Real.twoTo (-1)
      match isBelow middle with
      | some true => go fuel middle high
      | some false => go fuel low middle
      -- So near that more digits would have to say it.
      | none => ⟨low, high⟩
  go p 0 1

/-- A function, worked out to so many digits. -/
def of (curve : Curve) (digits : Nat := 64) : Coded :=
  let bent (slope exponent : Rat) : Coded :=
    let beta := joint (digits + 16) slope exponent
    { curve, digits, beta, alpha := Curve.alphaOf (digits + 16) slope exponent beta }
  match curve with
  | .line slope exponent _ | .extended slope exponent => bent slope exponent
  | _ => { curve, digits }

/-- `α * x ^ exponent - (α - 1)` from the joint on, and the line below it. -/
def bent (own : Coded) (slope exponent light : Rat) : Option Interval := do
  let x := Real.ofRat own.digits light
  -- At the joint itself both are the same.
  if (x.less own.beta).getD true then return Real.ofRat own.digits (slope * light)
  return (own.alpha.mul (← power own.digits x exponent)).sub (own.alpha.sub (.point 1))

/-- The inverse of `bent`. -/
def unbent (own : Coded) (slope exponent number : Rat) : Option Interval := do
  let v := Real.ofRat own.digits number
  if (v.less ((Real.ofRat own.digits slope).mul own.beta)).getD true then return Real.ofRat own.digits (number / slope)
  power own.digits ((v.add (own.alpha.sub (.point 1))).div own.digits own.alpha) (1 / exponent)

/-- The number for some light (Table 3): for `Lc` or `Lo`, whichever the text has for the function. None for light that it has no number for. [H.273: 8.2/2] -/
def number (own : Coded) (light : Rat) : Option Interval :=
  let p := own.digits
  let x := Real.ofRat p light
  match own.curve with
  -- [H.273: 8.3/19]
  | .line slope exponent isOdd => if 0 ≤ light then own.bent slope exponent light else if isOdd then (own.bent slope exponent (-light)).map (·.neg) else none
  -- `-(α * (-4 * Lc) ^ 0.45 - (α - 1)) ÷ 4`; a quarter of the way to `β` it meets the line, which goes on until there.
  -- [H.273: 8.3/19]
  | .extended slope exponent => if 0 ≤ light then own.bent slope exponent light else if light < -1 / 4 then none else (own.bent slope exponent (-4 * light)).map fun v => (v.div p (.point 4)).neg
  -- [H.273: 8.2/9]
  | .power exponent scale => if light < 0 then none else power p (Real.ofRat p (light / scale)) (1 / exponent)
  | .logarithm divisor =>
    if light < 0 then none else if light = 0 then some (.point 0) else do
      -- The light from which on it isn't 0 is the one for which the sum is.
      -- [H.273: 5.4/10]
      let v := (Interval.point 1).add (((← x.ln p).div p (← (Interval.point 10).ln p)).div p (Real.ofRat p divisor))
      return ⟨Real.greatest v.low 0, Real.greatest v.high 0⟩
  | .quantizer => if light < 0 then none else do
    let v ← power p x Curve.quantizerN
    -- [H.273: 8.2/9]
    power p (((Real.ofRat p Curve.quantizerC1).add ((Real.ofRat p Curve.quantizerC2).mul v)).div p ((Interval.point 1).add ((Real.ofRat p Curve.quantizerC3).mul v))) Curve.quantizerM
  | .hybrid =>
    if light < 0 then none
    else if light ≤ 1 / 12 then (Real.ofRat p (3 * light)).sqrt p
    -- [H.273: 8.2/9]
    else do return ((Real.ofRat p Curve.hybridA).mul (← (Real.ofRat p (12 * light - Curve.hybridB)).ln p)).add (Real.ofRat p Curve.hybridC)

/-- The light for a number, which is what whoever shows a picture asks for: that of the display where the text has a display's function, and where it has a camera's what the camera saw. [H.273: 8.2/2] -/
def light (own : Coded) (number : Rat) : Option Interval :=
  let p := own.digits
  let v := Real.ofRat p number
  match own.curve with
  | .line slope exponent isOdd => if 0 ≤ number then own.unbent slope exponent number else if isOdd then (own.unbent slope exponent (-number)).map (·.neg) else none
  | .extended slope exponent => if 0 ≤ number then own.unbent slope exponent number else if number < -1 / 4 then none else (own.unbent slope exponent (-4 * number)).map fun x => (x.div p (.point 4)).neg
  | .power exponent scale => if number < 0 then none else (power p v exponent).map (·.mul (Real.ofRat p scale))
  | .logarithm divisor => if number < 0 then none else if number = 0 then some (.point 0) else do ((Real.ofRat p ((number - 1) * divisor)).mul (← (Interval.point 10).ln p)).exp p
  | .quantizer => if number < 0 then none else do
    -- With `s = V ^ (1 ÷ m)` it is `((s - c1) ÷ (c2 - c3 * s)) ^ (1 ÷ n)`; a number that is less than that of no light has none, too.
    let s ← power p v (1 / Curve.quantizerM)
    let above := s.sub (Real.ofRat p Curve.quantizerC1)
    let below := (Real.ofRat p Curve.quantizerC2).sub ((Real.ofRat p Curve.quantizerC3).mul s)
    if below.low ≤ 0 then none else power p (Interval.div p ⟨Real.greatest above.low 0, Real.greatest above.high 0⟩ below) (1 / Curve.quantizerN)
  | .hybrid =>
    if number < 0 then none
    else if number ≤ 1 / 2 then some (Real.ofRat p (number * number / 3))
    else do return ((← ((Real.ofRat p (number - Curve.hybridC)).div p (Real.ofRat p Curve.hybridA)).exp p).add (Real.ofRat p Curve.hybridB)).div p (.point 12)

end Coded

/-! ## Light on a display

`Coded.light` is light by the measure of its own function. To put pictures beside each other their whites have to be alike: that of a page, which every ordinary picture has for its greatest number, and
which pictures with more light have at 203 cd/m² (CSS Color HDR §2.1). -/

/-- Three numbers of a color between their bounds. -/
abbrev Light := Interval × Interval × Interval

/-- How many cd/m² reference white has. -/
def referenceWhite : Rat := 203

/-- The greatest light that a function has a number for, where it is meant for a display with that much of it, in cd/m²: Table 3 says it for the quantizer, and BT.2100 for the hybrid function on the display
that it is made for (Table 5, with a gamma of 1.2). -/
def Curve.peak? : Curve → Option Rat
  | .quantizer => some 10000
  | .hybrid => some 1000
  | _ => none

/-- How a picture has its colors: its primaries, and its function worked out. -/
structure Coding where
  primaries : Primaries
  curve : Coded
deriving Inhabited

namespace Coding

/-- By the numbers of this text; none where one of them says nothing. -/
def ofCodes? (primaries transfer matrix : Nat) (digits : Nat := 64) : Option Coding := do return { primaries := ← Primaries.ofCode? primaries, curve := .of (← Curve.ofCode? transfer matrix) digits }

/-- A product and two sums, with all bounds. -/
def mix (p : Nat) (m : Rat × Rat × Rat) (v : Light) : Interval :=
  let part (q : Rat) (x : Interval) : Interval := if q = 0 then .point 0 else if q = 1 then x else (Real.ofRat p q).mul x
  (((part m.1 v.1).add (part m.2.1 v.2.1)).add (part m.2.2 v.2.2)).round (p + 32)

def times (p : Nat) (m : Matrix3) (v : Light) : Light := (mix p m.rows.1 v, mix p m.rows.2.1 v, mix p m.rows.2.2 v)

/-- How much of the luminance of white each of the three has: for BT.2020 as BT.2100 has it, with four places, and for others by their chromaticities. -/
def luminance? (primaries : Primaries) : Option (Rat × Rat × Rat) :=
  if some primaries = Primaries.ofCode? 9 then some (2627 / 10000, 6780 / 10000, 593 / 10000) else primaries.toXyz?.map (·.rows.2.1)

/-- What the hybrid function's display makes of the light that a camera saw: `YS ^ (γ - 1)` times as much, where `YS` is its luminance (BT.2100, Table 5). With an exponent below 0 it goes back. -/
def shownByHybrid (p : Nat) (primaries : Primaries) (exponent : Rat) (v : Light) : Option Light := do
  let y := mix p (← luminance? primaries) v
  if y.high ≤ 0 then return v
  let some factor := (Coded.power p ⟨Real.greatest y.low 0, y.high⟩ (if exponent < 0 then -exponent else exponent)) | none
  if exponent < 0 then
    if factor.low ≤ 0 then none else return (v.1.div p factor, v.2.1.div p factor, v.2.2.div p factor)
  else return (v.1.mul factor, v.2.1.mul factor, v.2.2.mul factor)

/-- The light of a color on a display, where 1 is reference white. A number outside of what the function has is taken as the nearest one that it has. -/
def light (own : Coding) (color : Rat × Rat × Rat) : Option Light := do
  let p := own.curve.digits
  let inside (v : Rat) : Rat := match own.curve.curve with
    | .line _ _ true => v
    | .extended _ _ => max (-1 / 4) v
    | _ => max 0 (min 1 v)
  -- [H.273: 8.3/11, 12]
  let one (v : Rat) : Option Interval := own.curve.light (inside v)
  let v : Light := (← one color.1, ← one color.2.1, ← one color.2.2)
  let v ← if own.curve.curve = .hybrid then shownByHybrid p own.primaries (2 / 10) v else some v
  match own.curve.curve.peak? with
  | none => return v
  | some peak => return times p ⟨((peak / referenceWhite, 0, 0), (0, peak / referenceWhite, 0), (0, 0, peak / referenceWhite))⟩ v

/-- The numbers for some light, each between its bounds. What the function has no number for becomes the nearest one that it has: no light below 0, and none above its greatest. -/
def numbers (own : Coding) (light : Light) : Option Light := do
  let p := own.curve.digits
  let v : Light := match own.curve.curve.peak? with
    | none => light
    | some peak => times p ⟨((referenceWhite / peak, 0, 0), (0, referenceWhite / peak, 0), (0, 0, referenceWhite / peak))⟩ light
  -- The luminance of what is shown is `YS ^ γ`, so that what the camera saw is this times `YD ^ ((1 - γ) ÷ γ)` (BT.2100, note 5i).
  let v ← if own.curve.curve = .hybrid then shownByHybrid p own.primaries (-1 / 6) (let up (x : Interval) : Interval := ⟨Real.greatest x.low 0, Real.greatest x.high 0⟩; (up v.1, up v.2.1, up v.2.2)) else some v
  let inside (x : Dyadic) : Rat := match own.curve.curve with
    | .line _ _ true => x.toRat
    | .extended _ _ => max (-1 / 4) (min (133 / 100) x.toRat)
    -- [H.273: 8.3/20]
    | _ => max 0 (min 1 x.toRat)
  -- [H.273: 8.3/15 to 17]
  let one (x : Interval) : Option Interval := if x.isPoint then own.curve.number (inside x.low) else do return ⟨(← own.curve.number (inside x.low)).low, (← own.curve.number (inside x.high)).high⟩
  return (← one v.1, ← one v.2.1, ← one v.2.2)

end Coding

/-! ## The place of chroma (8.7) -/

/-- Where the middle of the first sample of chroma is in a picture with a quarter as many of them, from the middle of the first pixel on: across and down, in pixels (Table 8). [H.264:
E.2.1/213] -/
def chromaPlace? (number : Nat) : Option (Rat × Rat) := match number with
  -- [H.273: 8.7/8]
  | 0 => some (0, 1 / 2)
  -- [H.273: 8.7/8]
  | 1 => some (1 / 2, 1 / 2)
  -- [H.273: 8.7/8]
  | 2 => some (0, 0)
  -- [H.273: 8.7/8]
  | 3 => some (1 / 2, 0)
  -- [H.273: 8.7/8]
  | 4 => some (0, 1)
  -- [H.273: 8.7/8]
  | 5 => some (1 / 2, 1)
  | _ => none

end Raster
