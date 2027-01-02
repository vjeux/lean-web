import Raster.Real.Series

/-!
# Bounds of elementary functions

The exponential function, the logarithm, the sine, the cosine, the arctangent and the square root, between two bounds that are close to each other: of
one number, and of all numbers of an interval (`Interval.exp`, …). `p` is the number of binary digits behind the point that are worked out. `none` stands
for an argument outside of the domain, or for one so great that nobody asks for its value.

`Raster.Real.Series` proves that the sums of the series are between their bounds. What is done here besides is to bring an argument to where the series is
good, by the rules that every table has: `e^(a + b) = e^a e^b`, `sin (x + 2πk) = sin x`, and so on. `Raster.Elementary` has the binary64 number that is
nearest to a value, which is what a program goes on with; here is where the value itself can be.
-/

namespace Raster.Real

/-! ## The exponential function and the logarithm -/

/-- `ln 2 = 2 artanh (1/3)` -/
def ln2 (p : Nat) : Fixed := (artanh p ((Fixed.one p).overNat 3)).timesInt 2

/-- Whether a number is so great that its exponential is not worked out. -/
def isTooGreat (x : Dyadic) : Bool := abs x > (2 ^ 20 : Nat)

/-- Bounds of `2ᵏ eʳ` for `r` from 0 to 4, where the series is good; and none if the digits are too few to know that `r` is there. -/
def expFrom (p : Nat) (k : Int) (r : Fixed) : Option Interval :=
  if 0 ≤ r.low ∧ r.high ≤ 4 * 2 ^ p then some ((expSmall p r).interval p k) else none

/-- Bounds of `eˣ`: with `x = k ln 2 + r`, it is `2ᵏ eʳ`. -/
def exp (p : Nat) (x : Dyadic) : Option Interval :=
  if isTooGreat x then none
  else if x = 0 then some (.point 1)
  else
    let own := Fixed.ofInterval p (.point x)
    -- The greatest `k` for which `r` is not below 0, whichever number between its bounds `ln 2` is: with a negative `k` the least of them is what counts.
    let k := own.low / (if own.low < 0 then (ln2 p).low else (ln2 p).high)
    expFrom p k (own.sub ((ln2 p).timesInt k))

/-- Bounds of `2ˣ`: with `x = k + r`, it is `2ᵏ e^(r ln 2)`. -/
def exp2 (p : Nat) (x : Dyadic) : Option Interval :=
  if isTooGreat x then none
  else
    let k := floor x
    let r := Fixed.ofInterval p (.point (x - (k : Dyadic)))
    if r.high = 0 then some (.point (twoTo k)) else expFrom p k (r.mul p (ln2 p))

/-- spec 065 FR5: from some number of terms on, twice the sums of `1/3 + (1/3)³/3 + (1/3)⁵/5 + …` are between the bounds of `ln 2`. -/
theorem ln2_has {p n : Nat} (hn : p / 3 + 2 ≤ n) : (ln2 p).Has p (2 * sumOf (oddTerm false (1 / 3) (1 / 3 * (1 / 3))) n) := by
  have three : (1 : Rat) / 3 * 3 = 1 := Rat.div_mul_cancel (by decide)
  have third := (Fixed.Has.one p).overNat (by decide : 0 < 3)
  rw [show (((3 : Nat) : Rat)) = 3 from rfl] at third
  exact (oddSum_has third (by grind) (by grind) hn).timesInt 2

theorem expFrom_has {p : Nat} {k : Int} {r : Fixed} {i : Interval} {q : Rat} (h : expFrom p k r = some i) (hr : r.Has p q) {n : Nat}
    (hn : p / 5 + 8 ≤ n) : i.Has (sumOf (expTerm q) n * 2 ^ k) := by
  unfold expFrom at h
  split at h
  · rename_i inside
    cases h
    have hp : (0 : Rat) < 2 ^ p := Rat.pow_pos (by decide)
    have low : (0 : Rat) ≤ r.low := Rat.intCast_le_intCast.mpr inside.1
    have high : (r.high : Rat) ≤ 4 * 2 ^ p := by
      have := Rat.intCast_le_intCast.mpr inside.2
      rwa [Rat.intCast_mul, Rat.intCast_pow] at this
    refine (expSmall_has hr ?_ ?_ hn).interval k
    · refine Rat.le_of_mul_le_mul_right (c := 2 ^ p) ?_ hp
      rw [Rat.zero_mul]
      exact Rat.le_trans low hr.1
    · exact Rat.le_of_mul_le_mul_right (Rat.le_trans hr.2 high) hp
  · cases h

/-- spec 065 FR5: the bounds of `eˣ` have the sums of the series of `eʳ`, times `2ᵏ`, where `x = k c + r` for every `c` that can be `ln 2` by its bounds. -/
theorem exp_has {p : Nat} {x : Dyadic} {i : Interval} (h : exp p x = some i) (hx : x ≠ 0) :
    ∃ k : Int, ∀ c : Rat, (ln2 p).Has p c → ∀ n : Nat, p / 5 + 8 ≤ n → i.Has (sumOf (expTerm (x.toRat - k * c)) n * 2 ^ k) := by
  unfold exp at h
  split at h
  · cases h
  · exact ⟨_, fun c hc n hn => expFrom_has h ((Fixed.Has.ofInterval (Interval.has_point x)).sub (hc.timesInt _)) hn⟩

/-- For a positive number `x = 2ᵉ m`, the exponent and `ln m = 2 artanh ((m - 1) / (m + 1))`. -/
def lnParts (p : Nat) (x : Dyadic) : Option (Int × Fixed) :=
  if x ≤ 0 then none
  else (exponent x).map fun e =>
    let m := Fixed.ofInterval p (.point (x * twoTo (-e)))
    if m.low = 2 ^ p ∧ m.high = 2 ^ p then (e, ⟨0, 0⟩)
    else (e, (artanh p ((m.sub (.one p)).div p (m.add (.one p)))).timesInt 2)

/-- Bounds of `ln x`. -/
def ln (p : Nat) (x : Dyadic) : Option Interval := (lnParts p x).map fun (e, m) => (((ln2 p).timesInt e).add m).interval p

/-- What is not negative is not rounded down to a negative number. -/
private theorem floor_nonneg {x : Dyadic} (h : 0 ≤ x.toRat) : 0 ≤ floor x := by
  match x with
  | .zero => exact Int.le_refl 0
  | .ofOdd n k hn =>
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow] at h
    have hk : (0 : Rat) < 2 ^ (-k) := Rat.zpow_pos (by decide)
    have hn : 0 ≤ n := by
      refine Rat.intCast_le_intCast.mp (Rat.le_of_mul_le_mul_right (c := 2 ^ (-k)) ?_ hk)
      rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul]
      exact h
    match k with
    | .ofNat k =>
      show 0 ≤ n >>> k
      rw [Int.shiftRight_eq_div_pow]
      exact Int.ediv_nonneg hn (Int.natCast_nonneg _)
    | .negSucc k => exact Int.mul_nonneg hn (Int.le_of_lt (Int.pow_pos (by decide)))

/-- A positive number divided by the power of two that its exponent says is from 1 to 2. -/
private theorem exponent_says {x : Dyadic} {e : Int} (hx : 0 < x.toRat) (he : exponent x = some e) :
    1 ≤ x.toRat * 2 ^ (-e) ∧ x.toRat * 2 ^ (-e) ≤ 2 := by
  match x with
  | .zero => cases he
  | .ofOdd n k hn =>
    simp only [exponent, Option.some.injEq] at he
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow] at hx ⊢
    have two : (2 : Rat) ≠ 0 := by decide
    have hk : (0 : Rat) < 2 ^ (-k) := Rat.zpow_pos (by decide)
    have pos : 0 < n := by
      refine Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right (c := 2 ^ (-k)) ?_ (Rat.le_of_lt hk))
      rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul]
      exact hx
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt pos)
    rw [Int.natAbs_natCast] at he
    have low : ((2 ^ a.log2 : Nat) : Rat) ≤ a := Rat.natCast_le_natCast.mpr (Nat.log2_self_le (by omega))
    have high : (a : Rat) ≤ ((2 ^ (a.log2 + 1) : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt Nat.lt_log2_self)
    rw [Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl] at low high
    rw [Rat.pow_succ] at high
    have hl : (0 : Rat) < 2 ^ a.log2 := Rat.pow_pos (by decide)
    have same : ((a : Int) : Rat) * 2 ^ (-k) * 2 ^ (-e) * 2 ^ a.log2 = a := by
      rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.zpow_natCast, ← Rat.zpow_add two, ← Rat.zpow_add two,
        show -k + (-e + (a.log2 : Int)) = 0 by omega, Rat.zpow_zero, Rat.mul_one, Rat.intCast_natCast]
    constructor <;> refine Rat.le_of_mul_le_mul_right (c := 2 ^ a.log2) ?_ hl <;> rw [same]
    · rwa [Rat.one_mul]
    · rwa [Rat.mul_comm 2]

/-- `(m - 1) / (m + 1)` is from 0 to 1/3, for `m` from 1 to 2. -/
private theorem ratio_says {m : Rat} (h1 : 1 ≤ m) (h2 : m ≤ 2) : 0 ≤ (m - 1) / (m + 1) ∧ 3 * ((m - 1) / (m + 1)) ≤ 1 := by
  have pos : 0 < m + 1 := by grind
  have cancel : (m - 1) / (m + 1) * (m + 1) = m - 1 := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  constructor <;> refine Rat.le_of_mul_le_mul_right (c := m + 1) ?_ pos
  · rw [cancel]
    grind
  · rw [Rat.mul_assoc, cancel]
    grind

/-- The series of odd powers of 0 comes to 0. -/
private theorem sumOf_oddTerm_zero (n : Nat) : sumOf (oddTerm false 0 (0 * 0)) n = 0 := by
  have power (k : Nat) : oddPower 0 (0 * 0) k = 0 := by
    cases k with
    | zero => rfl
    | succ k => rw [oddPower, Rat.mul_zero, Rat.mul_zero]
  induction n with
  | zero => rfl
  | succ n ih =>
    have term : oddTerm false 0 (0 * 0) n = 0 := by
      simp only [oddTerm, Bool.false_eq_true, false_and, ↓reduceIte]
      rw [power, Rat.div_def, Rat.zero_mul]
    rw [sumOf, ih, term, Rat.add_zero]

/-- spec 065 FR5: with `x = 2ᵉ m`, the bounds of `ln x` have `e c` and twice the sums of `z + z³/3 + z⁵/5 + …` for
`z = (m - 1) / (m + 1)` and every `c` that can be `ln 2` by its bounds. -/
theorem ln_has {p : Nat} {x : Dyadic} {i : Interval} {e : Int} (h : ln p x = some i) (he : exponent x = some e) :
    let m := x.toRat * 2 ^ (-e)
    let z := (m - 1) / (m + 1)
    ∀ c : Rat, (ln2 p).Has p c → ∀ n : Nat, p / 3 + 2 ≤ n → i.Has (e * c + 2 * sumOf (oddTerm false z (z * z)) n) := by
  intro m z c hc n hn
  unfold ln lnParts at h
  split at h
  · cases h
  rename_i hx
  have hx : 0 < x.toRat := Dyadic.toRat_lt_toRat_iff.mpr (Dyadic.not_le.mp hx)
  have ⟨m1, m2⟩ : 1 ≤ m ∧ m ≤ 2 := exponent_says hx he
  have hy : (x * twoTo (-e)).toRat = m := by
    rw [Dyadic.toRat_mul, twoTo, scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.neg_neg, show ((1 : Int) : Rat) = 1 from rfl, Rat.one_mul]
  have hp : (0 : Rat) < 2 ^ p := Rat.pow_pos (by decide)
  have hm := Fixed.Has.ofInterval (p := p) (Interval.has_point (x * twoTo (-e)))
  have hlow : 0 ≤ (Fixed.ofInterval p (.point (x * twoTo (-e)))).low := by
    refine floor_nonneg ?_
    rw [Fixed.toRat_mul_twoTo]
    exact Rat.mul_nonneg (by rw [Interval.point, hy]; grind) (Rat.le_of_lt hp)
  rw [hy] at hm
  simp only [he, Option.map_some, Option.some.injEq] at h
  generalize Fixed.ofInterval p (.point (x * twoTo (-e))) = a at h hm hlow
  -- Whatever has the part of `m`, the sum with `e ln 2` has the whole.
  have whole {b : Fixed} {q : Rat} (hb : b.Has p q) : ((((ln2 p).timesInt e).add b).interval p).Has (e * c + q) := by
    have := ((hc.timesInt e).add hb).interval 0
    rwa [Rat.zpow_zero, Rat.mul_one] at this
  split at h
  · rename_i isOne
    subst h
    have m0 : m = 1 := by
      have ⟨low, high⟩ := hm
      rw [isOne.1, Rat.intCast_pow, show ((2 : Int) : Rat) = 2 from rfl] at low
      rw [isOne.2, Rat.intCast_pow, show ((2 : Int) : Rat) = 2 from rfl] at high
      refine Rat.le_antisymm (Rat.le_of_mul_le_mul_right (c := 2 ^ p) ?_ hp) m1
      rwa [Rat.one_mul]
    have z0 : z = 0 := by
      show (m - 1) / (m + 1) = 0
      rw [m0, Rat.sub_self, Rat.div_def, Rat.zero_mul]
    rw [z0, sumOf_oddTerm_zero, Rat.mul_zero]
    exact whole (.zero p)
  · subst h
    have positive : 0 < (a.add (.one p)).low := Int.add_pos_of_nonneg_of_pos hlow (Int.pow_pos (by decide))
    have hz : ((a.sub (.one p)).div p (a.add (.one p))).Has p z := (hm.sub (.one p)).div (hm.add (.one p)) positive
    have ⟨z0, z3⟩ : 0 ≤ z ∧ 3 * z ≤ 1 := ratio_says m1 m2
    have half : 2 * (z * z) ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_left z3 z0
      grind
    exact whole ((oddSum_has hz z0 half hn).timesInt 2)

/-- Bounds of `log₂ x`. -/
def log2 (p : Nat) (x : Dyadic) : Option Interval := (lnParts p x).map fun (e, m) =>
  if m.high = 0 then .point (e : Dyadic) else (((Fixed.one p).timesInt e).add (m.div p (ln2 p))).interval p

/-! ## The arctangent, the sine and the cosine -/

/-- `π = 16 arctan (1/5) - 4 arctan (1/239)` -/
def pi (p : Nat) : Fixed :=
  let a := arctanSmall p ((Fixed.one p).overNat 5)
  let b := arctanSmall p ((Fixed.one p).overNat 239)
  (a.timesInt 16).sub (b.timesInt 4)

/-- spec 065 FR5: from some number of terms on, `16 arctan (1/5) - 4 arctan (1/239)` from Machin's series are between the bounds of `π`. -/
theorem pi_has {p n : Nat} (hn : p / 4 + 2 ≤ n) :
    (pi p).Has p (16 * sumOf (oddTerm true (1 / 5) (1 / 5 * (1 / 5))) n - 4 * sumOf (oddTerm true (1 / 239) (1 / 239 * (1 / 239))) n) := by
  have five : (1 : Rat) / 5 * 5 = 1 := Rat.div_mul_cancel (by decide)
  have fifth := (Fixed.Has.one p).overNat (by decide : 0 < 5)
  rw [show (((5 : Nat) : Rat)) = 5 from rfl] at fifth
  have big : (1 : Rat) / 239 * 239 = 1 := Rat.div_mul_cancel (by decide)
  have small := (Fixed.Has.one p).overNat (by decide : 0 < 239)
  rw [show (((239 : Nat) : Rat)) = 239 from rfl] at small
  exact ((oddSum_has fifth (by grind) (by grind) hn).timesInt 16).sub
    ((oddSum_has small (by grind) (by grind) hn).timesInt 4)

/-- `arctan z` for `z` from 0 to 1: the arctangent is twice that of `z / (1 + √(1 + z²))`, which after three times is less than 1/4. -/
def arctanUnit (p : Nat) (z : Fixed) : Fixed :=
  let half (z : Fixed) : Fixed := z.div p ((Fixed.one p).add (((Fixed.one p).add (z.mul p z)).sqrt p))
  (arctanSmall p (half (half (half z)))).timesInt 8

/-- The angle from the direction of `x` to that of the point `(x, y)`, from -π to π. The origin has none. -/
def arctan2 (p : Nat) (y x : Dyadic) : Option Interval :=
  if x = 0 ∧ y = 0 then none
  else
    let small (a b : Dyadic) : Fixed := arctanUnit p (.ofInterval p (quotient (p + 8) a b))
    -- Of the absolute values the angle is from 0 to π/2.
    let (a, b) := (abs y, abs x)
    let acute : Fixed := if a ≤ b then small a b else ((pi p).overNat 2).sub (small b a)
    let upper := if x < 0 then (pi p).sub acute else acute
    some ((if y < 0 then upper.neg else upper).interval p)

/-- Bounds of `arctan x`. -/
def arctan (p : Nat) (x : Dyadic) : Interval := if x = 0 then .point 0 else (arctan2 p x 1).getD (.point 0)

/-- What is known to be from -1 to 1. -/
def withinOne (x : Interval) : Interval := ⟨greatest x.low (-1), least x.high 1⟩

/-- Bounds of `sin x` and `cos x`, for a number that is not greater than `2^(p/2)`: the ones of `x - 2πk`, which is from -4 to 4. -/
def sinCos (p : Nat) (x : Dyadic) : Option (Interval × Interval) :=
  if abs x > twoTo (p / 2) then none
  else if x = 0 then some (.point 0, .point 1)
  else
    let own := Fixed.ofInterval p (.point x)
    let turn := (pi p).timesInt 2
    let k := (own.low + turn.low / 2) / turn.high
    let r := own.sub (turn.timesInt k)
    some (withinOne ((waveSum p r r 1).interval p), withinOne ((waveSum p r (.one p) 0).interval p))

/-! ## The square root -/

/-- Bounds of `√x` for a number that is not negative: with `x = 4ʰ y` it is `2ʰ √y`. If the root is a fraction with so few digits, it is that one. -/
def sqrt (p : Nat) (x : Dyadic) : Option Interval :=
  if x < 0 then none
  else match exponent x with
    | none => some (.point 0)
    | some e =>
      let h := e / 2
      let root := ((Fixed.ofInterval p (.point (x * twoTo (-2 * h)))).sqrt p).interval p h
      some (if root.low * root.low = x then .point root.low else root)

private theorem le_of_square_le {x y : Rat} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  refine Rat.not_lt.mp fun k => ?_
  have h1 := Rat.mul_lt_mul_of_pos_left k (show 0 < x by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt k) hy
  grind

private theorem square_scaled (n : Nat) (h : Int) (p : Nat) :
    (scaled n (h - p) * scaled n (h - p)).toRat * (2 ^ p * 2 ^ p) = (n * n : Nat) * (2 : Rat) ^ (2 * h) := by
  have two : (2 : Rat) ≠ 0 := by decide
  rw [Dyadic.toRat_mul, scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.neg_neg, Int.sub_eq_add_neg, Rat.zpow_add two, Rat.zpow_neg, Rat.zpow_natCast,
    show 2 * h = h + h by omega, Rat.zpow_add two, Rat.natCast_mul, Rat.intCast_natCast]
  have cancel : (2 ^ p : Rat)⁻¹ * 2 ^ p = 1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.pow_pos (by decide)))
  generalize (2 : Rat) ^ p = t at *
  generalize (2 : Rat) ^ h = u
  generalize t⁻¹ = s at *
  have : ∀ a b : Rat, a * (u * s) * (a * (u * s)) * (t * t) = a * a * (u * u) * (s * t) * (s * t) := by grind
  rw [this n 0, cancel, Rat.mul_one, Rat.mul_one]

/-- spec 065 FR5: the square of the lower bound of a root is not greater than the number, and that of the upper one is not less. -/
theorem sqrt_says {p : Nat} {x : Dyadic} {i : Interval} (h : sqrt p x = some i) :
    0 ≤ i.low.toRat ∧ 0 ≤ i.high.toRat ∧ i.low.toRat * i.low.toRat ≤ x.toRat ∧ x.toRat ≤ i.high.toRat * i.high.toRat := by
  unfold sqrt at h
  split at h
  · cases h
  rename_i hx
  have hx : 0 ≤ x.toRat := Dyadic.toRat_le_toRat_iff.mpr (Dyadic.not_lt.mp hx)
  split at h
  · rename_i he
    cases h
    match x with
    | .zero =>
      have zero : (0 : Rat) * 0 = 0 := Rat.mul_zero 0
      exact ⟨Rat.le_refl, Rat.le_refl, by show (0 : Rat) * 0 ≤ 0; rw [zero]; exact Rat.le_refl, by show (0 : Rat) ≤ 0 * 0; rw [zero]; exact Rat.le_refl⟩
    | .ofOdd .. => cases he
  rename_i e _
  simp only at h
  generalize hh : e / 2 = k at h
  generalize hy : x * twoTo (-2 * k) = y at h
  have two : (2 : Rat) ≠ 0 := by decide
  have hp : (0 : Rat) < 2 ^ p := Rat.pow_pos (by decide)
  have hk : (0 : Rat) < 2 ^ (2 * k) := Rat.zpow_pos (by decide)
  have hyx : y.toRat * 2 ^ (2 * k) = x.toRat := by
    rw [← hy, Dyadic.toRat_mul, twoTo, scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, show - -(-2 * k) = -(2 * k) by omega, Rat.zpow_neg,
      show ((1 : Int) : Rat) = 1 from rfl, Rat.one_mul, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hk), Rat.mul_one]
  have hy0 : 0 ≤ y.toRat := by
    refine Rat.le_of_mul_le_mul_right (c := 2 ^ (2 * k)) ?_ hk
    rw [hyx, Rat.zero_mul]
    exact hx
  have ⟨low, high⟩ := Fixed.Has.ofInterval (p := p) (Interval.has_point y)
  generalize Fixed.ofInterval p (.point y) = a at h low high
  -- The two roots, as integers.
  let l := (a.low.toNat * 2 ^ p).sqrt
  let u := (a.high.toNat * 2 ^ p).sqrt + 1
  have hl : ((l * l : Nat) : Rat) ≤ y.toRat * 2 ^ p * 2 ^ p := by
    have := Rat.natCast_le_natCast.mpr (Nat.sqrt_le (a.low.toNat * 2 ^ p))
    refine Rat.le_trans this ?_
    rw [Rat.natCast_mul, Rat.natCast_pow]
    refine Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt hp)
    rw [← Rat.intCast_natCast]
    by_cases h0 : 0 ≤ a.low
    · rw [Int.toNat_of_nonneg h0]
      exact low
    · rw [Int.toNat_of_nonpos (by omega)]
      exact Rat.mul_nonneg hy0 (Rat.le_of_lt hp)
  have hu : y.toRat * 2 ^ p * 2 ^ p ≤ ((u * u : Nat) : Rat) := by
    have := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_succ_sqrt (a.high.toNat * 2 ^ p)))
    refine Rat.le_trans ?_ this
    rw [Rat.natCast_mul, Rat.natCast_pow]
    refine Rat.mul_le_mul_of_nonneg_right (Rat.le_trans high ?_) (Rat.le_of_lt hp)
    rw [← Rat.intCast_natCast]
    exact Rat.intCast_le_intCast.mpr (Int.self_le_toNat _)
  have nonneg (n : Nat) : 0 ≤ (scaled n (k - p)).toRat := by
    rw [scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Rat.intCast_natCast]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.zpow_nonneg (by decide))
  have hpp := Rat.mul_pos hp hp
  have lower : (scaled l (k - p)).toRat * (scaled l (k - p)).toRat ≤ x.toRat := by
    refine Rat.le_of_mul_le_mul_right (c := 2 ^ p * 2 ^ p) ?_ hpp
    rw [← Dyadic.toRat_mul, square_scaled, ← hyx]
    have := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt hk)
    grind
  have upper : x.toRat ≤ (scaled u (k - p)).toRat * (scaled u (k - p)).toRat := by
    refine Rat.le_of_mul_le_mul_right (c := 2 ^ p * 2 ^ p) ?_ hpp
    rw [← Dyadic.toRat_mul, square_scaled, ← hyx]
    have := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt hk)
    grind
  have root : (a.sqrt p).interval p k = ⟨scaled l (k - p), scaled u (k - p)⟩ := rfl
  rw [root] at h
  split at h <;> cases h
  · rename_i exact_
    have exact_ := congrArg Dyadic.toRat exact_
    rw [Dyadic.toRat_mul] at exact_
    exact ⟨nonneg l, nonneg l, by rw [Interval.point, exact_]; exact Rat.le_refl, by rw [Interval.point, exact_]; exact Rat.le_refl⟩
  · exact ⟨nonneg l, nonneg u, lower, upper⟩

/-! ## All numbers of an interval -/

namespace Interval

/-- Bounds of `eˣ` for all numbers of an interval. -/
def exp (p : Nat) (x : Interval) : Option Interval := x.risingBounds (Real.exp p)

/-- Bounds of `2ˣ`. -/
def exp2 (p : Nat) (x : Interval) : Option Interval := x.risingBounds (Real.exp2 p)

/-- Bounds of `ln x`, for positive numbers. [H.273: 5.4/9] -/
def ln (p : Nat) (x : Interval) : Option Interval := x.risingBounds (Real.ln p)

/-- Bounds of `log₂ x`, for positive numbers. -/
def log2 (p : Nat) (x : Interval) : Option Interval := x.risingBounds (Real.log2 p)

/-- Bounds of `xʸ = 2^(y log₂ x)`, for a positive `x`. -/
def pow (p : Nat) (x y : Interval) : Option Interval := do ((← x.log2 p).mul y).exp2 p

/-- Bounds of `√x`, for numbers that are not negative. [H.273: 5.4/13] -/
def sqrt (p : Nat) (x : Interval) : Option Interval := x.risingBounds (Real.sqrt p)

/-- spec 065 FR5: the root of every square in the interval is between the bounds. -/
theorem sqrt_has {p : Nat} {a b : Interval} {r : Rat} (h : a.sqrt p = some b) (hr : 0 ≤ r) (ha : a.Has (r * r)) : b.Has r := by
  unfold sqrt risingBounds at h
  cases hl : Real.sqrt p a.low with
  | none => simp [hl] at h
  | some low =>
    cases hh : Real.sqrt p a.high with
    | none => simp [hl, hh] at h
    | some high =>
      simp only [hl, hh, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨le_of_square_le hr (Rat.le_trans (sqrt_says hl).2.2.1 ha.1), le_of_square_le (sqrt_says hh).2.1 (Rat.le_trans ha.2 (sqrt_says hh).2.2.2)⟩

/-- How many digits the sine and the cosine of a number need, so that what is left of it after whole turns is known. -/
private def digitsFor (p : Nat) (x : Interval) : Nat := match exponent (greatest (Real.abs x.low) (Real.abs x.high)) with
  | some e => max (p + e.toNat) (2 * e.toNat + 64)
  | none => p

/-- The sine, or the cosine, at the ends of an interval; and 1 and -1 where the function has them between the ends. -/
private def wave (p : Nat) (isCosine : Bool) (x : Interval) : Option Interval := do
  let at_ (x : Dyadic) : Option Interval := (sinCos p x).map fun both => if isCosine then both.2 else both.1
  if x.isPoint then at_ x.low
  else if 6 ≤ x.high - x.low then some ⟨-1, 1⟩
  else
    let ends := (← at_ x.low).hull (← at_ x.high)
    let half := (pi p).overNat 2
    -- The interval is shorter than a turn, so of the places that are a whole number of turns apart only the first ones from its lower end on can be in it.
    let first := (Fixed.ofInterval p (.point x.low)).low / (4 * half.high)
    let reaches (quarters : Int) : Bool := (List.range 4).any fun n => ((half.timesInt (4 * (first + n - 1) + quarters)).interval p).meets x
    let ends := if reaches (if isCosine then 0 else 1) then ends.hull (.point 1) else ends
    return if reaches (if isCosine then 2 else 3) then ends.hull (.point (-1)) else ends

/-- Bounds of `sin x`. -/
def sin (p : Nat) (x : Interval) : Option Interval := wave (digitsFor p x) false x

/-- Bounds of `cos x`. -/
def cos (p : Nat) (x : Interval) : Option Interval := wave (digitsFor p x) true x

/-- Bounds of the angles of all points `(x, y)` of a box, from -π to π. The angle jumps at the negative half of the axis, and around the origin it is any
one, so a box with some of these has bounds that say nothing. In every other one the least and the greatest angle are at corners. -/
def arctan2 (p : Nat) (y x : Interval) : Option Interval := do
  if y.has 0 ∧ x.low ≤ 0 ∧ ¬(y.isPoint ∧ (x.isPoint ∨ x.high < 0)) then
    let whole := (pi p).interval p
    return ⟨-whole.high, whole.high⟩
  else
    let corner (y x : Dyadic) : Option Interval := Real.arctan2 p y x
    return ((← corner y.low x.low).hull (← corner y.low x.high)).hull ((← corner y.high x.low).hull (← corner y.high x.high))

/-- Bounds of `arctan x`. -/
def arctan (p : Nat) (x : Interval) : Interval := ⟨(Real.arctan p x.low).low, (Real.arctan p x.high).high⟩

end Interval

end Raster.Real
