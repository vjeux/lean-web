/-!
# Intervals of real numbers

A real number that is known up to two bounds, both of which are fractions whose denominator is a power of two. Every function here gives bounds that
hold for all numbers between the bounds that it is given. For the rational numbers `Interval.Has` says so, and theorems below prove it.
-/

namespace Raster.Real

deriving instance Repr for Dyadic

instance : Hashable Dyadic where
  hash
    | .zero => 7
    | .ofOdd n k _ => mixHash (hash n) (hash k)
instance : Inhabited Dyadic := ⟨.zero⟩

/-- All real numbers from one to another, both included. -/
structure Interval where
  low : Dyadic
  high : Dyadic
deriving DecidableEq, Hashable, Repr, Inhabited

/-- One number. -/
def Interval.point (x : Dyadic) : Interval := ⟨x, x⟩

/-- `n · 2ᵉ` -/
def scaled (n e : Int) : Dyadic := .ofIntWithPrec n (-e)

/-- `2ᵉ` -/
def twoTo (e : Int) : Dyadic := scaled 1 e

def abs (x : Dyadic) : Dyadic := if x < 0 then -x else x
def least (x y : Dyadic) : Dyadic := if y < x then y else x
def greatest (x y : Dyadic) : Dyadic := if x < y then y else x

/-- The exponent of the greatest power of two that is not greater than a number, without its sign. Of zero there is none. -/
def exponent : Dyadic → Option Int
  | .zero => none
  | .ofOdd n k _ => some (n.natAbs.log2 - k)

/-- The greatest integer that is not greater than a number. -/
def floor : Dyadic → Int
  | .zero => 0
  | .ofOdd n k _ => match k with
    | .ofNat k => n >>> k
    | .negSucc k => n * 2 ^ (k + 1)

/-- The least integer that is not less than a number. -/
def ceil (x : Dyadic) : Int := -floor (-x)

/-- What is left of a number without its fraction, towards zero. -/
def truncate (x : Dyadic) : Int := if x < 0 then ceil x else floor x

/-- The integer that is nearest to a number; of two that are as near, the even one. -/
def roundEven (x : Dyadic) : Int :=
  let n := floor x
  let rest := x - (n : Dyadic)
  let half := twoTo (-1)
  if rest < half then n else if half < rest then n + 1 else if n % 2 = 0 then n else n + 1

/-- Bounds of `a / b`, for `b` that is not zero, whose first `count` binary digits are the same or that are next to each other. -/
def quotient (count : Nat) (a b : Dyadic) : Interval :=
  match exponent a, exponent b with
  | some e, some f =>
    let precision : Int := count + 1 - (e - f)
    let low := a.divAtPrec b precision
    if low * b = a then .point low else ⟨low, low + twoTo (-precision)⟩
  | _, _ => .point 0

/-- Bounds of a fraction: a number with this many digits behind the point, and the next one. -/
def ofRat (count : Nat) (q : Rat) : Interval :=
  let low := q.toDyadic count
  if low.toRat = q then .point low else ⟨low, low + twoTo (-count)⟩

namespace Interval

/-- Whether a number is in the interval. -/
def has (i : Interval) (x : Dyadic) : Bool := i.low ≤ x ∧ x ≤ i.high

/-- Whether two intervals have a number in common. -/
def meets (a b : Interval) : Bool := a.low ≤ b.high ∧ b.low ≤ a.high

def isPoint (i : Interval) : Bool := i.low = i.high

/-- The number in the middle. -/
def middle (i : Interval) : Dyadic := if i.isPoint then i.low else (i.low + i.high) * twoTo (-1)

/-- The least interval that has both. -/
def hull (a b : Interval) : Interval := ⟨least a.low b.low, greatest a.high b.high⟩

def neg (a : Interval) : Interval := ⟨-a.high, -a.low⟩
def add (a b : Interval) : Interval := ⟨a.low + b.low, a.high + b.high⟩
def sub (a b : Interval) : Interval := a.add b.neg

/-- The products of all numbers of two intervals: the ends are products of ends. -/
def mul (a b : Interval) : Interval :=
  let p := a.low * b.low
  let q := a.low * b.high
  let r := a.high * b.low
  let s := a.high * b.high
  ⟨least (least p q) (least r s), greatest (greatest p q) (greatest r s)⟩

/-- The quotients of all numbers of two intervals: the ends are quotients of ends. The second interval has only positive numbers, or only negative ones; for
the positive ones `Interval.Has.div` proves that no quotient is lost. -/
def div (count : Nat) (a b : Interval) : Interval :=
  let p := quotient count a.low b.low
  let q := quotient count a.low b.high
  let r := quotient count a.high b.low
  let s := quotient count a.high b.high
  (p.hull q).hull (r.hull s)

def abs (a : Interval) : Interval :=
  if 0 ≤ a.low then a else if a.high ≤ 0 then a.neg else ⟨0, greatest (-a.low) a.high⟩

/-- The interval with this much more on both sides. -/
def widen (a : Interval) (more : Dyadic) : Interval := ⟨a.low - more, a.high + more⟩

/-- The interval with no more than `count` binary digits in each of its ends, which are further apart for it: after many products the ends would have as
many digits as all factors together. -/
def round (count : Nat) (a : Interval) : Interval :=
  let digits (x : Dyadic) : Int := match exponent x with
    | some e => (count : Int) - 1 - e
    | none => 0
  ⟨a.low.roundDown (digits a.low), a.high.roundUp (digits a.high)⟩

/-- Whether every number of the first interval is less than every one of the second, or none is; and `none` if it depends on which they are. More
digits may then decide it. -/
def less (a b : Interval) : Option Bool := if a.high < b.low then some true else if b.high ≤ a.low then some false else none

/-- Whether two numbers are the same one: only single numbers can be. -/
def same (a b : Interval) : Option Bool :=
  if a.high < b.low ∨ b.high < a.low then some false else if a.isPoint ∧ b.isPoint then some true else none

/-- What a function that never falls makes of an interval, from its values at the ends. -/
def rising (f : Dyadic → Dyadic) (a : Interval) : Interval := ⟨f a.low, f a.high⟩

/-- The same from bounds of its values. -/
def risingBounds (f : Dyadic → Option Interval) (a : Interval) : Option Interval := do
  return ⟨(← f a.low).low, (← f a.high).high⟩

/-- What a function that never rises makes of an interval, from bounds of its values at the ends. -/
def fallingBounds (f : Dyadic → Option Interval) (a : Interval) : Option Interval := do
  return ⟨(← f a.high).low, (← f a.low).high⟩

end Interval

/-! ## The same with fewer steps

Compiled code uses these (`@[csimp]`), and the theorems say that they give the same. -/

/-- `quotient` by one division of integers, where that of two fractions first brings them to lowest terms. -/
def quotientOfIntegers (count : Nat) (a b : Dyadic) : Interval := match a, b with
  | .ofOdd n k _, .ofOdd m l _ =>
    let precision : Int := count + 1 - ((n.natAbs.log2 - k) - (m.natAbs.log2 - l))
    let (n, m) := if m < 0 then (-n, -m) else (n, m)
    let (n, m) := if 0 ≤ precision - k + l then (n <<< (precision - k + l).toNat, m) else (n, m <<< (-(precision - k + l)).toNat)
    let low := n / m
    if low * m = n then .point (.ofIntWithPrec low precision) else ⟨.ofIntWithPrec low precision, .ofIntWithPrec (low + 1) precision⟩
  | _, _ => .point 0

private theorem two_ne : (2 : Rat) ≠ 0 := by decide

private theorem cancel_right {a b c : Rat} (h : a * c = b * c) (hc : c ≠ 0) : a = b := by
  have := congrArg (· * c⁻¹) h
  simpa only [Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one] using this

/-- The floor of a fraction is the quotient of its integers. -/
private theorem floor_div (n m : Int) (hm : 0 < m) : ((n : Rat) / (m : Rat)).floor = n / m := by
  have pos : (0 : Rat) < m := Rat.intCast_lt_intCast.mpr hm
  have cancel : (n : Rat) / m * m = n := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  apply Int.le_antisymm
  · rw [Int.le_ediv_iff_mul_le hm]
    have h := Rat.mul_le_mul_of_nonneg_right (Rat.floor_le ((n : Rat) / m)) (Rat.le_of_lt pos)
    rw [cancel, ← Rat.intCast_mul] at h
    exact Rat.intCast_le_intCast.mp h
  · rw [Rat.le_floor_iff]
    refine Rat.le_of_mul_le_mul_right (c := m) ?_ pos
    rw [cancel, ← Rat.intCast_mul]
    exact Rat.intCast_le_intCast.mpr (Int.ediv_mul_le n (by omega))

/-- What a quotient is for two integers whose fraction is `2ᵖ` times as great. -/
private theorem quotient_of_integers {a b : Dyadic} {n m p : Int} (hm : 0 < m) (hb : b.toRat ≠ 0) (h : a.toRat / b.toRat * 2 ^ p = (n : Rat) / m) :
    (let low := a.divAtPrec b p; if low * b = a then Interval.point low else ⟨low, low + twoTo (-p)⟩) =
      if n / m * m = n then .point (.ofIntWithPrec (n / m) p) else ⟨.ofIntWithPrec (n / m) p, .ofIntWithPrec (n / m + 1) p⟩ := by
  have pos : (0 : Rat) < m := Rat.intCast_lt_intCast.mpr hm
  have hp : (2 : Rat) ^ p ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (by decide))
  have low : a.divAtPrec b p = .ofIntWithPrec (n / m) p := by
    apply Dyadic.toRat_inj.mp
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Rat.zpow_neg, ← Rat.div_def]
    unfold Dyadic.divAtPrec
    split
    · exact absurd rfl hb
    · rw [Rat.toRat_toDyadic, h, floor_div n m hm]
  have next : Dyadic.ofIntWithPrec (n / m) p + twoTo (-p) = .ofIntWithPrec (n / m + 1) p := by
    apply Dyadic.toRat_inj.mp
    rw [Dyadic.toRat_add, twoTo, scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.neg_neg, Rat.intCast_add, Rat.add_mul]
  have same : Dyadic.ofIntWithPrec (n / m) p * b = a ↔ n / m * m = n := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_mul, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Rat.zpow_neg, ← Rat.intCast_inj, Rat.intCast_mul]
    generalize ((n / m : Int) : Rat) = q at *
    generalize (2 : Rat) ^ p = t at *
    generalize a.toRat = x at *
    generalize b.toRat = y at *
    have ht : t⁻¹ * t = 1 := Rat.inv_mul_cancel t hp
    have hx : x / y * y = x := Rat.div_mul_cancel hb
    have hn : (n : Rat) / m * m = n := Rat.div_mul_cancel (Rat.ne_of_gt pos)
    have hm0 : (m : Rat) ≠ 0 := Rat.ne_of_gt pos
    constructor
    · intro e
      have : q = x / y * t := by
        have : q * t⁻¹ * y * t = x / y * y * t := by rw [e, hx]
        have : q * y = x / y * t * y := by grind
        exact cancel_right this hb
      rw [this, h, hn]
    · intro e
      have : q = x / y * t := by
        rw [h]; exact cancel_right (by rw [e, hn]) hm0
      rw [this]; grind
  simp only [low, next, same]

/-- A power of two beside an integer, where its exponent is not below 0. -/
private theorem shiftLeft_cast (n : Int) {e : Int} (he : 0 ≤ e) : ((n <<< e.toNat : Int) : Rat) = n * 2 ^ e := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le he
  rw [Int.toNat_natCast, Int.shiftLeft_eq, Rat.intCast_mul, Rat.zpow_natCast, Rat.intCast_pow]
  rfl

private theorem inv_mul (a b : Rat) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, Rat.zero_mul, Rat.inv_zero, Rat.zero_mul]
  by_cases hb : b = 0
  · rw [hb, Rat.mul_zero, Rat.inv_zero, Rat.mul_zero]
  have hab : a * b ≠ 0 := fun e => (Rat.mul_eq_zero.mp e).elim ha hb
  apply cancel_right (c := a * b) _ hab
  have x := Rat.inv_mul_cancel a ha
  have y := Rat.inv_mul_cancel b hb
  rw [Rat.inv_mul_cancel _ hab]
  grind

/-- spec 065 FR5: one division of integers gives the same bounds as that of the fractions. -/
@[csimp] theorem quotient_eq : @quotient = @quotientOfIntegers := by
  funext count a b
  match a, b with
  | .zero, b => cases b <;> rfl
  | .ofOdd _ _ _, .zero => rfl
  | .ofOdd n k hn, .ofOdd m l hm =>
    have hb : (Dyadic.ofOdd m l hm).toRat ≠ 0 := fun h => Dyadic.of_ne_zero (Dyadic.toRat_eq_zero_iff.mp h)
    have h0 : m ≠ 0 := fun e => by rw [e] at hm; simp at hm
    simp only [quotient, exponent, quotientOfIntegers]
    generalize (count : Int) + 1 - ((n.natAbs.log2 : Int) - k - ((m.natAbs.log2 : Int) - l)) = p
    -- With a positive divisor the fraction is the same.
    have hsign : ∀ n' m' : Int, (if m < 0 then (-n, -m) else (n, m)) = (n', m') → 0 < m' ∧ (n' : Rat) * m = n * m' := by
      intro n' m' e
      split at e <;> cases e
      · exact ⟨by omega, by rw [Rat.intCast_neg, Rat.intCast_neg, Rat.neg_mul, Rat.mul_neg]⟩
      · exact ⟨by omega, rfl⟩
    generalize hs : (if m < 0 then (-n, -m) else (n, m)) = s
    obtain ⟨n', m'⟩ := s
    obtain ⟨hpos, hcross⟩ := hsign n' m' hs
    have hm' : (m' : Rat) ≠ 0 := Rat.ne_of_gt (Rat.intCast_lt_intCast.mpr hpos)
    have hmr : (m : Rat) ≠ 0 := fun e => h0 (Rat.intCast_inj.mp e)
    have same : (n : Rat) / m = n' / m' := by
      apply cancel_right (c := m') _ hm'
      rw [Rat.div_mul_cancel hm']
      apply cancel_right (c := m) _ hmr
      rw [hcross, Rat.mul_assoc, Rat.mul_comm (m' : Rat) m, ← Rat.mul_assoc, Rat.div_mul_cancel hmr]
    have whole : (Dyadic.ofOdd n k hn).toRat / (Dyadic.ofOdd m l hm).toRat * 2 ^ p = (n' : Rat) / m' * 2 ^ (p - k + l) := by
      rw [Dyadic.toRat_ofOdd_eq_mul_two_pow, Dyadic.toRat_ofOdd_eq_mul_two_pow, ← same, show p - k + l = -k + (l + p) by omega, Rat.zpow_add two_ne, Rat.zpow_add two_ne, Rat.div_def, Rat.div_def, inv_mul,
        ← Rat.zpow_neg, Int.neg_neg]
      grind
    by_cases he : 0 ≤ p - k + l
    · simp only [he, ↓reduceIte]
      refine quotient_of_integers (a := .ofOdd n k hn) (b := .ofOdd m l hm) hpos hb ?_
      rw [whole, shiftLeft_cast n' he, Rat.div_def, Rat.div_def]; grind
    · simp only [he, ↓reduceIte]
      have he : 0 ≤ -(p - k + l) := by omega
      have pow : (0 : Rat) < 2 ^ (-(p - k + l)) := Rat.zpow_pos (by decide)
      have cast := shiftLeft_cast m' he
      have hpos' : 0 < m' <<< (-(p - k + l)).toNat := by
        rw [Int.shiftLeft_eq]; exact Int.mul_pos hpos (Int.pow_pos (by decide))
      refine quotient_of_integers (a := .ofOdd n k hn) (b := .ofOdd m l hm) hpos' hb ?_
      rw [whole, cast, Rat.div_def, Rat.div_def, inv_mul, ← Rat.zpow_neg, Int.neg_neg, Rat.mul_assoc]

namespace Interval

/-- `mul`, where a single number has two products and not four. -/
def mulByEnds (a b : Interval) : Interval :=
  if a.low = a.high then let (p, q) := (a.low * b.low, a.low * b.high); ⟨least p q, greatest p q⟩
  else if b.low = b.high then let (p, r) := (a.low * b.low, a.high * b.low); ⟨least p r, greatest p r⟩
  else
    let (p, q, r, s) := (a.low * b.low, a.low * b.high, a.high * b.low, a.high * b.high)
    ⟨least (least p q) (least r s), greatest (greatest p q) (greatest r s)⟩

/-- `div`, where a single number has two quotients and not four, and two of them have one. -/
def divByEnds (count : Nat) (a b : Interval) : Interval :=
  if a.low = a.high then if b.low = b.high then quotient count a.low b.low else (quotient count a.low b.low).hull (quotient count a.low b.high)
  else if b.low = b.high then (quotient count a.low b.low).hull (quotient count a.high b.low)
  else ((quotient count a.low b.low).hull (quotient count a.low b.high)).hull ((quotient count a.high b.low).hull (quotient count a.high b.high))

private theorem least_self (x : Dyadic) : least x x = x := ite_self x
private theorem greatest_self (x : Dyadic) : greatest x x = x := ite_self x
private theorem hull_self (i : Interval) : i.hull i = i := by rw [hull, least_self, greatest_self]

/-- spec 065 FR5: with the products of fewer ends the result is the same. -/
@[csimp] theorem mul_eq : @mul = @mulByEnds := by
  funext a b
  unfold mul mulByEnds
  split
  · next h => simp only [← h, least_self, greatest_self]
  · split
    · next h => simp only [← h, least_self, greatest_self]
    · rfl

/-- spec 065 FR5: with the quotients of fewer ends the result is the same. -/
@[csimp] theorem div_eq : @div = @divByEnds := by
  funext count a b
  unfold div divByEnds
  split
  · next h => split
              · next h' => simp only [← h, ← h', hull_self]
              · simp only [← h, hull_self]
  · split
    · next h => simp only [← h, hull_self]
    · rfl

end Interval

/-! ## Every number stays between the bounds -/

/-- Whether a rational number is in an interval. -/
def Interval.Has (i : Interval) (q : Rat) : Prop := i.low.toRat ≤ q ∧ q ≤ i.high.toRat

section

private theorem least_le_left (x y : Dyadic) : (least x y).toRat ≤ x.toRat := by
  rw [Dyadic.toRat_le_toRat_iff, least]
  split
  · exact Std.le_of_lt ‹_›
  · exact Dyadic.le_refl _

private theorem least_le_right (x y : Dyadic) : (least x y).toRat ≤ y.toRat := by
  rw [Dyadic.toRat_le_toRat_iff, least]
  split
  · exact Dyadic.le_refl _
  · exact Dyadic.not_lt.mp ‹_›

private theorem le_greatest_left (x y : Dyadic) : x.toRat ≤ (greatest x y).toRat := by
  rw [Dyadic.toRat_le_toRat_iff, greatest]
  split
  · exact Std.le_of_lt ‹_›
  · exact Dyadic.le_refl _

private theorem le_greatest_right (x y : Dyadic) : y.toRat ≤ (greatest x y).toRat := by
  rw [Dyadic.toRat_le_toRat_iff, greatest]
  split
  · exact Dyadic.le_refl _
  · exact Dyadic.not_lt.mp ‹_›

/-- What is between two numbers is between their products with a third one. -/
theorem mul_between (x : Rat) {a b c : Rat} (h : a ≤ b) (h' : b ≤ c) :
    x * a ≤ x * b ∧ x * b ≤ x * c ∨ x * c ≤ x * b ∧ x * b ≤ x * a := by
  rcases Std.le_total (a := 0) (b := x) with hx | hx
  · exact .inl ⟨Rat.mul_le_mul_of_nonneg_left h hx, Rat.mul_le_mul_of_nonneg_left h' hx⟩
  · have hx : 0 ≤ -x := by simpa using Rat.neg_le_neg hx
    have p := Rat.mul_le_mul_of_nonneg_left h hx
    have q := Rat.mul_le_mul_of_nonneg_left h' hx
    simp only [Rat.neg_mul, Rat.neg_le_neg_iff] at p q
    exact .inr ⟨q, p⟩

/-- A product of two numbers that are between others is between products of these. -/
theorem mul_corners {a b c d q r low high : Rat} (ha : a ≤ q) (hb : q ≤ b) (hc : c ≤ r) (hd : r ≤ d)
    (h1 : low ≤ a * c ∧ a * c ≤ high) (h2 : low ≤ a * d ∧ a * d ≤ high)
    (h3 : low ≤ b * c ∧ b * c ≤ high) (h4 : low ≤ b * d ∧ b * d ≤ high) : low ≤ q * r ∧ q * r ≤ high := by
  have p := mul_between a hc hd
  have p' := mul_between b hc hd
  have p'' := mul_between r ha hb
  simp only [Rat.mul_comm r] at p''
  grind

end

namespace Interval

theorem has_point (x : Dyadic) : (point x).Has x.toRat := ⟨Rat.le_refl, Rat.le_refl⟩

theorem Has.neg {a : Interval} {q : Rat} (h : a.Has q) : a.neg.Has (-q) := by
  simp only [Has, Interval.neg, Dyadic.toRat_neg] at h ⊢
  exact ⟨Rat.neg_le_neg h.2, Rat.neg_le_neg h.1⟩

theorem Has.add {a b : Interval} {q r : Rat} (h : a.Has q) (h' : b.Has r) : (a.add b).Has (q + r) := by
  simp only [Has, Interval.add, Dyadic.toRat_add] at h h' ⊢
  grind

theorem Has.sub {a b : Interval} {q r : Rat} (h : a.Has q) (h' : b.Has r) : (a.sub b).Has (q - r) := by
  rw [Rat.sub_eq_add_neg]
  exact h.add h'.neg

theorem Has.hullLeft {a : Interval} (b : Interval) {q : Rat} (h : a.Has q) : (a.hull b).Has q :=
  ⟨Rat.le_trans (least_le_left ..) h.1, Rat.le_trans h.2 (le_greatest_left ..)⟩

theorem Has.hullRight (a : Interval) {b : Interval} {q : Rat} (h : b.Has q) : (a.hull b).Has q :=
  ⟨Rat.le_trans (least_le_right ..) h.1, Rat.le_trans h.2 (le_greatest_right ..)⟩

/-- spec 065 FR5: the product of two numbers is between the bounds of the product. -/
theorem Has.mul {a b : Interval} {q r : Rat} (h : a.Has q) (h' : b.Has r) : (a.mul b).Has (q * r) := by
  refine mul_corners h.1 h.2 h'.1 h'.2 ?_ ?_ ?_ ?_ <;> rw [← Dyadic.toRat_mul]
  · exact ⟨Rat.le_trans (least_le_left ..) (least_le_left ..), Rat.le_trans (le_greatest_left ..) (le_greatest_left ..)⟩
  · exact ⟨Rat.le_trans (least_le_left ..) (least_le_right ..), Rat.le_trans (le_greatest_right ..) (le_greatest_left ..)⟩
  · exact ⟨Rat.le_trans (least_le_right ..) (least_le_left ..), Rat.le_trans (le_greatest_left ..) (le_greatest_right ..)⟩
  · exact ⟨Rat.le_trans (least_le_right ..) (least_le_right ..), Rat.le_trans (le_greatest_right ..) (le_greatest_right ..)⟩

theorem Has.widen {a : Interval} {more : Dyadic} {q : Rat} (h : a.Has q) (hm : 0 ≤ more) : (a.widen more).Has q := by
  have hm := Dyadic.toRat_le_toRat_iff.mpr hm
  simp only [Has, Interval.widen, Dyadic.toRat_sub, Dyadic.toRat_add] at h ⊢
  have : (0 : Dyadic).toRat = 0 := rfl
  grind

theorem Has.round {a : Interval} {q : Rat} (count : Nat) (h : a.Has q) : (a.round count).Has q :=
  ⟨Rat.le_trans (Dyadic.toRat_le_toRat_iff.mpr Dyadic.roundDown_le) h.1, Rat.le_trans h.2 (Dyadic.toRat_le_toRat_iff.mpr Dyadic.le_roundUp)⟩

/-- The absolute value of what is in an interval is in that of the interval. -/
theorem Has.abs {a : Interval} {q : Rat} (h : a.Has q) : a.abs.Has (if q < 0 then -q else q) := by
  have zero : (0 : Dyadic).toRat = 0 := rfl
  unfold Interval.abs
  split
  · rename_i hl
    have hl := Dyadic.toRat_le_toRat_iff.mpr hl
    have : ¬q < 0 := by have := h.1; grind
    simpa [this] using h
  · split
    · rename_i _ hh
      have hh := Dyadic.toRat_le_toRat_iff.mpr hh
      split
      · exact h.neg
      · have : q = 0 := by have := h.2; grind
        subst this
        simpa using h.neg
    · refine ⟨by rw [zero]; grind, ?_⟩
      have left := le_greatest_left (-a.low) a.high
      have right := le_greatest_right (-a.low) a.high
      rw [Dyadic.toRat_neg] at left
      have := h.1
      have := h.2
      grind

/-- spec 065 FR5: what is decided holds for all numbers of the two intervals. -/
theorem less_says {a b : Interval} {q r : Rat} (ha : a.Has q) (hb : b.Has r) {is : Bool} (h : less a b = some is) : is = decide (q < r) := by
  unfold less at h
  split at h
  · rename_i lt
    have lt := Dyadic.toRat_lt_toRat_iff.mpr lt
    cases h
    exact (decide_eq_true (Std.lt_of_le_of_lt ha.2 (Std.lt_of_lt_of_le lt hb.1))).symm
  · split at h
    · rename_i le
      have le := Dyadic.toRat_le_toRat_iff.mpr le
      cases h
      exact (decide_eq_false (Rat.not_lt.mpr (Rat.le_trans hb.2 (Rat.le_trans le ha.1)))).symm
    · cases h

/-- spec 065 FR5: the same for the question whether two numbers are one. -/
theorem same_says {a b : Interval} {q r : Rat} (ha : a.Has q) (hb : b.Has r) {is : Bool} (h : same a b = some is) : is = decide (q = r) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  unfold same at h
  split at h
  · rename_i apart
    cases h
    refine (decide_eq_false ?_).symm
    rcases apart with lt | lt <;> have lt := Dyadic.toRat_lt_toRat_iff.mpr lt <;> grind
  · split at h
    · rename_i nowhere points
      simp only [isPoint, decide_eq_true_eq, not_or, Dyadic.not_lt] at points nowhere
      have x := Dyadic.toRat_le_toRat_iff.mpr nowhere.1
      have y := Dyadic.toRat_le_toRat_iff.mpr nowhere.2
      have u := congrArg Dyadic.toRat points.1
      have v := congrArg Dyadic.toRat points.2
      cases h
      exact (decide_eq_true (by grind)).symm
    · cases h

end Interval

/-- A quotient of two numbers is between its bounds. -/
theorem quotient_has (count : Nat) (a : Dyadic) {b : Dyadic} (hb : b ≠ 0) : (quotient count a b).Has (a.toRat / b.toRat) := by
  match a, b with
  | _, .zero => exact absurd rfl hb
  | .zero, .ofOdd n k hn =>
    have : (Dyadic.zero : Dyadic).toRat = 0 := rfl
    simp only [quotient, exponent, this, Rat.div_def, Rat.zero_mul]
    exact Interval.has_point 0
  | .ofOdd m j hm, .ofOdd n k hn =>
    simp only [quotient, exponent]
    generalize (count : Int) + 1 - (_ - _) = precision
    have low : (Dyadic.divAtPrec (.ofOdd m j hm) (.ofOdd n k hn) precision) =
      ((Dyadic.ofOdd m j hm).toRat / (Dyadic.ofOdd n k hn).toRat).toDyadic precision := rfl
    rw [low]
    generalize hq : (Dyadic.ofOdd m j hm).toRat / (Dyadic.ofOdd n k hn).toRat = q
    split
    · rename_i h
      have h := congrArg Dyadic.toRat h
      rw [Dyadic.toRat_mul] at h
      have hb : (Dyadic.ofOdd n k hn).toRat ≠ 0 := by rw [ne_eq, Dyadic.toRat_eq_zero_iff]; exact hb
      have : (q.toDyadic precision).toRat = q := calc
        _ = (q.toDyadic precision).toRat * (Dyadic.ofOdd n k hn).toRat * (Dyadic.ofOdd n k hn).toRat⁻¹ := by
          rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]
        _ = q := by rw [h, ← Rat.div_def, hq]
      simpa only [this] using Interval.has_point (q.toDyadic precision)
    · refine ⟨Rat.toRat_toDyadic_le, ?_⟩
      have := Rat.lt_toRat_toDyadic_add (x := q) (prec := precision)
      simpa [twoTo, scaled] using Rat.le_of_lt this

private theorem inv_between {a b c : Rat} (ha : 0 < a) (h : a ≤ b) (h' : b ≤ c) : c⁻¹ ≤ b⁻¹ ∧ b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := Std.lt_of_lt_of_le ha h
  have hc : 0 < c := Std.lt_of_lt_of_le hb h'
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := b * c) _ (Rat.mul_pos hb hc)
    rw [Rat.mul_comm b c, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hc), Rat.one_mul, Rat.mul_comm c b, ← Rat.mul_assoc,
      Rat.inv_mul_cancel _ (Rat.ne_of_gt hb), Rat.one_mul]
    exact h'
  · apply Rat.le_of_mul_le_mul_right (c := a * b) _ (Rat.mul_pos ha hb)
    rw [Rat.mul_comm a b, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hb), Rat.one_mul, Rat.mul_comm b a, ← Rat.mul_assoc,
      Rat.inv_mul_cancel _ (Rat.ne_of_gt ha), Rat.one_mul]
    exact h

/-- spec 065 FR5: the quotient of two numbers is between the bounds of the quotient, if the second interval has only positive numbers. -/
theorem Interval.Has.div {a b : Interval} {q r : Rat} (count : Nat) (h : a.Has q) (h' : b.Has r) (hb : 0 < b.low) :
    (a.div count b).Has (q / r) := by
  have pos := Dyadic.toRat_lt_toRat_iff.mpr hb
  have zero : (0 : Dyadic).toRat = 0 := rfl
  rw [zero] at pos
  have order : b.low.toRat ≤ b.high.toRat := Rat.le_trans h'.1 h'.2
  have ne : ∀ {x : Dyadic}, 0 < x.toRat → x ≠ 0 := fun h e => by subst e; exact absurd h (by rw [zero]; exact Rat.lt_irrefl)
  have hl : b.low ≠ 0 := ne pos
  have hh : b.high ≠ 0 := ne (Std.lt_of_lt_of_le pos order)
  have inv := inv_between pos h'.1 h'.2
  rw [Rat.div_def]
  refine mul_corners h.1 h.2 inv.1 inv.2 ?_ ?_ ?_ ?_ <;> rw [← Rat.div_def]
  · exact Interval.Has.hullLeft _ (Interval.Has.hullRight _ (quotient_has count a.low hh))
  · exact Interval.Has.hullLeft _ (Interval.Has.hullLeft _ (quotient_has count a.low hl))
  · exact Interval.Has.hullRight _ (Interval.Has.hullRight _ (quotient_has count a.high hh))
  · exact Interval.Has.hullRight _ (Interval.Has.hullLeft _ (quotient_has count a.high hl))

theorem ofRat_has (count : Nat) (q : Rat) : (ofRat count q).Has q := by
  dsimp only [ofRat]
  split
  · rename_i h
    have := Interval.has_point (q.toDyadic count)
    rwa [h] at this
  · have low : (q.toDyadic count).toRat ≤ q := Rat.toRat_toDyadic_le
    have high := Rat.le_of_lt (Rat.lt_toRat_toDyadic_add (x := q) (prec := count))
    exact ⟨low, by simpa [twoTo, scaled] using high⟩

end Raster.Real
