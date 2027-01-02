import Wasm.Gen.NumericsVector

/-!
# What the numeric functions are

The document's chapter on numerics has formulas that say what a result satisfies, and not how to find it. The functions that compute
these are in `numerics.spectec` of `wasm-gen`, in the source's own notation, and three of them in `Wasm.Base`. Here is that each is
what its formula says, and that nothing else is.
-/

namespace Wasm.Numbers

/-! ## Integers next to a rational number -/

/-- spec 016 FR1: the integer i with q ≤ i < q + 1, of which there is one. -/
theorem ceilz_iff {q : Rat} {i : Int} : Spec.ceilz q = i ↔ q ≤ (i : Rat) ∧ (i : Rat) < q + 1 := by
  unfold Spec.ceilz
  have : (-Spec.floorz (-q) = i) ↔ Spec.floorz (-q) = -i := by omega
  rw [this, Spec.floorz_iff, Rat.intCast_neg]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> grind

/-- spec 016 FR1: truncation of a number that is not negative (“`\truncz(\pm q) = \pm i` if `i ∈ ℕ` and `+q - 1 < i ≤ +q`”). -/
theorem truncz_iff {q : Rat} (h : 0 ≤ q) {i : Int} : Spec.truncz q = i ↔ 0 ≤ i ∧ q - 1 < (i : Rat) ∧ (i : Rat) ≤ q := by
  unfold Spec.truncz
  rw [ite_eq_left (by simpa using h), Spec.floorz_iff]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨?_, by grind, a⟩
    have : ((-1 : Int) : Rat) < (i : Rat) := by
      rw [show ((-1 : Int) : Rat) = -1 from rfl]; grind
    have := Rat.intCast_lt_intCast.mp this
    omega
  · rintro ⟨_, a, b⟩
    exact ⟨b, by grind⟩

/-- spec 016 FR1: and of its negative. -/
theorem truncz_neg (q : Rat) : Spec.truncz (-q) = -Spec.truncz q := by
  unfold Spec.truncz
  by_cases a : q ≥ 0 <;> by_cases b : -q ≥ 0
  · have : q = 0 := by grind
    subst this
    decide +kernel
  · simp [a, b]
  · simp [a, b]
  · grind

/-- spec 016 FR1: the nearest integer, and of two that are equally near the even one. -/
theorem nearz_iff {q : Rat} {i : Int} : Spec.nearz q = i ↔
    (q - (i : Rat) < 1 / 2 ∧ (i : Rat) - q < 1 / 2) ∨ ((q - (i : Rat) = 1 / 2 ∨ (i : Rat) - q = 1 / 2) ∧ i % 2 = 0) := by
  obtain ⟨low, high⟩ := Spec.floorz_iff.mp (rfl : Spec.floorz q = Spec.floorz q)
  have whole {j : Int} (a : (Spec.floorz q : Rat) - 1 < (j : Rat)) (b : (j : Rat) < (Spec.floorz q : Rat) + 2) :
      j = Spec.floorz q ∨ j = Spec.floorz q + 1 := by
    have a : Spec.floorz q - 1 < j := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_sub]; exact a)
    have b : j < Spec.floorz q + 2 := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_add]; exact b)
    omega
  have half : Spec.floorz ((Spec.floorz q : Rat) / 2 + 1 / 2) = (Spec.floorz q + 1) / 2 := by
    rw [Spec.floorz_iff]
    generalize Spec.floorz q = k
    have a : (((k + 1) / 2 : Int) : Rat) * 2 ≤ (k : Rat) + 1 := by
      have h : (k + 1) / 2 * 2 ≤ k + 1 := by omega
      have := Rat.intCast_le_intCast.mpr h
      rw [Rat.intCast_mul, Rat.intCast_add] at this
      exact this
    have b : (k : Rat) + 1 < (((k + 1) / 2 : Int) : Rat) * 2 + 2 := by
      have h : k + 1 < (k + 1) / 2 * 2 + 2 := by omega
      have := Rat.intCast_lt_intCast.mpr h
      rw [Rat.intCast_add, Rat.intCast_add, Rat.intCast_mul] at this
      exact this
    constructor <;> grind
  unfold Spec.nearz
  generalize Spec.floorz q = k at *
  split
  · next h =>
    constructor
    · rintro rfl; left; constructor <;> grind
    · intro h'
      have : i = k ∨ i = k + 1 := whole (by grind) (by grind)
      rcases this with rfl | rfl
      · rfl
      · rw [Rat.intCast_add] at h'
        exfalso
        have : ((1 : Int) : Rat) = 1 := rfl
        rcases h' with h' | h' <;> grind
  · next h =>
    split
    · next h1 =>
      constructor
      · rintro rfl
        left
        rw [Rat.intCast_add]
        have : ((1 : Int) : Rat) = 1 := rfl
        constructor <;> grind
      · intro h'
        have : i = k ∨ i = k + 1 := whole (by grind) (by grind)
        rcases this with rfl | rfl
        · exfalso; rcases h' with h' | h' <;> grind
        · rfl
    · next h1 =>
      have eq : q = (k : Rat) + 1 / 2 := by grind
      rw [half]
      constructor
      · rintro rfl
        right
        refine ⟨?_, by omega⟩
        rcases (by omega : (k + 1) / 2 * 2 = k ∨ (k + 1) / 2 * 2 = k + 1) with e | e <;> rw [e]
        · left; grind
        · right; rw [Rat.intCast_add]; have : ((1 : Int) : Rat) = 1 := rfl; grind
      · intro h'
        have : i = k ∨ i = k + 1 := whole (by grind) (by grind)
        have even : i % 2 = 0 := by
          rcases h' with h' | h'
          · exfalso
            rcases this with rfl | rfl
            · grind
            · rw [Rat.intCast_add] at h'
              have : ((1 : Int) : Rat) = 1 := rfl
              grind
          · exact h'.2
        omega

/-! ## Powers of two and roots -/

theorem twoTo_eq (i : Int) : twoTo i = (2 : Rat) ^ i := by
  unfold twoTo
  split
  · next h =>
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Rat.zpow_natCast, Int.toNat_natCast, Rat.natCast_pow]
    rfl
  · next h =>
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := -i) (by omega)
    have : i = -(n : Int) := by omega
    subst this
    rw [Rat.zpow_neg, Rat.zpow_natCast, Int.neg_neg, Int.toNat_natCast, Rat.natCast_pow, Rat.div_def, Rat.one_mul]
    rfl

/-- spec 016 FR1: `$pow2` is the power of two with an exponent of either sign. -/
theorem pow2_eq (i : Int) : Spec.pow2 i = some ((2 : Rat) ^ i) := by
  rw [← twoTo_eq]
  unfold Spec.pow2 twoTo
  by_cases h : i ≥ 0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [Int.toNat?]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := -i) (by omega)
    rw [ite_eq_right h, ite_eq_right (by omega), hn]
    simp [Int.toNat?]

theorem two_pow_pos (i : Int) : (0 : Rat) < 2 ^ i := Rat.zpow_pos (by decide)

theorem two_pow_succ (i : Int) : (2 : Rat) ^ (i + 1) = 2 ^ i * 2 := Rat.zpow_add_one (by decide) i

theorem two_pow_mono {i j : Int} (h : i ≤ j) : (2 : Rat) ^ i ≤ 2 ^ j := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := j - i) (by omega)
  obtain rfl : j = i + (n : Int) := by omega
  clear hn h
  induction n with
  | zero => simp
  | succ n ih =>
    have : i + ((n + 1 : Nat) : Int) = i + (n : Int) + 1 := by omega
    rw [this, two_pow_succ]
    have := two_pow_pos (i + n)
    grind

theorem two_pow_lt {i j : Int} : (2 : Rat) ^ i < 2 ^ j ↔ i < j := by
  constructor
  · intro h
    by_cases a : i < j
    · exact a
    · have := two_pow_mono (by omega : j ≤ i)
      grind
  · intro h
    have := two_pow_mono (by omega : i + 1 ≤ j)
    rw [two_pow_succ] at this
    have := two_pow_pos i
    grind

theorem two_pow_le {i j : Int} : (2 : Rat) ^ i ≤ 2 ^ j ↔ i ≤ j := by
  constructor
  · intro h
    by_cases a : i ≤ j
    · exact a
    · have := two_pow_lt.mpr (by omega : j < i)
      grind
  · exact two_pow_mono

theorem two_pow_nat (n : Nat) : (2 : Rat) ^ (n : Int) = ((2 ^ n : Nat) : Rat) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]; rfl

theorem two_pow_add (i j : Int) : (2 : Rat) ^ (i + j) = 2 ^ i * 2 ^ j := Rat.zpow_add (by decide) i j

/-- A rational number times its denominator is its numerator. -/
theorem mul_den (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have positive : ((q.den : Int) : Rat) ≠ 0 := by
    have := Rat.natCast_pos.mpr q.den_pos
    exact fun h => Rat.lt_irrefl (a := 0) (by rw [show ((q.den : Int) : Rat) = (q.den : Rat) from rfl] at h; grind)
  have : q = (q.num : Rat) / ((q.den : Int) : Rat) := by rw [← Rat.divInt_eq_div, Rat.num_divInt_den]
  have e := congrArg (· * ((q.den : Int) : Rat)) this
  simp only [Rat.div_mul_cancel positive] at e
  exact e

/-- spec 016 FR1: the integer i with 2^i ≤ q < 2^(i + 1), of which there is one. -/
theorem log2z_iff {q : Rat} (h : 0 < q) {i : Int} : Spec.log2z q = some i ↔ (2 : Rat) ^ i ≤ q ∧ q < 2 ^ (i + 1) := by
  -- There is not more than one.
  have one {i j : Int} (a : (2 : Rat) ^ i ≤ q) (b : q < 2 ^ (j + 1)) : i ≤ j := by
    have : (2 : Rat) ^ i < 2 ^ (j + 1) := by grind
    have := two_pow_lt.mp this
    omega
  -- With the lengths of the numerator and of the denominator it is between two powers.
  have positive : 0 < q.num := by
    have := Rat.num_nonneg.mpr (Rat.le_of_lt h)
    have : q.num ≠ 0 := fun e => by have := Rat.num_eq_zero.mp e; grind
    omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt positive)
  have value : q * (q.den : Rat) = (n : Rat) := by rw [mul_den, hn]; rfl
  have n0 : n ≠ 0 := by omega
  have d0 : q.den ≠ 0 := q.den_nz
  have low_n := Rat.natCast_le_natCast.mpr (Nat.log2_self_le n0)
  have high_n := Rat.natCast_lt_natCast.mpr (Nat.lt_log2_self (n := n))
  have low_d := Rat.natCast_le_natCast.mpr (Nat.log2_self_le d0)
  have high_d := Rat.natCast_lt_natCast.mpr (Nat.lt_log2_self (n := q.den))
  rw [← two_pow_nat] at low_n high_n low_d high_d
  rw [show ((n.log2 + 1 : Nat) : Int) = (n.log2 : Int) + 1 from rfl, two_pow_succ] at high_n
  rw [show ((q.den.log2 + 1 : Nat) : Int) = (q.den.log2 : Int) + 1 from rfl, two_pow_succ] at high_d
  have d_positive : (0 : Rat) < q.den := Rat.natCast_pos.mpr q.den_pos
  -- 2^(a - b) with a and b these lengths.
  have split : (2 : Rat) ^ ((n.log2 : Int) - (q.den.log2 : Int)) * 2 ^ (q.den.log2 : Int) = 2 ^ (n.log2 : Int) := by
    rw [← two_pow_add]; congr 1; omega
  have pd := two_pow_pos (q.den.log2 : Int)
  have pk := two_pow_pos ((n.log2 : Int) - (q.den.log2 : Int))
  generalize hk : (n.log2 : Int) - (q.den.log2 : Int) = k at *
  generalize (2 : Rat) ^ (n.log2 : Int) = N at *
  generalize hD : (2 : Rat) ^ (q.den.log2 : Int) = D at *
  -- It is below twice the power, and above half of it.
  have above : q < 2 ^ (k + 1) := by
    rw [two_pow_succ]
    refine Rat.lt_of_mul_lt_mul_right (c := (q.den : Rat)) ?_ (Rat.le_of_lt d_positive)
    have := Rat.mul_le_mul_of_nonneg_left (a := D) (b := (q.den : Rat)) (c := 2 ^ k * 2) low_d (by grind)
    grind
  have below : (2 : Rat) ^ (k - 1) ≤ q := by
    have half : (2 : Rat) ^ (k - 1) * 2 = 2 ^ k := by rw [← two_pow_succ]; congr 1; omega
    refine Rat.le_of_mul_le_mul_right (c := (q.den : Rat)) ?_ d_positive
    have p1 := two_pow_pos (k - 1)
    have := Rat.mul_le_mul_of_nonneg_left (a := (q.den : Rat)) (b := D * 2) (c := 2 ^ (k - 1)) (Rat.le_of_lt high_d) (Rat.le_of_lt p1)
    have e : (2 : Rat) ^ (k - 1) * (D * 2) = 2 ^ k * D := by rw [← half]; grind
    rw [value]
    grind
  unfold Spec.log2z
  rw [ite_eq_left h, hn, Int.toNat_natCast]
  simp only [hk, Option.some.injEq, twoTo_eq]
  constructor
  · rintro rfl
    split
    · next a => exact ⟨a, above⟩
    · next a => exact ⟨below, by rw [show k - 1 + 1 = k by omega]; grind⟩
  · rintro ⟨a, b⟩
    split
    · next c => have := one a above; have := one c b; omega
    · next c =>
      have := one a above
      have := one below b
      have : i ≠ k := fun e => c (e ▸ a)
      omega

/-- spec 016 FR1: a number that is not positive has none. -/
theorem log2z_none {q : Rat} (h : ¬0 < q) : Spec.log2z q = none := by unfold Spec.log2z; simp [h]

/-- The root from its highest bit on. -/
theorem rootBits_spec {n : Nat} : ∀ {k s : Nat}, s * s ≤ n → n < (s + 2 ^ k) * (s + 2 ^ k) →
    rootBits n k s * rootBits n k s ≤ n ∧ n < (rootBits n k s + 1) * (rootBits n k s + 1)
  | 0, _, low, high => ⟨low, by simpa [rootBits] using high⟩
  | k + 1, s, low, high => by
    unfold rootBits
    split
    · next h => exact rootBits_spec h (by rw [Nat.add_assoc, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega]; exact high)
    · next h => exact rootBits_spec low (by omega)

/-- spec 016 FR1: the natural number n with n² ≤ q < (n + 1)², of which there is one. -/
theorem sqrtz_iff {q : Rat} (h : 0 ≤ q) {n : Nat} : Spec.sqrtz q = some n ↔
    ((n * n : Nat) : Rat) ≤ q ∧ q < (((n + 1) * (n + 1) : Nat) : Rat) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.le_floor_iff.mpr (by simpa using h) : (0 : Int) ≤ q.floor)
  -- The same is so of the floor.
  have low {a : Nat} : ((a : Nat) : Rat) ≤ q ↔ a ≤ m := by
    rw [show ((a : Nat) : Rat) = ((a : Int) : Rat) from rfl, ← Rat.le_floor_iff, hm]; omega
  have high {a : Nat} : q < ((a : Nat) : Rat) ↔ m < a := by
    rw [show ((a : Nat) : Rat) = ((a : Int) : Rat) from rfl, ← Rat.floor_lt_iff, hm]; omega
  rw [low, high]
  unfold Spec.sqrtz
  rw [ite_eq_left h, hm, Int.toNat_natCast, Option.some.injEq]
  have found : rootBits m (m.log2 / 2 + 1) 0 * rootBits m (m.log2 / 2 + 1) 0 ≤ m ∧
      m < (rootBits m (m.log2 / 2 + 1) 0 + 1) * (rootBits m (m.log2 / 2 + 1) 0 + 1) := by
    refine rootBits_spec (by omega) ?_
    rw [Nat.zero_add, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  generalize rootBits m (m.log2 / 2 + 1) 0 = r at *
  constructor
  · rintro rfl; exact found
  · rintro ⟨a, b⟩
    have less {x y : Nat} (a : x * x ≤ m) (b : m < (y + 1) * (y + 1)) : x ≤ y := by
      by_cases h : x ≤ y
      · exact h
      · have := Nat.mul_le_mul (by omega : y + 1 ≤ x) (by omega : y + 1 ≤ x); omega
    have := less a found.2
    have := less found.1 b
    omega

/-- spec 016 FR1: a negative number has none. -/
theorem sqrtz_none {q : Rat} (h : ¬0 ≤ q) : Spec.sqrtz q = none := by unfold Spec.sqrtz; simp [h]

/-! ## Bits -/

theorem bit_lt (b : Bit) : b.toNat < 2 := b.isLt

theorem bit_ext {a b : Bit} (h : a.toNat = b.toNat) : a = b := BitVec.eq_of_toNat_eq h

theorem reversed_eq (bs : List Bit) : Spec.reversed bs = bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [Spec.reversed, ih]

/-- The digit d_j of a number. -/
def digit (n j : Nat) : Bit := Spec.bit (decide (n % 2 ^ (j + 1) ≥ 2 ^ j))

theorem digit_toNat (n j : Nat) : (digit n j).toNat = n / 2 ^ j % 2 := by
  have two : n % 2 ^ (j + 1) = n % 2 ^ j + 2 ^ j * (n / 2 ^ j % 2) := by rw [Nat.pow_succ, Nat.mod_mul]
  have small : n % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  unfold digit
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h | h <;> rw [h] at two ⊢
  · have : ¬ 2 ^ j ≤ n % 2 ^ (j + 1) := by omega
    simp [this, Spec.bit]
  · have : 2 ^ j ≤ n % 2 ^ (j + 1) := by omega
    simp [this, Spec.bit]

theorem highbits_succ (N n : Nat) : Spec.highbits (N + 1) n = digit n N :: Spec.highbits N n := by
  simp [Spec.highbits, reversed_eq, Spec.lowbits, List.range_succ, digit]

theorem highbits_zero (n : Nat) : Spec.highbits 0 n = [] := rfl

theorem highbits_length (N n : Nat) : (Spec.highbits N n).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [highbits_succ, ih]

/-- Only the N lowest bits of the number matter. -/
theorem highbits_add (N a n : Nat) : Spec.highbits N (2 ^ N * a + n) = Spec.highbits N n := by
  suffices ∀ k ≤ N, Spec.highbits k (2 ^ N * a + n) = Spec.highbits k n from this N (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [highbits_succ, highbits_succ, ih (by omega)]
    congr 1
    refine bit_ext ?_
    rw [digit_toNat, digit_toNat]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
    have : 2 ^ (k + j + 1) * a + n = n + 2 ^ k * (2 * (2 ^ j * a)) := by
      rw [show k + j + 1 = k + (j + 1) by omega, Nat.pow_add, Nat.pow_succ]
      rw [Nat.add_comm]
      congr 1
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_mod_self_left]

theorem number_lt (bs : List Bit) : Spec.number bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have := bit_lt b
    simp only [Spec.number, List.length_cons, Nat.pow_succ]
    rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with h | h <;> rw [h] <;> omega

theorem number_highbits (N n : Nat) : Spec.number (Spec.highbits N n) = n % 2 ^ N := by
  induction N with
  | zero => simp [highbits_zero, Spec.number, Nat.mod_one]
  | succ N ih =>
    rw [highbits_succ, Spec.number, highbits_length, ih, digit_toNat, Nat.pow_succ, Nat.mod_mul]
    rw [Nat.mul_comm (n / 2 ^ N % 2), Nat.add_comm]

theorem highbits_number (bs : List Bit) : Spec.highbits bs.length (Spec.number bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have small := number_lt bs
    rw [List.length_cons, highbits_succ, Spec.number]
    congr 1
    · refine bit_ext ?_
      rw [digit_toNat, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt small]
      have := bit_lt b
      omega
    · rw [Nat.mul_comm, highbits_add, ih]

/-- spec 016 FR1: `$ibits_N(i)` are the bits d_{N-1} … d_0 with i = 2^{N-1}·d_{N-1} + … + 2^0·d_0, and nothing else is. -/
theorem ibits_iff {N : Nat} {i : iN N} {bs : List Bit} : Spec.ibits_ N i = bs ↔ bs.length = N ∧ Spec.number bs = i.toNat := by
  unfold Spec.ibits_
  constructor
  · rintro rfl
    exact ⟨highbits_length .., by rw [number_highbits, Nat.mod_eq_of_lt i.isLt]⟩
  · rintro ⟨rfl, h⟩
    rw [← h, highbits_number]

/-- spec 016 FR1: a number of bits is the sum of its digits, each times its power of two. -/
theorem number_eq_sum (bs : List Bit) :
    Spec.number bs = ((List.range bs.length).map fun j => (bs.reverse[j]?.getD 0).toNat * 2 ^ j).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have same : (List.range bs.length).map (fun j => ((b :: bs).reverse[j]?.getD 0).toNat * 2 ^ j) =
        (List.range bs.length).map fun j => (bs.reverse[j]?.getD 0).toNat * 2 ^ j := by
      refine List.map_congr_left fun j hj => ?_
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using List.mem_range.mp hj)]
    rw [Spec.number, List.length_cons, List.range_succ, List.map_append, List.sum_append, same, ← ih]
    simp [Nat.add_comm]

/-- spec 016 FR1: `$inv_ibits_` is the inverse of `$ibits_`, on the sequences of N bits. -/
theorem inv_ibits_iff {N : Nat} {bs : List Bit} {i : iN N} : Spec.inv_ibits_ N bs = some i ↔ Spec.ibits_ N i = bs := by
  rw [ibits_iff]
  unfold Spec.inv_ibits_
  split
  · next h => rw [uN.mk?_eq_some]; simp only [h, true_and]; exact eq_comm
  · next h => simp [h]

/-! ## Bytes -/

theorem byte_ext {a b : Byte} (h : a.toNat = b.toNat) : a = b := UInt8.toNat_inj.mp h

theorem inv_littleendian_append (xs ys : List Byte) :
    Spec.inv_littleendian (xs ++ ys) = Spec.inv_littleendian ys ++ Spec.inv_littleendian xs := by
  induction xs with
  | nil => simp [Spec.inv_littleendian]
  | cons x xs ih => simp [Spec.inv_littleendian, ih]

theorem inv_littleendian_one (c : Byte) : Spec.inv_littleendian [c] = Spec.highbits 8 c.toNat := by simp [Spec.inv_littleendian]

/-- spec 016 FR1: `$inv_littleendian` is the inverse of `$littleendian`, on sequences of whole bytes. -/
theorem littleendian_iff {bs : List Bit} {bytes : List Byte} : Spec.littleendian bs = some bytes ↔ Spec.inv_littleendian bytes = bs := by
  constructor
  · intro h
    fun_induction Spec.littleendian bs generalizing bytes with
    | case1 => simp at h; subst h; rfl
    | case2 b1 b2 b3 b4 b5 b6 b7 b8 rest ih =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨bytes', h1, c, h2, rfl⟩ := h
      rw [inv_littleendian_append, inv_littleendian_one, ih h1, Byte.mk?_eq_some.mp h2]
      exact congrArg (· ++ rest) (highbits_number [b1, b2, b3, b4, b5, b6, b7, b8])
    | case3 => simp at h
  · rintro rfl
    generalize hn : bytes.length = n
    induction n generalizing bytes with
    | zero => rw [List.eq_nil_of_length_eq_zero hn]; rfl
    | succ n ih =>
      rcases List.eq_nil_or_concat bytes with rfl | ⟨init, c, rfl⟩
      · simp at hn
      · rw [List.concat_eq_append, inv_littleendian_append, inv_littleendian_one]
        have eight := highbits_length 8 c.toNat
        have value := number_highbits 8 c.toNat
        rw [Nat.mod_eq_of_lt c.toNat_lt] at value
        match Spec.highbits 8 c.toNat, eight, value with
        | [b1, b2, b3, b4, b5, b6, b7, b8], _, value =>
          have := ih (bytes := init) (by simpa using hn)
          simp [Spec.littleendian, this, value, (Byte.mk?_eq_some (b := c)).mpr rfl]

theorem inv_littleendian_length (bytes : List Byte) : (Spec.inv_littleendian bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b bs ih => simp [Spec.inv_littleendian, ih, highbits_length]; omega

/-- spec 016 FR1: `$inv_ibytes_` is the inverse of `$ibytes_`. -/
theorem inv_ibytes_iff {N : Nat} {bytes : List Byte} {i : iN N} : Spec.inv_ibytes_ N bytes = some i ↔ Spec.ibytes_ N i = some bytes := by
  unfold Spec.inv_ibytes_ Spec.ibytes_
  rw [inv_ibits_iff, littleendian_iff]
  exact eq_comm

/-- spec 016 FR1: a number of N bits has N/8 bytes, where that is a whole number. -/
theorem ibytes_isSome {N : Nat} (h : 8 ∣ N) (i : iN N) : ∃ bytes, Spec.ibytes_ N i = some bytes ∧ 8 * bytes.length = N := by
  suffices ∀ (k : Nat) (bs : List Bit), bs.length = 8 * k → ∃ bytes, Spec.littleendian bs = some bytes ∧ bytes.length = k by
    obtain ⟨k, rfl⟩ := h
    obtain ⟨bytes, h1, h2⟩ := this k (Spec.ibits_ (8 * k) i) (highbits_length ..)
    exact ⟨bytes, h1, by omega⟩
  intro k
  induction k with
  | zero => intro bs h; exact ⟨[], by rw [List.eq_nil_of_length_eq_zero h]; rfl, rfl⟩
  | succ k ih =>
    intro bs h
    match bs, h with
    | b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest, h =>
      obtain ⟨bytes, h1, h2⟩ := ih rest (by simp at h; omega)
      have small := number_lt [b1, b2, b3, b4, b5, b6, b7, b8]
      refine ⟨bytes ++ [UInt8.ofNat (Spec.number [b1, b2, b3, b4, b5, b6, b7, b8])], ?_, by simp [h2]⟩
      have : Byte.mk? (Spec.number [b1, b2, b3, b4, b5, b6, b7, b8]) = some (UInt8.ofNat (Spec.number [b1, b2, b3, b4, b5, b6, b7, b8])) :=
        Byte.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt small)
      simp [Spec.littleendian, h1, this]
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h =>
      simp at h <;> omega

/-! ## Leading and trailing zeroes, and ones -/

/-- spec 016 FR1: a sequence of bits starts with k zeroes, and then with a one if there is more. -/
theorem zeroes_iff {bs : List Bit} {k : Nat} : Spec.zeroes bs = k ↔
    ∃ rest, bs = List.replicate k 0 ++ rest ∧ (rest = [] ∨ ∃ rest', rest = 1 :: rest') := by
  induction bs generalizing k with
  | nil =>
    constructor
    · rintro rfl; exact ⟨[], rfl, .inl rfl⟩
    · rintro ⟨rest, h, _⟩
      have := congrArg List.length h
      simp at this
      simp [Spec.zeroes]; omega
  | cons b bs ih =>
    have two : b = 0 ∨ b = 1 := by
      rcases (by have := bit_lt b; omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
      · exact .inl (bit_ext h)
      · exact .inr (bit_ext h)
    rcases two with rfl | rfl
    · have next : Spec.zeroes (0 :: bs) = 1 + Spec.zeroes bs := by rw [Spec.zeroes, ite_eq_left (by decide)]
      rw [next]
      constructor
      · rintro rfl
        obtain ⟨rest, h, more⟩ := ih.mp rfl
        exact ⟨rest, by rw [Nat.add_comm, List.replicate_succ, List.cons_append, ← h], more⟩
      · rintro ⟨rest, h, more⟩
        cases k with
        | zero =>
          rcases more with rfl | ⟨rest', rfl⟩
          · simp at h
          · simp at h
        | succ k =>
          rw [List.replicate_succ, List.cons_append, List.cons.injEq] at h
          rw [ih.mpr ⟨rest, h.2, more⟩, Nat.add_comm]
    · simp only [Spec.zeroes, show ((1 : Bit).toNat = 0) = False by simp, ite_false]
      constructor
      · rintro rfl; exact ⟨1 :: bs, rfl, .inr ⟨bs, rfl⟩⟩
      · rintro ⟨rest, h, _⟩
        cases k with
        | zero => rfl
        | succ k => simp [List.replicate_succ] at h

/-! ## Floating-point numbers

There are two widths, and what is said here holds for each by the same proof, from the number of digits M of the significand and the bias
B, which is the largest exponent. -/

/-- The width is one of floating-point numbers, with M digits in the significand and the bias B. -/
structure Width (N M E B : Nat) : Prop where
  digits : Spec.M N = some M
  exponents : Spec.E N = some E
  bias : Spec.fbias N = some B
  half : 2 ^ (E - 1) = B + 1
  top : 2 ^ E = 2 * B + 2
  size : N = 1 + E + M
  digits_pos : 1 ≤ M
  exponents_pos : 1 ≤ E
  bias_pos : 1 ≤ B

theorem width_32 : Width 32 23 8 127 := by constructor <;> decide
theorem width_64 : Width 64 52 11 1023 := by constructor <;> decide

/-- There are no others. -/
theorem width_cases {N M E B : Nat} (w : Width N M E B) : N = 32 ∨ N = 64 := by
  have := w.digits
  unfold Spec.M Spec.signif at this
  split at this <;> simp_all

variable {N M E B : Nat}

theorem Width.norm (w : Width N M E B) {m : Nat} {exp : Int} : FNMag.NORM_ok N m exp ↔ m < 2 ^ M ∧ 1 - (B : Int) ≤ exp ∧ exp ≤ B := by
  unfold FNMag.NORM_ok
  simp only [w.digits, w.exponents, Option.mem_def, Option.some.injEq, exists_eq_left', w.half]
  have := w.exponents_pos
  constructor
  · rintro ⟨a, _, b, c⟩
    have b : (2 : Int) - ((B + 1 : Nat) : Int) ≤ exp := b
    have c : exp ≤ ((B + 1 : Nat) : Int) - 1 := c
    exact ⟨a, by omega, by omega⟩
  · rintro ⟨a, b, c⟩
    refine ⟨a, this, ?_, ?_⟩
    · show (2 : Int) - ((B + 1 : Nat) : Int) ≤ exp
      omega
    · show exp ≤ ((B + 1 : Nat) : Int) - 1
      omega

theorem Width.subnorm (w : Width N M E B) {m : Nat} : FNMag.SUBNORM_ok N m ↔ m < 2 ^ M := by
  unfold FNMag.SUBNORM_ok
  simp [w.digits, w.exponents, w.exponents_pos]

theorem Width.nan (w : Width N M E B) {m : Nat} : FNMag.NAN_ok N m ↔ 1 ≤ m ∧ m < 2 ^ M := by
  unfold FNMag.NAN_ok
  simp [w.digits]

/-- The digits of a number with the one before them, if it has that, and the exponent: its magnitude is `digits * 2^(exponent - M)`. -/
def parts (M B : Nat) : FNMag N → Option (Nat × Int)
  | .NORM m exp _ => some (2 ^ M + m, exp)
  | .SUBNORM m _ => some (m, 1 - B)
  | _ => none

theorem scale (M : Nat) (exp : Int) : (2 : Rat) ^ exp = ((2 ^ M : Nat) : Rat) * 2 ^ (exp - M) := by
  rw [← two_pow_nat, ← two_pow_add]; congr 1; omega

/-- spec 016 FR1, FR10: `$fmag_` is the rational number that the document writes: (1 + m·2^{-M})·2^e, or (0 + m·2^{-M})·2^e with the smallest
exponent, and an infinity or a NaN has none. -/
theorem fmag_eq (w : Width N M E B) (p : FNMag N) : Spec.fmag_ N p = (parts M B p).map fun (k, x) => (k : Rat) * 2 ^ (x - (M : Int)) := by
  have positive : ((2 ^ M : Nat) : Rat) ≠ 0 := by
    have := Rat.natCast_pos.mpr (Nat.two_pow_pos M); grind
  cases p with
  | NORM m exp h =>
    simp only [Spec.fmag_, w.digits, Option.bind_eq_bind, Option.bind_some, pow2_eq, parts, Option.map_some]
    rw [ite_eq_left (by simp), scale M exp, Rat.natCast_add]
    congr 1
    rw [← Rat.mul_assoc, Rat.add_mul, Rat.div_mul_cancel positive, Rat.one_mul, Rat.add_comm]
  | SUBNORM m h =>
    simp only [Spec.fmag_, w.digits, w.bias, Option.bind_eq_bind, Option.bind_some, pow2_eq, parts, Option.map_some]
    rw [ite_eq_left (by simp), scale M (1 - (B : Int))]
    congr 1
    rw [← Rat.mul_assoc, Rat.div_mul_cancel positive]
  | INF => rfl
  | NAN m h => rfl

theorem parts_bounds (w : Width N M E B) {p : FNMag N} {k : Nat} {x : Int} (h : parts M B p = some (k, x)) :
    k < 2 ^ (M + 1) ∧ 1 - (B : Int) ≤ x ∧ x ≤ B ∧ (1 - (B : Int) < x → 2 ^ M ≤ k) := by
  have := w.bias_pos
  cases p with
  | NORM m exp ok =>
    simp only [parts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := w.norm.mp ok
    rw [Nat.pow_succ]
    omega
  | SUBNORM m ok =>
    simp only [parts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := w.subnorm.mp ok
    rw [Nat.pow_succ]
    omega
  | INF => simp [parts] at h
  | NAN m ok => simp [parts] at h

/-- `$fround_` gives the number with these digits and this exponent, or an infinity where they are past the largest. -/
theorem fround_eq (w : Width N M E B) {n : Nat} {e : Int} (h1 : n ≤ 2 ^ (M + 1)) (h2 : 1 - (B : Int) ≤ e) (h3 : 1 - (B : Int) < e → 2 ^ M ≤ n) :
    if B < e ∨ (e = B ∧ n = 2 ^ (M + 1)) then Spec.fround_ N n e = some .INF
    else ∃ p k x, Spec.fround_ N n e = some p ∧ parts M B p = some (k, x) ∧ (k : Rat) * 2 ^ (x - (M : Int)) = n * 2 ^ (e - (M : Int)) ∧ k % 2 = n % 2 := by
  have b := w.bias_pos
  have even : 2 ^ M % 2 = 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le w.digits_pos
    rw [hj, Nat.pow_add]; omega
  have double : 2 ^ (M + 1) = 2 ^ M * 2 := Nat.pow_succ 2 M
  unfold Spec.fround_
  simp only [w.digits, w.bias, Option.mem_def, Option.some.injEq, exists_eq_left', Option.bind_eq_bind, Option.bind_some]
  split
  · next h =>
    have := Nat.two_pow_pos M
    rw [ite_eq_right (by intro h'; have := h3 (by omega); omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · next h =>
    by_cases a : n < 2 ^ M
    · have e1 : e = 1 - (B : Int) := by
        rcases Int.lt_or_eq_of_le h2 with h2 | h2
        · have := h3 h2; omega
        · exact h2.symm
      subst e1
      exact ⟨.SUBNORM n (w.subnorm.mpr a), n, 1 - B, by rw [ite_eq_left a, dite_eq_left (w.subnorm.mpr a)], rfl, rfl, rfl⟩
    · by_cases c : n < 2 ^ (M + 1)
      · have ok : FNMag.NORM_ok N (n - 2 ^ M) e := w.norm.mpr ⟨by omega, h2, by omega⟩
        refine ⟨.NORM (n - 2 ^ M) e ok, n, e, ?_, by simp only [parts]; congr 2; omega, rfl, rfl⟩
        rw [ite_eq_right a, ite_eq_left ⟨c, by omega⟩, ite_eq_left (by omega), dite_eq_left ok]
      · have top : n = 2 ^ (M + 1) := by omega
        have ok : FNMag.NORM_ok N 0 (e + 1) := w.norm.mpr ⟨Nat.two_pow_pos M, by omega, by omega⟩
        refine ⟨.NORM 0 (e + 1) ok, 2 ^ M, e + 1, ?_, rfl, ?_, by omega⟩
        · rw [ite_eq_right a, ite_eq_right (by omega), ite_eq_left (by omega), dite_eq_left ok]
        · rw [top, double, Rat.natCast_mul, show e + 1 - (M : Int) = e - M + 1 by omega, two_pow_succ]
          rw [Rat.mul_assoc]
          congr 1
          exact Rat.mul_comm _ _

/-! ## Rounding, as the document defines it -/

/-- The rational number that a floating-point number is, if it is one: `$fval_`. -/
def value (N : Nat) (z : fN N) (q : Rat) : Prop := Spec.fval_ N z = some q

/-- “An *exact* floating-point number is a rational number that is exactly representable as a floating-point number of given bit width N.”

    | \F{exact}_N &=& \fN \cap \mathbb{Q} \\
-/
def Exact (N : Nat) (q : Rat) : Prop := ∃ z : fN N, value N z q

/-- “A *limit* number for a given floating-point bit width `N` is a positive or negative number whose magnitude is the smallest power of `2` that is not exactly representable as a floating-point number of width `N`”

    | \F{limit}_N &=& 2^{2^{\expon(N)-1}} \\
-/
def limit (N : Nat) : Rat := 2 ^ (((Spec.expon N).map fun E => 2 ^ (E - 1)).getD 0)

/-- “A *candidate* number is either an exact floating-point number or a positive or negative limit number.”

    | \F{candidate}_N &=& \F{exact}_N \cup \{+\F{limit}_N, -\F{limit}_N\} \\
-/
def Candidate (N : Nat) (q : Rat) : Prop := Exact N q ∨ q = limit N ∨ q = -limit N

/-- “A *candidate pair* is a pair of candidate numbers, such that no candidate number exists that lies between the two.”

    | \F{candidatepair}_N &=& \{ (z_1, z_2) \in \F{candidate}_N^2 ~|~ z_1 < z_2 \wedge \forall z \in \F{candidate}_N, z \leq z_1 \vee z \geq z_2\} \\[1ex]
-/
def CandidatePair (N : Nat) (a b : Rat) : Prop := Candidate N a ∧ Candidate N b ∧ a < b ∧ ∀ q, Candidate N q → q ≤ a ∨ b ≤ q

/-- Whether the significand of a candidate number is even; the limits are.

    | \F{even}_N((d + m\cdot 2^{-M}) \cdot 2^e) &\Leftrightarrow& m \mod 2 = 0 \\
    | \F{even}_N(\pm \F{limit}_N) &\Leftrightarrow& \F{true} \\
-/
def Even (N : Nat) (q : Rat) : Prop :=
  q = limit N ∨ q = -limit N ∨ ∃ p : FNMag N, (value N (.POS p) q ∨ value N (.NEG p) q) ∧
    ((∃ m exp h, p = .NORM m exp h ∧ m % 2 = 0) ∨ ∃ m h, p = .SUBNORM m h ∧ m % 2 = 0)

/-- A limit is an infinity, a zero has the sign of r, and another number is itself.

    | \F{rectify}_N(r, \pm \F{limit}_N) &=& \pm \infty \\
    | \F{rectify}_N(r, 0) &=& +0 \qquad (r \geq 0) \\
    | \F{rectify}_N(r, 0) &=& -0 \qquad (r < 0) \\
    | \F{rectify}_N(r, z) &=& z \\
-/
inductive Rectify (N : Nat) (r : Rat) : Rat → fN N → Prop where
  | limit : Rectify N r (limit N) (.POS .INF)
  | neg_limit : Rectify N r (-limit N) (.NEG .INF)
  | zero {h} : 0 ≤ r → Rectify N r 0 (.POS (.SUBNORM 0 h))
  | neg_zero {h} : r < 0 → Rectify N r 0 (.NEG (.SUBNORM 0 h))
  | exact {q z} : q ≠ limit N → q ≠ -limit N → q ≠ 0 → value N z q → Rectify N r q z

/-- The nearer one of the two, and of two that are equally near the even one.

    | \F{closest}_N(r, z_1, z_2) &=& \F{rectify}_N(r, z_1) & (\iff |r-z_1|<|r-z_2|) \\
    | \F{closest}_N(r, z_1, z_2) &=& \F{rectify}_N(r, z_2) & (\iff |r-z_1|>|r-z_2|) \\
    | \F{closest}_N(r, z_1, z_2) &=& \F{rectify}_N(r, z_1) & (\iff |r-z_1|=|r-z_2| \wedge \F{even}_N(z_1)) \\
    | \F{closest}_N(r, z_1, z_2) &=& \F{rectify}_N(r, z_2) & (\iff |r-z_1|=|r-z_2| \wedge \F{even}_N(z_2)) \\[1ex]
-/
inductive Closest (N : Nat) (r a b : Rat) : fN N → Prop where
  | first {z} : (r - a).abs < (r - b).abs → Rectify N r a z → Closest N r a b z
  | second {z} : (r - a).abs > (r - b).abs → Rectify N r b z → Closest N r a b z
  | first_even {z} : (r - a).abs = (r - b).abs → Even N a → Rectify N r a z → Closest N r a b z
  | second_even {z} : (r - a).abs = (r - b).abs → Even N b → Rectify N r b z → Closest N r a b z

/-- “A real number r is converted to a floating-point value of bit width N as follows”, clause by clause.

    | \ieee_N(0) &=& +0 \\
    | \ieee_N(r) &=& r & (\iff r \in \F{exact}_N) \\
    | \ieee_N(r) &=& +\infty & (\iff r \geq +\F{limit}_N) \\
    | \ieee_N(r) &=& -\infty & (\iff r \leq -\F{limit}_N) \\
    | \ieee_N(r) &=& \F{closest}_N(r, z_1, z_2) & (\iff z_1 < r < z_2 \wedge (z_1,z_2) \in \F{candidatepair}_N) \\[1ex]
-/
inductive Ieee (N : Nat) (r : Rat) : fN N → Prop where
  | zero {h} : r = 0 → Ieee N r (.POS (.SUBNORM 0 h))
  | exact {z} : r ≠ 0 → value N z r → Ieee N r z
  | above : limit N ≤ r → Ieee N r (.POS .INF)
  | below : r ≤ -limit N → Ieee N r (.NEG .INF)
  | closest {a b z} : r ≠ 0 → ¬Exact N r → a < r → r < b → CandidatePair N a b → Closest N r a b z → Ieee N r z

/-! ## Rounding: what is computed is what the document defines -/

variable {N M E B : Nat}

theorem scaled_le {x y s : Rat} (h : 0 < s) : x * s ≤ y * s ↔ x ≤ y :=
  ⟨fun a => Rat.le_of_mul_le_mul_right a h, fun a => Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt h)⟩

theorem scaled_eq {x y s : Rat} (h : 0 < s) : x * s = y * s ↔ x = y :=
  ⟨fun a => Rat.le_antisymm ((scaled_le h).mp (by grind)) ((scaled_le h).mp (by grind)), fun a => a ▸ rfl⟩

theorem below_next {k : Nat} (h : k < 2 ^ (M + 1)) (x : Int) : (k : Rat) * 2 ^ (x - (M : Int)) < 2 ^ (x + 1) := by
  rw [show x + 1 = ((M + 1 : Nat) : Int) + (x - M) by omega, two_pow_add, two_pow_nat]
  exact (Rat.mul_lt_mul_right (two_pow_pos _)).mpr (Rat.natCast_lt_natCast.mpr h)

theorem from_power {k : Nat} (h : 2 ^ M ≤ k) (x : Int) : (2 : Rat) ^ x ≤ (k : Rat) * 2 ^ (x - (M : Int)) := by
  rw [scale M x]
  exact (scaled_le (two_pow_pos _)).mpr (Rat.natCast_le_natCast.mpr h)

/-- The digits and the exponent of a number below infinity. -/
structure Digits (M B k : Nat) (x : Int) : Prop where
  small : k < 2 ^ (M + 1)
  low : 1 - (B : Int) ≤ x
  high : x ≤ B
  normal : 1 - (B : Int) < x → 2 ^ M ≤ k

theorem Digits.of_parts (w : Width N M E B) {p : FNMag N} {k : Nat} {x : Int} (h : parts M B p = some (k, x)) : Digits M B k x := by
  obtain ⟨a, b, c, d⟩ := parts_bounds w h
  exact ⟨a, b, c, d⟩

/-- A number has only one way to write it. -/
theorem Digits.unique {k k' : Nat} {x x' : Int} (d : Digits M B k x) (d' : Digits M B k' x')
    (h : (k : Rat) * 2 ^ (x - (M : Int)) = k' * 2 ^ (x' - (M : Int))) : k = k' ∧ x = x' := by
  have not_below {k k' : Nat} {x x' : Int} (d : Digits M B k x) (d' : Digits M B k' x')
      (h : (k : Rat) * 2 ^ (x - (M : Int)) = k' * 2 ^ (x' - (M : Int))) : ¬x < x' := fun lt => by
    have a := below_next d.small x
    have b := from_power (d'.normal (by have := d.low; omega)) x'
    have := two_pow_lt.mp (Rat.not_le.mp fun c => by grind : (2 : Rat) ^ x' < 2 ^ (x + 1))
    omega
  have : x = x' := by have := not_below d d' h; have := not_below d' d h.symm; omega
  subst this
  exact ⟨Rat.natCast_inj.mp ((scaled_eq (two_pow_pos _)).mp h), rfl⟩

theorem parts_inj {p p' : FNMag N} {k : Nat} {x : Int} (w : Width N M E B) (h : parts M B p = some (k, x))
    (h' : parts M B p' = some (k, x)) : p = p' := by
  cases p <;> cases p' <;> simp only [parts, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h h'
  · obtain ⟨rfl, rfl⟩ := h; obtain ⟨a, rfl⟩ := h'; obtain rfl := Nat.add_left_cancel a; rfl
  · next ok _ ok' => have := w.subnorm.mp ok'; omega
  · next ok _ _ ok' => have := w.subnorm.mp ok; omega
  · obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, _⟩ := h'; rfl

theorem value_pos (w : Width N M E B) {p : FNMag N} {q : Rat} : value N (.POS p) q ↔
    ∃ k x, parts M B p = some (k, x) ∧ q = (k : Rat) * 2 ^ (x - (M : Int)) := by
  unfold value
  rw [show Spec.fval_ N (.POS p) = Spec.fmag_ N p from rfl, fmag_eq w]
  constructor
  · intro h
    obtain ⟨⟨k, x⟩, a, b⟩ := Option.map_eq_some_iff.mp h
    exact ⟨k, x, a, b.symm⟩
  · rintro ⟨k, x, a, rfl⟩; rw [a]; rfl

theorem value_neg {p : FNMag N} {q : Rat} : value N (.NEG p) q ↔ value N (.POS p) (-q) := by
  unfold value
  rw [show Spec.fval_ N (.POS p) = Spec.fmag_ N p from rfl, show Spec.fval_ N (.NEG p) = (Spec.fmag_ N p).bind fun n => some (-n) from rfl]
  cases Spec.fmag_ N p with
  | none => simp
  | some n => simp only [Option.bind_some, Option.some.injEq]; constructor <;> intro h <;> grind

theorem value_nonneg (w : Width N M E B) {p : FNMag N} {q : Rat} (h : value N (.POS p) q) : 0 ≤ q := by
  obtain ⟨k, x, _, rfl⟩ := (value_pos w).mp h
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (two_pow_pos _))

/-- But for the two zeroes, a rational number is one floating-point number at most. -/
theorem value_unique (w : Width N M E B) {z z' : fN N} {q : Rat} (h0 : q ≠ 0) (h : value N z q) (h' : value N z' q) : z = z' := by
  have pos {p p' : FNMag N} {q : Rat} (h : value N (.POS p) q) (h' : value N (.POS p') q) : p = p' := by
    obtain ⟨k, x, a, rfl⟩ := (value_pos w).mp h
    obtain ⟨k', x', a', e⟩ := (value_pos w).mp h'
    obtain ⟨rfl, rfl⟩ := (Digits.of_parts w a).unique (.of_parts w a') e
    exact parts_inj w a a'
  cases z <;> cases z'
  · rw [pos h h']
  · have := value_nonneg w h; have := value_nonneg w (value_neg.mp h'); grind
  · have := value_nonneg w h'; have := value_nonneg w (value_neg.mp h); grind
  · rw [pos (value_neg.mp h) (value_neg.mp h')]

theorem limit_eq (w : Width N M E B) : limit N = 2 ^ ((B : Int) + 1) := by
  have e : Spec.expon N = some E := w.exponents
  unfold limit
  rw [e, Option.map_some, Option.getD_some, w.half, ← Rat.zpow_natCast]
  rfl

theorem exact_lt_limit (w : Width N M E B) {q : Rat} (h : Exact N q) : -limit N < q ∧ q < limit N := by
  have pos {p : FNMag N} {q : Rat} (h : value N (.POS p) q) : 0 ≤ q ∧ q < limit N := by
    refine ⟨value_nonneg w h, ?_⟩
    obtain ⟨k, x, a, rfl⟩ := (value_pos w).mp h
    have d := Digits.of_parts w a
    have := below_next d.small x
    have := two_pow_mono (by have := d.high; omega : x + 1 ≤ (B : Int) + 1)
    rw [limit_eq w]
    grind
  have l : 0 < limit N := by rw [limit_eq w]; exact two_pow_pos _
  obtain ⟨z, h⟩ := h
  cases z with
  | POS p => have := pos h; constructor <;> grind
  | NEG p => have := pos (value_neg.mp h); constructor <;> grind

/-- Every number with these digits and this exponent is one of the width. -/
theorem exact_of_digits (w : Width N M E B) {k : Nat} {x : Int} (d : Digits M B k x) : Exact N ((k : Rat) * 2 ^ (x - (M : Int))) := by
  by_cases a : k < 2 ^ M
  · have e : x = 1 - (B : Int) := by
      rcases Int.lt_or_eq_of_le d.low with h | h
      · have := d.normal h; omega
      · exact h.symm
    subst e
    exact ⟨.POS (.SUBNORM k (w.subnorm.mpr a)), (value_pos w).mpr ⟨_, _, rfl, rfl⟩⟩
  · have := d.small
    rw [Nat.pow_succ] at this
    refine ⟨.POS (.NORM (k - 2 ^ M) x (w.norm.mpr ⟨by omega, d.low, d.high⟩)), (value_pos w).mpr ⟨_, _, rfl, ?_⟩⟩
    congr 3
    omega

theorem candidate_neg {q : Rat} (h : Candidate N q) : Candidate N (-q) := by
  rcases h with ⟨z, h⟩ | rfl | rfl
  · left
    cases z with
    | POS p => exact ⟨.NEG p, value_neg.mpr (by rw [Rat.neg_neg]; exact h)⟩
    | NEG p => exact ⟨.POS p, value_neg.mp h⟩
  · exact .inr (.inr rfl)
  · exact .inr (.inl (Rat.neg_neg _))

/-- The number n * 2^(e - M) where n has as many digits as fit, or one more: it is a candidate. -/
theorem candidate_grid (w : Width N M E B) {n : Nat} {e : Int} (h1 : n ≤ 2 ^ (M + 1)) (h2 : 1 - (B : Int) ≤ e) (h3 : 1 - (B : Int) < e → 2 ^ M ≤ n)
    (h4 : e ≤ B) : Candidate N ((n : Rat) * 2 ^ (e - (M : Int))) := by
  by_cases a : n < 2 ^ (M + 1)
  · exact .inl (exact_of_digits w ⟨a, h2, h4, h3⟩)
  · have : n = 2 ^ (M + 1) := by omega
    subst this
    have e1 : ((2 ^ (M + 1) : Nat) : Rat) * 2 ^ (e - (M : Int)) = 2 ^ (e + 1) := by
      rw [← two_pow_nat, ← two_pow_add]; congr 1; omega
    rcases Int.lt_or_eq_of_le h4 with h | h
    · left
      have p := Nat.two_pow_pos M
      have := exact_of_digits w (k := 2 ^ M) (x := e + 1) ⟨by rw [Nat.pow_succ]; omega, by omega, by omega, fun _ => Nat.le_refl _⟩
      rw [← scale M (e + 1)] at this
      rw [e1]
      exact this
    · right; left
      rw [e1, limit_eq w, h]

/-- Nothing that is representable lies between two neighbours on the grid of an exponent. -/
theorem no_candidate_between (w : Width N M E B) {n : Nat} {e : Int} (h1 : n < 2 ^ (M + 1)) (h2 : 1 - (B : Int) ≤ e)
    (h3 : 1 - (B : Int) < e → 2 ^ M ≤ n) (h4 : e ≤ B) {q : Rat} (c : Candidate N q) :
    q ≤ (n : Rat) * 2 ^ (e - (M : Int)) ∨ ((n + 1 : Nat) : Rat) * 2 ^ (e - (M : Int)) ≤ q := by
  have s := two_pow_pos (e - (M : Int))
  have nonneg : 0 ≤ (n : Rat) * 2 ^ (e - (M : Int)) := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt s)
  have top : ((n + 1 : Nat) : Rat) * 2 ^ (e - (M : Int)) ≤ 2 ^ (e + 1) := by
    rw [show e + 1 = ((M + 1 : Nat) : Int) + (e - M) by omega, two_pow_add, two_pow_nat]
    exact (scaled_le s).mpr (Rat.natCast_le_natCast.mpr h1)
  have l : 2 ^ (e + 1) ≤ limit N := by rw [limit_eq w]; exact two_pow_mono (by omega)
  have lp : 0 < limit N := by rw [limit_eq w]; exact two_pow_pos _
  rcases c with ⟨z, h⟩ | rfl | rfl
  · cases z with
    | NEG p => have := value_nonneg w (value_neg.mp h); left; grind
    | POS p =>
      obtain ⟨k, x, a, rfl⟩ := (value_pos w).mp h
      have d := Digits.of_parts w a
      rcases Int.lt_trichotomy x e with lt | rfl | gt
      · -- A smaller exponent: it is below the power of e, which is below n.
        left
        have := below_next d.small x
        have := two_pow_mono (by omega : x + 1 ≤ e)
        have := from_power (h3 (by have := d.low; omega)) e
        grind
      · rcases Nat.lt_or_ge n k with lt | ge
        · right; exact (scaled_le s).mpr (Rat.natCast_le_natCast.mpr lt)
        · left; exact (scaled_le s).mpr (Rat.natCast_le_natCast.mpr ge)
      · right
        have := from_power (d.normal (by omega)) x
        have := two_pow_mono (by omega : e + 1 ≤ x)
        grind
  · right; grind
  · left; grind

variable {N M E B : Nat}

/-- What `$ieee_` does with a positive number: with e the exponent and s = 2^(e - M) the distance of the grid, it takes the nearest number
n of steps, and gives n·s. -/
structure Grid (M B : Nat) (q : Rat) (e : Int) (n : Nat) : Prop where
  low : 1 - (B : Int) ≤ e
  /-- The number is below the next power of two. -/
  below : q < 2 ^ (e + 1)
  /-- And not below this one, unless the exponent is the smallest. -/
  above : 1 - (B : Int) < e → (2 : Rat) ^ e ≤ q
  nearest : ∃ m : Nat, (n = m ∨ n = m + 1) ∧ (m : Rat) * 2 ^ (e - (M : Int)) ≤ q ∧ q < ((m + 1 : Nat) : Rat) * 2 ^ (e - (M : Int))
  near : Spec.nearz (q * 2 ^ ((M : Int) - e)) = n

theorem cancel (M : Nat) (e : Int) : (2 : Rat) ^ ((M : Int) - e) * 2 ^ (e - (M : Int)) = 1 := by
  rw [← two_pow_add, show (M : Int) - e + (e - M) = 0 by omega]; exact Rat.zpow_zero _

theorem fexp_eq (w : Width N M E B) {q : Rat} (h : 0 < q) : ∃ e, Spec.fexp_ N q = some e ∧ 1 - (B : Int) ≤ e ∧ q < 2 ^ (e + 1) ∧
    (1 - (B : Int) < e → (2 : Rat) ^ e ≤ q) := by
  obtain ⟨i, hi⟩ : ∃ i, Spec.log2z q = some i := by unfold Spec.log2z; rw [ite_eq_left h]; exact ⟨_, rfl⟩
  have ⟨a, b⟩ := (log2z_iff h).mp hi
  unfold Spec.fexp_
  simp only [hi, w.bias, Option.mem_def, Option.some.injEq, exists_eq_left', Option.bind_eq_bind, Option.bind_some]
  by_cases c : i ≥ 1 - (B : Int)
  · exact ⟨i, by rw [ite_eq_left ⟨h, c⟩], c, b, fun _ => a⟩
  · refine ⟨1 - B, by rw [ite_eq_right (by simp [c])], Int.le_refl _, ?_, fun h => absurd h (by omega)⟩
    have := two_pow_mono (by omega : i + 1 ≤ 1 - (B : Int) + 1)
    grind

theorem grid (w : Width N M E B) {q : Rat} (h : 0 < q) : ∃ e n, Spec.ieee_ N q = Spec.fround_ N n e ∧ Grid M B q e n := by
  obtain ⟨e, he, low, below, above⟩ := fexp_eq w h
  have s := two_pow_pos (e - (M : Int))
  have t := two_pow_pos ((M : Int) - e)
  have c := cancel M e
  -- The number of whole steps.
  have x0 : 0 ≤ q * 2 ^ ((M : Int) - e) := Rat.mul_nonneg (Rat.le_of_lt h) (Rat.le_of_lt t)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.le_floor_iff.mpr (by simpa using x0) : (0 : Int) ≤ (q * 2 ^ ((M : Int) - e)).floor)
  obtain ⟨f1, f2⟩ := Spec.floorz_iff.mp hm
  have back : q * 2 ^ ((M : Int) - e) * 2 ^ (e - (M : Int)) = q := by rw [Rat.mul_assoc, c, Rat.mul_one]
  have m1 : (m : Rat) * 2 ^ (e - (M : Int)) ≤ q := by
    have := (scaled_le s).mpr f1
    rw [back] at this
    exact this
  have m2 : q < ((m + 1 : Nat) : Rat) * 2 ^ (e - (M : Int)) := by
    have := (Rat.mul_lt_mul_right s).mpr f2
    rw [back] at this
    rw [Rat.natCast_add]
    exact this
  have near : ∃ n : Nat, Spec.nearz (q * 2 ^ ((M : Int) - e)) = n ∧ (n = m ∨ n = m + 1) := by
    have whole := nearz_iff.mp (rfl : Spec.nearz (q * 2 ^ ((M : Int) - e)) = _)
    generalize Spec.nearz (q * 2 ^ ((M : Int) - e)) = j at *
    have close : q * 2 ^ ((M : Int) - e) - (j : Rat) ≤ 1 / 2 ∧ (j : Rat) - q * 2 ^ ((M : Int) - e) ≤ 1 / 2 := by
      generalize q * 2 ^ ((M : Int) - e) = y at whole ⊢
      generalize (j : Rat) = i at whole ⊢
      have half : (0 : Rat) ≤ 1 / 2 := by decide +kernel
      generalize (1 / 2 : Rat) = h at whole half ⊢
      rcases whole with ⟨a, b⟩ | ⟨a | a, _⟩
      · exact ⟨Rat.le_of_lt a, Rat.le_of_lt b⟩
      · constructor <;> grind
      · constructor <;> grind
    have : ((m : Nat) : Int) - 1 < j := Rat.intCast_lt_intCast.mp (by
      rw [Rat.intCast_sub, show ((1 : Int) : Rat) = 1 from rfl]; have := close.1; grind)
    have : j < ((m : Nat) : Int) + 2 := Rat.intCast_lt_intCast.mp (by
      rw [Rat.intCast_add, show ((2 : Int) : Rat) = 2 from rfl]; have := close.2; grind)
    exact ⟨j.toNat, by omega, by omega⟩
  obtain ⟨n, hn, which⟩ := near
  refine ⟨e, n, ?_, low, below, above, ⟨m, which, m1, m2⟩, hn⟩
  unfold Spec.ieee_
  rw [ite_eq_right (by grind)]
  simp only [he, w.digits, pow2_eq, Option.bind_eq_bind, Option.bind_some, hn, Int.toNat?]

/-- The steps below the number have the digits that its exponent has. -/
theorem Grid.steps {q : Rat} {e : Int} {n m : Nat} (g : Grid M B q e n) (m1 : (m : Rat) * 2 ^ (e - (M : Int)) ≤ q)
    (m2 : q < ((m + 1 : Nat) : Rat) * 2 ^ (e - (M : Int))) : m < 2 ^ (M + 1) ∧ (1 - (B : Int) < e → 2 ^ M ≤ m) := by
  have s := two_pow_pos (e - (M : Int))
  constructor
  · have : (m : Rat) * 2 ^ (e - (M : Int)) < ((2 ^ (M + 1) : Nat) : Rat) * 2 ^ (e - (M : Int)) := by
      rw [← two_pow_nat, ← two_pow_add, show ((M + 1 : Nat) : Int) + (e - M) = e + 1 by omega]
      have := g.below; grind
    exact Rat.natCast_lt_natCast.mp ((Rat.mul_lt_mul_right s).mp this)
  · intro lt
    have a := g.above lt
    rw [scale M e] at a
    have : ((2 ^ M : Nat) : Rat) * 2 ^ (e - (M : Int)) < ((m + 1 : Nat) : Rat) * 2 ^ (e - (M : Int)) := by grind
    have := Rat.natCast_lt_natCast.mp ((Rat.mul_lt_mul_right s).mp this)
    omega

theorem power_even (w : Width N M E B) : 2 ^ M % 2 = 0 := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le w.digits_pos
  rw [hj, Nat.pow_add]; omega

/-- The even numbers of the grid are the document's. -/
theorem even_grid (w : Width N M E B) {n : Nat} {e : Int} (h1 : n ≤ 2 ^ (M + 1)) (h2 : 1 - (B : Int) ≤ e) (h3 : 1 - (B : Int) < e → 2 ^ M ≤ n)
    (h4 : e ≤ B) (even : n % 2 = 0) : Even N ((n : Rat) * 2 ^ (e - (M : Int))) := by
  have b := w.bias_pos
  have two := power_even w
  have f := fround_eq w h1 h2 h3
  split at f
  · next top =>
    left
    obtain ⟨rfl, rfl⟩ : e = B ∧ n = 2 ^ (M + 1) := by
      rcases top with h | h
      · omega
      · exact h
    rw [limit_eq w, ← two_pow_nat, ← two_pow_add]; congr 1; omega
  · obtain ⟨p, k, x, _, hp, same, parity⟩ := f
    right; right
    refine ⟨p, .inl ((value_pos w).mpr ⟨k, x, hp, same.symm⟩), ?_⟩
    cases p with
    | NORM m exp ok =>
      simp only [parts, Option.some.injEq, Prod.mk.injEq] at hp
      exact .inl ⟨m, exp, ok, rfl, by omega⟩
    | SUBNORM m ok =>
      simp only [parts, Option.some.injEq, Prod.mk.injEq] at hp
      exact .inr ⟨m, ok, rfl, by omega⟩
    | INF => simp [parts] at hp
    | NAN m ok => simp [parts] at hp

/-- What `$fround_` gives for a number of steps is the document's `rectify` of it. -/
theorem rectify_grid (w : Width N M E B) {q : Rat} (h : 0 ≤ q) {n : Nat} {e : Int} (h1 : n ≤ 2 ^ (M + 1)) (h2 : 1 - (B : Int) ≤ e)
    (h3 : 1 - (B : Int) < e → 2 ^ M ≤ n) (h4 : e ≤ B) {p : FNMag N} (hp : Spec.fround_ N n e = some p) :
    Rectify N q ((n : Rat) * 2 ^ (e - (M : Int))) (.POS p) := by
  have f := fround_eq w h1 h2 h3
  split at f
  · next top =>
    obtain ⟨rfl, rfl⟩ : e = B ∧ n = 2 ^ (M + 1) := by
      rcases top with h | h
      · omega
      · exact h
    obtain rfl := Option.some.inj (hp.symm.trans f)
    have : ((2 ^ (M + 1) : Nat) : Rat) * 2 ^ ((B : Int) - (M : Int)) = limit N := by
      rw [limit_eq w, ← two_pow_nat, ← two_pow_add]; congr 1; omega
    rw [this]
    exact .limit
  · obtain ⟨p', k, x, hp', parts', same, _⟩ := f
    obtain rfl := Option.some.inj (hp.symm.trans hp')
    have v : value N (.POS p) ((n : Rat) * 2 ^ (e - (M : Int))) := (value_pos w).mpr ⟨k, x, parts', same.symm⟩
    have below := exact_lt_limit w ⟨_, v⟩
    by_cases zero : (n : Rat) * 2 ^ (e - (M : Int)) = 0
    · have n0 : n = 0 := by
        have := Rat.mul_eq_zero.mp zero
        have s := two_pow_pos (e - (M : Int))
        rcases this with h | h
        · exact Rat.natCast_inj.mp h
        · grind
      subst n0
      have ok : FNMag.SUBNORM_ok N 0 := w.subnorm.mpr (Nat.two_pow_pos M)
      have e0 : e = 1 - (B : Int) := by
        rcases Int.lt_or_eq_of_le h2 with h | h
        · have := h3 h; have := Nat.two_pow_pos M; omega
        · exact h.symm
      have : p = .SUBNORM 0 ok := by
        have : Spec.fround_ N 0 e = some (.SUBNORM 0 ok) := by
          unfold Spec.fround_
          simp only [w.digits, Option.mem_def, Option.some.injEq, exists_eq_left']
          rw [ite_eq_left (Nat.two_pow_pos M), dite_eq_left ok]
        exact Option.some.inj (hp.symm.trans this)
      rw [zero, this]
      exact .zero h
    · exact .exact (by grind) (by grind) zero v

/-- The nearest number on the grid is what the document calls the closest of the candidate pair. -/
theorem grid_closest (w : Width N M E B) {q : Rat} {e : Int} {n : Nat} (g : Grid M B q e n) (h : 0 < q) (e_high : e ≤ B)
    (not_exact : ¬Exact N q) {p : FNMag N} (hp : Spec.fround_ N n e = some p) :
    ∃ a b, a < q ∧ q < b ∧ CandidatePair N a b ∧ Closest N q a b (.POS p) := by
  obtain ⟨m, which, m1, m2⟩ := g.nearest
  have s := two_pow_pos (e - (M : Int))
  have t := two_pow_pos ((M : Int) - e)
  have c := cancel M e
  -- The two neighbours have the digits that this exponent has.
  obtain ⟨small, normal⟩ := g.steps m1 m2
  have m1' : (m : Rat) * 2 ^ (e - (M : Int)) < q := by
    rcases Rat.le_iff_lt_or_eq.mp m1 with h | h
    · exact h
    · exact absurd (h ▸ exact_of_digits w ⟨small, g.low, e_high, normal⟩) not_exact
  refine ⟨_, _, m1', m2, ⟨candidate_grid w (by omega) g.low normal e_high, candidate_grid w (by omega) g.low (fun h => by have := normal h; omega) e_high,
    by grind, fun q' c => no_candidate_between w small g.low normal e_high c⟩, ?_⟩
  -- The distances, in steps.
  have back : q = q * 2 ^ ((M : Int) - e) * 2 ^ (e - (M : Int)) := by rw [Rat.mul_assoc, c, Rat.mul_one]
  generalize hy : q * 2 ^ ((M : Int) - e) = y at *
  generalize hs : (2 : Rat) ^ (e - (M : Int)) = step at *
  have next : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  have d1 : (q - (m : Rat) * step).abs = (y - m) * step := by rw [Rat.abs_of_nonneg (by grind), Rat.sub_eq_add_neg, back]; grind
  have d2 : (q - ((m + 1 : Nat) : Rat) * step).abs = (m + 1 - y) * step := by rw [Rat.abs_of_nonpos (by grind), next, back]; grind
  have r1 := rectify_grid w (Rat.le_of_lt h) (n := m) (e := e) (by omega) g.low normal e_high (p := p)
  have r2 := rectify_grid w (Rat.le_of_lt h) (n := m + 1) (e := e) (by omega) g.low (fun h => by have := normal h; omega) e_high (p := p)
  have e1 := even_grid w (n := m) (e := e) (by omega) g.low normal e_high
  have e2 := even_grid w (n := m + 1) (e := e) (by omega) g.low (fun h => by have := normal h; omega) e_high
  rw [hs] at r1 r2 e1 e2
  have near := nearz_iff.mp g.near
  have cast1 : (((m : Nat) : Int) : Rat) = (m : Rat) := rfl
  have cast2 : (((m + 1 : Nat) : Int) : Rat) = (m : Rat) + 1 := next
  rcases which with rfl | rfl
  · rw [cast1] at near
    rcases near with ⟨a, _⟩ | ⟨a, even⟩
    · refine .first ?_ (r1 hp)
      rw [d1, d2]
      exact (Rat.mul_lt_mul_right s).mpr (by grind)
    · by_cases eq : y - n = 1 / 2
      · refine .first_even ?_ (e1 (by omega)) (r1 hp)
        rw [d1, d2]
        exact (scaled_eq s).mpr (by grind)
      · refine .first ?_ (r1 hp)
        rw [d1, d2]
        exact (Rat.mul_lt_mul_right s).mpr (by grind)
  · rw [cast2] at near
    rcases near with ⟨_, a⟩ | ⟨a, even⟩
    · refine .second ?_ (r2 hp)
      rw [d1, d2]
      exact (Rat.mul_lt_mul_right s).mpr (by grind)
    · by_cases eq : (m : Rat) + 1 - y = 1 / 2
      · refine .second_even ?_ (e2 (by omega)) (r2 hp)
        rw [d1, d2]
        exact (scaled_eq s).mpr (by grind)
      · refine .second ?_ (r2 hp)
        rw [d1, d2]
        exact (Rat.mul_lt_mul_right s).mpr (by grind)

theorem limit_pos (w : Width N M E B) : 0 < limit N := by rw [limit_eq w]; exact two_pow_pos _

theorem value_zero (w : Width N M E B) : value N (.POS (.SUBNORM 0 (w.subnorm.mpr (Nat.two_pow_pos M)))) 0 :=
  (value_pos w).mpr ⟨0, _, rfl, (Rat.zero_mul _).symm⟩

/-- Of a positive number. -/
theorem ieee_pos (w : Width N M E B) {q : Rat} (h : 0 < q) : ∃ p, Spec.ieee_ N q = some p ∧ Ieee N q (.POS p) := by
  obtain ⟨e, n, eq, g⟩ := grid w h
  obtain ⟨m, which, m1, m2⟩ := g.nearest
  have s := two_pow_pos (e - (M : Int))
  rw [eq]
  by_cases big : (B : Int) < e
  · -- It is at least the limit.
    have : limit N ≤ q := by
      rw [limit_eq w]
      have := g.above (by have := w.bias_pos; omega)
      have := two_pow_mono (by omega : (B : Int) + 1 ≤ e)
      grind
    refine ⟨.INF, ?_, .above this⟩
    have bias := w.bias_pos
    have m_big := (g.steps m1 m2).2 (by omega)
    have m_small := (g.steps m1 m2).1
    have f := fround_eq w (n := n) (e := e) (by omega) g.low (fun _ => by omega)
    rwa [ite_eq_left (.inl big)] at f
  · have e_high : e ≤ B := by omega
    have q_small : q < limit N := by
      rw [limit_eq w]
      have := g.below
      have := two_pow_mono (by omega : e + 1 ≤ (B : Int) + 1)
      grind
    have m_small := (g.steps m1 m2).1
    have normal := (g.steps m1 m2).2
    have f := fround_eq w (n := n) (e := e) (by omega) g.low (fun h => by have := normal h; omega)
    by_cases ex : Exact N q
    · -- A number of the width is on the grid, and nothing is nearer to it.
      have on : q = (m : Rat) * 2 ^ (e - (M : Int)) := by
        have := no_candidate_between w m_small g.low normal e_high (.inl ex)
        rcases this with h | h <;> grind
      have nm : n = m := by
        have near := g.near
        rw [on, Rat.mul_assoc, Rat.mul_comm (2 ^ (e - (M : Int))), cancel, Rat.mul_one] at near
        have := nearz_iff.mp near
        have own : Spec.nearz (m : Rat) = ((m : Nat) : Int) := nearz_iff.mpr (.inl ⟨by
          rw [show (((m : Nat) : Int) : Rat) = (m : Rat) from rfl, Rat.sub_self]; decide +kernel, by
          rw [show (((m : Nat) : Int) : Rat) = (m : Rat) from rfl, Rat.sub_self]; decide +kernel⟩)
        have := near.symm.trans own
        omega
      subst nm
      rw [ite_eq_right (by omega)] at f
      obtain ⟨p, k, x, hp, parts', same, _⟩ := f
      exact ⟨p, hp, .exact (by grind) ((value_pos w).mpr ⟨k, x, parts', by rw [same]; exact on⟩)⟩
    · have : ∃ p, Spec.fround_ N n e = some p := by
        split at f
        · exact ⟨_, f⟩
        · obtain ⟨p, _, _, hp, _⟩ := f; exact ⟨p, hp⟩
      obtain ⟨p, hp⟩ := this
      obtain ⟨a, b, lt, gt, pair, closest⟩ := grid_closest w g h e_high ex hp
      exact ⟨p, hp, .closest (by grind) ex lt gt pair closest⟩

/-- A number of steps that is even by the document is even. -/
theorem grid_even (w : Width N M E B) {n : Nat} {e : Int} (d : Digits M B n e) (even : Even N ((n : Rat) * 2 ^ (e - (M : Int)))) : n % 2 = 0 := by
  have two := power_even w
  have ex := exact_lt_limit w (exact_of_digits w d)
  have nonneg : 0 ≤ (n : Rat) * 2 ^ (e - (M : Int)) := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (two_pow_pos _))
  rcases even with h | h | ⟨p, v, parity⟩
  · grind
  · grind
  · have v : value N (.POS p) ((n : Rat) * 2 ^ (e - (M : Int))) := by
      rcases v with v | v
      · exact v
      · have v := value_neg.mp v
        have := value_nonneg w v
        have zero : (n : Rat) * 2 ^ (e - (M : Int)) = 0 := by grind
        rw [zero] at v ⊢
        exact v
    obtain ⟨k, x, hp, same⟩ := (value_pos w).mp v
    obtain ⟨rfl, rfl⟩ := d.unique (.of_parts w hp) same
    rcases parity with ⟨m, exp, ok, rfl, even⟩ | ⟨m, ok, rfl, even⟩ <;> simp only [parts, Option.some.injEq, Prod.mk.injEq] at hp <;> omega

/-- Two candidates side by side around a positive number are not both even. -/
theorem not_both_even (w : Width N M E B) {r a b : Rat} (h : 0 < r) (small : r < limit N) (h1 : a < r) (h2 : r < b) (c : CandidatePair N a b)
    (ea : Even N a) (eb : Even N b) : False := by
  obtain ⟨e, n, _, g⟩ := grid w h
  obtain ⟨m, _, m1, m2⟩ := g.nearest
  obtain ⟨m_small, normal⟩ := g.steps m1 m2
  have e_high : e ≤ B := by
    by_cases big : (B : Int) < e
    · have := g.above (by have := w.bias_pos; omega)
      have := two_pow_mono (by omega : (B : Int) + 1 ≤ e)
      rw [limit_eq w] at small
      grind
    · omega
  have next := fun h => (by have := normal h; omega : 2 ^ M ≤ m + 1)
  have ca := candidate_grid w (n := m) (by omega) g.low normal e_high
  have cb := candidate_grid w (n := m + 1) (by omega) g.low next e_high
  have x1 := no_candidate_between w m_small g.low normal e_high c.1
  have x2 := no_candidate_between w m_small g.low normal e_high c.2.1
  have x3 := c.2.2.2 _ ca
  have x4 := c.2.2.2 _ cb
  obtain rfl : a = (m : Rat) * 2 ^ (e - (M : Int)) := by grind
  obtain rfl : b = ((m + 1 : Nat) : Rat) * 2 ^ (e - (M : Int)) := by grind
  have p := grid_even w ⟨m_small, g.low, e_high, normal⟩ ea
  by_cases top : m + 1 < 2 ^ (M + 1)
  · have := grid_even w ⟨top, g.low, e_high, next⟩ eb
    omega
  · have : 2 ^ (M + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    omega

/-- The document's definition gives one result at most, for a positive number. -/
theorem ieee_unique_pos (w : Width N M E B) {r : Rat} (positive : 0 < r) {z z' : fN N} (h : Ieee N r z) (h' : Ieee N r z') : z = z' := by
  have l := limit_pos w
  -- There is one candidate pair around a number.
  have pair {a b a' b' : Rat} (h1 : a < r) (h2 : r < b) (c : CandidatePair N a b) (h1' : a' < r) (h2' : r < b') (c' : CandidatePair N a' b') :
      a = a' ∧ b = b' := by
    have x1 := c.2.2.2 a' c'.1
    have x2 := c.2.2.2 b' c'.2.1
    have x3 := c'.2.2.2 a c.1
    have x4 := c'.2.2.2 b c.2.1
    constructor <;> grind
  have rect {q : Rat} {z z' : fN N} (h : Rectify N r q z) (h' : Rectify N r q z') : z = z' := by
    generalize hq : q = q' at h'
    cases h with
    | limit => cases h' <;> first | rfl | (exfalso; grind)
    | neg_limit => cases h' <;> first | rfl | (exfalso; grind)
    | zero => cases h' <;> first | rfl | (exfalso; grind)
    | neg_zero => cases h' <;> first | rfl | (exfalso; grind)
    | exact a b c v =>
      cases h' with
      | exact _ _ _ v' => subst hq; exact value_unique w c v v'
      | _ => exfalso; grind
  have r0 : r ≠ 0 := by grind
  -- The other clauses exclude each other.
  have ends {a b : Rat} (h1 : a < r) (h2 : r < b) (c : CandidatePair N a b) : -limit N < r ∧ r < limit N := by
    have x1 := c.2.2.2 (limit N) (.inr (.inl rfl))
    have x2 := c.2.2.2 (-limit N) (.inr (.inr rfl))
    have own1 : -limit N ≤ a ∧ a ≤ limit N := by
      rcases c.1 with h | rfl | rfl
      · have := exact_lt_limit w h; constructor <;> grind
      · constructor <;> grind
      · constructor <;> grind
    have own2 : -limit N ≤ b ∧ b ≤ limit N := by
      rcases c.2.1 with h | rfl | rfl
      · have := exact_lt_limit w h; constructor <;> grind
      · constructor <;> grind
      · constructor <;> grind
    constructor <;> grind
  cases h with
  | zero a => exact absurd a r0
  | exact _ v =>
    have small := exact_lt_limit w ⟨_, v⟩
    cases h' with
    | zero a => exact absurd a r0
    | exact _ v' => exact value_unique w r0 v v'
    | above a => grind
    | below a => grind
    | closest _ no => exact absurd ⟨_, v⟩ no
  | above a =>
    cases h' with
    | zero a => exact absurd a r0
    | exact _ v' => have := exact_lt_limit w ⟨_, v'⟩; grind
    | above _ => rfl
    | below _ => grind
    | closest _ _ h1 h2 c => have := ends h1 h2 c; grind
  | below a =>
    cases h' with
    | zero a => exact absurd a r0
    | exact _ v' => have := exact_lt_limit w ⟨_, v'⟩; grind
    | above _ => grind
    | below _ => rfl
    | closest _ _ h1 h2 c => have := ends h1 h2 c; grind
  | closest _ no h1 h2 c near =>
    have e := ends h1 h2 c
    cases h' with
    | zero a => exact absurd a r0
    | exact _ v' => exact absurd ⟨_, v'⟩ no
    | above _ => grind
    | below _ => grind
    | closest _ _ h1' h2' c' near' =>
      obtain ⟨rfl, rfl⟩ := pair h1 h2 c h1' h2' c'
      have not_both := not_both_even w positive e.2 h1 h2 c
      cases near with
      | first lt rz => cases near' with
        | first _ rz' => exact rect rz rz'
        | second gt _ => grind
        | first_even eq _ _ => grind
        | second_even eq _ _ => grind
      | second gt rz => cases near' with
        | first lt _ => grind
        | second _ rz' => exact rect rz rz'
        | first_even eq _ _ => grind
        | second_even eq _ _ => grind
      | first_even eq ea rz => cases near' with
        | first lt _ => grind
        | second gt _ => grind
        | first_even _ _ rz' => exact rect rz rz'
        | second_even _ eb _ => exact (not_both ea eb).elim
      | second_even eq eb rz => cases near' with
        | first lt _ => grind
        | second gt _ => grind
        | first_even _ ea _ => exact (not_both ea eb).elim
        | second_even _ _ rz' => exact rect rz rz'

variable {N M E B : Nat}

theorem trichotomy (a b : Rat) : a < b ∨ a = b ∨ b < a := by grind

/-- The number with the other sign. -/
def minus : fN N → fN N
  | .POS p => .NEG p
  | .NEG p => .POS p

theorem minus_minus (z : fN N) : minus (minus z) = z := by cases z <;> rfl

theorem value_minus {z : fN N} {q : Rat} (h : value N z q) : value N (minus z) (-q) := by
  cases z with
  | POS p => exact value_neg.mpr (by rw [Rat.neg_neg]; exact h)
  | NEG p => exact value_neg.mp h

theorem exact_minus {q : Rat} : Exact N (-q) ↔ Exact N q :=
  ⟨fun ⟨z, h⟩ => ⟨minus z, by have := value_minus h; rwa [Rat.neg_neg] at this⟩, fun ⟨z, h⟩ => ⟨minus z, value_minus h⟩⟩

theorem even_minus {q : Rat} (h : Even N q) : Even N (-q) := by
  rcases h with rfl | rfl | ⟨p, v, parity⟩
  · exact .inr (.inl rfl)
  · exact .inl (Rat.neg_neg _)
  · refine .inr (.inr ⟨p, ?_, parity⟩)
    rcases v with v | v
    · exact .inr (value_minus v)
    · exact .inl (value_minus v)

theorem pair_minus {a b : Rat} (h : CandidatePair N a b) : CandidatePair N (-b) (-a) := by
  obtain ⟨ha, hb, lt, none⟩ := h
  refine ⟨candidate_neg hb, candidate_neg ha, by grind, fun q hq => ?_⟩
  have := none (-q) (candidate_neg hq)
  rcases this with h | h
  · right; grind
  · left; grind

theorem rectify_minus {r q : Rat} (r0 : r ≠ 0) {z : fN N} (h : Rectify N r q z) : Rectify N (-r) (-q) (minus z) := by
  cases h with
  | limit => exact .neg_limit
  | neg_limit => rw [Rat.neg_neg]; exact .limit
  | zero h => rw [Rat.neg_zero]; exact .neg_zero (by grind)
  | neg_zero h => rw [Rat.neg_zero]; exact .zero (by grind)
  | exact a b c v => exact .exact (by grind) (by grind) (by grind) (value_minus v)

theorem closest_minus {r a b : Rat} (r0 : r ≠ 0) {z : fN N} (h : Closest N r a b z) : Closest N (-r) (-b) (-a) (minus z) := by
  have d (x : Rat) : (-r - -x).abs = (r - x).abs := by rw [← Rat.abs_neg]; congr 1; grind
  cases h with
  | first lt rz => exact .second (by rw [d, d]; exact lt) (rectify_minus r0 rz)
  | second gt rz => exact .first (by rw [d, d]; exact gt) (rectify_minus r0 rz)
  | first_even eq e rz => exact .second_even (by rw [d, d]; exact eq.symm) (even_minus e) (rectify_minus r0 rz)
  | second_even eq e rz => exact .first_even (by rw [d, d]; exact eq.symm) (even_minus e) (rectify_minus r0 rz)

theorem ieee_minus {r : Rat} (r0 : r ≠ 0) {z : fN N} (h : Ieee N r z) : Ieee N (-r) (minus z) := by
  cases h with
  | zero e => exact absurd e r0
  | exact a v => exact .exact (by grind) (value_minus v)
  | above a => exact .below (by grind)
  | below a => exact .above (by grind)
  | closest a no h1 h2 c near => exact .closest (by grind) (fun h => no (exact_minus.mp h)) (by grind) (by grind) (pair_minus c) (closest_minus r0 near)

/-- spec 016 FR1, FR10: **rounding is what the document defines**, for every rational number: `$float_` gives z exactly when `\ieee_N(r)` is z,
and it always gives one. The document's definition goes over all pairs of candidates; the function computes the exponent and rounds. -/
theorem float_iff (w : Width N M E B) {r : Rat} {z : fN N} : Spec.float_ N r = some z ↔ Ieee N r z := by
  -- What is computed satisfies the definition.
  have sound : ∃ z, Spec.float_ N r = some z ∧ Ieee N r z := by
    unfold Spec.float_
    rcases trichotomy r 0 with lt | rfl | gt
    · obtain ⟨p, hp, i⟩ := ieee_pos w (q := -r) (by grind)
      refine ⟨.NEG p, by rw [ite_eq_right (by grind), hp]; rfl, ?_⟩
      have := ieee_minus (by grind) i
      rwa [Rat.neg_neg] at this
    · have ok : FNMag.SUBNORM_ok N 0 := w.subnorm.mpr (Nat.two_pow_pos M)
      refine ⟨.POS (.SUBNORM 0 ok), ?_, .zero rfl⟩
      rw [ite_eq_left (by simp), Spec.ieee_, ite_eq_left rfl, dite_eq_left ok]
      rfl
    · obtain ⟨p, hp, i⟩ := ieee_pos w gt
      exact ⟨.POS p, by rw [ite_eq_left (by grind), hp]; rfl, i⟩
  -- And the definition has one result.
  have unique {z z' : fN N} (h : Ieee N r z) (h' : Ieee N r z') : z = z' := by
    have l := limit_pos w
    rcases trichotomy r 0 with lt | rfl | gt
    · have := ieee_unique_pos w (by grind) (ieee_minus (by grind) h) (ieee_minus (by grind) h')
      rw [← minus_minus z, this, minus_minus]
    · have zero {z : fN N} (h : Ieee N 0 z) : ∃ ok, z = .POS (.SUBNORM 0 ok) := by
        cases h with
        | zero _ => exact ⟨_, rfl⟩
        | exact a _ => exact absurd rfl a
        | above a => grind
        | below a => grind
        | closest a => exact absurd rfl a
      obtain ⟨_, rfl⟩ := zero h
      obtain ⟨_, rfl⟩ := zero h'
      rfl
    · exact ieee_unique_pos w gt h h'
  obtain ⟨z', hz, i⟩ := sound
  constructor
  · intro h; obtain rfl := Option.some.inj (h.symm.trans hz); exact i
  · intro h; rw [hz, unique h i]

/-! ## The square root

The document rounds the root as a real number. Rounding only compares it with candidates and with the middle between two of them, and a
comparison with a root is one with its square, so that needs no real numbers. `$fsqrt_float_` rounds a rational number that is near to the
root and compares in the same way with each of these. -/

/-- “a < √q” -/
def BelowRoot (q a : Rat) : Prop := a < 0 ∨ a * a < q

/-- “√q < b” -/
def AboveRoot (q b : Rat) : Prop := 0 < b ∧ q < b * b

/-- “√q = x” -/
def IsRoot (q x : Rat) : Prop := 0 ≤ x ∧ x * x = q

/-- `\F{closest}_N(√q, a, b)` for a < √q < b: a is nearer where √q is below the middle. -/
inductive ClosestRoot (N : Nat) (q a b : Rat) : fN N → Prop where
  | first {z} : AboveRoot q ((a + b) / 2) → Rectify N q a z → ClosestRoot N q a b z
  | second {z} : BelowRoot q ((a + b) / 2) → Rectify N q b z → ClosestRoot N q a b z
  | first_even {z} : IsRoot q ((a + b) / 2) → Even N a → Rectify N q a z → ClosestRoot N q a b z
  | second_even {z} : IsRoot q ((a + b) / 2) → Even N b → Rectify N q b z → ClosestRoot N q a b z

/-- `\ieee_N(√q)` for a positive q, clause by clause as `Ieee`. The root of a positive number is no zero and not below the negative limit. -/
inductive IeeeRoot (N : Nat) (q : Rat) : fN N → Prop where
  | exact {x z} : IsRoot q x → value N z x → IeeeRoot N q z
  | above : ¬AboveRoot q (limit N) → IeeeRoot N q (.POS .INF)
  | closest {a b z} : (∀ x, IsRoot q x → ¬Exact N x) → BelowRoot q a → AboveRoot q b → CandidatePair N a b → ClosestRoot N q a b z → IeeeRoot N q z

theorem square_lt {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * a < b * b ↔ a < b := by
  constructor
  · intro h
    by_cases c : a < b
    · exact c
    · have := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp c) hb
      have := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.mp c) ha
      grind
  · intro h
    have b0 : 0 < b := by grind
    have := Rat.mul_lt_mul_of_pos_right h b0
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) ha
    grind

/-- The same comparisons, in steps of the grid: with n the whole number of steps below the root, and P the steps that are below it. -/
theorem compare_root {P n : Nat} {Q X C : Rat} (p1 : ((P * P : Nat) : Rat) ≤ Q) (p2 : Q < ((2 * P * (2 * P) : Nat) : Rat))
    (n1 : ((n * n : Nat) : Rat) ≤ Q) (n2 : Q < (((n + 1) * (n + 1) : Nat) : Rat))
    (hX : (((n * n : Nat) : Rat) = Q ∧ X = n) ∨ (((n * n : Nat) : Rat) ≠ Q ∧ X = 1 / 2 + (n : Rat)))
    (c0 : 0 ≤ C) (hC : C < P ∨ ((2 * P : Nat) : Rat) ≤ C ∨ ∃ j : Nat, C = j) :
    (C < X ↔ C * C < Q) ∧ (X < C ↔ Q < C * C) := by
  have low : P ≤ n := by
    have : P * P < (n + 1) * (n + 1) := Rat.natCast_lt_natCast.mp (by grind)
    by_cases h : P ≤ n
    · exact h
    · have := Nat.mul_le_mul (by omega : n + 1 ≤ P) (by omega : n + 1 ≤ P); omega
  have high : n < 2 * P := by
    have : n * n < 2 * P * (2 * P) := Rat.natCast_lt_natCast.mp (by grind)
    by_cases h : n < 2 * P
    · exact h
    · have := Nat.mul_le_mul (by omega : 2 * P ≤ n) (by omega : 2 * P ≤ n); omega
  have low' := Rat.natCast_le_natCast.mpr low
  have high' := Rat.natCast_le_natCast.mpr (by omega : n + 1 ≤ 2 * P)
  have half : (0 : Rat) < 1 / 2 ∧ (1 / 2 : Rat) < 1 := by decide +kernel
  have next : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  have around : (n : Rat) ≤ X ∧ X < n + 1 := by rcases hX with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> grind
  rw [Rat.natCast_mul] at p1 p2 n1 n2
  rcases hC with h | h | ⟨j, rfl⟩
  · have := (square_lt c0 Rat.natCast_nonneg).mpr h
    constructor <;> constructor <;> intro _ <;> grind
  · have : ¬C * C < ((2 * P : Nat) : Rat) * ((2 * P : Nat) : Rat) := fun x => by
      have := (square_lt c0 Rat.natCast_nonneg).mp x; grind
    constructor <;> constructor <;> intro _ <;> grind
  · rcases Nat.lt_trichotomy j n with lt | rfl | gt
    · have a := Rat.natCast_lt_natCast.mpr lt
      have := (square_lt Rat.natCast_nonneg Rat.natCast_nonneg).mpr a
      constructor <;> constructor <;> intro _ <;> grind
    · rw [Rat.natCast_mul] at hX
      rcases hX with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> constructor <;> constructor <;> intro _ <;> grind
    · have a := Rat.natCast_le_natCast.mpr (by omega : n + 1 ≤ j)
      have : ¬(j : Rat) * j < ((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) := fun x => by
        have := (square_lt Rat.natCast_nonneg Rat.natCast_nonneg).mp x; grind
      constructor <;> constructor <;> intro _ <;> grind

variable {N M E B : Nat}

theorem half_of (a b : Rat) : (a + b) / 2 * 2 = a + b := Rat.div_mul_cancel (by decide)

/-- The number that `$fsqrt_near_` gives is a multiple of 2^(-i) if that is the root, and else the middle between two of them. -/
theorem fsqrt_near_eq {q : Rat} {i : Int} {n : Nat} {x : Rat} (h : Spec.fsqrt_near_ N q i n = some x) :
    (((n * n : Nat) : Rat) = q * 2 ^ (i * 2) ∧ x = 2 ^ (-i) * (n : Rat)) ∨
      (((n * n : Nat) : Rat) ≠ q * 2 ^ (i * 2) ∧ x = 2 ^ (-i) * (1 / 2 + (n : Rat))) := by
  unfold Spec.fsqrt_near_ at h
  simp only [pow2_eq, Option.mem_def, Option.some.injEq, exists_eq_left', Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · next e => exact .inl ⟨e, (Option.some.inj h).symm⟩
  · next e => exact .inr ⟨e, (Option.some.inj h).symm⟩

/-- A power of two times a whole number is a whole number where the exponent is not negative. -/
theorem whole_of_pow {j : Int} (h : 0 ≤ j) (k : Nat) : ∃ m : Nat, (k : Rat) * 2 ^ j = m := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact ⟨k * 2 ^ n, by rw [two_pow_nat, Rat.natCast_mul]⟩

/-- A candidate in steps of 2^(r - M - 2) is far below 2^r, or not below 2^(r + 1), or a whole number of them, and even. -/
theorem candidate_steps (w : Width N M E B) {c : Rat} (c0 : 0 ≤ c) (h : Candidate N c) (r : Int) :
    c < 2 ^ r ∨ (2 : Rat) ^ (r + 1) ≤ c ∨ ∃ j : Nat, c * 2 ^ (((M + 1 : Nat) : Int) - r) = j := by
  have l := limit_pos w
  rcases h with ⟨z, v⟩ | rfl | rfl
  · -- A number of the width.
    obtain ⟨k, x, e, d⟩ : ∃ (k : Nat) (x : Int), c = (k : Rat) * 2 ^ (x - (M : Int)) ∧ Digits M B k x := by
      cases z with
      | POS p => obtain ⟨k, x, hp, e⟩ := (value_pos w).mp v; exact ⟨k, x, e, .of_parts w hp⟩
      | NEG p =>
        have := value_nonneg w (value_neg.mp v)
        obtain rfl : c = 0 := by grind
        have b := w.bias_pos
        exact ⟨0, 1 - B, (Rat.zero_mul _).symm, ⟨Nat.two_pow_pos _, Int.le_refl _, by omega, fun h => absurd h (by omega)⟩⟩
    by_cases a : x < r
    · left
      have := below_next d.small x
      have := two_pow_mono (by omega : x + 1 ≤ r)
      grind
    · right; right
      obtain ⟨m, hm⟩ := whole_of_pow (j := x - (M : Int) + (((M + 1 : Nat) : Int) - r)) (by omega) k
      exact ⟨m, by rw [e, Rat.mul_assoc, ← two_pow_add, hm]⟩
  · rw [limit_eq w]
    by_cases a : r + 1 ≤ (B : Int) + 1
    · exact .inr (.inl (two_pow_mono a))
    · by_cases a' : (B : Int) + 1 < r
      · exact .inl (two_pow_lt.mpr a')
      · right; right
        obtain ⟨m, hm⟩ := whole_of_pow (j := (B : Int) + 1 + (((M + 1 : Nat) : Int) - r)) (by omega) 1
        exact ⟨m, by rw [← two_pow_add, ← hm]; exact (Rat.one_mul _).symm⟩
  · grind

theorem candidate_le (w : Width N M E B) {c : Rat} (h : Candidate N c) : c ≤ limit N := by
  have l := limit_pos w
  rcases h with h | rfl | rfl
  · have := exact_lt_limit w h; grind
  · grind
  · grind

/-- A candidate pair is two neighbours on the grid of some exponent. -/
theorem pair_grid (w : Width N M E B) {a b : Rat} (a0 : 0 ≤ a) (c : CandidatePair N a b) : ∃ (m : Nat) (e : Int),
    m < 2 ^ (M + 1) ∧ 1 - (B : Int) ≤ e ∧ a = (m : Rat) * 2 ^ (e - (M : Int)) ∧ b = ((m + 1 : Nat) : Rat) * 2 ^ (e - (M : Int)) := by
  have lt := c.2.2.1
  have top := candidate_le w c.2.1
  have mid := half_of a b
  generalize (a + b) / 2 = y at mid
  obtain ⟨e, n, _, g⟩ := grid w (q := y) (by grind)
  obtain ⟨m, _, m1, m2⟩ := g.nearest
  obtain ⟨m_small, normal⟩ := g.steps m1 m2
  have e_high : e ≤ B := by
    by_cases big : (B : Int) < e
    · have := g.above (by have := w.bias_pos; omega)
      have := two_pow_mono (by omega : (B : Int) + 1 ≤ e)
      rw [limit_eq w] at top
      grind
    · omega
  have x1 := no_candidate_between w m_small g.low normal e_high c.1
  have x2 := no_candidate_between w m_small g.low normal e_high c.2.1
  have x3 := c.2.2.2 _ (candidate_grid w (n := m) (by omega) g.low normal e_high)
  have x4 := c.2.2.2 _ (candidate_grid w (n := m + 1) (by omega) g.low (fun h => by have := normal h; omega) e_high)
  exact ⟨m, e, m_small, g.low, by grind, by grind⟩

/-- And so is the middle of a candidate pair, in steps of half that size. -/
theorem middle_steps (w : Width N M E B) {a b : Rat} (a0 : 0 ≤ a) (c : CandidatePair N a b) (r : Int) :
    (a + b) / 2 < 2 ^ r ∨ ∃ j : Nat, (a + b) / 2 * 2 ^ (((M + 2 : Nat) : Int) - r) = j := by
  obtain ⟨m, e, small, _, rfl, rfl⟩ := pair_grid w a0 c
  have next : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  have half : (2 : Rat) ^ (e - (M : Int)) = 2 ^ (e - (M : Int) - 1) * 2 := by rw [← two_pow_succ]; congr 1; omega
  have mid : ((m : Rat) * 2 ^ (e - (M : Int)) + ((m + 1 : Nat) : Rat) * 2 ^ (e - (M : Int))) / 2 = ((2 * m + 1 : Nat) : Rat) * 2 ^ (e - (M : Int) - 1) := by
    have := half_of ((m : Rat) * 2 ^ (e - (M : Int))) (((m + 1 : Nat) : Rat) * 2 ^ (e - (M : Int)))
    have two : ((2 * m + 1 : Nat) : Rat) = 2 * (m : Rat) + 1 := by rw [Rat.natCast_add, Rat.natCast_mul]; rfl
    rw [two]
    rw [next, half] at *
    grind
  rw [mid]
  by_cases a : e < r
  · left
    have := below_next (M := M + 1) (k := 2 * m + 1) (by rw [Nat.pow_succ]; omega) e
    rw [show e - ((M + 1 : Nat) : Int) = e - M - 1 by omega] at this
    have := two_pow_mono (by omega : e + 1 ≤ r)
    grind
  · right
    obtain ⟨j, hj⟩ := whole_of_pow (j := e - (M : Int) - 1 + (((M + 2 : Nat) : Int) - r)) (by omega) (2 * m + 1)
    exact ⟨j, by rw [Rat.mul_assoc, ← two_pow_add, hj]⟩

/-- What `$fsqrt_float_` rounds: a number that compares with every candidate, and with the middle of every pair of them, as the root. -/
theorem root_near (w : Width N M E B) {q : Rat} (h : 0 < q) : ∃ x, 0 < x ∧ Spec.fsqrt_float_ N q = Spec.float_ N x ∧
    ∀ c, 0 ≤ c → (Candidate N c ∨ ∃ a b, CandidatePair N a b ∧ 0 ≤ a ∧ c = (a + b) / 2) →
      (c < x ↔ c * c < q) ∧ (x < c ↔ q < c * c) := by
  obtain ⟨l, hl⟩ : ∃ l, Spec.log2z q = some l := by unfold Spec.log2z; rw [ite_eq_left h]; exact ⟨_, rfl⟩
  have ⟨l1, l2⟩ := (log2z_iff h).mp hl
  -- With r the exponent of the root, i = M + 2 - r makes the root a number from 2^(M+2) on and below 2^(M+3).
  obtain ⟨r, hr⟩ : ∃ r, Spec.floorz ((l : Rat) / 2) = r := ⟨_, rfl⟩
  have r_eq : r = l / 2 := by
    obtain ⟨a, b⟩ := Spec.floorz_iff.mp hr
    have e := Rat.div_mul_cancel (a := (l : Rat)) (b := 2) (by decide)
    have x1 : r * 2 ≤ l := Rat.intCast_le_intCast.mp (by rw [Rat.intCast_mul, show ((2 : Int) : Rat) = 2 from rfl]; grind)
    have x2 : l < r * 2 + 2 := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_add, Rat.intCast_mul, show ((2 : Int) : Rat) = 2 from rfl]; grind)
    omega
  obtain ⟨i, hi⟩ : ∃ i : Int, i = ((M + 2 : Nat) : Int) - r := ⟨_, rfl⟩
  have scale_eq : Spec.fsqrt_scale_ N q = some i := by
    unfold Spec.fsqrt_scale_
    simp only [w.digits, hl, Option.bind_eq_bind, Option.bind_some]
    rw [hi, hr]
  have t := two_pow_pos (i * 2)
  have Q0 : 0 ≤ q * 2 ^ (i * 2) := Rat.mul_nonneg (Rat.le_of_lt h) (Rat.le_of_lt t)
  obtain ⟨n, hn⟩ : ∃ n, Spec.sqrtz (q * 2 ^ (i * 2)) = some n := by unfold Spec.sqrtz; rw [ite_eq_left Q0]; exact ⟨_, rfl⟩
  obtain ⟨n1, n2⟩ := (sqrtz_iff Q0).mp hn
  obtain ⟨x, hx⟩ : ∃ x, Spec.fsqrt_near_ N q i n = some x := by
    unfold Spec.fsqrt_near_
    simp only [pow2_eq, Option.bind_eq_bind, Option.bind_some]
    split <;> exact ⟨_, rfl⟩
  have near := fsqrt_near_eq hx
  have u := two_pow_pos (-i)
  have v := two_pow_pos i
  -- The bounds of the root, in steps.
  have sq : (2 : Rat) ^ (i * 2) = 2 ^ i * 2 ^ i := by rw [← two_pow_add]; congr 1; omega
  have p1 : ((2 ^ (M + 2) * 2 ^ (M + 2) : Nat) : Rat) ≤ q * 2 ^ (i * 2) := by
    have : (2 : Rat) ^ (r * 2) ≤ q := by have := two_pow_mono (by omega : r * 2 ≤ l); grind
    have := (scaled_le t).mpr this
    rw [← two_pow_add] at this
    rw [← Nat.pow_add, ← two_pow_nat]
    rwa [show ((M + 2 + (M + 2) : Nat) : Int) = r * 2 + i * 2 by omega]
  have p2 : q * 2 ^ (i * 2) < ((2 * 2 ^ (M + 2) * (2 * 2 ^ (M + 2)) : Nat) : Rat) := by
    have : q < (2 : Rat) ^ (r * 2 + 2) := by have := two_pow_mono (by omega : l + 1 ≤ r * 2 + 2); grind
    have := (Rat.mul_lt_mul_right t).mpr this
    rw [← two_pow_add] at this
    rw [show 2 * 2 ^ (M + 2) = 2 ^ (M + 3) by rw [Nat.pow_succ 2 (M + 2)]; omega, ← Nat.pow_add, ← two_pow_nat]
    rwa [show ((M + 3 + (M + 3) : Nat) : Int) = r * 2 + 2 + i * 2 by omega]
  -- The rounded number in steps.
  have back : ∀ y : Rat, 2 ^ (-i) * y * 2 ^ i = y := fun y => by
    rw [Rat.mul_comm (2 ^ (-i)), Rat.mul_assoc, ← two_pow_add, show -i + i = 0 by omega, Rat.zpow_zero, Rat.mul_one]
  have hX : (((n * n : Nat) : Rat) = q * 2 ^ (i * 2) ∧ x * 2 ^ i = n) ∨ (((n * n : Nat) : Rat) ≠ q * 2 ^ (i * 2) ∧ x * 2 ^ i = 1 / 2 + (n : Rat)) := by
    rcases near with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact .inl ⟨a, back _⟩
    · exact .inr ⟨a, back _⟩
  have n_pos : 0 < n := by
    have := Nat.two_pow_pos (M + 2)
    have : 2 ^ (M + 2) * 2 ^ (M + 2) < (n + 1) * (n + 1) := Rat.natCast_lt_natCast.mp (by grind)
    have := Nat.mul_pos (Nat.two_pow_pos (M + 2)) (Nat.two_pow_pos (M + 2))
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have : 4 ≤ 2 ^ (M + 2) := by rw [Nat.pow_add]; have := Nat.two_pow_pos M; omega
      have := Nat.mul_le_mul this this
      omega
    · exact h
  have x_pos : 0 < x := by
    have := Rat.natCast_pos.mpr n_pos
    rcases near with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Rat.mul_pos u (by grind)
  refine ⟨x, x_pos, ?_, fun c c0 hc => ?_⟩
  · unfold Spec.fsqrt_float_
    simp only [scale_eq, pow2_eq, hn, hx, Option.bind_eq_bind, Option.bind_some]
  · have cmp := compare_root (P := 2 ^ (M + 2)) (Q := q * 2 ^ (i * 2)) (X := x * 2 ^ i) (C := c * 2 ^ i) p1 p2 n1 n2 hX
      (Rat.mul_nonneg c0 (Rat.le_of_lt v)) ?_
    · rw [Rat.mul_lt_mul_right v, Rat.mul_lt_mul_right v] at cmp
      have e : c * 2 ^ i * (c * 2 ^ i) = c * c * 2 ^ (i * 2) := by rw [sq]; grind
      rw [e, Rat.mul_lt_mul_right t, Rat.mul_lt_mul_right t] at cmp
      exact cmp
    · -- A candidate, or the middle of two, is a whole number of steps unless it is far below or above.
      have at_power (k : Int) : (2 : Rat) ^ (r + k) * 2 ^ i = 2 ^ (((M + 2 : Nat) : Int) + k) := by rw [← two_pow_add]; congr 1; omega
      have low (lt : c < 2 ^ r) : c * 2 ^ i < ((2 ^ (M + 2) : Nat) : Rat) := by
        have := (Rat.mul_lt_mul_right v).mpr lt
        have e := at_power 0
        rw [Int.add_zero, Int.add_zero] at e
        rwa [e, two_pow_nat] at this
      rcases hc with hc | ⟨a, b, pair, a0, rfl⟩
      · rcases candidate_steps w c0 hc r with s | s | ⟨j, hj⟩
        · exact .inl (low s)
        · right; left
          have := (scaled_le v).mpr s
          rwa [at_power 1, show ((M + 2 : Nat) : Int) + 1 = ((M + 3 : Nat) : Int) by omega, two_pow_nat,
            show 2 ^ (M + 3) = 2 * 2 ^ (M + 2) by rw [Nat.pow_succ 2 (M + 2)]; omega] at this
        · right; right
          have : (2 : Rat) ^ i = 2 ^ (((M + 1 : Nat) : Int) - r) * 2 := by rw [← two_pow_succ, hi]; congr 1; omega
          exact ⟨j * 2, by rw [this, ← Rat.mul_assoc, hj, Rat.natCast_mul]; rfl⟩
      · rcases middle_steps w a0 pair r with s | ⟨j, hj⟩
        · exact .inl (low s)
        · exact .inr (.inr ⟨j, by rw [hi]; exact hj⟩)

theorem rectify_sign {r r' a : Rat} (h : 0 ≤ r) (h' : 0 ≤ r') {z : fN N} (rz : Rectify N r a z) : Rectify N r' a z := by
  cases rz with
  | limit => exact .limit
  | neg_limit => exact .neg_limit
  | zero _ => exact .zero h'
  | neg_zero lt => grind
  | exact a b c v => exact .exact a b c v

/-- The distances of a number between two others compare as the number with their middle. -/
theorem distances {x a b : Rat} (h1 : a < x) (h2 : x < b) : ((x - a).abs < (x - b).abs ↔ x < (a + b) / 2) ∧
    ((x - a).abs > (x - b).abs ↔ (a + b) / 2 < x) ∧ ((x - a).abs = (x - b).abs ↔ x = (a + b) / 2) := by
  have m := half_of a b
  rw [Rat.abs_of_nonneg (by grind), Rat.abs_of_nonpos (by grind)]
  generalize (a + b) / 2 = y at m ⊢
  refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, ⟨fun _ => ?_, fun _ => ?_⟩, ⟨fun _ => ?_, fun _ => ?_⟩⟩ <;> grind

/-- spec 016 FR1, FR10: **the square root is the document's `\ieee_N(\sqrt{q})`**, for every positive rational number. -/
theorem sqrt_iff (w : Width N M E B) {q : Rat} (h : 0 < q) {z : fN N} : Spec.fsqrt_float_ N q = some z ↔ IeeeRoot N q z := by
  obtain ⟨x, x0, eq, cmp⟩ := root_near w h
  rw [eq, float_iff w]
  have l := limit_pos w
  have q0 := Rat.le_of_lt h
  have x0' := Rat.le_of_lt x0
  -- A candidate that is a root is the number that is rounded, and the other way around.
  have root {c : Rat} (c0 : 0 ≤ c) (hc : Candidate N c) : c = x ↔ c * c = q := by
    have := cmp c c0 (.inl hc)
    constructor <;> intro _ <;> grind
  have candidate0 : Candidate N 0 := .inl ⟨_, value_zero w⟩
  constructor
  · intro i
    cases i with
    | zero e => grind
    | exact _ v => exact .exact ⟨x0', (root x0' (.inl ⟨_, v⟩)).mp rfl⟩ v
    | above a => exact .above fun ⟨_, b⟩ => by have := (cmp _ (Rat.le_of_lt l) (.inl (.inr (.inl rfl)))).2.mpr b; grind
    | below a => grind
    | @closest a b _ _ no h1 h2 pair near =>
      have a0 : 0 ≤ a := by have := pair.2.2.2 0 candidate0; grind
      have mid0 : 0 ≤ (a + b) / 2 := by have := half_of a b; grind
      have m := cmp _ mid0 (.inr ⟨a, b, pair, a0, rfl⟩)
      obtain ⟨d1, d2, d3⟩ := distances h1 h2
      refine .closest (fun y ⟨y0, hy⟩ ex => ?_) (.inr ((cmp a a0 (.inl pair.1)).1.mp h1)) ⟨by grind, (cmp b (by grind) (.inl pair.2.1)).2.mp h2⟩ pair ?_
      · obtain rfl := (root y0 (.inl ex)).mpr hy; exact no ex
      · have mid_pos : 0 < (a + b) / 2 := by have := half_of a b; grind
        cases near with
        | first lt rz => exact .first ⟨mid_pos, m.2.mp (d1.mp lt)⟩ (rectify_sign x0' q0 rz)
        | second gt rz => exact .second (.inr (m.1.mp (d2.mp gt))) (rectify_sign x0' q0 rz)
        | first_even e ev rz => exact .first_even ⟨mid0, by have := d3.mp e; grind⟩ ev (rectify_sign x0' q0 rz)
        | second_even e ev rz => exact .second_even ⟨mid0, by have := d3.mp e; grind⟩ ev (rectify_sign x0' q0 rz)
  · intro i
    cases i with
    | @exact y _ hy v =>
      obtain rfl := (root hy.1 (.inl ⟨_, v⟩)).mpr hy.2
      exact .exact (by grind) v
    | above a =>
      have := (cmp _ (Rat.le_of_lt l) (.inl (.inr (.inl rfl)))).2
      exact .above (Rat.not_lt.mp fun b => a ⟨l, this.mp b⟩)
    | @closest a b _ no below above pair near =>
      have a0 : 0 ≤ a := by have := pair.2.2.2 0 candidate0; have := above.1; grind
      have h1 : a < x := (cmp a a0 (.inl pair.1)).1.mpr (below.resolve_left (by grind))
      have h2 : x < b := (cmp b (Rat.le_of_lt above.1) (.inl pair.2.1)).2.mpr above.2
      have mid0 : 0 ≤ (a + b) / 2 := by have := half_of a b; grind
      have m := cmp _ mid0 (.inr ⟨a, b, pair, a0, rfl⟩)
      obtain ⟨d1, d2, d3⟩ := distances h1 h2
      refine .closest (by grind) (fun ex => no x ⟨x0', (root x0' (.inl ex)).mp rfl⟩ ex) h1 h2 pair ?_
      cases near with
      | first lt rz => exact .first (d1.mpr (m.2.mpr lt.2)) (rectify_sign q0 x0' rz)
      | second gt rz => exact .second (d2.mpr (m.1.mpr (gt.resolve_left (by grind)))) (rectify_sign q0 x0' rz)
      | first_even e ev rz => exact .first_even (d3.mpr (by have := e.2; grind)) ev (rectify_sign q0 x0' rz)
      | second_even e ev rz => exact .second_even (d3.mpr (by have := e.2; grind)) ev (rectify_sign q0 x0' rz)

/-! ## Counting bits -/

theorem lowbits_eq (N n : Nat) : Spec.lowbits N n = (Spec.highbits N n).reverse := by simp [Spec.highbits, reversed_eq]

theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  rcases (by have := bit_lt b; omega : b.toNat = 0 ∨ b.toNat = 1) with h | h
  · exact .inl (bit_ext h)
  · exact .inr (bit_ext h)

theorem zeroes_le (bs : List Bit) : Spec.zeroes bs ≤ bs.length := by
  obtain ⟨rest, h, _⟩ := zeroes_iff.mp (rfl : Spec.zeroes bs = _)
  have := congrArg List.length h
  simp at this
  omega

/-- A count of the bits of a number is one of the numbers of its width. -/
theorem count_fits {N k : Nat} (h : k ≤ N) : uN.mk? N k = some (BitVec.ofNat N k) :=
  uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h Nat.lt_two_pow_self))

/-- spec 016 FR1: `$iclz_N(i)` is k where `\ibits_N(i) = 0^k~(1~d^\ast)^?`. -/
theorem iclz_iff {N : Nat} {i c : iN N} : Spec.iclz_ N i = some c ↔
    ∃ rest, Spec.ibits_ N i = List.replicate c.toNat 0 ++ rest ∧ (rest = [] ∨ ∃ ds, rest = 1 :: ds) := by
  unfold Spec.iclz_ Spec.ibits_
  rw [uN.mk?_eq_some, eq_comm, zeroes_iff]

/-- spec 016 FR1: `$ictz_N(i)` is k where `\ibits_N(i) = (d^\ast~1)^?~0^k`. -/
theorem ictz_iff {N : Nat} {i c : iN N} : Spec.ictz_ N i = some c ↔
    ∃ rest, Spec.ibits_ N i = rest ++ List.replicate c.toNat 0 ∧ (rest = [] ∨ ∃ ds, rest = ds ++ [1]) := by
  unfold Spec.ictz_ Spec.ibits_
  rw [uN.mk?_eq_some, eq_comm, zeroes_iff, lowbits_eq]
  constructor
  · rintro ⟨rest, h, more⟩
    refine ⟨rest.reverse, by rw [← List.reverse_reverse (Spec.highbits N i.toNat), h]; simp, ?_⟩
    rcases more with rfl | ⟨ds, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨ds.reverse, by simp⟩
  · rintro ⟨rest, h, more⟩
    refine ⟨rest.reverse, by rw [h]; simp, ?_⟩
    rcases more with rfl | ⟨ds, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨ds.reverse, by simp⟩

/-- `(0^\ast~1)^k~0^\ast`: `zs` is how many zeroes there are before each one. -/
def ones (zs : List Nat) (last : Nat) : List Bit := (zs.map fun z => List.replicate z 0 ++ [1]).flatten ++ List.replicate last 0

theorem sum_ones (bs : List Bit) (k : Nat) : Spec.sum (bs.map BitVec.toNat) = k ↔ ∃ zs last, zs.length = k ∧ bs = ones zs last := by
  have sum_cons (b : Bit) (bs : List Bit) : Spec.sum ((b :: bs).map BitVec.toNat) = b.toNat + Spec.sum (bs.map BitVec.toNat) := rfl
  constructor
  · rintro rfl
    induction bs with
    | nil => exact ⟨[], 0, rfl, rfl⟩
    | cons b bs ih =>
      obtain ⟨zs, last, h, rfl⟩ := ih
      rw [sum_cons, ← h]
      rcases bit_cases b with rfl | rfl
      · cases zs with
        | nil => exact ⟨[], last + 1, by simp, by simp [ones, List.replicate_succ]⟩
        | cons z zs => exact ⟨(z + 1) :: zs, last, by simp, by simp [ones, List.replicate_succ]⟩
      · exact ⟨0 :: zs, last, by simp [Nat.add_comm], by simp [ones]⟩
  · rintro ⟨zs, last, rfl, rfl⟩
    have zeros (z : Nat) (bs : List Bit) : Spec.sum ((List.replicate z 0 ++ bs).map BitVec.toNat) = Spec.sum (bs.map BitVec.toNat) := by
      induction z with
      | zero => rfl
      | succ z ih => rw [List.replicate_succ, List.cons_append, sum_cons, ih]; simp
    induction zs with
    | nil => simpa [ones, Spec.sum] using zeros last []
    | cons z zs ih =>
      have : ones (z :: zs) last = List.replicate z 0 ++ (1 :: ones zs last) := by simp [ones]
      rw [this, zeros, sum_cons, ih, List.length_cons, Nat.add_comm]
      rfl

/-- `\ibits_N(i) = (0^\ast~1)^k~0^\ast`. -/
def HasOnes (N : Nat) (i : iN N) (k : Nat) : Prop := ∃ zs last, zs.length = k ∧ Spec.ibits_ N i = ones zs last

/-- spec 016 FR1: `$ipopcnt_N(i)` is the k with which the bits of `i` are so. -/
theorem ipopcnt_iff {N : Nat} {i c : iN N} : Spec.ipopcnt_ N i = some c ↔ HasOnes N i c.toNat := by
  unfold Spec.ipopcnt_ HasOnes Spec.ibits_
  rw [uN.mk?_eq_some, eq_comm]
  exact sum_ones _ _

/-! ## The bits of floating-point numbers -/

variable {N M E B : Nat}

/-- The numbers in the fields of the exponent and of the significand. -/
def fields (E B : Nat) : FNMag N → Nat × Nat
  | .NORM m exp _ => ((exp + (B : Int)).toNat, m)
  | .SUBNORM m _ => (0, m)
  | .INF => (2 ^ E - 1, 0)
  | .NAN n _ => (2 ^ E - 1, n)

theorem replicate_zero (n : Nat) : List.replicate n (0 : Bit) = Spec.highbits n 0 := by
  have : Spec.number (List.replicate n (0 : Bit)) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, Spec.number, ih]; simp
  have h := highbits_number (List.replicate n (0 : Bit))
  rw [this, List.length_replicate] at h
  exact h.symm

theorem replicate_one (n : Nat) : List.replicate n (1 : Bit) = Spec.highbits n (2 ^ n - 1) := by
  have : Spec.number (List.replicate n (1 : Bit)) = 2 ^ n - 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := Nat.two_pow_pos n
      rw [List.replicate_succ, Spec.number, ih, List.length_replicate, Nat.pow_succ, show (1 : Bit).toNat = 1 from rfl]
      omega
  have h := highbits_number (List.replicate n (1 : Bit))
  rw [this, List.length_replicate] at h
  exact h.symm

/-- The exponent of a number is an integer. -/
theorem norm_int (w : Width N M E B) {m : Nat} {exp : Int} (ok : FNMag.NORM_ok N m exp) :
    m < 2 ^ M ∧ ∃ x : Nat, exp + (B : Int) = x ∧ 1 ≤ x ∧ x ≤ 2 * B := by
  obtain ⟨a, b, c⟩ := w.norm.mp ok
  exact ⟨a, (exp + (B : Int)).toNat, by omega, by omega, by omega⟩

theorem fields_lt (w : Width N M E B) (p : FNMag N) : (fields E B p).1 < 2 ^ E ∧ (fields E B p).2 < 2 ^ M := by
  have t := w.top
  have := Nat.two_pow_pos M
  cases p with
  | NORM m exp ok => obtain ⟨a, x, hx, _, _⟩ := norm_int w ok; simp only [fields, hx, Int.toNat_natCast]; omega
  | SUBNORM m ok => have := w.subnorm.mp ok; simp only [fields]; omega
  | INF => simp only [fields]; omega
  | NAN n ok => have := w.nan.mp ok; simp only [fields]; omega

theorem fmagbits_eq (w : Width N M E B) (p : FNMag N) :
    Spec.fmagbits_ N p = some (Spec.highbits E (fields E B p).1 ++ Spec.highbits M (fields E B p).2) := by
  cases p with
  | NORM m exp ok =>
    obtain ⟨_, k, hk, _, _⟩ := norm_int w ok
    simp only [Spec.fmagbits_, w.exponents, w.bias, w.digits, Option.bind_eq_bind, Option.bind_some, fields, hk, Int.toNat?, Int.toNat_natCast]
  | SUBNORM m ok => simp only [Spec.fmagbits_, w.exponents, w.digits, Option.bind_eq_bind, Option.bind_some, fields, ← replicate_zero]; rfl
  | INF => simp only [Spec.fmagbits_, w.exponents, w.digits, Option.bind_eq_bind, Option.bind_some, fields, ← replicate_zero, ← replicate_one]; rfl
  | NAN n ok => simp only [Spec.fmagbits_, w.exponents, w.digits, Option.bind_eq_bind, Option.bind_some, fields, ← replicate_one]; rfl

theorem inv_fmagbits_iff (w : Width N M E B) {x m : Nat} (hx : x < 2 ^ E) (hm : m < 2 ^ M) {p : FNMag N} :
    Spec.inv_fmagbits_ N x m = some p ↔ fields E B p = (x, m) := by
  have t := w.top
  have b := w.bias_pos
  unfold Spec.inv_fmagbits_
  simp only [w.exponents, w.bias, Option.mem_def, Option.some.injEq, exists_eq_left', Option.bind_eq_bind, Option.bind_some]
  constructor
  · intro h
    split at h
    · next x0 =>
      split at h
      · obtain rfl := Option.some.inj h; rw [x0]; rfl
      · cases h
    · next x0 =>
      split at h
      · next c => obtain rfl := Option.some.inj h; simp only [fields, Prod.mk.injEq]; omega
      · split at h
        · split at h
          · obtain rfl := Option.some.inj h
            simp only [fields, Prod.mk.injEq, and_true]
            next c _ => exact (by omega : 2 ^ E - 1 = x)
          · cases h
        · split at h
          · obtain rfl := Option.some.inj h
            simp only [fields, Prod.mk.injEq, and_true]
            rw [Int.sub_add_cancel, Int.toNat_natCast]
          · cases h
  · intro h
    cases p with
    | NORM k exp ok =>
      obtain ⟨_, y, hy, y1, y2⟩ := norm_int w ok
      simp only [fields, Prod.mk.injEq, hy, Int.toNat_natCast] at h
      obtain ⟨rfl, rfl⟩ := h
      have e : (y : Int) - (B : Int) = exp := by rw [← hy]; exact Int.add_sub_cancel _ _
      subst e
      clear hy
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left ok]
    | SUBNORM k ok =>
      simp only [fields, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left rfl, dite_eq_left ok]
    | INF =>
      simp only [fields, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    | NAN k ok =>
      have r := w.nan.mp ok
      simp only [fields, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), dite_eq_left ok]

/-- spec 016 FR1, FR10: `$inv_fbits_` is the inverse of `$fbits_`, which every sequence of N bits has. -/
theorem inv_fbits_iff (w : Width N M E B) {bs : List Bit} {f : fN N} : Spec.inv_fbits_ N bs = some f ↔ Spec.fbits_ N f = some bs := by
  have size := w.size
  constructor
  · intro h
    match bs with
    | [] => cases h
    | b :: rest =>
      unfold Spec.inv_fbits_ at h
      simp only [w.exponents, w.digits, Option.bind_eq_bind, Option.bind_some, Nat.zero_add] at h
      split at h
      · next len =>
        rw [ite_eq_left (by omega), ite_eq_left (by omega)] at h
        obtain ⟨p, hp, hf⟩ := Option.bind_eq_some_iff.mp h
        have l1 : (rest.take E).length = E := by rw [List.length_take]; omega
        have l2 : ((rest.drop E).take M).length = M := by rw [List.length_take, List.length_drop]; omega
        have s1 := number_lt (rest.take E)
        have s2 := number_lt ((rest.drop E).take M)
        rw [l1] at s1
        rw [l2] at s2
        rw [List.drop_zero] at hp
        have e := (inv_fmagbits_iff w s1 s2).mp hp
        have m := fmagbits_eq w p
        rw [e] at m
        have h1 := highbits_number (rest.take E)
        have h2 := highbits_number ((rest.drop E).take M)
        rw [l1] at h1
        rw [l2] at h2
        simp only [h1, h2] at m
        rw [List.take_of_length_le (by rw [List.length_drop]; omega : (rest.drop E).length ≤ M), List.take_append_drop] at m
        rcases bit_cases b with rfl | rfl <;> simp [Spec.signed_float_] at hf <;> subst hf <;> simp [Spec.fbits_, m]
      · cases h
  · intro h
    -- The fields of the number are those that were put together.
    have go (b : Bit) (p : FNMag N) : Spec.inv_fbits_ N (b :: (Spec.highbits E (fields E B p).1 ++ Spec.highbits M (fields E B p).2)) =
        some (Spec.signed_float_ N b p) := by
      obtain ⟨s1, s2⟩ := fields_lt w p
      unfold Spec.inv_fbits_
      simp only [w.exponents, w.digits, Option.bind_eq_bind, Option.bind_some, Nat.zero_add, List.length_append, highbits_length, List.drop_zero]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      rw [List.take_left' (highbits_length ..), List.drop_left' (highbits_length ..), List.take_of_length_le (by rw [highbits_length]; omega)]
      rw [number_highbits, number_highbits, Nat.mod_eq_of_lt s1, Nat.mod_eq_of_lt s2, (inv_fmagbits_iff w s1 s2).mpr rfl]
      rfl
    cases f with
    | POS p =>
      simp only [Spec.fbits_, fmagbits_eq w, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      rw [← h]
      exact go 0 p
    | NEG p =>
      simp only [Spec.fbits_, fmagbits_eq w, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      rw [← h]
      exact go 1 p

variable {N M E B : Nat}

/-- spec 016 FR1: `$inv_fbytes_` is the inverse of `$fbytes_`. -/
theorem inv_fbytes_iff (w : Width N M E B) {bytes : List Byte} {f : fN N} : Spec.inv_fbytes_ N bytes = some f ↔ Spec.fbytes_ N f = some bytes := by
  unfold Spec.inv_fbytes_ Spec.fbytes_
  rw [inv_fbits_iff w]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, littleendian_iff]
  constructor
  · intro h; exact ⟨_, h, rfl⟩
  · rintro ⟨_, h, rfl⟩; exact h

theorem fbits_length (w : Width N M E B) (f : fN N) : ∃ bs, Spec.fbits_ N f = some bs ∧ bs.length = N := by
  have size := w.size
  have go (b : Bit) (p : FNMag N) : (b :: (Spec.highbits E (fields E B p).1 ++ Spec.highbits M (fields E B p).2)).length = N := by
    rw [List.length_cons, List.length_append, highbits_length, highbits_length]; omega
  cases f with
  | POS p => exact ⟨0 :: (Spec.highbits E (fields E B p).1 ++ Spec.highbits M (fields E B p).2), by rw [Spec.fbits_, fmagbits_eq w]; rfl, go _ p⟩
  | NEG p => exact ⟨1 :: (Spec.highbits E (fields E B p).1 ++ Spec.highbits M (fields E B p).2), by rw [Spec.fbits_, fmagbits_eq w]; rfl, go _ p⟩

/-- Every sequence of N bits is the one of a number. -/
theorem fbits_surjective (w : Width N M E B) {bs : List Bit} (h : bs.length = N) : ∃ f, Spec.inv_fbits_ N bs = some f := by
  have size := w.size
  match bs, h with
  | [], h => simp at h; omega
  | b :: rest, h =>
    rw [List.length_cons] at h
    have l1 : (rest.take E).length = E := by rw [List.length_take]; omega
    have l2 : ((rest.drop E).take M).length = M := by rw [List.length_take, List.length_drop]; omega
    have s1 := number_lt (rest.take E)
    have s2 := number_lt ((rest.drop E).take M)
    rw [l1] at s1
    rw [l2] at s2
    have : ∃ p : FNMag N, fields E B p = (Spec.number (rest.take E), Spec.number ((rest.drop E).take M)) := by
      generalize Spec.number (rest.take E) = x at s1
      generalize Spec.number ((rest.drop E).take M) = m at s2
      have t := w.top
      by_cases x0 : x = 0
      · subst x0; exact ⟨.SUBNORM m (w.subnorm.mpr s2), rfl⟩
      · by_cases xt : x = 2 ^ E - 1
        · by_cases m0 : m = 0
          · subst m0 xt; exact ⟨.INF, rfl⟩
          · subst xt; exact ⟨.NAN m (w.nan.mpr ⟨by omega, s2⟩), rfl⟩
        · refine ⟨.NORM m ((x : Int) - B) (w.norm.mpr ⟨s2, by omega, by omega⟩), ?_⟩
          simp only [fields, Int.sub_add_cancel, Int.toNat_natCast]
    obtain ⟨p, hp⟩ := this
    refine ⟨Spec.signed_float_ N b p, ?_⟩
    unfold Spec.inv_fbits_
    simp only [w.exponents, w.digits, Option.bind_eq_bind, Option.bind_some, Nat.zero_add, List.drop_zero]
    rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega), (inv_fmagbits_iff w s1 s2).mpr hp]
    rfl

/-! ## Lanes -/

/-- A type whose values have n bytes each: what gives them, and its inverse. -/
structure Coded {α : Type} (n : Nat) (to : α → Option (List Byte)) (of : List Byte → Option α) : Prop where
  inverse : ∀ {bytes a}, of bytes = some a ↔ to a = some bytes
  length : ∀ a, ∃ bytes, to a = some bytes ∧ bytes.length = n
  all : ∀ {bytes : List Byte}, bytes.length = n → ∃ a, of bytes = some a

theorem coded_int {k : Nat} : Coded k (Spec.ibytes_ (8 * k)) (Spec.inv_ibytes_ (8 * k)) where
  inverse := inv_ibytes_iff
  length i := by obtain ⟨bytes, h, l⟩ := ibytes_isSome (Nat.dvd_mul_right 8 k) i; exact ⟨bytes, h, by omega⟩
  all h := by
    have l := inv_littleendian_length ‹List Byte›
    refine ⟨BitVec.ofNat _ (Spec.number (Spec.inv_littleendian ‹List Byte›)), ?_⟩
    unfold Spec.inv_ibytes_ Spec.inv_ibits_
    rw [ite_eq_left (by omega), uN.mk?_eq_some]
    have := number_lt (Spec.inv_littleendian ‹List Byte›)
    rw [l, h] at this
    simpa using Nat.mod_eq_of_lt this

theorem coded_float (w : Width N M E B) {k : Nat} (h8 : N = 8 * k) : Coded k (Spec.fbytes_ N) (Spec.inv_fbytes_ N) where
  inverse := inv_fbytes_iff w
  length f := by
    obtain ⟨bs, h, l⟩ := fbits_length w f
    obtain ⟨bytes, h', l'⟩ := ibytes_isSome (Nat.dvd_mul_right 8 k) (BitVec.ofNat (8 * k) (Spec.number bs))
    have e : Spec.ibits_ (8 * k) (BitVec.ofNat (8 * k) (Spec.number bs)) = bs := by
      rw [ibits_iff]
      have := number_lt bs
      rw [l, h8] at this
      exact ⟨by omega, by simpa using (Nat.mod_eq_of_lt this).symm⟩
    rw [Spec.ibytes_, e] at h'
    exact ⟨bytes, by unfold Spec.fbytes_; rw [h]; exact h', by omega⟩
  all h := by
    have l := inv_littleendian_length ‹List Byte›
    exact fbits_surjective w (by omega)

/-- The pieces of n bytes each. -/
def pieces (n k : Nat) (bytes : List Byte) : List (List Byte) := (List.range k).map fun j => (bytes.drop (j * n)).take n

theorem pieces_succ (n k : Nat) (bytes : List Byte) : pieces n (k + 1) bytes = bytes.take n :: pieces n k (bytes.drop n) := by
  simp only [pieces, List.range_succ_eq_map, List.map_cons, Nat.zero_mul, List.drop_zero, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, List.drop_drop]
  congr 2
  rw [Nat.succ_mul, Nat.add_comm]

theorem concat_eq {X : Type} (xss : List (List X)) : Spec.concat_ xss = xss.flatten := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp [Spec.concat_, ih]

variable {α : Type} {n : Nat} {to : α → Option (List Byte)} {of : List Byte → Option α}

/-- Joining the bytes of k values, and taking k values from the bytes, are inverse to each other. -/
theorem join_iff (c : Coded n to of) : ∀ {k : Nat} {bytes : List Byte} {xs : List α}, bytes.length = k * n →
    ((pieces n k bytes).mapM of = some xs ↔ xs.length = k ∧ ∃ bss, xs.mapM to = some bss ∧ bss.flatten = bytes) := by
  intro k
  induction k with
  | zero =>
    intro bytes xs h
    rw [Nat.zero_mul] at h
    obtain rfl := List.eq_nil_of_length_eq_zero h
    constructor
    · intro e; simp [pieces] at e; subst e; exact ⟨rfl, [], rfl, rfl⟩
    · rintro ⟨e, _⟩; obtain rfl := List.eq_nil_of_length_eq_zero e; rfl
  | succ k ih =>
    intro bytes xs h
    rw [Nat.succ_mul] at h
    have l1 : (bytes.take n).length = n := by rw [List.length_take]; omega
    have l2 : (bytes.drop n).length = k * n := by rw [List.length_drop]; omega
    rw [pieces_succ, List.mapM_cons]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨x, hx, ys, hys, rfl⟩
      obtain ⟨len, bss, h1, h2⟩ := (ih l2).mp hys
      refine ⟨by simp [len], bytes.take n :: bss, ?_, by rw [List.flatten_cons, h2, List.take_append_drop]⟩
      simp [List.mapM_cons, c.inverse.mp hx, h1]
    · rintro ⟨len, bss, h1, h2⟩
      match xs, len with
      | x :: ys, len =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
        obtain ⟨bs, hbs, rest, hrest, rfl⟩ := h1
        obtain ⟨bs', hbs', len'⟩ := c.length x
        obtain rfl := Option.some.inj (hbs.symm.trans hbs')
        rw [List.flatten_cons] at h2
        have e1 : bytes.take n = bs := by rw [← h2, List.take_left' len']
        have e2 : bytes.drop n = rest.flatten := by rw [← h2, List.drop_left' len']
        refine ⟨x, by rw [e1]; exact c.inverse.mpr hbs, ys, (ih l2).mpr ⟨by simpa using len, rest, hrest, e2.symm⟩, rfl⟩

theorem mapM_congr {α β : Type} {f g : α → Option β} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by rw [List.mapM_cons, List.mapM_cons, h x (by simp), mapM_congr fun y hy => h y (by simp [hy])]

/-- What both functions do for one type of lanes, with k bytes each and M of them. -/
theorem lanes_go {α : Type} {k M : Nat} {to : α → Option (List Byte)} {of : List Byte → Option α} (c : Coded k to of) (h : 8 * k * M = 128)
    (v : iN 128) (cs : List α) :
    ((Spec.ibytes_ 128 v).bind fun bytes => (List.range M).mapM fun j =>
        if j * k + k ≤ bytes.length then of ((bytes.drop (j * k)).take k) else none) = some cs ↔
      cs.length = M ∧ ((cs.mapM to).bind fun bss => Spec.inv_ibytes_ 128 (Spec.concat_ bss)) = some v := by
  obtain ⟨bytes, hb, len⟩ := ibytes_isSome (N := 128) (by decide) v
  have whole : bytes.length = M * k := by rw [Nat.mul_assoc] at h; rw [Nat.mul_comm M k]; omega
  have same : ((List.range M).mapM fun j => if j * k + k ≤ bytes.length then of ((bytes.drop (j * k)).take k) else none) =
      (pieces k M bytes).mapM of := by
    rw [pieces, List.mapM_map]
    refine mapM_congr fun j hj => ?_
    rw [ite_eq_left]
    · rfl
    · have := Nat.mul_le_mul_right k (List.mem_range.mp hj : j + 1 ≤ M)
      rw [Nat.succ_mul] at this
      omega
  rw [hb, Option.bind_some, same, join_iff c whole]
  simp only [Option.bind_eq_some_iff, concat_eq, inv_ibytes_iff, hb, Option.some.injEq]
  constructor
  · rintro ⟨a, bss, h1, h2⟩; exact ⟨a, bss, h1, h2.symm⟩
  · rintro ⟨a, bss, h1, h2⟩; exact ⟨a, bss, h1, h2.symm⟩

/-- The same, with the number of lanes as a dimension. -/
theorem lanes_dim {α : Type} {k : Nat} {to : α → Option (List Byte)} {of : List Byte → Option α} (c : Coded k to of) {M : Dim}
    (h : 8 * k * M.i = 128) (v : iN 128) (cs : List α) :
    ((Spec.ibytes_ 128 v).bind fun bytes => (List.range M.i).mapM fun j =>
        if j * k + k ≤ bytes.length then of ((bytes.drop (j * k)).take k) else none) = some cs ↔
      (if ok : Dim.mk_ok cs.length then
        if Dim.mk cs.length ok = M then (cs.mapM to).bind fun bss => Spec.inv_ibytes_ 128 (Spec.concat_ bss) else none
      else none) = some v := by
  rw [lanes_go c h]
  constructor
  · rintro ⟨l, h⟩
    have ok : Dim.mk_ok cs.length := l ▸ M.h
    have e : Dim.mk cs.length ok = M := by cases M; subst l; rfl
    rw [dite_eq_left ok, ite_eq_left e, h]
  · intro h
    split at h
    · next ok =>
      split at h
      · next e => exact ⟨by rw [← e], h⟩
      · cases h
    · cases h

/-- And there is a value for each lane. -/
theorem lanes_some {α : Type} {k : Nat} {to : α → Option (List Byte)} {of : List Byte → Option α} (c : Coded k to of) {M : Nat}
    (h : 8 * k * M = 128) (v : iN 128) : ∃ cs, ((Spec.ibytes_ 128 v).bind fun bytes => (List.range M).mapM fun j =>
        if j * k + k ≤ bytes.length then of ((bytes.drop (j * k)).take k) else none) = some cs ∧ cs.length = M := by
  obtain ⟨bytes, hb, len⟩ := ibytes_isSome (N := 128) (by decide) v
  have whole : bytes.length = M * k := by rw [Nat.mul_assoc] at h; rw [Nat.mul_comm M k]; omega
  suffices ∀ js : List Nat, (∀ j ∈ js, j < M) → ∃ cs, (js.mapM fun j =>
      if j * k + k ≤ bytes.length then of ((bytes.drop (j * k)).take k) else none) = some cs ∧ cs.length = js.length by
    obtain ⟨cs, h1, h2⟩ := this (List.range M) fun j hj => List.mem_range.mp hj
    exact ⟨cs, by rw [hb]; exact h1, by simpa using h2⟩
  intro js
  induction js with
  | nil => intro _; exact ⟨[], rfl, rfl⟩
  | cons j js ih =>
    intro hj
    have bound := Nat.mul_le_mul_right k (hj j (by simp) : j + 1 ≤ M)
    rw [Nat.succ_mul] at bound
    obtain ⟨cs, h1, h2⟩ := ih fun i hi => hj i (by simp [hi])
    obtain ⟨a, ha⟩ := c.all (bytes := (bytes.drop (j * k)).take k) (by rw [List.length_take, List.length_drop]; omega)
    exact ⟨a :: cs, by rw [List.mapM_cons, ite_eq_left (by omega), ha, h1]; rfl, by simp [h2]⟩

/-- The bytes of a lane are as many as the source computes from its bits. -/
theorem lane_bytes {n k : Nat} (h : n = 8 * k) : Rat.toNat? ((n : Rat) / (8 : Rat)) = some k := by
  subst h
  have : ((8 * k : Nat) : Rat) / 8 = (k : Rat) := by
    rw [Rat.natCast_mul, Rat.mul_comm]; exact Rat.mul_div_cancel (by decide)
  rw [this]
  simp [Rat.toNat?, Rat.toInt?, Int.toNat?]

/-- `$lanes_` for one type of lanes, with k bytes each. -/
def take {α : Type} (k M : Nat) (of : List Byte → Option α) (v : iN 128) : Option (List α) :=
  (Spec.ibytes_ 128 v).bind fun bytes => (List.range M).mapM fun j =>
    if j * k + k ≤ bytes.length then of ((bytes.drop (j * k)).take k) else none

/-- It takes as many bytes as the source computes from the bits of the lane. -/
theorem take_eq {α : Type} {n k M : Nat} (h : n = 8 * k) (of : List Byte → Option α) (v : iN 128) :
    ((Spec.ibytes_ 128 v).bind fun bytes => (Rat.toNat? ((n : Rat) / (8 : Rat))).bind fun k => (List.range M).mapM fun j =>
      if j * k + k ≤ bytes.length then of ((bytes.drop (j * k)).take k) else none) = take k M of v := by
  rw [lane_bytes h]; rfl

-- The bytes of a number are not to be computed where two sides are compared.
attribute [local irreducible] Spec.ibytes_ Spec.inv_ibytes_ Spec.fbytes_ Spec.inv_fbytes_ Rat.toNat? Spec.concat_ in
/-- spec 016 FR1, FR10: **the lanes of a vector are the values of its bytes**, as many bytes at a time as a lane has, and `$inv_lanes_` puts them
together again: each is the inverse of the other, for every shape. -/
theorem lanes_iff : {sh : Shape} → {v : Vec_ .V128} → {cs : List (Lane_ (Spec.lanetype sh))} →
    (Spec.lanes_ sh v = some cs ↔ Spec.inv_lanes_ sh cs = some v)
  | .X .I32 _ h, v, cs => (iff_of_eq (congrArg (· = some cs) (take_eq (k := 4) rfl _ v))).trans (lanes_dim (coded_int (k := 4)) h v cs)
  | .X .I64 _ h, v, cs => (iff_of_eq (congrArg (· = some cs) (take_eq (k := 8) rfl _ v))).trans (lanes_dim (coded_int (k := 8)) h v cs)
  | .X .F32 _ h, v, cs => (iff_of_eq (congrArg (· = some cs) (take_eq (k := 4) rfl _ v))).trans (lanes_dim (coded_float width_32 (k := 4) rfl) h v cs)
  | .X .F64 _ h, v, cs => (iff_of_eq (congrArg (· = some cs) (take_eq (k := 8) rfl _ v))).trans (lanes_dim (coded_float width_64 (k := 8) rfl) h v cs)
  | .X .I8 _ h, v, cs => (iff_of_eq (congrArg (· = some cs) (take_eq (k := 1) rfl _ v))).trans (lanes_dim (coded_int (k := 1)) h v cs)
  | .X .I16 _ h, v, cs => (iff_of_eq (congrArg (· = some cs) (take_eq (k := 2) rfl _ v))).trans (lanes_dim (coded_int (k := 2)) h v cs)

attribute [local irreducible] Spec.ibytes_ Spec.inv_ibytes_ Spec.fbytes_ Spec.inv_fbytes_ Rat.toNat? Spec.concat_ in
/-- spec 016 FR1: every vector has its lanes, as many as the shape says. -/
theorem lanes_isSome : (sh : Shape) → (v : Vec_ .V128) → ∃ cs, Spec.lanes_ sh v = some cs ∧ cs.length = (Spec.dim sh).i
  | .X .I32 _ h, v => by
    obtain ⟨cs, h1, h2⟩ := lanes_some (coded_int (k := 4)) h v
    exact ⟨cs, (take_eq (k := 4) rfl _ v).trans h1, h2⟩
  | .X .I64 _ h, v => by
    obtain ⟨cs, h1, h2⟩ := lanes_some (coded_int (k := 8)) h v
    exact ⟨cs, (take_eq (k := 8) rfl _ v).trans h1, h2⟩
  | .X .F32 _ h, v => by
    obtain ⟨cs, h1, h2⟩ := lanes_some (coded_float width_32 (k := 4) rfl) h v
    exact ⟨cs, (take_eq (k := 4) rfl _ v).trans h1, h2⟩
  | .X .F64 _ h, v => by
    obtain ⟨cs, h1, h2⟩ := lanes_some (coded_float width_64 (k := 8) rfl) h v
    exact ⟨cs, (take_eq (k := 8) rfl _ v).trans h1, h2⟩
  | .X .I8 _ h, v => by
    obtain ⟨cs, h1, h2⟩ := lanes_some (coded_int (k := 1)) h v
    exact ⟨cs, (take_eq (k := 1) rfl _ v).trans h1, h2⟩
  | .X .I16 _ h, v => by
    obtain ⟨cs, h1, h2⟩ := lanes_some (coded_int (k := 2)) h v
    exact ⟨cs, (take_eq (k := 2) rfl _ v).trans h1, h2⟩

end Wasm.Numbers
