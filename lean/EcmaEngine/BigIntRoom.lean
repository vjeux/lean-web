import Ecma.Log2

/-!
# Room for the result of an operator

V8 and SpiderMonkey keep a BigInt as digits of 64 bits, and set the digits of a result aside before they compute it. So `+`, `-`, `*` and `**`
throw at the limit for some results that would fit (spec 011 FR8, spec 012 FR8). JavaScriptCore goes by the result.

V8's rules are those of `BigInt::Add`, `BigInt::Multiply` and `BigInt::Exponentiate` in its `src/objects/bigint.cc` (`spec-data/v8/LICENSE`).
They were converted from V8 14.6.202.34, as Node 26.15.1 has it: <https://github.com/nodejs/node/blob/941629326e97614302fbb7094fc4881da338ca26/deps/v8/src/objects/bigint.cc>.
SpiderMonkey's were found by asking it: 13,068 sums, differences and products at the edges of the digits, and 1,004 powers.

`max` is the number of digits that a BigInt can have. All of this is about the size of the operands without their signs, except that a sum of
two numbers with different signs never needs another digit.
-/

namespace EcmaEngine.BigIntRoom

open Ecma

/-- How many digits of 64 bits a number has. -/
def digits (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n => log2 n / 64 + 1

/-- A sum: a digit more than the longer one has, unless one is 0 or their signs differ. -/
def sum (max : Nat) (x y : Int) : Bool :=
  Nat.beq x.natAbs 0 || Nat.beq y.natAbs 0 || decide (x < 0) != decide (y < 0) || Nat.blt (Nat.max (digits x.natAbs) (digits y.natAbs)) max

/-- A product: the digits of both. -/
def product (max x y : Nat) : Bool := Nat.beq x 0 || Nat.beq y 0 || Nat.ble (digits x + digits y) max

/-- Squares `square` again and again, and multiplies `result` with it where the binary digit of `n` is 1: whether there is room for each of
these products. `fuel` bounds the binary digits of `n`. -/
def squaring (max : Nat) : (fuel n square : Nat) → (result : Option Nat) → Bool
  | 0, _, _, _ => true
  | _, 0, _, _ => true
  | fuel + 1, n, square, result => match product max square square with
    | false => false
    | true => match Nat.beq (Nat.mod n 2) 1, result with
      | false, _ => squaring max fuel (Nat.div n 2) (square * square) result
      | true, none => squaring max fuel (Nat.div n 2) (square * square) (some (square * square))
      | true, some r => match product max r (square * square) with
        | true => squaring max fuel (Nat.div n 2) (square * square) (some (r * (square * square)))
        | false => false

/-- What both engines know without computing anything: the powers of 0 and 1, and the powers with a small or a very large exponent. -/
def known (max b n : Nat) : Option Bool :=
  match Nat.ble b 1 || Nat.ble n 1, Nat.ble (64 * max) n with
  | true, _ => some true
  | false, true => some false
  | false, false => none

/-- `b` to the power `n` in V8, which shifts for a power of 2 only. -/
def powerV8 (max b n : Nat) : Bool :=
  match known max b n, Nat.beq b 2 with
  | some answer, _ => answer
  | none, true => Nat.ble (n / 64 + 1) max
  | none, false => squaring max (log2 n + 1) (Nat.div n 2) b (match Nat.beq (Nat.mod n 2) 1 with | true => some b | false => none)

/-- `b` to the power `n` in SpiderMonkey, which shifts for every power of 2 that has one digit, and otherwise multiplies 1 with the first square
too when `b` has one digit. -/
def powerSpiderMonkey (max b n : Nat) : Bool :=
  let one := Nat.beq (digits b) 1
  match known max b n, one && Nat.beq b (2 ^ log2 b) with
  | some answer, _ => answer
  | none, true => Nat.ble (log2 b * n / 64 + 1) max
  | none, false => squaring max (log2 n + 1) (Nat.div n 2) b (match Nat.beq (Nat.mod n 2) 1, one with
    | true, _ => some b
    | false, true => some 1
    | false, false => none)

/-! ## What is refused

An engine refuses only results that need all the digits that a BigInt can have, or more: at most 64 bits are lost. -/

/-- A number with all of `max` digits, or more. -/
def Full (max r : Nat) : Prop := 2 ^ (64 * (max - 1)) ≤ r

theorem Full.mono {max r s : Nat} (h : Full max r) (hs : r ≤ s) : Full max s := Nat.le_trans h hs

theorem le_of_digits {n : Nat} (h : n ≠ 0) : 2 ^ (64 * (digits n - 1)) ≤ n := by
  have hd : digits n = Nat.log2 n / 64 + 1 := by
    cases n with
    | zero => exact absurd rfl h
    | succ n => show log2 (n + 1) / 64 + 1 = _; rw [log2_eq]
  rw [hd, Nat.add_sub_cancel]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le h)

theorem digits_pos {n : Nat} (h : n ≠ 0) : 0 < digits n := by
  cases n with
  | zero => exact absurd rfl h
  | succ n => show 0 < log2 (n + 1) / 64 + 1; omega

/-- spec 012 FR8, spec 011 FR8: a sum is refused only if it needs all digits. -/
theorem sum_refuses {max : Nat} {x y : Int} (h : sum max x y = false) : Full max (x + y).natAbs := by
  unfold sum at h
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
  obtain ⟨⟨⟨hx, hy⟩, hs⟩, hd⟩ := h
  have hx : x.natAbs ≠ 0 := fun h => by rw [h] at hx; cases hx
  have hy : y.natAbs ≠ 0 := fun h => by rw [h] at hy; cases hy
  have hd : max ≤ Nat.max (digits x.natAbs) (digits y.natAbs) := by
    rw [← Bool.not_eq_true, Nat.blt_eq] at hd; omega
  have hn : (x + y).natAbs = x.natAbs + y.natAbs := by
    by_cases h1 : x < 0 <;> by_cases h2 : y < 0 <;> simp only [h1, h2, decide_true, decide_false] at hs <;> first | omega | cases hs
  have big : ∀ {n : Nat}, n ≠ 0 → max ≤ digits n → Full max n := fun h0 h =>
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (le_of_digits h0)
  rw [hn]
  have : Nat.max (digits x.natAbs) (digits y.natAbs) = digits x.natAbs ∨ Nat.max (digits x.natAbs) (digits y.natAbs) = digits y.natAbs := by
    rcases Nat.le_total (digits x.natAbs) (digits y.natAbs) with h | h
    · exact .inr (Nat.max_eq_right h)
    · exact .inl (Nat.max_eq_left h)
  rcases this with h | h <;> rw [h] at hd
  · exact (big hx hd).mono (Nat.le_add_right ..)
  · exact (big hy hd).mono (Nat.le_add_left ..)

/-- spec 012 FR8, spec 011 FR8: a product is refused only if it needs all digits. -/
theorem product_refuses {max x y : Nat} (h : product max x y = false) : Full max (x * y) := by
  unfold product at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨hx, hy⟩, hd⟩ := h
  have hx : x ≠ 0 := fun h => by subst h; cases hx
  have hy : y ≠ 0 := fun h => by subst h; cases hy
  have hd : max < digits x + digits y := by rw [← Bool.not_eq_true, Nat.ble_eq] at hd; omega
  have px := digits_pos hx
  have py := digits_pos hy
  calc 2 ^ (64 * (max - 1)) ≤ 2 ^ (64 * (digits x - 1) + 64 * (digits y - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ (64 * (digits x - 1)) * 2 ^ (64 * (digits y - 1)) := Nat.pow_add ..
    _ ≤ x * y := Nat.mul_le_mul (le_of_digits hx) (le_of_digits hy)

/-- One round of `squaring`. -/
theorem squaring_succ (max fuel n s : Nat) (r : Option Nat) : squaring max (fuel + 1) (n + 1) s r =
    match product max s s with
    | false => false
    | true => match Nat.beq (Nat.mod (n + 1) 2) 1, r with
      | false, _ => squaring max fuel (Nat.div (n + 1) 2) (s * s) r
      | true, none => squaring max fuel (Nat.div (n + 1) 2) (s * s) (some (s * s))
      | true, some v => match product max v (s * s) with
        | true => squaring max fuel (Nat.div (n + 1) 2) (s * s) (some (v * (s * s)))
        | false => false := rfl

theorem squaring_refuses {max : Nat} : ∀ {fuel n s : Nat} {r : Option Nat}, 0 < s → (∀ v, r = some v → 0 < v) →
    squaring max fuel n s r = false → Full max (r.getD 1 * s ^ (2 * n))
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, 0, _, _, _, _, h => by cases h
  | fuel + 1, n + 1, s, r, hs, hr, h => by
    have hr0 : 0 < r.getD 1 := by cases r with | none => exact Nat.one_pos | some v => exact hr v rfl
    have hss : 0 < s * s := Nat.mul_pos hs hs
    -- s ^ (2 (n + 1)) in squares of s
    have pow_eq : s ^ (2 * (n + 1)) = (s * s) ^ (n + 1) := by rw [Nat.pow_mul, Nat.pow_two]
    rw [squaring_succ] at h
    split at h
    · next hp =>
      refine (product_refuses hp).mono ?_
      rw [pow_eq]
      calc s * s = 1 * (s * s) ^ 1 := by rw [Nat.pow_one, Nat.one_mul]
        _ ≤ _ := Nat.mul_le_mul hr0 (Nat.pow_le_pow_right hss (by omega))
    · have half : 2 * ((n + 1) / 2) + (n + 1) % 2 = n + 1 := by omega
      split at h
      · -- an even exponent
        have := squaring_refuses hss hr h
        refine this.mono (Nat.mul_le_mul_left _ ?_)
        rw [pow_eq]; exact Nat.pow_le_pow_right hss (by show 2 * ((n + 1) / 2) ≤ _; omega)
      · next hm =>
        have hm : (n + 1) % 2 = 1 := Nat.eq_of_beq_eq_true hm
        have := squaring_refuses hss (fun v hv => by cases hv; exact hss) h
        refine this.mono ?_
        show s * s * (s * s) ^ (2 * ((n + 1) / 2)) ≤ 1 * _
        rw [Nat.one_mul, pow_eq, Nat.mul_comm (s * s), ← Nat.pow_succ]
        exact Nat.pow_le_pow_right hss (by omega)
      · next v hm =>
        have hm : (n + 1) % 2 = 1 := Nat.eq_of_beq_eq_true hm
        have hv : 0 < v := hr v rfl
        split at h
        · have := squaring_refuses hss (fun w hw => by cases hw; exact Nat.mul_pos hv hss) h
          refine this.mono ?_
          show v * (s * s) * (s * s) ^ (2 * ((n + 1) / 2)) ≤ v * _
          rw [Nat.mul_assoc, pow_eq, Nat.mul_comm (s * s), ← Nat.pow_succ]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hss (by omega))
        · next hp =>
          refine (product_refuses hp).mono (Nat.mul_le_mul_left _ ?_)
          rw [pow_eq]
          calc s * s = (s * s) ^ 1 := (Nat.pow_one _).symm
            _ ≤ _ := Nat.pow_le_pow_right hss (by omega)

/-- `Full` for a power that is 2 ^ (64 `max`) or more. -/
theorem full_of_exponent {max b n : Nat} (hb : 2 ≤ b) (h : 64 * (max - 1) ≤ log2 b * n) : Full max (b ^ n) := by
  have : 2 ^ log2 b ≤ b := by rw [log2_eq]; exact Nat.log2_self_le (by omega)
  calc 2 ^ (64 * (max - 1)) ≤ 2 ^ (log2 b * n) := Nat.pow_le_pow_right (by decide) h
    _ = (2 ^ log2 b) ^ n := Nat.pow_mul ..
    _ ≤ b ^ n := Nat.pow_le_pow_left this n

theorem known_refuses {max b n : Nat} (h : known max b n = some false) : 2 ≤ b ∧ Full max (b ^ n) := by
  unfold known at h
  split at h
  · cases h
  · next h1 h2 =>
    rw [Bool.or_eq_false_iff, ← Bool.not_eq_true, Nat.ble_eq] at h1
    rw [Nat.ble_eq] at h2
    have hb : 2 ≤ b := by omega
    refine ⟨hb, full_of_exponent hb ?_⟩
    have : 1 ≤ log2 b := by rw [log2_eq]; exact (Nat.le_log2 (by omega)).mpr hb
    calc 64 * (max - 1) ≤ 1 * n := by omega
      _ ≤ _ := Nat.mul_le_mul_right n this
  · cases h

/-- How both engines begin: with the base where the exponent is odd. -/
theorem started_refuses {max b n fuel : Nat} {r : Option Nat} (hb : 2 ≤ b) (hr : r = some b ∧ n % 2 = 1 ∨ (r = none ∨ r = some 1) ∧ n % 2 = 0)
    (h : squaring max fuel (n / 2) b r = false) : Full max (b ^ n) := by
  have pos : ∀ v, r = some v → 0 < v := fun v hv => by
    rcases hr with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> cases hv <;> omega
  refine (squaring_refuses (by omega) pos h).mono ?_
  rcases hr with ⟨rfl, hn⟩ | ⟨rfl | rfl, hn⟩
  · show b * b ^ _ ≤ _
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · show 1 * b ^ _ ≤ _
    rw [Nat.one_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · show 1 * b ^ _ ≤ _
    rw [Nat.one_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem known_none {max b n : Nat} (h : known max b n = none) : 2 ≤ b := by
  unfold known at h
  split at h
  · cases h
  · cases h
  · next h1 _ => rw [Bool.or_eq_false_iff, ← Bool.not_eq_true, Nat.ble_eq] at h1; omega

/-- spec 012 FR8, spec 011 FR8: V8 and SpiderMonkey refuse a power only if it needs all digits. -/
theorem power_refuses {max b n : Nat} (h : powerV8 max b n = false ∨ powerSpiderMonkey max b n = false) : Full max (b ^ n) := by
  have odd : ∀ {c : Bool}, Nat.beq (Nat.mod n 2) 1 = c → (c = true → n % 2 = 1) ∧ (c = false → n % 2 = 0) := by
    intro c hc
    refine ⟨fun h => Nat.eq_of_beq_eq_true (by rw [← h]; exact hc), fun h => ?_⟩
    have : n % 2 ≠ 1 := fun h' => by
      rw [show Nat.mod n 2 = 1 from h'] at hc; rw [h] at hc; cases hc
    omega
  rcases h with h | h
  · unfold powerV8 at h
    cases hk : known max b n with
    | some answer =>
      rw [hk] at h
      simp only at h
      subst h; exact (known_refuses hk).2
    | none =>
      rw [hk] at h
      cases hb : Nat.beq b 2 with
      | true =>
        rw [hb] at h
        simp only at h
        rw [← Bool.not_eq_true, Nat.ble_eq] at h
        obtain rfl : b = 2 := Nat.eq_of_beq_eq_true hb
        refine full_of_exponent (by decide) ?_
        rw [show log2 2 = 1 by decide]; omega
      | false =>
        rw [hb] at h
        simp only at h
        refine started_refuses (known_none hk) ?_ h
        cases hm : Nat.beq (Nat.mod n 2) 1
        · exact .inr ⟨.inl rfl, (odd hm).2 rfl⟩
        · exact .inl ⟨rfl, (odd hm).1 rfl⟩
  · unfold powerSpiderMonkey at h
    cases hk : known max b n with
    | some answer =>
      rw [hk] at h
      simp only at h
      subst h; exact (known_refuses hk).2
    | none =>
      rw [hk] at h
      cases hb : Nat.beq (digits b) 1 && Nat.beq b (2 ^ log2 b) with
      | true =>
        simp only [hb] at h
        rw [← Bool.not_eq_true, Nat.ble_eq] at h
        exact full_of_exponent (known_none hk) (by omega)
      | false =>
        simp only [hb] at h
        refine started_refuses (known_none hk) ?_ h
        cases hm : Nat.beq (Nat.mod n 2) 1
        · cases Nat.beq (digits b) 1
          · exact .inr ⟨.inl rfl, (odd hm).2 rfl⟩
          · exact .inr ⟨.inr rfl, (odd hm).2 rfl⟩
        · exact .inl ⟨rfl, (odd hm).1 rfl⟩

/-- spec 005 FR13, spec 012 FR8: `product_refuses` doesn't hold for one that keeps a digit back. -/
theorem not_product_refuses : ¬ ∀ {max x y : Nat}, product (max - 1) x y = false → Full max (x * y) := fun h =>
  absurd (h (max := 3) (x := 2 ^ 64) (y := 1) (by decide +kernel)) (by unfold Full; decide +kernel)

end EcmaEngine.BigIntRoom
