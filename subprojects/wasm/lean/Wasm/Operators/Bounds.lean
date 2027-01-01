import Wasm.Document
import Wasm.Integers
import Wasm.Undefined

/-!
# What no example shows of numbers

The generator looks for examples of everything that can become of a clause, and of every single mistake in one (spec 016 FR1). Where there
can be none, `crates/wasm-gen/src/lean/hand.rs` says why (`NEVER`, `NOT_FOUND`), and the reason is a theorem here: a condition that always
holds or is always defined, or a change after which the function is the same.
-/

namespace Wasm.Test

open Numbers Integers

variable {N : Nat} {P : Choices}

/-! ## Values of floating-point numbers -/

/-- spec 016 FR1: a number that is no infinity, no NaN and no zero is above 0 without its sign. So the conditions `0 < q` and `-q < 0`, which
come after the clauses for zeroes, always hold. -/
theorem numbers_are_positive {p : FNMag N} {q : Rat} (h : Spec.fmag_ N p = some q) (nonzero : ∀ ok, p ≠ .SUBNORM 0 ok) : 0 < q := by
  obtain ⟨M, E, B, w⟩ : ∃ M E B, Width N M E B := by
    rcases width_or_none N with w | ⟨m, _, _⟩
    · exact w
    · cases p <;> simp [Spec.fmag_, m] at h
  have a := value_nonneg w (p := p) h
  rcases Rat.le_iff_lt_or_eq.mp a with b | rfl
  · exact b
  · obtain ⟨ok, e | e⟩ := Symmetric.zero_of_value (z := .POS p) h
    · exact absurd (fN.POS.inj e) (nonzero ok)
    · cases e

/-- spec 016 FR1: of two numbers one is not above the other, and only equal numbers and the two zeroes have the same value. So the last
clauses of `$fmin_` and `$fmax_` always apply, and it makes no difference there, nor in the comparisons, whether equal values count. -/
theorem values_are_ordered {z_1 z_2 : fN N} {q_1 q_2 : Rat} (h_1 : Spec.fval_ N z_1 = some q_1) (h_2 : Spec.fval_ N z_2 = some q_2)
    (h : ∀ ok ok', ¬(z_1 = .POS (.SUBNORM 0 ok) ∧ z_2 = .NEG (.SUBNORM 0 ok')))
    (h' : ∀ ok ok', ¬(z_1 = .NEG (.SUBNORM 0 ok) ∧ z_2 = .POS (.SUBNORM 0 ok'))) :
    (¬q_1 ≤ q_2 → q_2 ≤ q_1) ∧ (¬q_1 ≥ q_2 → q_2 ≥ q_1) ∧ (q_1 = q_2 → z_1 = z_2) := by
  refine ⟨by grind, by grind, ?_⟩
  rintro rfl
  exact Symmetric.same_value h_1 h_2 h h'

/-! ## Powers, parts and exponents -/

/-- spec 016 FR1: at 0 both clauses of `$pow2` and of `$truncz` give the same. -/
theorem both_clauses_at_zero : (((2 ^ 0 : Nat) : Rat) = 1 / ((2 ^ 0 : Nat) : Rat)) ∧ Spec.floorz 0 = -Spec.floorz (-0) := by decide +kernel

/-- spec 016 FR1: truncating keeps the sign: what `$trunc__` and `$relaxed_trunc__` ask of a positive number on the one side, and of a
negative one on the other, always holds. -/
theorem truncating_keeps_the_sign {q : Rat} (h : 0 ≤ q) : 0 ≤ Spec.truncz q ∧ Spec.truncz (-q) ≤ 0 ∧ Spec.truncz (-q) = -Spec.truncz q := by
  have a : 0 ≤ Spec.truncz q := by
    unfold Spec.truncz
    rw [ite_eq_left h]
    exact Rat.le_floor_iff.mpr h
  exact ⟨a, by rw [truncz_neg]; omega, truncz_neg _⟩

/-- spec 016 FR1: where a negative number is truncated to a number without a sign, that is 0, and so is the positive one. -/
theorem truncated_to_zero {q : Rat} (h : 0 ≤ q) (low : (-1 : Int) < Spec.truncz (-q)) : Spec.truncz (-q) = 0 ∧ Spec.truncz q = 0 := by
  obtain ⟨a, b, c⟩ := truncating_keeps_the_sign h
  omega

/-- spec 016 FR1: a positive number that has a sign in N' bits is the same number without one. -/
theorem truncated_with_or_without_a_sign {N' : Nat} {p : FNMag N} {q : Rat} (h : Spec.fmag_ N p = some q)
    (nonneg : 0 ≤ q) (high : Spec.truncz q < ((2 ^ (N' - 1) : Nat) : Int)) (n' : 1 ≤ N') : Spec.trunc__ N N' .U (.POS p) = Spec.trunc__ N N' .S (.POS p) := by
  have a := (truncating_keeps_the_sign nonneg).1
  have whole : 2 ^ N' = 2 ^ (N' - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  have pos := Nat.two_pow_pos (N' - 1)
  have same : Spec.inv_signed_ N' (Spec.truncz q) = Int.toNat? (Spec.truncz q) := by unfold Spec.inv_signed_; rw [ite_eq_left ⟨a, n', high⟩]
  cases p with
  | INF => rfl
  | NAN n ok => rfl
  | NORM m exp ok =>
    simp only [Spec.trunc__, h, Option.mem_def, Option.some.injEq, exists_eq_left', Option.bind_eq_bind, Option.bind_some, same]
    rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨n', by omega, high⟩]
  | SUBNORM m ok =>
    simp only [Spec.trunc__, h, Option.mem_def, Option.some.injEq, exists_eq_left', Option.bind_eq_bind, Option.bind_some, same]
    rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨n', by omega, high⟩]

/-- spec 016 FR1: `$fexp_`: a number that is not positive has no logarithm, and at the smallest exponent both clauses give the same. -/
theorem exponents {q : Rat} : (¬q > 0 → Spec.log2z q = none) ∧ ∀ (B : Nat) (i : Int), ¬i > 1 - (B : Int) → i ≥ 1 - (B : Int) → i = 1 - B := by
  refine ⟨fun h => ?_, by omega⟩
  unfold Spec.log2z
  rw [ite_eq_right h]

/-! ## Conditions that are always defined, or always hold -/

/-- spec 016 FR1: a bit sequence of a number of N bits has N of them, so it can be taken apart at every place, and be turned around. -/
theorem bits_have_the_width (i : iN N) : (Spec.ibits_ N i).length = N ∧ ∀ n ≤ N, (Spec.ibits_ N i).take n ++ (Spec.ibits_ N i).drop n = Spec.ibits_ N i ∧
    ((Spec.ibits_ N i).take n).length = n ∧ ((Spec.ibits_ N i).drop n).length = N - n := by
  have l : (Spec.ibits_ N i).length = N := highbits_length ..
  exact ⟨l, fun n h => ⟨List.take_append_drop .., by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩⟩

/-- spec 016 FR1: the number with N ones, which `$inot_` uses. -/
theorem ones_are_a_number : uN.mk? N (2 ^ N - 1) = some (BitVec.ofNat N (2 ^ N - 1)) :=
  uN.mk?_eq_some.mpr (by have := Nat.two_pow_pos N; simp)

/-- spec 016 FR1: a divisor that is not 0 has a width that is not 0, and then both numbers have a sign: the last clauses of `$idiv_` and
`$irem_` are always defined. -/
theorem divisors_have_a_sign {i_1 i_2 : iN N} (h : i_2.toNat ≠ 0) : ∃ n m, Spec.signed_ N i_1.toNat = some n ∧ Spec.signed_ N i_2.toNat = some m := by
  have n1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h'
    · have := i_2.isLt; omega
    · exact h'
  obtain ⟨n, hn⟩ := Symmetric.signed_some n1 i_1
  obtain ⟨m, hm⟩ := Symmetric.signed_some n1 i_2
  exact ⟨n, m, hn, hm⟩

theorem nans_defined {M E B : Nat} (w : Width N M E B) (zs : List (fN N)) : ∃ out, Spec.nans_ P N zs = some out := by
  by_cases h : P.ND = true
  · obtain ⟨out, h, _⟩ := Nans.mem_nans w h zs; exact ⟨out, h⟩
  · exact ⟨_, Nans.nans_deterministic w h zs⟩

theorem float_defined {M E B : Nat} (w : Width N M E B) (q : Rat) : ∃ z, Spec.float_ N q = some z := by
  have pos {q : Rat} (h : 0 < q) : ∃ p, Spec.ieee_ N q = some p := by obtain ⟨p, h, _⟩ := ieee_pos w h; exact ⟨p, h⟩
  unfold Spec.float_
  by_cases h : q ≥ 0
  · rw [ite_eq_left h]
    rcases Rat.le_iff_lt_or_eq.mp h with a | rfl
    · obtain ⟨p, h⟩ := pos a; exact ⟨.POS p, by rw [h]; rfl⟩
    · exact ⟨.POS (.SUBNORM 0 (w.subnorm.mpr (Nat.two_pow_pos M))), by rw [Spec.ieee_, ite_eq_left rfl, dite_eq_left]; rfl⟩
  · rw [ite_eq_right h]
    obtain ⟨p, h⟩ := pos (q := -q) (by grind); exact ⟨.NEG p, by rw [h]; rfl⟩

/-- spec 016 FR1: a product always has a result, which the condition of `$frelaxed_madd_` gives a name. -/
theorem fmul_defined {M E B : Nat} (w : Width N M E B) (z_1 z_2 : fN N) : ∃ out, Spec.fmul_ P N z_1 z_2 = some out := by
  have n (zs : List (fN N)) := nans_defined (P := P) w zs
  have general (z_1 z_2 : fN N) (h_1 : ¬Nans.IsNan z_1 ∧ z_1 ≠ .POS .INF ∧ z_1 ≠ .NEG .INF) (h_2 : ¬Nans.IsNan z_2 ∧ z_2 ≠ .POS .INF ∧ z_2 ≠ .NEG .INF) :
      ∃ out, ((Spec.fval_ N z_1).bind fun a => (Spec.fval_ N z_2).bind fun b => (Spec.float_ N (a * b)).bind fun f => some [f]) = some out := by
    obtain ⟨a, ha⟩ := Symmetric.norm_or_subnorm z_1 h_1.2 h_1.1
    obtain ⟨b, hb⟩ := Symmetric.norm_or_subnorm z_2 h_2.2 h_2.1
    obtain ⟨z, hz⟩ := float_defined w (a * b)
    exact ⟨[z], by simp [ha, hb, hz]⟩
  rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;>
    first
    | exact ⟨_, rfl⟩
    | exact n _
    | exact general _ _ (by simp [Nans.IsNan]) (by simp [Nans.IsNan])

/-- spec 016 FR1: the relaxed minimum and maximum choose one of four results. For two zeroes the last one is one of those before it, and the
first is the smaller or the larger zero as well, so some of the four are the same. -/
theorem relaxed_zeroes (ok ok' : FNMag.SUBNORM_ok N 0) :
    Spec.fmin_ P N (.POS (.SUBNORM 0 ok)) (.NEG (.SUBNORM 0 ok')) = some [.NEG (.SUBNORM 0 ok')] ∧
      Spec.fmin_ P N (.NEG (.SUBNORM 0 ok)) (.POS (.SUBNORM 0 ok')) = some [.NEG (.SUBNORM 0 ok)] ∧
      Spec.fmax_ P N (.POS (.SUBNORM 0 ok)) (.NEG (.SUBNORM 0 ok')) = some [.POS (.SUBNORM 0 ok)] ∧
      Spec.fmax_ P N (.NEG (.SUBNORM 0 ok)) (.POS (.SUBNORM 0 ok')) = some [.POS (.SUBNORM 0 ok')] := ⟨rfl, rfl, rfl, rfl⟩

/-- spec 016 FR1: every lane can be converted, so what the first six clauses of `$lcvtop__` define is defined. -/
theorem extend_defined {N' : Nat} (h : 1 ≤ N) (longer : N ≤ N') (sx : Sx) (i : iN N) : ∃ c, Spec.extend__ N N' sx i = some c := by
  have lt := i.isLt
  have more := Nat.pow_le_pow_right (n := 2) (by decide) longer
  cases sx with
  | U => exact ⟨BitVec.ofNat N' i.toNat, uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt more))⟩
  | S =>
    have half : 2 ^ (N - 1) ≤ 2 ^ (N' - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have whole : 2 ^ N = 2 ^ (N - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
    have whole' : 2 ^ N' = 2 ^ (N' - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
    obtain ⟨n, hn⟩ := Symmetric.signed_some h i
    have bounds : -((2 ^ (N' - 1) : Nat) : Int) ≤ n ∧ n < ((2 ^ (N' - 1) : Nat) : Int) := by
      unfold Spec.signed_ at hn
      split at hn
      · simp only [Option.some.injEq] at hn; omega
      · split at hn
        · simp only [Option.some.injEq] at hn; omega
        · cases hn
    have : ∃ m, Spec.inv_signed_ N' n = some m ∧ m < 2 ^ N' := by
      unfold Spec.inv_signed_
      by_cases s : 0 ≤ n
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le s
        exact ⟨m, by rw [ite_eq_left ⟨s, by omega, bounds.2⟩]; rfl, by omega⟩
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n + ((2 ^ N' : Nat) : Int))
        exact ⟨m, by rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, bounds.1, by omega⟩, hm]; rfl, by omega⟩
    obtain ⟨m, hm, small⟩ := this
    exact ⟨BitVec.ofNat N' m, by simp only [Spec.extend__, hn, hm, Option.bind_eq_bind, Option.bind_some]; exact uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt small)⟩

/-- spec 016 FR1: every number can be converted to a floating-point one, and every floating-point one to a width of integers. -/
theorem convert_defined {M E B N' : Nat} (w : Width N' M E B) (h : 1 ≤ N) (sx : Sx) (i : iN N) : ∃ c, Spec.convert__ N N' sx i = some c := by
  cases sx with
  | U => exact float_defined w _
  | S =>
    obtain ⟨n, hn⟩ := Symmetric.signed_some h i
    obtain ⟨z, hz⟩ := float_defined w (n : Rat)
    exact ⟨z, by simp only [Spec.convert__, hn, Option.bind_eq_bind, Option.bind_some, hz]⟩

theorem trunc_sat_defined {N' : Nat} (h : 1 ≤ N') (sx : Sx) (z : fN N) : ∃ c, Spec.trunc_sat__ N N' sx z = some c := by
  have pos : 1 ≤ 2 ^ N' := Nat.two_pow_pos N'
  have half : 1 ≤ 2 ^ (N' - 1) := Nat.two_pow_pos (N' - 1)
  have whole : 2 ^ N' = 2 ^ (N' - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  have fits {n : Nat} (h : n < 2 ^ N') : uN.mk? N' n = some (BitVec.ofNat N' n) := uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt h)
  by_cases nan : Nans.IsNan z
  · rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> cases sx <;>
      first | exact absurd nan id | (simp only [Spec.trunc_sat__, fits pos, Option.bind_eq_bind, Option.bind_some]; exact ⟨_, rfl⟩)
  by_cases inf : z = .POS .INF ∨ z = .NEG .INF
  · obtain ⟨n, hn, small⟩ := inv_signed_fits h (i := -((2 ^ (N' - 1) : Nat) : Int)) (by omega) (by omega)
    rcases inf with rfl | rfl <;> cases sx <;> simp only [Spec.trunc_sat__, Option.bind_eq_bind]
    · exact ⟨_, by rw [ite_eq_left pos, fits (by omega)]; rfl⟩
    · exact ⟨_, by rw [ite_eq_left ⟨h, half⟩, fits (by omega)]; rfl⟩
    · exact ⟨_, by rw [fits pos]; rfl⟩
    · exact ⟨_, by rw [ite_eq_left h, hn, Option.bind_some, fits small]; rfl⟩
  · obtain ⟨q, hq⟩ := Symmetric.norm_or_subnorm z ⟨fun e => inf (.inl e), fun e => inf (.inr e)⟩ nan
    obtain ⟨u, hu, small_u⟩ := sat_u_fits N' (Spec.truncz q)
    obtain ⟨s, hs, small_s⟩ := sat_s_fits h (Spec.truncz q)
    rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> cases sx <;>
      first
      | exact absurd (.inl rfl) inf
      | exact absurd (.inr rfl) inf
      | exact absurd trivial nan
      | (simp only [Spec.trunc_sat__, hq, hu, fits small_u, Option.bind_eq_bind, Option.bind_some]; exact ⟨_, rfl⟩)
      | (simp only [Spec.trunc_sat__, hq, hs, fits small_s, Option.bind_eq_bind, Option.bind_some]; exact ⟨_, rfl⟩)

/-- spec 016 FR1: a type of conversions says itself that `REINTERPRET` is between types of one size. -/
theorem reinterpreting_keeps_the_size (inn : Inn) (fnn : Fnn) :
    (CvtOp.Inn_Fnn.REINTERPRET_ok inn fnn → Spec.size inn.toNumType = Spec.size fnn.toNumType) ∧
      (CvtOp.Fnn_Inn.REINTERPRET_ok fnn inn → Spec.size fnn.toNumType = Spec.size inn.toNumType) := ⟨id, id⟩

/-- A quotient that lies in the width is a number of it. -/
theorem trunc_defined {N' : Nat} (h : 1 ≤ N') (sx : Sx) (z : fN N) : ∃ c, Spec.trunc__ N N' sx z = some c := by
  have fits {n : Nat} (h : n < 2 ^ N') : uN.mk? N' n = some (BitVec.ofNat N' n) := uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt h)
  have unsigned (q? : Option Rat) (sign : Rat → Rat) : ∃ c, (if ∃ n ∈ q?, (-1) < Spec.truncz (sign n) ∧ Spec.truncz (sign n) < ((2 ^ N' : Nat) : Int) then
      q?.bind fun n => (Int.toNat? (Spec.truncz (sign n))).bind fun n_1 => (uN.mk? N' n_1).bind fun c => some (some c) else some none) = some c := by
    split
    · next cond =>
      obtain ⟨q, rfl, low, high⟩ := cond
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ Spec.truncz (sign q))
      exact ⟨some (BitVec.ofNat N' m), by simp only [Option.bind_some, hm]; exact Option.bind_eq_some_iff.mpr ⟨m, rfl, by rw [fits (by omega)]; rfl⟩⟩
    · exact ⟨none, rfl⟩
  have signed (q? : Option Rat) (sign : Rat → Rat) : ∃ c, (if 1 ≤ N' ∧ (∃ n ∈ q?, -((2 ^ (N' - 1) : Nat) : Int) - (1 : Int) < Spec.truncz (sign n) ∧ Spec.truncz (sign n) < ((2 ^ (N' - 1) : Nat) : Int)) then
      q?.bind fun n => (Spec.inv_signed_ N' (Spec.truncz (sign n))).bind fun n_1 => (uN.mk? N' n_1).bind fun c => some (some c) else some none) = some c := by
    split
    · next cond =>
      obtain ⟨_, q, rfl, low, high⟩ := cond
      obtain ⟨m, hm, small⟩ := inv_signed_fits h (i := Spec.truncz (sign q)) (by omega) high
      exact ⟨some (BitVec.ofNat N' m), by simp only [Option.bind_some, hm, fits small]⟩
    · exact ⟨none, rfl⟩
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> cases sx <;>
    first
    | exact ⟨_, rfl⟩
    | exact unsigned _ id
    | exact unsigned _ (- ·)
    | exact signed _ id
    | exact signed _ (- ·)

theorem relaxed_trunc_defined {N' : Nat} (h : 1 ≤ N') (sx : Sx) (z : fN N) : ∃ out, Spec.relaxed_trunc__ P N N' sx z = some out := by
  obtain ⟨a, ha⟩ := trunc_defined h sx z
  obtain ⟨b, hb⟩ := trunc_sat_defined h sx z
  obtain ⟨us, hus⟩ : ∃ us, (List.range (2 ^ N')).mapM (fun i => uN.mk? N' i) = some us := by
    obtain ⟨us, hus, _⟩ := Nans.mapM_all (f := fun i => uN.mk? N' i) (xs := List.range (2 ^ N')) fun i hi =>
      ⟨BitVec.ofNat N' i, uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt (List.mem_range.mp hi))⟩
    exact ⟨us, hus⟩
  have chosen (R : Relaxed2) : ∃ out, Spec.relaxed2 P R b.toList us = some out := Option.isSome_iff_exists.mp (Document.parameters_are_defined.1 R b.toList us)
  have both {c : Prop} [Decidable c] {R : Relaxed2} : ∃ out, (if c then (Spec.trunc__ N N' sx z).bind fun i? => some i?.toList
      else (Spec.trunc_sat__ N N' sx z).bind fun i? => ((List.range (2 ^ N')).mapM fun i => uN.mk? N' i).bind fun us => Spec.relaxed2 P R i?.toList us) = some out := by
    split
    · exact ⟨_, by rw [ha]; rfl⟩
    · obtain ⟨out, e⟩ := chosen R; exact ⟨out, by rw [hb, hus]; exact e⟩
  cases sx <;> cases z <;> exact both

theorem demote_defined {N' M E B : Nat} (w : Width N' M E B) (z : fN N) : ∃ out, Spec.demote__ P N N' z = some out := by
  have one : FNMag.NAN_ok N' 1 := Nans.one_ok w
  have zero : FNMag.SUBNORM_ok N' 0 := w.subnorm.mpr (Nat.two_pow_pos M)
  have nan {c : Prop} [Decidable c] : ∃ out, (if c then Spec.nans_ P N' [] else if h : FNMag.NAN_ok N' 1 then Spec.nans_ P N' [fN.POS (FNMag.NAN 1 h)] else none) = some out := by
    split
    · exact nans_defined w _
    · exact nans_defined w _
  have number {p : FNMag N} (h : ∃ q, Spec.fmag_ N p = some q) (sign : Rat → Rat) :
      ∃ out, ((Spec.fmag_ N p).bind fun n => (Spec.float_ N' (sign n)).bind fun f => some [f]) = some out := by
    obtain ⟨q, hq⟩ := h
    obtain ⟨f, hf⟩ := float_defined w (sign q)
    exact ⟨[f], by simp only [hq, Option.bind_some, hf]⟩
  rcases z with (⟨_, _, ok⟩ | ⟨_ | _, ok⟩ | _ | _) | (⟨_, _, ok⟩ | ⟨_ | _, ok⟩ | _ | _) <;>
    first
    | exact nan
    | exact ⟨_, rfl⟩
    | exact ⟨_, dite_eq_left zero⟩
    | exact number (norm_value ok) id
    | exact number (norm_value ok) (- ·)
    | exact number (subnorm_value ok) id
    | exact number (subnorm_value ok) (- ·)

theorem promote_defined {N' M E B : Nat} (w : Width N' M E B) (z : fN N) : ∃ out, Spec.promote__ P N N' z = some out := by
  have one : FNMag.NAN_ok N' 1 := Nans.one_ok w
  have nan {c : Prop} [Decidable c] : ∃ out, (if c then Spec.nans_ P N' [] else if h : FNMag.NAN_ok N' 1 then Spec.nans_ P N' [fN.POS (FNMag.NAN 1 h)] else none) = some out := by
    split
    · exact nans_defined w _
    · exact nans_defined w _
  have ieee {q : Rat} (h : 0 ≤ q) : ∃ p, Spec.ieee_ N' q = some p := by
    rcases Rat.le_iff_lt_or_eq.mp h with a | rfl
    · obtain ⟨p, h, _⟩ := ieee_pos w a; exact ⟨p, h⟩
    · exact ⟨.SUBNORM 0 (w.subnorm.mpr (Nat.two_pow_pos M)), by rw [Spec.ieee_, ite_eq_left rfl, dite_eq_left]⟩
  have magnitude {p : FNMag N} (h : ∃ q, Spec.fmag_ N p = some q) (p' : FNMag N → Option (FNMag N')) (e : p' p = (Spec.fmag_ N p).bind (Spec.ieee_ N')) : ∃ m, p' p = some m := by
    obtain ⟨q, hq⟩ := h
    obtain ⟨M', E', B', w'⟩ : ∃ M E B, Width N M E B := by
      rcases width_or_none N with w | ⟨m, _, _⟩
      · exact w
      · cases p <;> simp [Spec.fmag_, m] at hq
    obtain ⟨m, hm⟩ := ieee (value_nonneg w' (p := p) hq)
    exact ⟨m, by rw [e, hq]; exact hm⟩
  have same {p : FNMag N} (h : ∃ m, Spec.fsamemag__ N N' p = some m) : (∃ out, Spec.promote__ P N N' (.POS p) = some out) ∧ ∃ out, Spec.promote__ P N N' (.NEG p) = some out := by
    by_cases nan' : Nans.IsNan (.POS p : fN N)
    · cases p <;> first | exact absurd nan' id | exact ⟨nan, nan⟩
    · obtain ⟨m, hm⟩ := h
      cases p <;> first | exact absurd trivial nan' | exact ⟨⟨[.POS m], by simp only [Spec.promote__, Spec.fsame__, hm]; rfl⟩, ⟨[.NEG m], by simp only [Spec.promote__, Spec.fsame__, hm]; rfl⟩⟩
  have all (p : FNMag N) : (∃ out, Spec.promote__ P N N' (.POS p) = some out) ∧ ∃ out, Spec.promote__ P N N' (.NEG p) = some out := by
    cases p with
    | NORM _ _ ok => exact same (magnitude (norm_value ok) _ rfl)
    | SUBNORM _ ok => exact same (magnitude (subnorm_value ok) _ rfl)
    | INF => exact same ⟨.INF, rfl⟩
    | NAN _ _ => exact ⟨nan, nan⟩
  cases z with
  | POS p => exact (all p).1
  | NEG p => exact (all p).2

/-- spec 016 FR1: every lane can be converted, whatever the conversion and the lane are, so the premises of the six clauses of `$lcvtop__` are
defined. -/
theorem conversions_defined : (sh_1 sh_2 : Shape) → (op : VCvtOp sh_1 sh_2) → (c : Lane_ (Spec.lanetype sh_1)) → ∃ out, Spec.lcvtop__ P sh_1 sh_2 op c = some out
  | .X lt_1 M_1 h_1, .X lt_2 M_2 h_2, op, c => by
    have int {N N' : Nat} (h : 1 ≤ N) (longer : N ≤ N') (sx : Sx) (i : iN N) : ∃ out, ((Spec.extend__ N N' sx i).bind fun i => some [i]) = some out := by
      obtain ⟨c, hc⟩ := extend_defined h longer sx i; exact ⟨[c], by rw [hc]; rfl⟩
    have float {N N' M E B : Nat} (w : Width N' M E B) (h : 1 ≤ N) (sx : Sx) (i : iN N) : ∃ out, ((Spec.convert__ N N' sx i).bind fun f => some [f]) = some out := by
      obtain ⟨c, hc⟩ := convert_defined w h sx i; exact ⟨[c], by rw [hc]; rfl⟩
    have trunc {N N' : Nat} (h : 1 ≤ N') (sx : Sx) (z : fN N) : ∃ out, ((Spec.trunc_sat__ N N' sx z).bind fun i? => some i?.toList) = some out := by
      obtain ⟨c, hc⟩ := trunc_sat_defined h sx z; exact ⟨c.toList, by rw [hc]; rfl⟩
    cases lt_1 <;> cases lt_2 <;> cases op <;> first
      | exact int (by decide) (by decide) _ _
      | (exfalso; rename_i ok; revert ok; simp only [VCvtOp.Jnn_Jnn.EXTEND_ok]; decide)
      | exact float width_32 (by decide) _ _
      | exact float width_64 (by decide) _ _
      | exact trunc (by decide) _ _
      | exact relaxed_trunc_defined (by decide) _ _
      | exact demote_defined width_32 _
      | exact demote_defined width_64 _
      | exact promote_defined width_32 _
      | exact promote_defined width_64 _

end Wasm.Test
