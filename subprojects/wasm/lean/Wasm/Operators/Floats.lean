import Wasm.Operators.Integers

/-!
# What the sentences of the chapter on numerics claim of the operations on floating-point numbers

Which operations give a NaN, that each gives something, and that each is rounded once. `Wasm.Operators.Integers` says what this is for.
-/

namespace Wasm.Sentences

open Numbers Integers Test

variable {N N' : Nat} {P : Choices}

/-! ## What each operation gives -/

/-- What an operation gives is a NaN, as `$nans_` says for its operands, or one number that is none. -/
def NansOrNumber (P : Choices) (zs : List (fN N)) (out : Option (List (fN N))) : Prop :=
  out = Spec.nans_ P N zs ∨ ∃ z, out = some [z] ∧ ¬Nans.IsNan z

/-- An operation on numbers that has no result gives the canonical NaNs, as if it had no operands. -/
theorem nans_of_numbers {zs : List (fN N)} (h : ∀ z ∈ zs, ¬Nans.IsNan z) : Spec.nans_ P N [] = Spec.nans_ P N zs :=
  Symmetric.nans_congr (by
    simp only [List.not_mem_nil, false_implies, implies_true, true_iff]
    intro z hz
    rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | exact absurd trivial (h _ hz))

section
variable {M E B : Nat} (w : Width N M E B)
include w

theorem rounded (zs : List (fN N)) (q : Rat) : NansOrNumber P zs ((Spec.float_ N q).bind fun f => some [f]) := by
  obtain ⟨z, h⟩ := float_defined w q
  refine .inr ⟨z, by rw [h]; rfl, fun nan => ?_⟩
  have no_value {q : Rat} (v : value N z q) : False := by
    rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | exact nan | cases v
  have rectified {r a : Rat} (h : Rectify N r a z) : False := by
    cases h with
    | exact _ _ _ v => exact no_value v
    | _ => exact nan
  cases (float_iff w).mp h with
  | exact _ v => exact no_value v
  | closest _ _ _ _ _ c => cases c <;> exact rectified ‹_›
  | _ => exact nan

theorem of_one (zs : List (fN N)) (g : Rat → Rat) {z : fN N} (h : ∃ q, Spec.fval_ N z = some q) :
    NansOrNumber P zs ((Spec.fval_ N z).bind fun x => (Spec.float_ N (g x)).bind fun f => some [f]) := by
  obtain ⟨q, hq⟩ := h; rw [hq]; exact rounded w zs (g q)

theorem of_two (zs : List (fN N)) (g : Rat → Rat → Rat) {a b : fN N} (ha : ∃ q, Spec.fval_ N a = some q) (hb : ∃ q, Spec.fval_ N b = some q) :
    NansOrNumber P zs ((Spec.fval_ N a).bind fun x => (Spec.fval_ N b).bind fun y => (Spec.float_ N (g x y)).bind fun f => some [f]) := by
  obtain ⟨q, hq⟩ := ha; rw [hq]; exact of_one w zs (g q) hb

theorem of_three (zs : List (fN N)) (g : Rat → Rat → Rat → Rat) {a b c : fN N} (ha : ∃ q, Spec.fval_ N a = some q)
    (hb : ∃ q, Spec.fval_ N b = some q) (hc : ∃ q, Spec.fval_ N c = some q) :
    NansOrNumber P zs ((Spec.fval_ N a).bind fun x => (Spec.fval_ N b).bind fun y => (Spec.fval_ N c).bind fun z =>
      (Spec.float_ N (g x y z)).bind fun f => some [f]) := by
  obtain ⟨q, hq⟩ := ha; rw [hq]; exact of_two w zs (g q) hb hc

theorem of_zero (zs : List (fN N)) (f : FNMag.SUBNORM_ok N 0 → fN N) (h : ∀ ok, ¬Nans.IsNan (f ok)) :
    NansOrNumber P zs (if h : FNMag.SUBNORM_ok N 0 then some [f h] else none) := by
  rw [dite_eq_left (w.subnorm.mpr (Nat.two_pow_pos M))]; exact .inr ⟨_, rfl, h _⟩

/-- spec 016 FR1: "When the result of a floating-point operator … is a NaN …": of a sum. -/
theorem fadd_gives (z_1 z_2 : fN N) : NansOrNumber P [z_1, z_2] (Spec.fadd_ P N z_1 z_2) := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2
  · exact .inl (Nans.fadd_nan h)
  have numbers := nans_of_numbers (P := P) (zs := [z_1, z_2]) (by simpa [not_or] using h)
  rcases z_1 with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
  all_goals
    rcases z_2 with (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) | (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) <;> first | (exfalso; exact h (.inr trivial); done) | skip
  all_goals first
    | exact .inr ⟨_, rfl, id⟩
    | exact .inl numbers
    | exact of_two w _ (· + ·) (has_value (by simp) (by simp) (by simp) (by simp)) (has_value (by simp) (by simp) (by simp) (by simp))
    | (simp only [Spec.fadd_]
       split
       · exact of_zero w _ _ fun _ => id
       · exact of_two w _ (· + ·) (has_value (by simp) (by simp) (by simp) (by simp)) (has_value (by simp) (by simp) (by simp) (by simp)))

/-- The same of a difference. -/
theorem fsub_gives (z_1 z_2 : fN N) : NansOrNumber P [z_1, z_2] (Spec.fsub_ P N z_1 z_2) := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2
  · exact .inl (Nans.fsub_nan h)
  · obtain ⟨z, m, e⟩ := difference_is_a_sum (P := P) z_1 z_2
    rw [e]
    rcases fadd_gives (P := P) w z_1 z with n | n
    · refine .inl (n.trans ?_)
      have hz : ¬Nans.IsNan z := by
        rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> cases m <;> first | exact id | exact absurd (.inr trivial) h
      rw [← nans_of_numbers (zs := [z_1, z_2]) (by simpa [not_or] using h), ← nans_of_numbers (zs := [z_1, z]) (by simpa [hz] using fun x => h (.inl x))]
    · exact .inr n

/-- The same of a product. -/
theorem fmul_gives (z_1 z_2 : fN N) : NansOrNumber P [z_1, z_2] (Spec.fmul_ P N z_1 z_2) := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2
  · exact .inl (Nans.fmul_nan h)
  have numbers := nans_of_numbers (P := P) (zs := [z_1, z_2]) (by simpa [not_or] using h)
  rcases z_1 with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
  all_goals
    rcases z_2 with (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) | (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) <;> first | (exfalso; exact h (.inr trivial); done) | skip
  all_goals first
    | exact .inr ⟨_, rfl, id⟩
    | exact .inl numbers
    | exact of_two w _ (· * ·) (has_value (by simp) (by simp) (by simp) (by simp)) (has_value (by simp) (by simp) (by simp) (by simp))

/-- The same of a quotient. -/
theorem fdiv_gives (z_1 z_2 : fN N) : NansOrNumber P [z_1, z_2] (Spec.fdiv_ P N z_1 z_2) := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2
  · exact .inl (Nans.fdiv_nan h)
  have numbers := nans_of_numbers (P := P) (zs := [z_1, z_2]) (by simpa [not_or] using h)
  have quotient (a b : fN N) (ha : ∃ q, Spec.fval_ N a = some q) (hb : ∃ q, Spec.fval_ N b = some q)
      (nonzero : ∀ ok, b ≠ .POS (.SUBNORM 0 ok) ∧ b ≠ .NEG (.SUBNORM 0 ok)) : NansOrNumber P [z_1, z_2] ((Spec.fval_ N a).bind fun x =>
        (Spec.fval_ N b).bind fun y => if y ≠ 0 then (Spec.float_ N (x / y)).bind fun f => some [f] else none) := by
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    have q0 : q ≠ 0 := by
      rintro rfl
      obtain ⟨ok, e | e⟩ := Symmetric.zero_of_value hq
      · exact (nonzero ok).1 e
      · exact (nonzero ok).2 e
    rw [hp, hq, Option.bind_some, Option.bind_some, ite_eq_left q0]; exact rounded w _ _
  rcases z_1 with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
  all_goals
    rcases z_2 with (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) | (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) <;> first | (exfalso; exact h (.inr trivial); done) | skip
  all_goals first
    | exact .inr ⟨_, rfl, id⟩
    | exact .inl numbers
    | exact of_zero w _ _ fun _ => id
    | exact quotient _ _ (has_value (by simp) (by simp) (by simp) (by simp)) (has_value (by simp) (by simp) (by simp) (by simp)) (by simp)

/-- The same of a fused multiply-add. -/
theorem fma_gives (z_1 z_2 z_3 : fN N) : NansOrNumber P [z_1, z_2, z_3] (Spec.fma_ P N z_1 z_2 z_3) := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2 ∨ Nans.IsNan z_3
  · exact .inl (Nans.fma_nan h)
  have numbers := nans_of_numbers (P := P) (zs := [z_1, z_2, z_3]) (by simpa [not_or] using h)
  rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
  all_goals
    rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inr (.inl trivial)); done) | skip
  all_goals
    rcases z_3 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inr (.inr trivial)); done) | skip
  all_goals first
    | exact .inr ⟨_, rfl, id⟩
    | exact .inl numbers
    | exact of_three w _ (fun x y z => x * y + z) (has_value (by simp) (by simp) (by simp) (by simp))
        (has_value (by simp) (by simp) (by simp) (by simp)) (has_value (by simp) (by simp) (by simp) (by simp))

omit w in
/-- The same of the smaller and of the larger one of two numbers. -/
theorem fmin_gives (z_1 z_2 : fN N) : NansOrNumber P [z_1, z_2] (Spec.fmin_ P N z_1 z_2) ∧ NansOrNumber P [z_1, z_2] (Spec.fmax_ P N z_1 z_2) := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2
  · exact ⟨.inl (Nans.fmin_nan h), .inl (Nans.fmax_nan h)⟩
  have one_of (R : Rat → Rat → Prop) [∀ a b, Decidable (R a b)] (total : ∀ a b, ¬R a b → R b a) (a b : fN N) (na : ¬Nans.IsNan a) (nb : ¬Nans.IsNan b)
      (ha : ∃ q, Spec.fval_ N a = some q) (hb : ∃ q, Spec.fval_ N b = some q) : NansOrNumber P [z_1, z_2]
        (if ∃ n ∈ Spec.fval_ N a, ∃ n_1 ∈ Spec.fval_ N b, R n n_1 then some [a]
          else (Spec.fval_ N b).bind fun n => (Spec.fval_ N a).bind fun n_1 => if R n n_1 then some [b] else none) := by
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    simp only [hp, hq, Option.mem_some_iff, exists_eq_left', Option.bind_some]
    split
    · exact .inr ⟨_, rfl, na⟩
    · next h => rw [ite_eq_left (total _ _ h)]; exact .inr ⟨_, rfl, nb⟩
  constructor
  all_goals
    rcases z_1 with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
  all_goals
    rcases z_2 with (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) | (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) <;> first | (exfalso; exact h (.inr trivial); done) | skip
  all_goals first
    | exact .inr ⟨_, rfl, id⟩
    | exact one_of (· ≤ ·) (fun a b h => by grind) _ _ id id (has_value (by simp) (by simp) (by simp) (by simp)) (has_value (by simp) (by simp) (by simp) (by simp))
    | exact one_of (· ≥ ·) (fun a b h => by grind) _ _ id id (has_value (by simp) (by simp) (by simp) (by simp)) (has_value (by simp) (by simp) (by simp) (by simp))

/-- The same of the square root and of the four that make a number whole. -/
theorem whole_gives (z : fN N) : NansOrNumber P [z] (Spec.fsqrt_ P N z) ∧ NansOrNumber P [z] (Spec.fceil_ P N z) ∧ NansOrNumber P [z] (Spec.ffloor_ P N z) ∧
    NansOrNumber P [z] (Spec.ftrunc_ P N z) ∧ NansOrNumber P [z] (Spec.fnearest_ P N z) := by
  by_cases h : Nans.IsNan z
  · exact ⟨.inl (Nans.fsqrt_nan h), .inl (Nans.fceil_nan h), .inl (Nans.ffloor_nan h), .inl (Nans.ftrunc_nan h), .inl (Nans.fnearest_nan h)⟩
  have numbers := nans_of_numbers (P := P) (zs := [z]) (by simpa using h)
  -- A number below or above 0 that becomes a zero in a range, and is rounded otherwise.
  have in_range {p : FNMag N} (hp : ∃ q, Spec.fmag_ N p = some q) (R : Rat → Prop) [DecidablePred R] (f : FNMag.SUBNORM_ok N 0 → fN N) (hf : ∀ ok, ¬Nans.IsNan (f ok))
      (g : Rat → Rat) : NansOrNumber P [z] (if ∃ n ∈ Spec.fmag_ N p, R n then (if h : FNMag.SUBNORM_ok N 0 then some [f h] else none)
        else (Spec.fmag_ N p).bind fun n => (Spec.float_ N (g n)).bind fun f => some [f]) := by
    obtain ⟨q, hq⟩ := hp
    simp only [hq, Option.mem_some_iff, exists_eq_left', Option.bind_some]
    split
    · exact of_zero w _ _ hf
    · exact rounded w _ _
  have always {p : FNMag N} (hp : ∃ q, Spec.fmag_ N p = some q) (g : Rat → Rat) :
      NansOrNumber P [z] ((Spec.fmag_ N p).bind fun n => (Spec.float_ N (g n)).bind fun f => some [f]) := by
    obtain ⟨q, hq⟩ := hp; rw [hq]; exact rounded w _ _
  have root {p : FNMag N} (hp : ∃ q, Spec.fmag_ N p = some q) (nonzero : ∀ ok, p ≠ .SUBNORM 0 ok) :
      NansOrNumber P [z] ((Spec.fmag_ N p).bind fun n => (Spec.fsqrt_float_ N n).bind fun f => some [f]) := by
    obtain ⟨q, hq⟩ := hp
    obtain ⟨x, _, e, _⟩ := root_near w (numbers_are_positive hq nonzero)
    rw [hq, Option.bind_some, e]; exact rounded w _ _
  rcases z with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; exact h trivial; done) | skip
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact .inr ⟨_, rfl, id⟩
    | exact .inl numbers
    | exact root (norm_value a) (by simp)
    | exact root (subnorm_value a) (by simp)
    | exact always (norm_value a) _
    | exact always (subnorm_value a) _
    | exact in_range (norm_value a) _ _ (fun _ => id) _
    | exact in_range (subnorm_value a) _ _ (fun _ => id) _

/-- spec 016 FR1: "All operators use non-stop mode": whatever the operands are, an operation has a result, at least one. "There is no
observable difference between quiet and signalling NaNs": of the NaNs among its operands `$nans_` only asks whether they are canonical
(`Wasm.Symmetric.nans_congr`). -/
theorem there_is_a_result {zs : List (fN N)} {out : Option (List (fN N))} (h : NansOrNumber P zs out) : ∃ all, out = some all ∧ all ≠ [] := by
  rcases h with rfl | ⟨z, rfl, _⟩
  · by_cases h : P.ND = true
    · obtain ⟨out, e, all⟩ := Nans.mem_nans w h zs
      exact ⟨out, e, List.ne_nil_of_mem ((all _).mpr ⟨_, Nans.canon_ok w, .inl rfl, .inl rfl⟩)⟩
    · exact ⟨_, Nans.nans_deterministic w h zs, by simp⟩
  · exact ⟨_, rfl, by simp⟩

/-- spec 016 FR1, FR3: "Following the recommendation that operators propagate NaN payloads from their operands is permitted but not
required": the payload of each NaN among the operands, with its highest bit set, is one that the result can have, with either sign; and the
canonical one always is. -/
theorem payloads_may_be_kept (h : P.ND = true) (zs : List (fN N)) : ∃ out, Spec.nans_ P N zs = some out ∧
    (∀ n ok, .POS (.NAN n ok) ∈ zs ∨ .NEG (.NAN n ok) ∈ zs → ∃ ok', .POS (.NAN (n ||| 2 ^ (M - 1)) ok') ∈ out ∧ .NEG (.NAN (n ||| 2 ^ (M - 1)) ok') ∈ out) ∧
    ∃ ok, .POS (.NAN (2 ^ (M - 1)) ok) ∈ out := by
  obtain ⟨out, e, all⟩ := Nans.mem_nans w h zs
  refine ⟨out, e, fun n ok operand => ?_, Nans.canon_ok w, (all _).mpr ⟨_, _, .inl rfl, .inl rfl⟩⟩
  have small : n ||| 2 ^ (M - 1) < 2 ^ M := Nat.or_lt_two_pow (w.nan.mp ok).2 (Nat.pow_lt_pow_right (by decide) (by have := w.digits_pos; omega))
  have high : 2 ^ (M - 1) ≤ n ||| 2 ^ (M - 1) := Nat.right_le_or
  have ok' : FNMag.NAN_ok N (n ||| 2 ^ (M - 1)) := w.nan.mpr ⟨by have := Nat.two_pow_pos (M - 1); omega, small⟩
  have either : n ||| 2 ^ (M - 1) = 2 ^ (M - 1) ∨ 2 ^ (M - 1) ≤ n ||| 2 ^ (M - 1) ∧ ∃ z ∈ zs, ¬Nans.Canonical z := by
    by_cases c : n = 2 ^ (M - 1)
    · exact .inl (by rw [c, Nat.or_self])
    · have other : ∀ m, Spec.canon_ N = some m → m ≠ n := fun m hm e => c (by rw [Nans.canon_eq w] at hm; exact (e ▸ (Option.some.inj hm).symm : n = _))
      rcases operand with z | z
      · exact .inr ⟨high, _, z, fun x => other n x rfl⟩
      · exact .inr ⟨high, _, z, fun x => other n x rfl⟩
  exact ⟨ok', (all _).mpr ⟨_, ok', .inl rfl, either⟩, (all _).mpr ⟨_, ok', .inr rfl, either⟩⟩

end

/-- spec 016 FR1: `pmin` and `pmax` of a NaN are their first operand as it is, with its sign and its payload (`wasm-nans-of-pmin`). -/
theorem pmin_of_a_nan {z_1 z_2 : fN N} (h : Nans.IsNan z_1 ∨ Nans.IsNan z_2) : Spec.fpmin_ N z_1 z_2 = some [z_1] ∧ Spec.fpmax_ N z_1 z_2 = some [z_1] := by
  have no {a b : fN N} (h : Nans.IsNan a ∨ Nans.IsNan b) : ¬∃ u32 ∈ Spec.flt_ N a b, u32.toNat = 1 := by
    have e : Spec.flt_ N a b = some 0 := by
      rcases a with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> rcases b with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;>
        first | rfl | (exfalso; exact h.elim id id)
    rintro ⟨u, hu, one⟩
    rw [e] at hu; cases hu; exact absurd one (by decide)
  exact ⟨ite_eq_right (no h.symm), ite_eq_right (no h)⟩

/-! ## Every operation rounds once -/

/-- z is r, rounded: the number of `Ieee`, and one of the two zeroes where r is 0. -/
def Rounded (N : Nat) (r : Rat) (z : fN N) : Prop := (r = 0 → value N z 0) ∧ (r ≠ 0 → Ieee N r z)

theorem negated (z : fN N) : Spec.fneg_ N z = [Spec.fminus_ N z] := by
  rcases z with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> rfl

section
variable {M E B : Nat} (w : Width N M E B)
include w

theorem rounded_is {q : Rat} {z : fN N} (h : Ieee N q z) : Rounded N q z := by
  refine ⟨fun e => ?_, fun _ => h⟩
  have l := limit_pos w
  cases h with
  | zero _ => exact (zero_value _).1
  | exact n _ => exact absurd e n
  | above h => grind
  | below h => grind
  | closest n => exact absurd e n

theorem result (q : Rat) : ∃ z, ((Spec.float_ N q).bind fun f => some [f]) = some [z] ∧ Rounded N q z := by
  obtain ⟨z, h⟩ := float_defined w q
  exact ⟨z, by rw [h]; rfl, rounded_is w ((float_iff w).mp h)⟩

omit w in
theorem itself {z : fN N} {q r : Rat} (h : value N z q) (e : r = q) : ∃ s, some [z] = some [s] ∧ Rounded N r s :=
  ⟨z, rfl, fun e' => (e.symm.trans e') ▸ h, fun n => .exact n (e ▸ h)⟩

omit w in
theorem a_zero {ok : FNMag.SUBNORM_ok N 0} {r : Rat} (e : r = 0) :
    (∃ s, some [(.POS (.SUBNORM 0 ok) : fN N)] = some [s] ∧ Rounded N r s) ∧ ∃ s, some [(.NEG (.SUBNORM 0 ok) : fN N)] = some [s] ∧ Rounded N r s :=
  ⟨itself (zero_value ok).1 e, itself (zero_value ok).2 e⟩

omit w in
theorem is_zero {ok : FNMag.SUBNORM_ok N 0} {q : Rat} : (value N (.POS (.SUBNORM 0 ok)) q → q = 0) ∧ (value N (.NEG (.SUBNORM 0 ok)) q → q = 0) :=
  ⟨fun h => Option.some.inj (h.symm.trans (zero_value ok).1), fun h => Option.some.inj (h.symm.trans (zero_value ok).2)⟩

omit w in
theorem opposite {p : FNMag N} {x y : Rat} (h_1 : value N (.POS p) x) (h_2 : value N (.NEG p) y) : x + y = 0 ∧ y + x = 0 := by
  have := Option.some.inj (h_1.symm.trans (value_neg.mp h_2)); constructor <;> grind

/-- spec 016 FR1, FR10: "All operators use round-to-nearest ties-to-even": of two numbers with values, a sum is what their exact sum is
rounded to. -/
theorem fadd_rounds {z_1 z_2 : fN N} {x y : Rat} (h_1 : value N z_1 x) (h_2 : value N z_2 y) : ∃ z, Spec.fadd_ P N z_1 z_2 = some [z] ∧ Rounded N (x + y) z := by
  have sum : ∃ z, ((Spec.fval_ N z_1).bind fun a => (Spec.fval_ N z_2).bind fun b => (Spec.float_ N (a + b)).bind fun f => some [f]) = some [z] ∧
      Rounded N (x + y) z := by
    rw [h_1, h_2]; exact result w _
  rcases z_1 with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; cases h_1; done) | skip
  all_goals
    rcases z_2 with (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) | (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) <;> first | (exfalso; cases h_2; done) | skip
  all_goals first
    | exact sum
    | exact (a_zero (by rw [is_zero.1 h_1, is_zero.1 h_2]; rfl)).1
    | exact (a_zero (by rw [is_zero.1 h_1, is_zero.2 h_2]; rfl)).1
    | exact (a_zero (by rw [is_zero.2 h_1, is_zero.1 h_2]; rfl)).1
    | exact (a_zero (by rw [is_zero.2 h_1, is_zero.2 h_2]; rfl)).2
    | exact itself h_1 (by rw [is_zero.1 h_2]; exact Rat.add_zero _)
    | exact itself h_1 (by rw [is_zero.2 h_2]; exact Rat.add_zero _)
    | exact itself h_2 (by rw [is_zero.1 h_1]; exact Rat.zero_add _)
    | exact itself h_2 (by rw [is_zero.2 h_1]; exact Rat.zero_add _)
    | (simp only [Spec.fadd_]
       split
       · next e =>
         rw [dite_eq_left (w.subnorm.mpr (Nat.two_pow_pos M))]
         cases e
         first
         | exact (a_zero (opposite h_1 h_2).1).1
         | exact (a_zero (opposite h_2 h_1).2).1
       · exact sum)

/-- spec 016 FR1, FR10: the same of a difference. -/
theorem fsub_rounds {z_1 z_2 : fN N} {x y : Rat} (h_1 : value N z_1 x) (h_2 : value N z_2 y) : ∃ z, Spec.fsub_ P N z_1 z_2 = some [z] ∧ Rounded N (x - y) z := by
  obtain ⟨z, m, e⟩ := difference_is_a_sum (P := P) z_1 z_2
  rw [negated] at m
  have v : value N z (-y) := by
    cases m
    rw [value, Symmetric.value_minus, h_2]; rfl
  rw [e, Rat.sub_eq_add_neg]; exact fadd_rounds w h_1 v

/-- spec 016 FR1, FR10: the same of a product. -/
theorem fmul_rounds {z_1 z_2 : fN N} {x y : Rat} (h_1 : value N z_1 x) (h_2 : value N z_2 y) : ∃ z, Spec.fmul_ P N z_1 z_2 = some [z] ∧ Rounded N (x * y) z := by
  have product : ∃ z, ((Spec.fval_ N z_1).bind fun a => (Spec.fval_ N z_2).bind fun b => (Spec.float_ N (a * b)).bind fun f => some [f]) = some [z] ∧
      Rounded N (x * y) z := by
    rw [h_1, h_2]; exact result w _
  rcases z_1 with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; cases h_1; done) | skip
  all_goals
    rcases z_2 with (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) | (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) <;> first | (exfalso; cases h_2; done) | skip
  all_goals first
    | exact product
    | exact (a_zero (by rw [is_zero.1 h_1]; exact Rat.zero_mul _)).1
    | exact (a_zero (by rw [is_zero.1 h_1]; exact Rat.zero_mul _)).2
    | exact (a_zero (by rw [is_zero.2 h_1]; exact Rat.zero_mul _)).1
    | exact (a_zero (by rw [is_zero.2 h_1]; exact Rat.zero_mul _)).2
    | exact (a_zero (by rw [is_zero.1 h_2]; exact Rat.mul_zero _)).1
    | exact (a_zero (by rw [is_zero.1 h_2]; exact Rat.mul_zero _)).2
    | exact (a_zero (by rw [is_zero.2 h_2]; exact Rat.mul_zero _)).1
    | exact (a_zero (by rw [is_zero.2 h_2]; exact Rat.mul_zero _)).2

/-- spec 016 FR1, FR10: the same of a quotient. For a square root it is `Wasm.Numbers.sqrt_iff`. -/
theorem fdiv_rounds {z_1 z_2 : fN N} {x y : Rat} (h_1 : value N z_1 x) (h_2 : value N z_2 y) (nonzero : y ≠ 0) :
    ∃ z, Spec.fdiv_ P N z_1 z_2 = some [z] ∧ Rounded N (x / y) z := by
  have quotient : ∃ z, ((Spec.fval_ N z_1).bind fun a => (Spec.fval_ N z_2).bind fun b => if b ≠ 0 then (Spec.float_ N (a / b)).bind fun f => some [f] else none) =
      some [z] ∧ Rounded N (x / y) z := by
    rw [h_1, h_2, Option.bind_some, Option.bind_some, ite_eq_left nonzero]; exact result w _
  rcases z_1 with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; cases h_1; done) | skip
  all_goals
    rcases z_2 with (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) | (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) <;> first
      | (exfalso; cases h_2; done) | (exfalso; exact nonzero (is_zero.1 h_2); done) | (exfalso; exact nonzero (is_zero.2 h_2); done) | skip
  all_goals first
    | exact quotient
    | (have zero : x / y = 0 := by rw [is_zero.1 h_1, Rat.div_def, Rat.zero_mul]
       first | exact (a_zero zero).1 | exact (a_zero zero).2)
    | (have zero : x / y = 0 := by rw [is_zero.2 h_1, Rat.div_def, Rat.zero_mul]
       first | exact (a_zero zero).1 | exact (a_zero zero).2)

/-- spec 016 FR1, FR10: "It computes (z_1 · z_2) + z_3 as if with unbounded range and precision, rounding only once for the final result."
-/
theorem fma_rounds {z_1 z_2 z_3 : fN N} {x y t : Rat} (h_1 : value N z_1 x) (h_2 : value N z_2 y) (h_3 : value N z_3 t) :
    ∃ z, Spec.fma_ P N z_1 z_2 z_3 = some [z] ∧ Rounded N (x * y + t) z := by
  have both : ∃ z, ((Spec.fval_ N z_1).bind fun a => (Spec.fval_ N z_2).bind fun b => (Spec.fval_ N z_3).bind fun c =>
      (Spec.float_ N (a * b + c)).bind fun f => some [f]) = some [z] ∧ Rounded N (x * y + t) z := by rw [h_1, h_2, h_3]; exact result w _
  -- Where the product and what is added are zeroes, so is the sum.
  have zeroes (h : (x = 0 ∨ y = 0) ∧ t = 0) : x * y + t = 0 := by rcases h with ⟨rfl | rfl, rfl⟩ <;> simp [Rat.add_zero]
  have zero {ok : FNMag.SUBNORM_ok N 0} {q : Rat} (h : value N (.POS (.SUBNORM 0 ok)) q ∨ value N (.NEG (.SUBNORM 0 ok)) q) : q = 0 := h.elim is_zero.1 is_zero.2
  rcases z_1 with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; cases h_1; done) | skip
  all_goals
    rcases z_2 with (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) | (⟨_, _, b⟩ | ⟨_ | _, b⟩ | _ | _) <;> first | (exfalso; cases h_2; done) | skip
  all_goals
    rcases z_3 with (⟨_, _, c⟩ | ⟨_ | _, c⟩ | _ | _) | (⟨_, _, c⟩ | ⟨_ | _, c⟩ | _ | _) <;> first | (exfalso; cases h_3; done) | skip
  all_goals first
    | exact both
    | exact (a_zero (zeroes ⟨.inl (zero (.inl h_1)), zero (.inl h_3)⟩)).1
    | exact (a_zero (zeroes ⟨.inl (zero (.inl h_1)), zero (.inr h_3)⟩)).1
    | exact (a_zero (zeroes ⟨.inl (zero (.inl h_1)), zero (.inr h_3)⟩)).2
    | exact (a_zero (zeroes ⟨.inl (zero (.inr h_1)), zero (.inl h_3)⟩)).1
    | exact (a_zero (zeroes ⟨.inl (zero (.inr h_1)), zero (.inr h_3)⟩)).1
    | exact (a_zero (zeroes ⟨.inl (zero (.inr h_1)), zero (.inr h_3)⟩)).2
    | exact (a_zero (zeroes ⟨.inr (zero (.inl h_2)), zero (.inr h_3)⟩)).2
    | exact (a_zero (zeroes ⟨.inr (zero (.inr h_2)), zero (.inr h_3)⟩)).2

end

/-! ## Results that need no rounding -/

section
variable {M E B : Nat} (w : Width N M E B)
include w

/-- A number with as many digits as the width has, at any place that it has, is a floating-point number. -/
theorem exact_multiple {k : Nat} (small : k < 2 ^ (M + 1)) : ∀ (n : Nat) {x : Int}, x = 1 - (B : Int) + n → x ≤ B →
    Exact N ((k : Rat) * 2 ^ (x - (M : Int))) := by
  intro n
  induction n generalizing k with
  | zero => intro x e high; exact exact_of_digits w ⟨small, by omega, high, by omega⟩
  | succ n ih =>
    intro x e high
    by_cases a : 2 ^ M ≤ k
    · exact exact_of_digits w ⟨small, by omega, high, fun _ => a⟩
    · have two : (k : Rat) * 2 ^ (x - (M : Int)) = ((2 * k : Nat) : Rat) * 2 ^ ((x - 1) - (M : Int)) := by
        rw [show x - (M : Int) = ((x - 1) - (M : Int)) + 1 by omega, two_pow_succ, Rat.natCast_mul]; grind
      rw [two]
      exact ih (by rw [Nat.pow_succ]; omega) (by omega) (by omega)

/-- The digits of a width are fewer than its exponents. -/
theorem more_exponents : (M : Int) + 1 ≤ B := by
  rcases width_cases w with rfl | rfl
  · have d := Option.some.inj (w.digits.symm.trans width_32.digits); have b := Option.some.inj (w.bias.symm.trans width_32.bias); omega
  · have d := Option.some.inj (w.digits.symm.trans width_64.digits); have b := Option.some.inj (w.bias.symm.trans width_64.bias); omega

theorem small_whole_is_exact {i : Int} (h : i.natAbs ≤ 2 ^ M) : Exact N (i : Rat) := by
  have m := more_exponents w
  have nat {n : Nat} (h : n ≤ 2 ^ M) : Exact N (n : Rat) := by
    have := exact_multiple w (k := n) (by rw [Nat.pow_succ]; have := Nat.two_pow_pos M; omega) (M + B - 1) (x := M) (by omega) (by omega)
    rwa [show (M : Int) - (M : Int) = 0 by omega, Rat.zpow_zero, Rat.mul_one] at this
  rcases Int.natAbs_eq i with e | e
  · rw [e, Rat.intCast_natCast]; exact nat h
  · rw [e, Rat.intCast_neg, Rat.intCast_natCast]; exact exact_minus.mpr (nat h)

/-- spec 016 FR1: "Return the smallest integral value that is not smaller than z": the whole numbers next to a floating-point number are
ones themselves, so rounding them changes nothing. A number is whole, or has fewer digits before the point than the width has. -/
theorem whole_is_exact {q : Rat} (h : Exact N q) {i : Int} (low : (i : Rat) - 1 < q) (high : q < (i : Rat) + 1) : Exact N (i : Rat) := by
  have pos {q : Rat} (h : Exact N q) (q0 : 0 ≤ q) {i : Int} (low : (i : Rat) - 1 < q) (high : q < (i : Rat) + 1) : Exact N (i : Rat) := by
    obtain ⟨z, v⟩ := h
    obtain ⟨p, v⟩ : ∃ p, value N (.POS p) q := by
      cases z with
      | POS p => exact ⟨p, v⟩
      | NEG p =>
        have := value_nonneg w (value_neg.mp v)
        have e : q = 0 := by grind
        exact ⟨_, e ▸ value_zero w⟩
    obtain ⟨k, x, hp, e⟩ := (value_pos w).mp v
    have d := Digits.of_parts w hp
    by_cases big : (M : Int) ≤ x
    · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x - (M : Int))
      have whole : q = ((k * 2 ^ s : Nat) : Int) := by rw [e, hs, two_pow_nat, Rat.intCast_natCast, Rat.natCast_mul]
      have : i = ((k * 2 ^ s : Nat) : Int) := by
        rw [whole] at low high
        have a : ((i - 1 : Int) : Rat) < (((k * 2 ^ s : Nat) : Int) : Rat) := by rw [Rat.intCast_sub]; exact low
        have b : (((k * 2 ^ s : Nat) : Int) : Rat) < ((i + 1 : Int) : Rat) := by rw [Rat.intCast_add]; exact high
        have := Rat.intCast_lt_intCast.mp a; have := Rat.intCast_lt_intCast.mp b; omega
      rw [this, ← whole]; exact ⟨_, v⟩
    · have : q < ((2 ^ M : Nat) : Rat) := by
        have := below_next d.small x
        have := two_pow_mono (by omega : x + 1 ≤ (M : Int))
        rw [two_pow_nat] at this
        rw [e]; grind
      refine small_whole_is_exact w ?_
      have a : ((-1 : Int) : Rat) < (i : Rat) := by have : ((-1 : Int) : Rat) = -1 := by rfl
                                                    grind
      have b : ((i - 1 : Int) : Rat) < (((2 ^ M : Nat) : Int) : Rat) := by rw [Rat.intCast_sub, Rat.intCast_natCast]; grind
      have := Rat.intCast_lt_intCast.mp a; have := Rat.intCast_lt_intCast.mp b; omega
  by_cases q0 : 0 ≤ q
  · exact pos h q0 low high
  · have := pos (exact_minus.mpr h) (by grind) (i := -i) (by rw [Rat.intCast_neg]; grind) (by rw [Rat.intCast_neg]; grind)
    rw [Rat.intCast_neg] at this
    exact exact_minus.mp this

/-- What each of the four does with a number that is not 0: it gives a zero in a range, and rounds a whole number next to the number
otherwise. -/
theorem whole_result {p : FNMag N} {m q : Rat} (hm : Spec.fmag_ N p = some m) (sign : q = m ∨ q = -m) {g : Rat → Rat} {i : Int} (hg : g m = (i : Rat))
    (low : (i : Rat) - 1 < q) (high : q < (i : Rat) + 1) :
    (i ≠ 0 → ∃ s, ((Spec.fmag_ N p).bind fun n => (Spec.float_ N (g n)).bind fun f => some [f]) = some [s] ∧ value N s (i : Rat)) ∧
      ∀ (R : Rat → Prop) [DecidablePred R] (f : FNMag.SUBNORM_ok N 0 → fN N), (∀ ok, value N (f ok) 0) → (R m ↔ i = 0) →
        ∃ s, (if ∃ n ∈ Spec.fmag_ N p, R n then (if h : FNMag.SUBNORM_ok N 0 then some [f h] else none)
          else (Spec.fmag_ N p).bind fun n => (Spec.float_ N (g n)).bind fun f => some [f]) = some [s] ∧ value N s (i : Rat) := by
  have general (nonzero : i ≠ 0) : ∃ s, ((Spec.fmag_ N p).bind fun n => (Spec.float_ N (g n)).bind fun f => some [f]) = some [s] ∧ value N s (i : Rat) := by
    have ex : Exact N q := by
      rcases sign with rfl | rfl
      · exact ⟨.POS p, hm⟩
      · exact exact_minus.mpr ⟨.POS p, hm⟩
    obtain ⟨s, v⟩ := whole_is_exact w ex low high
    have : (i : Rat) ≠ 0 := by exact_mod_cast nonzero
    exact ⟨s, by rw [hm, Option.bind_some, hg, rounds_to_itself v this]; rfl, v⟩
  refine ⟨general, fun R _ f zero range => ?_⟩
  simp only [hm, Option.mem_some_iff, exists_eq_left']
  split
  · next r =>
    have zero_ok : FNMag.SUBNORM_ok N 0 := w.subnorm.mpr (Nat.two_pow_pos M)
    exact ⟨f zero_ok, by rw [dite_eq_left zero_ok], by rw [range.mp r]; exact zero zero_ok⟩
  · next r => rw [← hm]; exact general fun e => r (range.mpr e)

omit w in
/-- Where the whole numbers next to a positive number, and to that number with a minus sign, are 0: these are the ranges in the document's
clauses. -/
theorem where_it_is_zero {m : Rat} (m0 : 0 < m) : Spec.ceilz m ≠ 0 ∧ Spec.floorz (-m) ≠ 0 ∧ (0 < m ∧ m < 1 ↔ Spec.floorz m = 0) ∧
    (-1 < -m ∧ -m < 0 ↔ Spec.ceilz (-m) = 0) ∧ (0 < m ∧ m ≤ 1 / 2 ↔ Spec.nearz m = 0) := by
  have zero : ((0 : Int) : Rat) = 0 := rfl
  refine ⟨fun e => ?_, fun e => ?_, ?_, ?_, ?_⟩
  · have := (ceilz_iff.mp e).1; grind
  · have := (Spec.floorz_iff.mp e).1; grind
  · rw [Spec.floorz_iff, zero]; constructor <;> grind
  · rw [ceilz_iff, zero]; constructor <;> grind
  · rw [nearz_iff, zero]
    have half : (0 : Rat) < 1 / 2 := by decide +kernel
    generalize (1 : Rat) / 2 = t at half ⊢
    constructor
    · rintro ⟨_, h⟩
      rcases Rat.le_iff_lt_or_eq.mp h with h | h
      · left; constructor <;> grind
      · right; exact ⟨.inl (by grind), by decide⟩
    · rintro (h | ⟨h | h, _⟩) <;> grind

omit w in
theorem nearz_neg (m : Rat) : Spec.nearz (-m) = -Spec.nearz m := by
  refine nearz_iff.mpr ?_
  rw [Rat.intCast_neg]
  rcases (nearz_iff (q := m)).mp rfl with ⟨a, b⟩ | ⟨a, e⟩
  · left; constructor <;> grind
  · right
    refine ⟨?_, by omega⟩
    rcases a with a | a
    · right; grind
    · left; grind

/-- spec 016 FR1, FR10: "Else return the smallest integral value that is not smaller than z", "the largest integral value that is not larger
than z", "the integral value with the same sign as z and the largest magnitude that is not larger than the magnitude of z" and "the integral
value that is nearest to z; if two values are equally near, return the even one": each result has exactly that value, although the formulas
round it. -/
theorem results_are_whole {z : fN N} {q : Rat} (h : value N z q) :
    (∃ s, Spec.fceil_ P N z = some [s] ∧ value N s (Spec.ceilz q : Rat)) ∧ (∃ s, Spec.ffloor_ P N z = some [s] ∧ value N s (Spec.floorz q : Rat)) ∧
      (∃ s, Spec.ftrunc_ P N z = some [s] ∧ value N s (Spec.truncz q : Rat)) ∧ ∃ s, Spec.fnearest_ P N z = some [s] ∧ value N s (Spec.nearz q : Rat) := by
  have zeroes {ok : FNMag.SUBNORM_ok N 0} : value N (.POS (.SUBNORM 0 ok)) ((0 : Int) : Rat) ∧ value N (.NEG (.SUBNORM 0 ok)) ((0 : Int) : Rat) := zero_value ok
  have none : Spec.ceilz 0 = 0 ∧ Spec.floorz 0 = 0 ∧ Spec.truncz 0 = 0 ∧ Spec.nearz 0 = 0 := by decide +kernel
  have up (q : Rat) := (ceilz_iff (q := q)).mp rfl
  have down (q : Rat) := (Spec.floorz_iff (q := q)).mp rfl
  have near (q : Rat) : (Spec.nearz q : Rat) - 1 < q ∧ q < (Spec.nearz q : Rat) + 1 := by
    have n := (nearz_iff (q := q)).mp rfl
    have half : (0 : Rat) < 1 / 2 ∧ (1 : Rat) / 2 < 1 := by decide +kernel
    generalize (1 : Rat) / 2 = t at half n
    rcases n with n | ⟨n | n, _⟩ <;> constructor <;> grind
  have mag {p : FNMag N} {q : Rat} (h : value N (.POS p) q) : Spec.fmag_ N p = some q := h
  have minus {i : Int} : (-(i : Rat)) = ((-i : Int) : Rat) := (Rat.intCast_neg i).symm
  rcases z with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exfalso; cases h; done) | skip
  case POS.SUBNORM.zero =>
    rw [is_zero.1 h, none.1, none.2.1, none.2.2.1, none.2.2.2]
    exact ⟨⟨_, rfl, zeroes.1⟩, ⟨_, rfl, zeroes.1⟩, ⟨_, rfl, zeroes.1⟩, _, rfl, zeroes.1⟩
  case NEG.SUBNORM.zero =>
    rw [is_zero.2 h, none.1, none.2.1, none.2.2.1, none.2.2.2]
    exact ⟨⟨_, rfl, zeroes.2⟩, ⟨_, rfl, zeroes.2⟩, ⟨_, rfl, zeroes.2⟩, _, rfl, zeroes.2⟩
  case POS.NORM | POS.SUBNORM.succ =>
    have h := mag h
    have m0 := numbers_are_positive h (by simp)
    obtain ⟨n1, _, r1, _, r2⟩ := where_it_is_zero m0
    rw [show Spec.truncz q = Spec.floorz q from ite_eq_left (Rat.le_of_lt m0)]
    exact ⟨(whole_result w h (.inl rfl) (g := fun n => (Spec.ceilz n : Rat)) rfl (by have := up q; grind) (by have := up q; grind)).1 n1,
      (whole_result w h (.inl rfl) (g := fun n => (Spec.floorz n : Rat)) rfl (by have := down q; grind) (by have := down q; grind)).2 _ _ (fun ok => (zero_value ok).1) r1,
      (whole_result w h (.inl rfl) (g := fun n => (Spec.floorz n : Rat)) rfl (by have := down q; grind) (by have := down q; grind)).2 _ _ (fun ok => (zero_value ok).1) r1,
      (whole_result w h (.inl rfl) (g := fun n => (Spec.nearz n : Rat)) rfl (near q).1 (near q).2).2 _ _ (fun ok => (zero_value ok).1) r2⟩
  case NEG.NORM | NEG.SUBNORM.succ =>
    obtain ⟨m, rfl⟩ : ∃ m, q = -m := ⟨-q, (Rat.neg_neg q).symm⟩
    have h := value_neg.mp h
    rw [Rat.neg_neg] at h
    have h := mag h
    have m0 := numbers_are_positive h (by simp)
    obtain ⟨_, n1, r1, r2, r3⟩ := where_it_is_zero m0
    have cut : Spec.truncz (-m) = -Spec.floorz m := by rw [truncz_neg, show Spec.truncz m = Spec.floorz m from ite_eq_left (Rat.le_of_lt m0)]
    have a := down m
    have b := near m
    rw [cut, nearz_neg]
    exact ⟨(whole_result w h (.inr rfl) (g := fun n => (Spec.ceilz (-n) : Rat)) rfl (by have := up (-m); grind) (by have := up (-m); grind)).2 _ _ (fun ok => (zero_value ok).2) r2,
      (whole_result w h (.inr rfl) (g := fun n => (Spec.floorz (-n) : Rat)) rfl (by have := down (-m); grind) (by have := down (-m); grind)).1 n1,
      (whole_result w h (.inr rfl) (g := fun n => -(Spec.floorz n : Rat)) minus (by rw [← minus]; grind) (by rw [← minus]; grind)).2 _ _ (fun ok => (zero_value ok).2) (by grind),
      (whole_result w h (.inr rfl) (g := fun n => -(Spec.nearz n : Rat)) minus (by rw [← minus]; grind) (by rw [← minus]; grind)).2 _ _ (fun ok => (zero_value ok).2) (by grind)⟩

end
/-- A number of 32 bits is one of 64 bits. -/
theorem wider_is_exact {q : Rat} (h : Exact 32 q) : Exact 64 q := by
  have pos {p : FNMag 32} {q : Rat} (h : value 32 (.POS p) q) : Exact 64 q := by
    obtain ⟨k, x, hp, e⟩ := (value_pos width_32).mp h
    have d := Digits.of_parts width_32 hp
    by_cases zero : k = 0
    · subst zero; exact ⟨_, by rw [e]; simpa using value_zero width_64⟩
    -- As many digits as there are, moved up until the highest one is in its place.
    have l := Nat.log2_self_le zero
    have l' := @Nat.lt_log2_self k
    have small : k.log2 < 24 := (Nat.log2_lt zero).mpr d.small
    have low := d.low
    have high := d.high
    have whole : (k * 2 ^ (52 - k.log2)) < 2 ^ 53 ∧ 2 ^ 52 ≤ k * 2 ^ (52 - k.log2) := by
      constructor
      · calc k * 2 ^ (52 - k.log2) < 2 ^ (k.log2 + 1) * 2 ^ (52 - k.log2) := Nat.mul_lt_mul_of_pos_right l' (Nat.two_pow_pos _)
          _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
      · calc 2 ^ 52 = 2 ^ k.log2 * 2 ^ (52 - k.log2) := by rw [← Nat.pow_add]; congr 1; omega
          _ ≤ _ := Nat.mul_le_mul_right _ l
    have same : q = ((k * 2 ^ (52 - k.log2) : Nat) : Rat) * 2 ^ ((x - 23 + (k.log2 : Int)) - (52 : Nat)) := by
      rw [e, Rat.natCast_mul, ← two_pow_nat, Rat.mul_assoc, ← two_pow_add]; congr 2; omega
    rw [same]
    exact exact_of_digits width_64 ⟨whole.1, by omega, by omega, fun _ => whole.2⟩
  obtain ⟨z, h⟩ := h
  cases z with
  | POS p => exact pos h
  | NEG p => exact exact_minus.mp (pos (value_neg.mp h))

/-- spec 016 FR1, FR10: "Else, return z": what is no NaN is the same number with 64 bits, a zero and an infinity with their sign too. -/
theorem promote_keeps_the_value {z : fN 32} (h : ¬Nans.IsNan z) : ∃ s, Spec.promote__ P 32 64 z = some [s] ∧
    (∀ q, value 32 z q → value 64 s q) ∧ (z = .POS .INF → s = .POS .INF) ∧ (z = .NEG .INF → s = .NEG .INF) ∧
    (∀ ok, z = .POS (.SUBNORM 0 ok) → ∃ ok', s = .POS (.SUBNORM 0 ok')) ∧ ∀ ok, z = .NEG (.SUBNORM 0 ok) → ∃ ok', s = .NEG (.SUBNORM 0 ok') := by
  -- What becomes of the number without its sign.
  have mag {p : FNMag 32} (hp : ∃ q, Spec.fmag_ 32 p = some q) : ∃ p', Spec.fsamemag__ 32 64 p = some p' ∧ (∀ q, value 32 (.POS p) q → value 64 (.POS p') q) ∧
      ((∃ ok, p = .SUBNORM 0 ok) → ∃ ok', p' = .SUBNORM 0 ok') := by
    obtain ⟨q, hq⟩ := hp
    have same : Spec.fsamemag__ 32 64 p = Spec.ieee_ 64 q := by cases p <;> first | (simp only [Spec.fsamemag__, hq]; rfl) | cases hq
    have q0 : 0 ≤ q := value_nonneg width_32 (p := p) hq
    rcases Rat.le_iff_lt_or_eq.mp q0 with a | rfl
    · obtain ⟨s, v⟩ := wider_is_exact ⟨.POS p, hq⟩
      have r := rounds_to_itself v (by grind)
      obtain ⟨p', e, _⟩ := ieee_pos width_64 a
      have : s = .POS p' := by
        have r' : Spec.float_ 64 q = some (.POS p') := by unfold Spec.float_; rw [ite_eq_left q0, e]; rfl
        exact Option.some.inj (r.symm.trans r')
      refine ⟨p', by rw [same, e], fun q' h => ?_, fun ⟨ok, z⟩ => ?_⟩
      · rw [← Option.some.inj (hq.symm.trans h), ← this]; exact v
      · subst z; have := Option.some.inj (hq.symm.trans (zero_value ok).1); grind
    · have ok : FNMag.SUBNORM_ok 64 0 := width_64.subnorm.mpr (by decide)
      refine ⟨.SUBNORM 0 ok, by rw [same, Spec.ieee_, ite_eq_left rfl, dite_eq_left ok], fun q' h => ?_, fun _ => ⟨ok, rfl⟩⟩
      rw [← Option.some.inj (hq.symm.trans h)]; exact (zero_value ok).1
  have signs {p : FNMag 32} (hp : ∃ q, Spec.fmag_ 32 p = some q) (z : fN 32) (hz : z = .POS p ∨ z = .NEG p) : ∃ s, Spec.promote__ P 32 64 z = some [s] ∧
      (∀ q, value 32 z q → value 64 s q) ∧ (z = .POS .INF → s = .POS .INF) ∧ (z = .NEG .INF → s = .NEG .INF) ∧
      (∀ ok, z = .POS (.SUBNORM 0 ok) → ∃ ok', s = .POS (.SUBNORM 0 ok')) ∧ ∀ ok, z = .NEG (.SUBNORM 0 ok) → ∃ ok', s = .NEG (.SUBNORM 0 ok') := by
    obtain ⟨p', e, v, zero⟩ := mag hp
    obtain ⟨q, hq⟩ := hp
    have none : p ≠ .INF ∧ ∀ n ok, p ≠ .NAN n ok := ⟨by rintro rfl; exact (nomatch hq), by rintro n ok rfl; exact (nomatch hq)⟩
    rcases hz with rfl | rfl
    · refine ⟨.POS p', ?_, v, fun h => absurd (fN.POS.inj h) none.1, (fun h => nomatch h), fun ok h => ?_, (fun _ h => nomatch h)⟩
      · cases p <;> first | (simp only [Spec.promote__, Spec.fsame__, e]; rfl) | exact absurd rfl (none.2 _ _)
      · obtain ⟨ok', h⟩ := zero ⟨ok, fN.POS.inj h⟩; exact ⟨ok', by rw [h]⟩
    · refine ⟨.NEG p', ?_, fun q h => value_neg.mpr (v _ (value_neg.mp h)), (fun h => nomatch h), fun h => absurd (fN.NEG.inj h) none.1, (fun _ h => nomatch h), fun ok h => ?_⟩
      · cases p <;> first | (simp only [Spec.promote__, Spec.fsame__, e]; rfl) | exact absurd rfl (none.2 _ _)
      · obtain ⟨ok', h⟩ := zero ⟨ok, fN.NEG.inj h⟩; exact ⟨ok', by rw [h]⟩
  rcases z with (⟨_, _, a⟩ | ⟨_, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_, a⟩ | _ | _) <;> first | (exfalso; exact h trivial; done) | skip
  · exact signs (norm_value a) _ (.inl rfl)
  · exact signs (subnorm_value a) _ (.inl rfl)
  · exact ⟨.POS .INF, rfl, (fun _ h => nomatch h), fun _ => rfl, (fun h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  · exact signs (norm_value a) _ (.inr rfl)
  · exact signs (subnorm_value a) _ (.inr rfl)
  · exact ⟨.NEG .INF, rfl, (fun _ h => nomatch h), (fun h => nomatch h), fun _ => rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

end Wasm.Sentences
