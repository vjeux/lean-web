import Wasm.Undefined

/-!
# Functions that are the same in either order

The generator looks for examples that would find a mistake in a clause, such as two arguments in the wrong order (spec 016 FR1). Where the
order makes no difference there is nothing to find: these are the functions of `SYMMETRIC` and `FOR_EACH_LANE` in
`crates/wasm-gen/src/lean/hand.rs`, with a theorem for each, by its name.
-/

namespace Wasm.Symmetric

open Numbers

variable {N : Nat} {P : Choices}

/-! ## Sequences -/

theorem mapM_zip {α β : Type} {f : α → α → Option β} (h : ∀ a b, f a b = f b a) : ∀ xs ys : List α,
    ((List.zip xs ys).mapM fun (a, b) => f a b) = (List.zip ys xs).mapM fun (a, b) => f a b
  | [], ys => by cases ys <;> rfl
  | x :: xs, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.zip_cons_cons, List.mapM_cons, h x y]
    rw [mapM_zip h xs ys]

theorem map_zip {α β : Type} {f : α → α → β} (h : ∀ a b, f a b = f b a) : ∀ xs ys : List α,
    ((List.zip xs ys).map fun (a, b) => f a b) = (List.zip ys xs).map fun (a, b) => f a b
  | [], ys => by cases ys <;> rfl
  | x :: xs, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.zip_cons_cons, List.map_cons, h x y]
    rw [map_zip h xs ys]

/-- With a third sequence, as in a product of the first two and a sum. -/
theorem mapM_zip3 {α β : Type} {f : α → α → α → Option β} (h : ∀ a b c, f a b c = f b a c) : ∀ xs ys zs : List α,
    ((List.zip xs (List.zip ys zs)).mapM fun (a, b, c) => f a b c) = (List.zip ys (List.zip xs zs)).mapM fun (a, b, c) => f a b c
  | [], ys, zs => by cases ys <;> cases zs <;> rfl
  | x :: xs, [], zs => by cases zs <;> rfl
  | x :: xs, y :: ys, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
    simp only [List.zip_cons_cons, List.mapM_cons, h x y]
    rw [mapM_zip3 h xs ys zs]

/-- What is computed first does not matter. -/
theorem bind_swap {α β γ : Type} (a : Option α) (b : Option β) (f : α → β → Option γ) :
    (a.bind fun x => b.bind fun y => f x y) = b.bind fun y => a.bind fun x => f x y := by cases a <;> cases b <;> rfl

/-! ## Bits and integers -/

theorem bitand (a b : Bit) : Spec.bitand a b = Spec.bitand b a := by unfold Spec.bitand; simp only [and_comm]
theorem bitor (a b : Bit) : Spec.bitor a b = Spec.bitor b a := by unfold Spec.bitor; simp only [and_comm]
theorem bitxor (a b : Bit) : Spec.bitxor a b = Spec.bitxor b a := by unfold Spec.bitxor; simp only [eq_comm]

theorem iadd_ (i_1 i_2 : iN N) : Spec.iadd_ N i_1 i_2 = Spec.iadd_ N i_2 i_1 := by unfold Spec.iadd_; rw [Nat.add_comm]
theorem imul_ (i_1 i_2 : iN N) : Spec.imul_ N i_1 i_2 = Spec.imul_ N i_2 i_1 := by unfold Spec.imul_; rw [Nat.mul_comm]

theorem iand_ (i_1 i_2 : iN N) : Spec.iand_ N i_1 i_2 = Spec.iand_ N i_2 i_1 := by
  unfold Spec.iand_; rw [map_zip bitand]; simp only [eq_comm]
theorem ior_ (i_1 i_2 : iN N) : Spec.ior_ N i_1 i_2 = Spec.ior_ N i_2 i_1 := by
  unfold Spec.ior_; rw [map_zip bitor]; simp only [eq_comm]
theorem ixor_ (i_1 i_2 : iN N) : Spec.ixor_ N i_1 i_2 = Spec.ixor_ N i_2 i_1 := by
  unfold Spec.ixor_; rw [map_zip bitxor]; simp only [eq_comm]

theorem ieq_ (i_1 i_2 : iN N) : Spec.ieq_ N i_1 i_2 = Spec.ieq_ N i_2 i_1 := by unfold Spec.ieq_; simp only [eq_comm]
theorem ine_ (i_1 i_2 : iN N) : Spec.ine_ N i_1 i_2 = Spec.ine_ N i_2 i_1 := by unfold Spec.ine_; simp only [ne_comm]

/-- A number with a sign is only one number. -/
theorem signed_inj {i_1 i_2 : iN N} {n : Int} (h_1 : Spec.signed_ N i_1.toNat = some n) (h_2 : Spec.signed_ N i_2.toNat = some n) : i_1 = i_2 := by
  have lt_1 := i_1.isLt
  have lt_2 := i_2.isLt
  refine BitVec.eq_of_toNat_eq ?_
  unfold Spec.signed_ at h_1 h_2
  have half (h : 1 ≤ N) : 2 ^ N = 2 ^ (N - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  split at h_1
  · split at h_2
    · simp only [Option.some.injEq] at h_1 h_2; omega
    · split at h_2
      · simp only [Option.some.injEq] at h_1 h_2; omega
      · cases h_2
  · split at h_1
    · split at h_2
      · simp only [Option.some.injEq] at h_1 h_2; omega
      · split at h_2
        · simp only [Option.some.injEq] at h_1 h_2; omega
        · cases h_2
    · cases h_1

/-- Every number has a sign, but at the width 0. -/
theorem signed_some (h : 1 ≤ N) (i : iN N) : ∃ n, Spec.signed_ N i.toNat = some n := by
  have lt := i.isLt
  unfold Spec.signed_
  by_cases c : i.toNat < 2 ^ (N - 1)
  · exact ⟨_, ite_eq_left ⟨h, c⟩⟩
  · exact ⟨_, by rw [ite_eq_right (by omega), ite_eq_left ⟨h, by omega, lt⟩]⟩

/-- What is chosen by comparing numbers with a sign. -/
theorem of_signs {i_1 i_2 : iN N} (R : Int → Int → Prop) [∀ a b, Decidable (R a b)] (total : ∀ a b, ¬R a b → R b a) (antisymm : ∀ a b, R a b → R b a → a = b) :
    (if ∃ n ∈ Spec.signed_ N i_1.toNat, ∃ n_1 ∈ Spec.signed_ N i_2.toNat, R n n_1 then some i_1 else some i_2) =
      if ∃ n ∈ Spec.signed_ N i_2.toNat, ∃ n_1 ∈ Spec.signed_ N i_1.toNat, R n n_1 then some i_2 else some i_1 := by
  by_cases h : 1 ≤ N
  · obtain ⟨a, ha⟩ := signed_some h i_1
    obtain ⟨b, hb⟩ := signed_some h i_2
    simp only [ha, hb, Option.mem_def, Option.some.injEq, exists_eq_left']
    by_cases c : R a b
    · by_cases d : R b a
      · obtain rfl := antisymm a b c d
        rw [signed_inj ha hb]
      · rw [ite_eq_left c, ite_eq_right d]
    · rw [ite_eq_right c, ite_eq_left (total a b c)]
  · obtain rfl : N = 0 := by omega
    rw [show i_1 = i_2 from Subsingleton.elim _ _]

/-- Of two that are not the same one is smaller. -/
theorem imin_ (sx : Sx) (i_1 i_2 : iN N) : Spec.imin_ N sx i_1 i_2 = Spec.imin_ N sx i_2 i_1 := by
  have same (h : i_1.toNat = i_2.toNat) : i_1 = i_2 := BitVec.eq_of_toNat_eq h
  cases sx <;> simp only [Spec.imin_]
  · rcases Nat.lt_trichotomy i_1.toNat i_2.toNat with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [same h]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  · exact of_signs (· ≤ ·) (by omega) (by omega)
theorem imax_ (sx : Sx) (i_1 i_2 : iN N) : Spec.imax_ N sx i_1 i_2 = Spec.imax_ N sx i_2 i_1 := by
  have same (h : i_1.toNat = i_2.toNat) : i_1 = i_2 := BitVec.eq_of_toNat_eq h
  cases sx <;> simp only [Spec.imax_]
  · rcases Nat.lt_trichotomy i_1.toNat i_2.toNat with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [same h]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · exact of_signs (· ≥ ·) (by omega) (by omega)

theorem iadd_sat_ (sx : Sx) (i_1 i_2 : iN N) : Spec.iadd_sat_ N sx i_1 i_2 = Spec.iadd_sat_ N sx i_2 i_1 := by
  cases sx <;> simp only [Spec.iadd_sat_, Option.bind_eq_bind]
  · rw [Nat.add_comm]
  · rw [bind_swap]; simp only [Int.add_comm]
theorem iavgr_ (sx : Sx) (i_1 i_2 : iN N) : Spec.iavgr_ N sx i_1 i_2 = Spec.iavgr_ N sx i_2 i_1 := by
  cases sx
  · simp only [Spec.iavgr_, Nat.add_comm i_1.toNat]
  · rfl
theorem iq15mulr_sat_ (sx : Sx) (i_1 i_2 : iN N) : Spec.iq15mulr_sat_ N sx i_1 i_2 = Spec.iq15mulr_sat_ N sx i_2 i_1 := by
  cases sx
  · rfl
  · simp only [Spec.iq15mulr_sat_, Option.bind_eq_bind]; rw [bind_swap]; simp only [Int.mul_comm]
theorem irelaxed_q15mulr_ (sx : Sx) (i_1 i_2 : iN N) : Spec.irelaxed_q15mulr_ P N sx i_1 i_2 = Spec.irelaxed_q15mulr_ P N sx i_2 i_1 := by
  cases sx
  · rfl
  · simp only [Spec.irelaxed_q15mulr_, iq15mulr_sat_ .S i_1 i_2, and_comm (a := i_1.toNat = _)]

theorem ivmul_ (is_1 is_2 : List (iN N)) : Spec.ivmul_ N is_1 is_2 = Spec.ivmul_ N is_2 is_1 := by
  unfold Spec.ivmul_; rw [map_zip imul_]; simp only [eq_comm]
theorem ivdot_ (is_1 is_2 : List (iN N)) : Spec.ivdot_ N is_1 is_2 = Spec.ivdot_ N is_2 is_1 := by
  unfold Spec.ivdot_; rw [map_zip imul_]; simp only [eq_comm (a := is_1.length)]
theorem ivdot_sat_ (is_1 is_2 : List (iN N)) : Spec.ivdot_sat_ N is_1 is_2 = Spec.ivdot_sat_ N is_2 is_1 := by
  unfold Spec.ivdot_sat_; rw [map_zip imul_]; simp only [eq_comm (a := is_1.length)]

/-! ## Floating-point numbers -/

theorem feq_ (z_1 z_2 : fN N) : Spec.feq_ N z_1 z_2 = Spec.feq_ N z_2 z_1 := by
  rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;>
    first | rfl | (simp only [Spec.feq_, eq_comm])
theorem fne_ (z_1 z_2 : fN N) : Spec.fne_ N z_1 z_2 = Spec.fne_ N z_2 z_1 := by
  rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;>
    first | rfl | (simp only [Spec.fne_, ne_comm])

theorem fadd_ (z_1 z_2 : fN N) : Spec.fadd_ P N z_1 z_2 = Spec.fadd_ P N z_2 z_1 := by
  rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;>
    first
    | rfl
    | exact Nans.nans_perm (.swap ..)
    | (simp only [Spec.fadd_, Option.bind_eq_bind]; rw [bind_swap]; simp only [Rat.add_comm, eq_comm]; done)

theorem fmul_ (z_1 z_2 : fN N) : Spec.fmul_ P N z_1 z_2 = Spec.fmul_ P N z_2 z_1 := by
  rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;>
    first
    | rfl
    | exact Nans.nans_perm (.swap ..)
    | (simp only [Spec.fmul_, Option.bind_eq_bind]; rw [bind_swap]; simp only [Rat.mul_comm]; done)

/-- The numbers with the value 0 are the two zeroes. -/
theorem zero_of_value {z : fN N} (h : Spec.fval_ N z = some 0) : ∃ ok, z = .POS (.SUBNORM 0 ok) ∨ z = .NEG (.SUBNORM 0 ok) := by
  obtain ⟨M, E, B, w⟩ : ∃ M E B, Width N M E B := by
    rcases width_or_none N with w | ⟨m, _, _⟩
    · exact w
    · rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> simp [Spec.fval_, Spec.fmag_, m] at h
  have of_mag {p : FNMag N} (h : value N (.POS p) 0) : ∃ ok, p = .SUBNORM 0 ok := by
    obtain ⟨k, x, hp, e⟩ := (value_pos w).mp h
    have k0 : k = 0 := by
      rcases Rat.mul_eq_zero.mp e.symm with h | h
      · exact Rat.natCast_inj.mp h
      · have := two_pow_pos (x - (M : Int)); grind
    subst k0
    cases p with
    | NORM m exp ok => simp only [parts, Option.some.injEq, Prod.mk.injEq] at hp; have := Nat.two_pow_pos M; omega
    | SUBNORM m ok => simp only [parts, Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, _⟩ := hp; exact ⟨ok, rfl⟩
    | INF => simp [parts] at hp
    | NAN n ok => simp [parts] at hp
  cases z with
  | POS p => obtain ⟨ok, rfl⟩ := of_mag h; exact ⟨ok, .inl rfl⟩
  | NEG p => obtain ⟨ok, rfl⟩ := of_mag (value_neg.mp h); exact ⟨ok, .inr rfl⟩

/-- Two numbers with one value are the same number, but for the two zeroes. -/
theorem same_value {z_1 z_2 : fN N} {q : Rat} (h_1 : Spec.fval_ N z_1 = some q) (h_2 : Spec.fval_ N z_2 = some q)
    (h : ∀ ok ok', ¬(z_1 = .POS (.SUBNORM 0 ok) ∧ z_2 = .NEG (.SUBNORM 0 ok')))
    (h' : ∀ ok ok', ¬(z_1 = .NEG (.SUBNORM 0 ok) ∧ z_2 = .POS (.SUBNORM 0 ok'))) : z_1 = z_2 := by
  by_cases q0 : q = 0
  · subst q0
    obtain ⟨ok, a⟩ := zero_of_value h_1
    obtain ⟨ok', b⟩ := zero_of_value h_2
    rcases a with rfl | rfl <;> rcases b with rfl | rfl
    · rfl
    · exact absurd ⟨rfl, rfl⟩ (h ok ok')
    · exact absurd ⟨rfl, rfl⟩ (h' ok ok')
    · rfl
  · obtain ⟨M, E, B, w⟩ : ∃ M E B, Width N M E B := by
      rcases width_or_none N with w | ⟨m, _, _⟩
      · exact w
      · rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> simp [Spec.fval_, Spec.fmag_, m] at h_1
    exact value_unique w q0 h_1 h_2

/-- What is no infinity and no NaN has a value. -/
theorem norm_or_subnorm (z : fN N) (h : z ≠ .POS .INF ∧ z ≠ .NEG .INF) (h' : ¬Nans.IsNan z) : ∃ q, Spec.fval_ N z = some q := by
  rcases number_cases z with v | (rfl | rfl) | ⟨n, _⟩
  · exact v
  · exact absurd rfl h.1
  · exact absurd rfl h.2
  · exact absurd n h'

/-- “the smaller value of `z_1` and `z_2`”, where neither is a NaN, an infinity or a zero beside the other zero. -/
theorem of_values (R : Rat → Rat → Prop) [∀ a b, Decidable (R a b)] (total : ∀ a b, ¬R a b → R b a) (antisymm : ∀ a b, R a b → R b a → a = b)
    {z_1 z_2 : fN N} (h : ∀ ok ok', ¬(z_1 = .POS (.SUBNORM 0 ok) ∧ z_2 = .NEG (.SUBNORM 0 ok')))
    (h' : ∀ ok ok', ¬(z_1 = .NEG (.SUBNORM 0 ok) ∧ z_2 = .POS (.SUBNORM 0 ok'))) {q_1 q_2 : Rat} (h_1 : Spec.fval_ N z_1 = some q_1)
    (h_2 : Spec.fval_ N z_2 = some q_2) :
    (if ∃ n ∈ Spec.fval_ N z_1, ∃ n_1 ∈ Spec.fval_ N z_2, R n n_1 then some [z_1]
      else (Spec.fval_ N z_2).bind fun n => (Spec.fval_ N z_1).bind fun n_1 => if R n n_1 then some [z_2] else none) =
    (if ∃ n ∈ Spec.fval_ N z_2, ∃ n_1 ∈ Spec.fval_ N z_1, R n n_1 then some [z_2]
      else (Spec.fval_ N z_1).bind fun n => (Spec.fval_ N z_2).bind fun n_1 => if R n n_1 then some [z_1] else none) := by
  simp only [h_1, h_2, Option.mem_def, Option.some.injEq, exists_eq_left', Option.bind_some]
  by_cases c : R q_1 q_2
  · by_cases d : R q_2 q_1
    · obtain rfl := antisymm _ _ c d
      rw [same_value h_1 h_2 h h']
    · rw [ite_eq_left c, ite_eq_right d, ite_eq_left c]
  · have d := total _ _ c
    rw [ite_eq_right c, ite_eq_left d, ite_eq_left d]

/-- The same, from what the numbers are. -/
theorem both_values (R : Rat → Rat → Prop) [∀ a b, Decidable (R a b)] (total : ∀ a b, ¬R a b → R b a) (antisymm : ∀ a b, R a b → R b a → a = b)
    {z_1 z_2 : fN N} (h : ∀ ok ok', ¬(z_1 = .POS (.SUBNORM 0 ok) ∧ z_2 = .NEG (.SUBNORM 0 ok')))
    (h' : ∀ ok ok', ¬(z_1 = .NEG (.SUBNORM 0 ok) ∧ z_2 = .POS (.SUBNORM 0 ok'))) (i_1 : z_1 ≠ .POS .INF ∧ z_1 ≠ .NEG .INF) (n_1 : ¬Nans.IsNan z_1)
    (i_2 : z_2 ≠ .POS .INF ∧ z_2 ≠ .NEG .INF) (n_2 : ¬Nans.IsNan z_2) :
    (if ∃ n ∈ Spec.fval_ N z_1, ∃ n_1 ∈ Spec.fval_ N z_2, R n n_1 then some [z_1]
      else (Spec.fval_ N z_2).bind fun n => (Spec.fval_ N z_1).bind fun n_1 => if R n n_1 then some [z_2] else none) =
    (if ∃ n ∈ Spec.fval_ N z_2, ∃ n_1 ∈ Spec.fval_ N z_1, R n n_1 then some [z_2]
      else (Spec.fval_ N z_1).bind fun n => (Spec.fval_ N z_2).bind fun n_1 => if R n n_1 then some [z_1] else none) := by
  obtain ⟨_, h_1⟩ := norm_or_subnorm z_1 i_1 n_1
  obtain ⟨_, h_2⟩ := norm_or_subnorm z_2 i_2 n_2
  exact of_values R total antisymm h h' h_1 h_2

theorem fmin_ (z_1 z_2 : fN N) : Spec.fmin_ P N z_1 z_2 = Spec.fmin_ P N z_2 z_1 := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2
  · rw [Nans.fmin_nan h, Nans.fmin_nan h.symm]; exact Nans.nans_perm (.swap ..)
  · rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
    all_goals
      rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inr trivial); done) | skip
    all_goals first
      | rfl
      | exact both_values (· ≤ ·) (by grind) (by grind) (by simp) (by simp) ⟨by simp, by simp⟩ (by simp [Nans.IsNan]) ⟨by simp, by simp⟩
          (by simp [Nans.IsNan])

theorem fmax_ (z_1 z_2 : fN N) : Spec.fmax_ P N z_1 z_2 = Spec.fmax_ P N z_2 z_1 := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2
  · rw [Nans.fmax_nan h, Nans.fmax_nan h.symm]; exact Nans.nans_perm (.swap ..)
  · rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
    all_goals
      rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inr trivial); done) | skip
    all_goals first
      | rfl
      | exact both_values (· ≥ ·) (by grind) (by grind) (by simp) (by simp) ⟨by simp, by simp⟩ (by simp [Nans.IsNan]) ⟨by simp, by simp⟩
          (by simp [Nans.IsNan])

/-- Three numbers and what is computed from them. -/
theorem bind_swap3 {α β : Type} (a b c : Option α) {f : α → α → α → Option β} (h : ∀ x y z, f x y z = f y x z) :
    (a.bind fun x => b.bind fun y => c.bind fun z => f x y z) = b.bind fun x => a.bind fun y => c.bind fun z => f x y z := by
  cases a <;> cases b <;> cases c <;> simp [h]

theorem fma_ (z_1 z_2 z_3 : fN N) : Spec.fma_ P N z_1 z_2 z_3 = Spec.fma_ P N z_2 z_1 z_3 := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2 ∨ Nans.IsNan z_3
  · rw [Nans.fma_nan h, Nans.fma_nan (by rcases h with h | h | h <;> simp [h])]
    exact Nans.nans_perm (.swap ..)
  · have n (x y z : Rat) : ((Spec.float_ N (x * y + z)).bind fun f => some [f]) = (Spec.float_ N (y * x + z)).bind fun f => some [f] := by
      rw [Rat.mul_comm]
    rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
    all_goals
      rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inr (.inl trivial)); done) | skip
    all_goals
      rcases z_3 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inr (.inr trivial)); done) | skip
    all_goals first
      | rfl
      | exact bind_swap3 _ _ _ n

theorem frelaxed_madd_ (z_1 z_2 z_3 : fN N) : Spec.frelaxed_madd_ P N z_1 z_2 z_3 = Spec.frelaxed_madd_ P N z_2 z_1 z_3 := by
  unfold Spec.frelaxed_madd_; rw [fmul_, fma_]

/-- `$nans_` only asks whether all of the NaNs are canonical. -/
theorem nans_congr {xs ys : List (fN N)} (h : (∀ z ∈ xs, Spec.canonical N z = some true) ↔ ∀ z ∈ ys, Spec.canonical N z = some true) :
    Spec.nans_ P N xs = Spec.nans_ P N ys := by
  unfold Spec.nans_
  simp only [Option.mem_def, exists_eq_right, h]

theorem canonical_minus (z : fN N) : Spec.canonical N (Spec.fminus_ N z) = Spec.canonical N z := by
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl

theorem minus_nan (z : fN N) : Nans.IsNan (Spec.fminus_ N z) ↔ Nans.IsNan z := by
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> exact Iff.rfl

theorem value_minus (z : fN N) : Spec.fval_ N (Spec.fminus_ N z) = (Spec.fval_ N z).map fun q => -q := by
  cases z with
  | POS p => rw [Spec.fminus_, show Spec.fval_ N (.NEG p) = (Spec.fmag_ N p).bind fun n => some (-n) from rfl]; cases h : Spec.fmag_ N p <;> simp [Spec.fval_, h]
  | NEG p => cases h : Spec.fmag_ N p <;> simp [Spec.fminus_, Spec.fval_, h]

/-- “(-z₁) · z₂”, where the values of both are known. -/
theorem fmul_minus (z_1 z_2 : fN N) : Spec.fmul_ P N (Spec.fminus_ N z_1) z_2 = Spec.fmul_ P N (Spec.fminus_ N z_2) z_1 := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2
  · rw [Nans.fmul_nan (by simpa [minus_nan] using h), Nans.fmul_nan (by simpa [minus_nan] using h.symm)]
    exact nans_congr (by simp [canonical_minus, and_comm])
  · have n (a b : fN N) : ((Spec.fval_ N (Spec.fminus_ N a)).bind fun x => (Spec.fval_ N b).bind fun y =>
          (Spec.float_ N (x * y)).bind fun f => some [f]) =
        (Spec.fval_ N (Spec.fminus_ N b)).bind fun x => (Spec.fval_ N a).bind fun y => (Spec.float_ N (x * y)).bind fun f => some [f] := by
      rw [value_minus, value_minus]
      cases Spec.fval_ N a <;> cases Spec.fval_ N b <;> simp
      next a b => rw [show -a * b = -b * a by grind]
    rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
    all_goals
      rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inr trivial); done) | skip
    all_goals first
      | rfl
      | exact n (.POS _) (.POS _)
      | exact n (.POS _) (.NEG _)
      | exact n (.NEG _) (.POS _)
      | exact n (.NEG _) (.NEG _)

/-- “(-z₁) · z₂ + z₃” -/
theorem fma_minus (z_1 z_2 z_3 : fN N) : Spec.fma_ P N (Spec.fminus_ N z_1) z_2 z_3 = Spec.fma_ P N (Spec.fminus_ N z_2) z_1 z_3 := by
  by_cases h : Nans.IsNan z_1 ∨ Nans.IsNan z_2 ∨ Nans.IsNan z_3
  · rw [Nans.fma_nan (by simpa [minus_nan] using h), Nans.fma_nan (by rcases h with h | h | h <;> simp [h, minus_nan])]
    exact nans_congr (by simp [canonical_minus, and_left_comm])
  · have n (a b c : fN N) : ((Spec.fval_ N (Spec.fminus_ N a)).bind fun x => (Spec.fval_ N b).bind fun y => (Spec.fval_ N c).bind fun z =>
          (Spec.float_ N (x * y + z)).bind fun f => some [f]) =
        (Spec.fval_ N (Spec.fminus_ N b)).bind fun x => (Spec.fval_ N a).bind fun y => (Spec.fval_ N c).bind fun z =>
          (Spec.float_ N (x * y + z)).bind fun f => some [f] := by
      rw [value_minus, value_minus]
      cases Spec.fval_ N a <;> cases Spec.fval_ N b <;> cases Spec.fval_ N c <;> simp
      next a b c => rw [show -a * b = -b * a by grind]
    rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inl trivial); done) | skip
    all_goals
      rcases z_2 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inr (.inl trivial)); done) | skip
    all_goals
      rcases z_3 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exfalso; exact h (.inr (.inr trivial)); done) | skip
    all_goals first
      | rfl
      | exact n (.POS _) (.POS _) _
      | exact n (.POS _) (.NEG _) _
      | exact n (.NEG _) (.POS _) _
      | exact n (.NEG _) (.NEG _) _

theorem frelaxed_nmadd_ (z_1 z_2 z_3 : fN N) : Spec.frelaxed_nmadd_ P N z_1 z_2 z_3 = Spec.frelaxed_nmadd_ P N z_2 z_1 z_3 := by
  unfold Spec.frelaxed_nmadd_ Spec.frelaxed_madd_; rw [fmul_minus, fma_minus]

/-! ## Vectors: what is the same in either order for numbers is so for each lane -/

/-- Two sequences of lanes, and what is computed from each pair. -/
theorem both_lanes {α β γ : Type} (a b : Option (List α)) {f : α → α → Option β} (h : ∀ x y, f x y = f y x) (k : List β → Option γ) :
    (a.bind fun xs => b.bind fun ys => if xs.length = ys.length then ((List.zip xs ys).mapM fun (x, y) => f x y).bind k else none) =
      b.bind fun ys => a.bind fun xs => if ys.length = xs.length then ((List.zip ys xs).mapM fun (x, y) => f x y).bind k else none := by
  cases a with
  | none => cases b <;> rfl
  | some xs =>
    cases b with
    | none => rfl
    | some ys => simp only [Option.bind_some, mapM_zip h xs ys, eq_comm (a := xs.length)]

attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ in
theorem ivbinop_ {f : (N : Nat) → iN N → iN N → Option (iN N)} (h : ∀ N a b, f N a b = f N b a) : (sh : Shape) → (v_1 v_2 : Vec_ .V128) →
    Spec.ivbinop_ f sh v_1 v_2 = Spec.ivbinop_ f sh v_2 v_1
  | .X .I32 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _) _
  | .X .I64 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _) _
  | .X .I8 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _) _
  | .X .I16 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _) _
  | .X .F32 _ _, _, _ | .X .F64 _ _, _, _ => rfl

attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ in
theorem ivbinopsx_ {f : (N : Nat) → Sx → iN N → iN N → Option (iN N)} (h : ∀ N sx a b, f N sx a b = f N sx b a) : (sh : Shape) → (sx : Sx) → (v_1 v_2 : Vec_ .V128) →
    Spec.ivbinopsx_ f sh sx v_1 v_2 = Spec.ivbinopsx_ f sh sx v_2 v_1
  | .X .I32 _ _, sx, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _ sx) _
  | .X .I64 _ _, sx, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _ sx) _
  | .X .I8 _ _, sx, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _ sx) _
  | .X .I16 _ _, sx, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _ sx) _
  | .X .F32 _ _, _, _, _ | .X .F64 _ _, _, _, _ => rfl

attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ in
theorem ivbinopsxnd_ {f : (N : Nat) → Sx → iN N → iN N → Option (List (iN N))} (h : ∀ N sx a b, f N sx a b = f N sx b a) : (sh : Shape) → (sx : Sx) → (v_1 v_2 : Vec_ .V128) →
    Spec.ivbinopsxnd_ f sh sx v_1 v_2 = Spec.ivbinopsxnd_ f sh sx v_2 v_1
  | .X .I32 _ _, sx, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _ sx) _
  | .X .I64 _ _, sx, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _ sx) _
  | .X .I8 _ _, sx, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _ sx) _
  | .X .I16 _ _, sx, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _ sx) _
  | .X .F32 _ _, _, _, _ | .X .F64 _ _, _, _, _ => rfl

attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ in
theorem fvbinop_ {f : (N : Nat) → fN N → fN N → Option (List (fN N))} (h : ∀ N a b, f N a b = f N b a) :
    (sh : Shape) → (v_1 v_2 : Vec_ .V128) → Spec.fvbinop_ f sh v_1 v_2 = Spec.fvbinop_ f sh v_2 v_1
  | .X .F32 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _) _
  | .X .F64 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (h _) _
  | .X .I32 _ _, _, _ | .X .I64 _ _, _, _ | .X .I8 _ _, _, _ | .X .I16 _ _, _, _ => rfl

/-- What a comparison gives for a pair of lanes. -/
def compare {α : Type} (k : Nat) (f : α → α → Option U32) (a b : α) : Option (iN k) :=
  (f a b).bind fun u => (uN.mk? 1 u.toNat).bind fun c => Spec.extend__ 1 k .S c

theorem compare_comm {α : Type} {k : Nat} {f : α → α → Option U32} (h : ∀ a b, f a b = f b a) (a b : α) : compare k f a b = compare k f b a := by
  unfold compare; rw [h]

attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ in
theorem ivrelop_ {f : (N : Nat) → iN N → iN N → Option U32} (h : ∀ N a b, f N a b = f N b a) :
    (sh : Shape) → (v_1 v_2 : Vec_ .V128) → Spec.ivrelop_ f sh v_1 v_2 = Spec.ivrelop_ f sh v_2 v_1
  | .X .I32 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (compare_comm (k := Spec.lsizenn .I32) (h (Spec.lsizenn .I32))) _
  | .X .I64 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (compare_comm (k := Spec.lsizenn .I64) (h (Spec.lsizenn .I64))) _
  | .X .I8 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (compare_comm (k := Spec.lsizenn .I8) (h (Spec.lsizenn .I8))) _
  | .X .I16 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (compare_comm (k := Spec.lsizenn .I16) (h (Spec.lsizenn .I16))) _
  | .X .F32 _ _, _, _ | .X .F64 _ _, _, _ => rfl

attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ in
theorem fvrelop_ {f : (N : Nat) → fN N → fN N → Option U32} (h : ∀ N a b, f N a b = f N b a) :
    (sh : Shape) → (v_1 v_2 : Vec_ .V128) → Spec.fvrelop_ f sh v_1 v_2 = Spec.fvrelop_ f sh v_2 v_1
  | .X .F32 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (compare_comm (k := Spec.sizenn .F32) (h (Spec.sizenn .F32))) _
  | .X .F64 _ _, v_1, v_2 => both_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (compare_comm (k := Spec.sizenn .F64) (h (Spec.sizenn .F64))) _
  | .X .I32 _ _, _, _ | .X .I64 _ _, _, _ | .X .I8 _ _, _, _ | .X .I16 _ _, _, _ => rfl

/-- Three sequences of lanes, for a function that is the same with the first two in the other order. -/
theorem three_lanes {α β γ : Type} (a b c : Option (List α)) {f : α → α → α → Option β} (h : ∀ x y z, f x y z = f y x z) (k : List β → Option γ) :
    (a.bind fun xs => b.bind fun ys => c.bind fun zs =>
        if xs.length = ys.length ∧ xs.length = zs.length then ((List.zip xs (List.zip ys zs)).mapM fun (x, y, z) => f x y z).bind k else none) =
      b.bind fun ys => a.bind fun xs => c.bind fun zs =>
        if ys.length = xs.length ∧ ys.length = zs.length then ((List.zip ys (List.zip xs zs)).mapM fun (x, y, z) => f x y z).bind k else none := by
  cases a with
  | none => cases b <;> rfl
  | some xs =>
    cases b with
    | none => rfl
    | some ys =>
      cases c with
      | none => rfl
      | some zs =>
        simp only [Option.bind_some, mapM_zip3 h xs ys zs]
        by_cases e : xs.length = ys.length
        · simp only [e, true_and]
        · rw [ite_eq_right (fun x => e x.1), ite_eq_right (fun x => e x.1.symm)]

attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ in
theorem fvternop_ {f : (N : Nat) → fN N → fN N → fN N → Option (List (fN N))} (h : ∀ N a b c, f N a b c = f N b a c) :
    (sh : Shape) → (v_1 v_2 v_3 : Vec_ .V128) → Spec.fvternop_ f sh v_1 v_2 v_3 = Spec.fvternop_ f sh v_2 v_1 v_3
  | .X .F32 _ _, v_1, v_2, v_3 => three_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (Spec.lanes_ _ v_3) (h _) _
  | .X .F64 _ _, v_1, v_2, v_3 => three_lanes (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) (Spec.lanes_ _ v_3) (h _) _
  | .X .I32 _ _, _, _, _ | .X .I64 _ _, _, _, _ | .X .I8 _ _, _, _, _ | .X .I16 _ _, _, _, _ => rfl

/-- The lanes of both from one place on, each made longer. -/
theorem both_parts {α β γ : Type} (a b : Option (List α)) (i k : Nat) (g : α → Option β) {f : List β → List β → Option (List β)}
    (h : ∀ x y, f x y = f y x) (e : List β → Option γ) :
    (a.bind fun xs => if i + k ≤ xs.length then b.bind fun ys =>
        if i + k ≤ ys.length then (((xs.drop i).take k).mapM g).bind fun us => (((ys.drop i).take k).mapM g).bind fun vs => (f us vs).bind e
        else none else none) =
      b.bind fun ys => if i + k ≤ ys.length then a.bind fun xs =>
        if i + k ≤ xs.length then (((ys.drop i).take k).mapM g).bind fun us => (((xs.drop i).take k).mapM g).bind fun vs => (f us vs).bind e
        else none else none := by
  cases a with
  | none => cases b <;> simp
  | some xs =>
    cases b with
    | none => simp
    | some ys =>
      simp only [Option.bind_some]
      by_cases x : i + k ≤ xs.length <;> by_cases y : i + k ≤ ys.length <;> simp only [x, y, ite_true, ite_false]
      rw [bind_swap]
      simp only [h]

attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ in
/-- Where both vectors have the same sign. -/
theorem ivextbinop__ {f : (N : Nat) → List (iN N) → List (iN N) → Option (List (iN N))} (h : ∀ N a b, f N a b = f N b a) :
    (sh_1 sh_2 : Shape) → (sx : Sx) → (i k : LaneIdx) → (v_1 v_2 : Vec_ .V128) →
      Spec.ivextbinop__ f sh_1 sh_2 sx sx i k v_1 v_2 = Spec.ivextbinop__ f sh_1 sh_2 sx sx i k v_2 v_1
  | .X .I32 _ _, .X .I32 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I32 _ _, .X .I64 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I32 _ _, .X .I8 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I32 _ _, .X .I16 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I64 _ _, .X .I32 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I64 _ _, .X .I64 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I64 _ _, .X .I8 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I64 _ _, .X .I16 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I8 _ _, .X .I32 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I8 _ _, .X .I64 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I8 _ _, .X .I8 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I8 _ _, .X .I16 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I16 _ _, .X .I32 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I16 _ _, .X .I64 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I16 _ _, .X .I8 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I16 _ _, .X .I16 _ _, _, i, k, v_1, v_2 => both_parts (Spec.lanes_ _ v_1) (Spec.lanes_ _ v_2) i.toNat k.toNat _ (h _) _
  | .X .I32 _ _, .X .F32 _ _, _, _, _, _, _ | .X .I32 _ _, .X .F64 _ _, _, _, _, _, _ => rfl
  | .X .I64 _ _, .X .F32 _ _, _, _, _, _, _ | .X .I64 _ _, .X .F64 _ _, _, _, _, _, _ => rfl
  | .X .I8 _ _, .X .F32 _ _, _, _, _, _, _ | .X .I8 _ _, .X .F64 _ _, _, _, _, _, _ => rfl
  | .X .I16 _ _, .X .F32 _ _, _, _, _, _, _ | .X .I16 _ _, .X .F64 _ _, _, _, _, _, _ => rfl
  | .X .F32 _ _, _, _, _, _, _, _ | .X .F64 _ _, _, _, _, _, _, _ => rfl

end Wasm.Symmetric
