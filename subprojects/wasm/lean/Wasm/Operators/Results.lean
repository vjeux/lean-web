import Wasm.Operators.Relaxed

/-!
# What every operator of the chapter on numerics gives

That each operation on floating-point numbers has a result for all operands, and which NaNs those of the relaxed ones can be. With these, what
the chapter says of all operators is said of each one. `Wasm.Operators.Integers` says what this is for.
-/

namespace Wasm.Sentences

open Numbers Integers Test

variable {N N' : Nat} {P : Choices}

/-! ## Terms of the chapter -/

/-- spec 016 FR1: "When there are multiple inputs, they must be of equal length": of two sequences with different lengths the operators that
take sequences have no result. -/
theorem lengths_must_be_equal {i_1s i_2s : List (iN N)} (h : i_1s.length ≠ i_2s.length) :
    Spec.ivmul_ N i_1s i_2s = none ∧ Spec.ivdot_ N i_1s i_2s = none ∧ Spec.ivdot_sat_ N i_1s i_2s = none ∧ Spec.ivrelaxed_dot_ P N i_1s i_2s = none := by
  have dot : Spec.ivdot_ N i_1s i_2s = none := by unfold Spec.ivdot_; rw [ite_eq_right h]
  refine ⟨ite_eq_right h, dot, by unfold Spec.ivdot_sat_; rw [ite_eq_right h], ?_⟩
  unfold Spec.ivrelaxed_dot_
  rw [dot]; rfl

/-- spec 016 FR1: "The meta variable q is used to range over (signless) rational magnitudes, excluding NaN or ∞": `$rational` says which
magnitudes these are, and they are those that `$fmag_` has a rational number for. -/
theorem rational_magnitudes (p : FNMag N) : (Spec.rational N p = true ↔ p ≠ .INF ∧ ∀ n ok, p ≠ .NAN n ok) ∧
    (Spec.rational N p = true ↔ ∃ q, Spec.fmag_ N p = some q) := by
  rcases p with ⟨m, x, ok⟩ | ⟨m, ok⟩ | _ | ⟨n, ok⟩
  · exact ⟨by simp [Spec.rational], by simp only [Spec.rational, true_iff]; exact norm_value ok⟩
  · exact ⟨by simp [Spec.rational], by simp only [Spec.rational, true_iff]; exact subnorm_value ok⟩
  · exact ⟨by simp [Spec.rational], by simp [Spec.rational, Spec.fmag_]⟩
  · exact ⟨⟨fun h => (nomatch h), fun h => absurd rfl (h.2 n ok)⟩, by simp [Spec.rational, Spec.fmag_]⟩

/-! ## A result for all operands -/

/-- What an operation gives, whatever its operands are: a result, at least one. -/
def HasAResult {α : Type} (out : Option (List α)) : Prop := ∃ all, out = some all ∧ all ≠ []

section
variable {M E B : Nat} (w : Width N M E B)
include w

/-- spec 016 FR1, FR10: "All operators use non-stop mode": whatever the operands are, each operation on floating-point numbers has a result.
-/
theorem every_operator_has_a_result (z_1 z_2 z_3 : fN N) :
    (HasAResult (Spec.fadd_ P N z_1 z_2) ∧ HasAResult (Spec.fsub_ P N z_1 z_2) ∧ HasAResult (Spec.fmul_ P N z_1 z_2) ∧
      HasAResult (Spec.fdiv_ P N z_1 z_2) ∧ HasAResult (Spec.fma_ P N z_1 z_2 z_3)) ∧
    (HasAResult (Spec.fmin_ P N z_1 z_2) ∧ HasAResult (Spec.fmax_ P N z_1 z_2) ∧ HasAResult (Spec.fpmin_ N z_1 z_2) ∧
      HasAResult (Spec.fpmax_ N z_1 z_2) ∧ Spec.fcopysign_ N z_1 z_2 ≠ [] ∧ Spec.fabs_ N z_1 ≠ [] ∧ Spec.fneg_ N z_1 ≠ []) ∧
    (HasAResult (Spec.fsqrt_ P N z_1) ∧ HasAResult (Spec.fceil_ P N z_1) ∧ HasAResult (Spec.ffloor_ P N z_1) ∧
      HasAResult (Spec.ftrunc_ P N z_1) ∧ HasAResult (Spec.fnearest_ P N z_1)) := by
  have whole := whole_gives (P := P) w z_1
  have min := fmin_gives (P := P) z_1 z_2
  have one_of {c : Prop} [Decidable c] {a b : fN N} : HasAResult (if c then some [a] else some [b]) := by split <;> exact ⟨_, rfl, by simp⟩
  refine ⟨⟨there_is_a_result w (fadd_gives w z_1 z_2), there_is_a_result w (fsub_gives w z_1 z_2), there_is_a_result w (fmul_gives w z_1 z_2),
      there_is_a_result w (fdiv_gives w z_1 z_2), there_is_a_result w (fma_gives w z_1 z_2 z_3)⟩,
    ⟨there_is_a_result w min.1, there_is_a_result w min.2, one_of, one_of, ?_, ?_, ?_⟩,
    ⟨there_is_a_result w whole.1, there_is_a_result w whole.2.1, there_is_a_result w whole.2.2.1, there_is_a_result w whole.2.2.2.1,
      there_is_a_result w whole.2.2.2.2⟩⟩
  · rcases z_1 with _ | _ <;> rcases z_2 with _ | _ <;> simp [Spec.fcopysign_]
  · rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> simp [Spec.fabs_]
  · rw [negated]; simp

end

/-- spec 016 FR1: and so has each comparison, for a NaN too. (`$feq_` and `$fne_` have one by their type.) -/
theorem comparisons_have_a_result (z_1 z_2 : fN N) : (∃ c, Spec.flt_ N z_1 z_2 = some c) ∧ (∃ c, Spec.fgt_ N z_1 z_2 = some c) ∧
    (∃ c, Spec.fle_ N z_1 z_2 = some c) ∧ ∃ c, Spec.fge_ N z_1 z_2 = some c := by
  refine ⟨flt_some z_1 z_2, ?_, ?_, ?_⟩
  · unfold Spec.fgt_
    split
    case h_11 =>
      obtain ⟨q1, h1⟩ := has_value (N := N) (z := z_1) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
      obtain ⟨q2, h2⟩ := has_value (N := N) (z := z_2) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some]
      split <;> exact ⟨_, rfl⟩
    all_goals (repeat' split) <;> exact ⟨_, rfl⟩
  · unfold Spec.fle_
    split
    case h_11 =>
      obtain ⟨q1, h1⟩ := has_value (N := N) (z := z_1) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
      obtain ⟨q2, h2⟩ := has_value (N := N) (z := z_2) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some]
      split <;> exact ⟨_, rfl⟩
    all_goals (repeat' split) <;> exact ⟨_, rfl⟩
  · unfold Spec.fge_
    split
    case h_11 =>
      obtain ⟨q1, h1⟩ := has_value (N := N) (z := z_1) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
      obtain ⟨q2, h2⟩ := has_value (N := N) (z := z_2) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some]
      split <;> exact ⟨_, rfl⟩
    all_goals (repeat' split) <;> exact ⟨_, rfl⟩

section
variable {M E B : Nat} (w : Width N M E B)
include w

/-- spec 016 FR1: and so have the conversions between two widths. -/
theorem conversions_have_a_result (z : fN 32) {K : Nat} (z' : fN K) :
    (∃ all, Spec.promote__ P 32 64 z = some all ∧ all ≠ []) ∧ ∃ all, Spec.demote__ P K N z' = some all ∧ all ≠ [] := by
  constructor
  · by_cases h : Nans.IsNan z
    · rw [(Nans.promote_nan width_64 h).1]; exact there_is_a_result width_64 (.inl rfl)
    · obtain ⟨s, e, _⟩ := promote_keeps_the_value (P := P) h; exact ⟨_, e, by simp⟩
  · by_cases h : Nans.IsNan z'
    · rw [(Nans.promote_nan w h).2]; exact there_is_a_result w (.inl rfl)
    have finite {p : FNMag K} (g : Rat → Rat) (hp : ∃ q, Spec.fmag_ K p = some q) :
        ∃ all, ((Spec.fmag_ K p).bind fun n => (Spec.float_ N (g n)).bind fun f => some [f]) = some all ∧ all ≠ [] := by
      obtain ⟨q, hq⟩ := hp; rw [hq]; exact there_is_a_result (P := P) (zs := []) w (rounded w _ _)
    rcases z' with (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) | (⟨_, _, a⟩ | ⟨_ | _, a⟩ | _ | _) <;> first | (exact absurd trivial h; done) | skip
    all_goals first
      | exact ⟨_, rfl, by simp⟩
      | exact there_is_a_result (P := P) (zs := []) w (of_zero w _ _ fun _ => id)
      | exact finite id (norm_value a)
      | exact finite id (subnorm_value a)
      | exact finite (fun q => -q) (norm_value a)
      | exact finite (fun q => -q) (subnorm_value a)

/-- What `$nans_` gives, in both profiles. -/
theorem nans_all (zs : List (fN N)) : ∃ all, Spec.nans_ P N zs = some all ∧ ∀ z, z ∈ all ↔ ∃ n ok, (z = .POS (.NAN n ok) ∨ P.ND = true ∧ z = .NEG (.NAN n ok)) ∧
    (n = 2 ^ (M - 1) ∨ P.ND = true ∧ 2 ^ (M - 1) ≤ n ∧ ∃ z ∈ zs, ¬Nans.Canonical z) := by
  by_cases h : P.ND = true
  · obtain ⟨all, e, m⟩ := Nans.mem_nans w h zs
    exact ⟨all, e, by simpa only [h, true_and] using m⟩
  · refine ⟨_, Nans.nans_deterministic w h zs, fun z => ?_⟩
    rw [List.mem_singleton]
    constructor
    · exact fun e => ⟨_, Nans.canon_ok w, .inl e, .inl rfl⟩
    · rintro ⟨n, ok, e | ⟨nd, _⟩, rfl | ⟨nd, _⟩⟩ <;> first | exact e | exact absurd nd h

/-- spec 016 FR1, FR3: "When the result of a floating-point operator … is a NaN …": of the relaxed multiply-add, whether it rounds once or
twice. It gives one number that is no NaN, or the NaNs that `$nans_` has for its three operands. -/
theorem madd_gives (digits : 2 ≤ M) (z_1 z_2 z_3 : fN N) : ∃ out, Spec.frelaxed_madd_ P N z_1 z_2 z_3 = some out ∧
    ((∃ z, out = [z] ∧ ¬Nans.IsNan z) ∨ ∃ all, Spec.nans_ P N [z_1, z_2, z_3] = some all ∧ ∀ z, z ∈ out ↔ z ∈ all) := by
  have either (R : Relaxed2) (a b : List (fN N)) : Spec.relaxed2 P R a b = some a ∨ Spec.relaxed2 P R a b = some b := by
    obtain ⟨i, hi⟩ := R
    unfold Spec.relaxed2
    split
    · rcases hi with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · exact .inl rfl
  obtain ⟨all, hall, m⟩ := nans_all (P := P) w [z_1, z_2, z_3]
  -- Rounded once.
  obtain ⟨once, h_once, one⟩ : ∃ once, Spec.fma_ P N z_1 z_2 z_3 = some once ∧ ((∃ z, once = [z] ∧ ¬Nans.IsNan z) ∨ ∀ z, z ∈ once ↔ z ∈ all) := by
    rcases fma_gives (P := P) w z_1 z_2 z_3 with e | ⟨z, e, n⟩
    · exact ⟨all, e.trans hall, .inr fun _ => Iff.rfl⟩
    · exact ⟨_, e, .inl ⟨z, rfl, n⟩⟩
  -- Rounded twice.
  obtain ⟨fs, h_fs, fss, h_fss, twice⟩ : ∃ fs, Spec.fmul_ P N z_1 z_2 = some fs ∧ ∃ fss, (fs.mapM fun f => Spec.fadd_ P N f z_3) = some fss ∧
      ((∃ z, fss.flatten = [z] ∧ ¬Nans.IsNan z) ∨ ∀ z, z ∈ fss.flatten ↔ z ∈ all) := by
    have half := Nat.two_pow_pos (M - 1)
    have double : 2 ^ M = 2 ^ (M - 1) + 2 ^ (M - 1) := by rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega
    have two : 2 ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ M - 1)
    have canonical {n : Nat} {ok : FNMag.NAN_ok N n} {z : fN N} (e : z = .POS (.NAN n ok) ∨ z = .NEG (.NAN n ok)) : Nans.Canonical z ↔ n = 2 ^ (M - 1) := by
      rcases e with rfl | rfl <;> simp only [Nans.Canonical, Nans.canon_eq w, Option.some.injEq] <;> exact eq_comm
    have plain {z : fN N} (n : ¬Nans.IsNan z) : Nans.Canonical z := by
      rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | trivial | exact absurd trivial n
    obtain ⟨products, h_products, m'⟩ := nans_all (P := P) w [z_1, z_2]
    rcases fmul_gives (P := P) w z_1 z_2 with e | ⟨z, e, n⟩
    · -- The product is a NaN, and so are all sums.
      have is_nan {f : fN N} (hf : f ∈ products) : Nans.IsNan f := by
        obtain ⟨_, _, e | ⟨_, e⟩, _⟩ := (m' f).mp hf <;> rw [e] <;> trivial
      have sum (f : fN N) (hf : f ∈ products) : ∃ ys, Spec.fadd_ P N f z_3 = some ys := by
        rw [Nans.fadd_nan (.inl (is_nan hf))]; obtain ⟨ys, h, _⟩ := nans_all (P := P) w [f, z_3]; exact ⟨ys, h⟩
      obtain ⟨fss, h_fss, mem⟩ := Nans.mapM_all sum
      refine ⟨products, e.trans h_products, fss, h_fss, .inr fun z => ?_⟩
      have of (f : fN N) (hf : f ∈ products) (n : Nat) (ok) (hz : z = .POS (.NAN n ok) ∨ P.ND = true ∧ z = .NEG (.NAN n ok))
          (hn : n = 2 ^ (M - 1) ∨ P.ND = true ∧ 2 ^ (M - 1) ≤ n ∧ ∃ z ∈ [f, z_3], ¬Nans.Canonical z) : z ∈ fss.flatten := by
        obtain ⟨ys, h, my⟩ := nans_all (P := P) w [f, z_3]
        exact List.mem_flatten.mpr ⟨ys, (mem ys).mpr ⟨f, hf, (Nans.fadd_nan (.inl (is_nan hf))).trans h⟩, (my z).mpr ⟨n, ok, hz, hn⟩⟩
      have canon : .POS (.NAN _ (Nans.canon_ok w)) ∈ products := (m' _).mpr ⟨_, Nans.canon_ok w, .inl rfl, .inl rfl⟩
      constructor
      · intro hz
        obtain ⟨ys, hy, hz⟩ := List.mem_flatten.mp hz
        obtain ⟨f, hf, e⟩ := (mem ys).mp hy
        obtain ⟨ys', h, my⟩ := nans_all (P := P) w [f, z_3]
        rw [Nans.fadd_nan (.inl (is_nan hf)), h] at e
        cases e
        obtain ⟨n, ok, hz, hn⟩ := (my z).mp hz
        refine (m z).mpr ⟨n, ok, hz, hn.imp id fun ⟨nd, high, g, hg, other⟩ => ⟨nd, high, ?_⟩⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · obtain ⟨k, ok', e', hk⟩ := (m' g).mp hf
          rcases hk with rfl | ⟨_, _, y, hy, no⟩
          · exact absurd ((canonical (e'.imp id And.right)).mpr rfl) other
          · exact ⟨y, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; rcases hy with h | h <;> simp [h], no⟩
        · exact ⟨g, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; simp [hg], other⟩
      · intro hz
        obtain ⟨n, ok, hz, hn⟩ := (m z).mp hz
        rcases hn with rfl | ⟨nd, high, y, hy, no⟩
        · exact of _ canon _ ok hz (.inl rfl)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          by_cases third : y = z_3
          · exact of _ canon n ok hz (.inr ⟨nd, high, y, by simp [third], no⟩)
          · have ok' : FNMag.NAN_ok N (2 ^ (M - 1) + 1) := w.nan.mpr (by omega)
            have among : .POS (.NAN _ ok') ∈ products :=
              (m' _).mpr ⟨_, ok', .inl rfl, .inr ⟨nd, by omega, y, by simp only [List.mem_cons, List.not_mem_nil, or_false]; rcases hy with h | h | h <;> simp_all, no⟩⟩
            exact of _ among n ok hz (.inr ⟨nd, high, _, List.mem_cons_self, fun c => by have := (canonical (.inl rfl)).mp c; omega⟩)
    · -- One product, and one sum or the NaNs of that.
      have none_1 : ¬Nans.IsNan z_1 ∧ ¬Nans.IsNan z_2 := by
        rw [← not_or]
        intro h
        rw [Nans.fmul_nan h, h_products] at e
        have := (m' z).mp (Option.some.inj e ▸ List.mem_singleton.mpr rfl)
        obtain ⟨_, _, h | ⟨_, h⟩, _⟩ := this <;> exact n (h ▸ trivial)
      refine ⟨[z], e, ?_⟩
      rcases fadd_gives (P := P) w z z_3 with e' | ⟨s, e', n'⟩
      · refine ⟨[all], ?_, .inr fun z => by simp⟩
        have same : Spec.nans_ P N [z, z_3] = Spec.nans_ P N [z_1, z_2, z_3] := Symmetric.nans_congr (by
          have a := plain n; have b := plain none_1.1; have c := plain none_1.2
          simp only [Nans.canonical_iff w]
          constructor
          · intro h g hg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact b
            · exact c
            · exact h _ (by simp)
          · intro h g hg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact a
            · exact h _ (by simp))
        simp only [List.mapM_cons, List.mapM_nil, e', same, hall]; rfl
      · exact ⟨[[s]], by simp only [List.mapM_cons, List.mapM_nil, e']; rfl, .inl ⟨s, rfl, n'⟩⟩
  have e : Spec.frelaxed_madd_ P N z_1 z_2 z_3 = Spec.relaxed2 P P.R_fmadd fss.flatten once := by
    unfold Spec.frelaxed_madd_
    simp only [Option.bind_eq_bind, h_fs, h_once, h_fss, Option.bind_some, concat_eq]
  rcases either P.R_fmadd fss.flatten once with h | h
  · exact ⟨_, e.trans h, twice.imp id fun t => ⟨all, hall, t⟩⟩
  · exact ⟨_, e.trans h, one.imp id fun t => ⟨all, hall, t⟩⟩
end

/-! ## NaNs of the relaxed operations -/

/-- spec 016 FR1, FR3: the relaxed minimum of a NaN and another number, by the choice of the implementation: a NaN as of `min`, or the first
operand, or the second one, or the one that is no NaN, if one is not. A NaN among these is that operand as it is, with its sign and its
payload (`wasm-nans-of-pmin`). So is the maximum. -/
theorem relaxed_min_of_a_nan {z_1 z_2 : fN N} (h : Nans.IsNan z_1 ∨ Nans.IsNan z_2) : ∃ z, (z = z_1 ∨ z = z_2) ∧ (Nans.IsNan z → Nans.IsNan z_1 ∧ Nans.IsNan z_2) ∧
    Spec.frelaxed_min_ P N z_1 z_2 = (Spec.nans_ P N [z_1, z_2]).bind (fun zs => Spec.relaxed4 P P.R_fmin zs [z_1] [z_2] [z]) ∧
    Spec.frelaxed_max_ P N z_1 z_2 = (Spec.nans_ P N [z_1, z_2]).bind (fun zs => Spec.relaxed4 P P.R_fmax zs [z_1] [z_2] [z]) := by
  rw [← Nans.fmin_nan h]
  have same : Spec.fmin_ P N z_1 z_2 = Spec.fmax_ P N z_1 z_2 := (Nans.fmin_nan h).trans (Nans.fmax_nan h).symm
  by_cases h_1 : Nans.IsNan z_1
  · refine ⟨z_2, .inr rfl, fun h_2 => ⟨h_1, h_2⟩, ?_, ?_⟩
    · rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h_1
    · rw [same]; rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h_1
  · have h_2 : Nans.IsNan z_2 := h.resolve_left h_1
    refine ⟨z_1, .inl rfl, fun h => ⟨h, h_2⟩, ?_, ?_⟩
    · rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exact absurd trivial h_1; done) | skip
      all_goals rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h_2
    · rw [same]
      rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exact absurd trivial h_1; done) | skip
      all_goals rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h_2

/-! ## What the choices of an implementation make a difference for -/

/-- spec 016 FR1, FR3: "Relaxed unsigned truncation is non-deterministic for NaNs and out-of-range values", and so is the signed one: of
each such value every number is a result where the choice is the second one, and the first one gives what `trunc_sat` does. -/
theorem relaxed_trunc_out_of_range (h' : 1 ≤ N') (sx : Sx) {z : fN N} (h : Spec.trunc__ N N' sx z = some none) :
    (P.ND = true → P.R_trunc_u.i = 1 → P.R_trunc_s.i = 1 → ∃ out, Spec.relaxed_trunc__ P N N' sx z = some out ∧ ∀ i : iN N', i ∈ out) ∧
      (P.R_trunc_u.i = 0 → P.R_trunc_s.i = 0 → Spec.relaxed_trunc__ P N N' sx z = (Spec.trunc_sat__ N N' sx z).map Option.toList) := by
  obtain ⟨us, hus, all⟩ := Nans.mapM_all (f := fun i => uN.mk? N' i) (xs := List.range (2 ^ N')) fun i hi =>
    ⟨BitVec.ofNat N' i, uN.mk?_eq_some.mpr (by simpa using Nat.mod_eq_of_lt (List.mem_range.mp hi))⟩
  have every (i : iN N') : i ∈ us := (all i).mpr ⟨i.toNat, List.mem_range.mpr i.isLt, uN.mk?_eq_some.mpr rfl⟩
  obtain ⟨c, hc⟩ := trunc_sat_defined h' sx z
  have both (R : Relaxed2) (e : Spec.relaxed_trunc__ P N N' sx z = Spec.relaxed2 P R c.toList us) :
      (P.ND = true → R.i = 1 → ∃ out, Spec.relaxed_trunc__ P N N' sx z = some out ∧ ∀ i : iN N', i ∈ out) ∧
        (R.i = 0 → Spec.relaxed_trunc__ P N N' sx z = (Spec.trunc_sat__ N N' sx z).map Option.toList) := by
    rw [e, hc]
    refine ⟨fun nd one => ⟨us, by simp [Spec.relaxed2, nd, one], every⟩, fun zero => ?_⟩
    by_cases nd : P.ND = true <;> simp [Spec.relaxed2, nd, zero]
  -- With a value in the range it would have a result.
  have of_mag {p : FNMag N} {q : Rat} (hq : Spec.fmag_ N p = some q) : Spec.fval_ N (.POS p) = some q ∧ Spec.fval_ N (.NEG p) = some (-q) :=
    ⟨hq, by rw [Spec.fval_, hq]; rfl⟩
  have not_finite {p : FNMag N} (finite : Spec.rational N p = true) :
      ¬(Nans.IsNan (.POS p) ∨ fN.POS p = .POS .INF ∨ fN.POS p = .NEG .INF) ∧ ¬(Nans.IsNan (.NEG p) ∨ fN.NEG p = .POS .INF ∨ fN.NEG p = .NEG .INF) := by
    have := (rational_magnitudes p).1.mp finite
    rcases p with _ | _ | _ | ⟨n, ok⟩
    case INF => exact absurd rfl this.1
    case NAN => exact absurd rfl (this.2 n ok)
    all_goals exact ⟨fun h => h.elim id (fun h => h.elim (fun h => (nomatch h)) (fun h => (nomatch h))), fun h => h.elim id (fun h => h.elim (fun h => (nomatch h)) (fun h => (nomatch h)))⟩
  have none := (truncation_has_no_result h' sx z).mp h
  have taken {cond : Prop} [Decidable cond] {a : Option (List (iN N'))} (no : ¬cond) (R : Relaxed2) :
      (if cond then a else (Spec.trunc_sat__ N N' sx z).bind fun i? => ((List.range (2 ^ N')).mapM fun i => uN.mk? N' i).bind fun us =>
        Spec.relaxed2 P R i?.toList us) = Spec.relaxed2 P R c.toList us := by
    rw [ite_eq_right no, hc, Option.bind_some, hus, Option.bind_some]
  rcases z with p | p <;> cases sx
  · refine (both P.R_trunc_u (taken ?_ _)).imp (fun x a b _ => x a b) (fun x a _ => x a)
    rintro ⟨finite, q, hq, low, high⟩
    rcases none with n | n | n | ⟨r, hr, no⟩
    · exact (not_finite finite).1 (.inl n)
    · exact (not_finite finite).1 (.inr (.inl n))
    · exact (not_finite finite).1 (.inr (.inr n))
    · cases hr.symm.trans (of_mag hq).1; exact no ⟨low, high⟩
  · refine (both P.R_trunc_s (taken ?_ _)).imp (fun x a _ b => x a b) (fun x _ a => x a)
    rintro ⟨finite, _, q, hq, low, high⟩
    rcases none with n | n | n | ⟨r, hr, no⟩
    · exact (not_finite finite).1 (.inl n)
    · exact (not_finite finite).1 (.inr (.inl n))
    · exact (not_finite finite).1 (.inr (.inr n))
    · cases hr.symm.trans (of_mag hq).1; exact no ⟨low, high⟩
  · refine (both P.R_trunc_u (taken ?_ _)).imp (fun x a b _ => x a b) (fun x a _ => x a)
    rintro ⟨finite, q, hq, low, high⟩
    rcases none with n | n | n | ⟨r, hr, no⟩
    · exact (not_finite finite).2 (.inl n)
    · exact (not_finite finite).2 (.inr (.inl n))
    · exact (not_finite finite).2 (.inr (.inr n))
    · cases hr.symm.trans (of_mag hq).2; exact no ⟨low, high⟩
  · refine (both P.R_trunc_s (taken ?_ _)).imp (fun x a _ b => x a b) (fun x _ a => x a)
    rintro ⟨finite, _, q, hq, low, high⟩
    rcases none with n | n | n | ⟨r, hr, no⟩
    · exact (not_finite finite).2 (.inl n)
    · exact (not_finite finite).2 (.inr (.inl n))
    · exact (not_finite finite).2 (.inr (.inr n))
    · cases hr.symm.trans (of_mag hq).2; exact no ⟨low, high⟩

end Wasm.Sentences
