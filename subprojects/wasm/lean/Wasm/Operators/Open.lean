import Wasm.Machine.Operators
import Wasm.Operators.Results

/-!
# What the machine does where an operator has several results

The source has a list of all results of an operator. Where a NaN has a payload that is not canonical these are all arithmetic NaNs, and for a relaxed truncation out of its range every number. The machine must not make such a list, so
`Wasm.Machine.Operators` has how many results there are and which one has which number. Here is that both have the same results: for every operator, operand and choice.
-/

namespace Wasm.Operators.Open

open Machine Machine.Results Numbers Nans Test

variable {N N' M E B M' E' B' : Nat} {P : Choices} {α β γ : Type}

/-! ## The same results -/

/-- Both are defined or neither is, and what is a result of the one is one of the other. -/
def Same (r : Option (Results α)) (l : Option (List α)) : Prop := match r, l with
  | some r, some l => ∀ a, r.Has a ↔ a ∈ l
  | none, none => True
  | _, _ => False

theorem same_list (l : Option (List α)) : Same (l.map .ofList) l := by
  cases l with
  | none => trivial
  | some l => exact fun _ => has_ofList

theorem same_one (a : α) : Same (some (.one a)) (some [a]) := fun b => by rw [has_one, List.mem_singleton]

/-- A NaN that a payload makes, by its number. -/
theorem has_nans (w : Width N M E B) (a : fN N) : (⟨2 * 2 ^ (M - 1), fun k => if k < 2 ^ (M - 1) then nan? N false (2 ^ (M - 1) + k) else nan? N true k⟩ : Results (fN N)).Has a ↔
    ∃ n ok, (a = .POS (.NAN n ok) ∨ a = .NEG (.NAN n ok)) ∧ 2 ^ (M - 1) ≤ n := by
  have half : 2 ^ M = 2 ^ (M - 1) + 2 ^ (M - 1) := by
    have := Nat.pow_succ 2 (M - 1); rw [show (M - 1).succ = M by have := w.digits_pos; omega] at this; omega
  have p := Nat.two_pow_pos (M - 1)
  constructor
  · rintro ⟨k, small, h⟩
    dsimp only at small h
    split at h
    · next low =>
      unfold nan? at h
      split at h
      · next ok => cases h; exact ⟨_, ok, .inl rfl, by omega⟩
      · cases h
    · next high =>
      unfold nan? at h
      split at h
      · next ok => cases h; exact ⟨_, ok, .inr rfl, by omega⟩
      · cases h
  · rintro ⟨n, ok, h, high⟩
    have top := (w.nan.mp ok).2
    rcases h with rfl | rfl
    · refine ⟨n - 2 ^ (M - 1), by dsimp only; omega, ?_⟩
      dsimp only
      rw [ite_eq_left (by omega), show 2 ^ (M - 1) + (n - 2 ^ (M - 1)) = n by omega, nan?, dite_eq_left ok]; rfl
    · refine ⟨n, by dsimp only; omega, ?_⟩
      dsimp only
      rw [ite_eq_right (by omega), nan?, dite_eq_left ok]; rfl

theorem anyPayload_iff {zs : List (fN N)} : anyPayload zs = true ↔ ∃ z ∈ zs, ¬Canonical z := by
  simp [anyPayload, List.any_eq_true]

/-- A number whose payload is not canonical is a NaN. -/
theorem is_nan {z : fN N} (h : ¬Canonical z) : IsNan z := by
  rcases z with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | trivial | exact absurd trivial h

/-- spec 016 FR3, FR16: the NaNs of `$nans_`, for every list of operands. -/
theorem nansOf_same (w : Width N M E B) (zs : List (fN N)) : Same (nansOf P zs) (Spec.nans_ P N zs) := by
  unfold nansOf
  split
  · next h =>
    obtain ⟨out, e, all⟩ := mem_nans (P := P) w h.1 zs
    rw [canon_eq w, e]
    intro a
    refine (has_nans w a).trans ((all a).trans ?_).symm
    have other := anyPayload_iff.mp h.2
    exact exists_congr fun n => exists_congr fun ok => and_congr_right fun _ => ⟨fun h => h.elim (fun e => Nat.le_of_eq e.symm) (·.1), fun h => .inr ⟨h, other⟩⟩
  · exact same_list _

/-- An operator whose results are the NaNs of `$nans_` for its operands where the payload of one of them is not canonical. -/
theorem computed_as (w : Width N M E B) {zs : List (fN N)} {out : Option (List (fN N))}
    (h : (∃ z ∈ zs, ¬Canonical z) → ∃ all all', Spec.nans_ P N zs = some all ∧ out = some all' ∧ ∀ z, z ∈ all' ↔ z ∈ all) : Same (computed P zs fun _ => out) out := by
  unfold computed
  split
  · next c =>
    obtain ⟨all, all', e, e', same⟩ := h (anyPayload_iff.mp c.2)
    have := nansOf_same (P := P) w zs
    rw [e] at this
    rw [e']
    cases e : nansOf P zs <;> rw [e] at this
    · exact this.elim
    · exact fun a => (this a).trans (same a).symm
  · exact same_list _

theorem computed_same (w : Width N M E B) {zs : List (fN N)} {out : Option (List (fN N))} (h : (∃ z ∈ zs, IsNan z) → out = Spec.nans_ P N zs) :
    Same (computed P zs fun _ => out) out := computed_as w fun ⟨z, hz, no⟩ => by
  obtain ⟨all, e, _⟩ := Sentences.nans_all (P := P) w zs
  exact ⟨all, all, e, (h ⟨z, hz, is_nan no⟩).trans e, fun _ => Iff.rfl⟩

theorem one_nan {z : fN N} {o : Option (List (fN N))} (h : IsNan z → o = Spec.nans_ P N [z]) : (∃ x ∈ [z], IsNan x) → o = Spec.nans_ P N [z] := by
  rintro ⟨x, hx, n⟩; rw [List.mem_singleton.mp hx] at n; exact h n

theorem two_nans {z_1 z_2 : fN N} {o : Option (List (fN N))} (h : IsNan z_1 ∨ IsNan z_2 → o = Spec.nans_ P N [z_1, z_2]) :
    (∃ x ∈ [z_1, z_2], IsNan x) → o = Spec.nans_ P N [z_1, z_2] := by
  rintro ⟨x, hx, n⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h (.inl n)
  · rw [List.mem_singleton.mp hx] at n; exact h (.inr n)

/-! ## The operators on numbers -/

section
variable (w : Width N M E B) (z z_1 z_2 z_3 : fN N)
include w

theorem fsqrt_same : Same (computed P [z] fun _ => Spec.fsqrt_ P N z) (Spec.fsqrt_ P N z) := computed_same w (one_nan fsqrt_nan)
theorem fceil_same : Same (computed P [z] fun _ => Spec.fceil_ P N z) (Spec.fceil_ P N z) := computed_same w (one_nan fceil_nan)
theorem ffloor_same : Same (computed P [z] fun _ => Spec.ffloor_ P N z) (Spec.ffloor_ P N z) := computed_same w (one_nan ffloor_nan)
theorem ftrunc_same : Same (computed P [z] fun _ => Spec.ftrunc_ P N z) (Spec.ftrunc_ P N z) := computed_same w (one_nan ftrunc_nan)
theorem fnearest_same : Same (computed P [z] fun _ => Spec.fnearest_ P N z) (Spec.fnearest_ P N z) := computed_same w (one_nan fnearest_nan)
theorem fadd_same : Same (computed P [z_1, z_2] fun _ => Spec.fadd_ P N z_1 z_2) (Spec.fadd_ P N z_1 z_2) := computed_same w (two_nans fadd_nan)
theorem fsub_same : Same (computed P [z_1, z_2] fun _ => Spec.fsub_ P N z_1 z_2) (Spec.fsub_ P N z_1 z_2) := computed_same w (two_nans fsub_nan)
theorem fmul_same : Same (computed P [z_1, z_2] fun _ => Spec.fmul_ P N z_1 z_2) (Spec.fmul_ P N z_1 z_2) := computed_same w (two_nans fmul_nan)
theorem fdiv_same : Same (computed P [z_1, z_2] fun _ => Spec.fdiv_ P N z_1 z_2) (Spec.fdiv_ P N z_1 z_2) := computed_same w (two_nans fdiv_nan)
theorem fmin_same : Same (computed P [z_1, z_2] fun _ => Spec.fmin_ P N z_1 z_2) (Spec.fmin_ P N z_1 z_2) := computed_same w (two_nans fmin_nan)
theorem fmax_same : Same (computed P [z_1, z_2] fun _ => Spec.fmax_ P N z_1 z_2) (Spec.fmax_ P N z_1 z_2) := computed_same w (two_nans fmax_nan)

/-- The relaxed multiplication and addition gives a NaN where an operand is one, whether it rounds once or twice. -/
theorem madd_nan {z_1 z_2 z_3 : fN N} (h : IsNan z_1 ∨ IsNan z_2 ∨ IsNan z_3) {out : List (fN N)} (e : Spec.frelaxed_madd_ P N z_1 z_2 z_3 = some out) : ∀ z ∈ out, IsNan z := by
  have nans {zs all : List (fN N)} (e : Spec.nans_ P N zs = some all) : ∀ z ∈ all, IsNan z := fun z hz => by
    obtain ⟨all', e', m⟩ := Sentences.nans_all (P := P) w zs
    rw [e] at e'; cases e'
    obtain ⟨_, _, h | ⟨_, h⟩, _⟩ := (m z).mp hz <;> rw [h] <;> trivial
  simp only [Spec.frelaxed_madd_, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨fs, hfs, fss, hfss, once, h_once, e⟩ := e
  have twice : ∀ z ∈ Spec.concat_ fss, IsNan z := fun z hz => by
    rw [concat_eq] at hz
    obtain ⟨ys, hy, hz⟩ := List.mem_flatten.mp hz
    obtain ⟨f, hf, e⟩ := Sentences.mapM_from hfss ys hy
    have nan : IsNan f ∨ IsNan z_3 := by
      rcases h with h | h | h
      · exact .inl (nans ((fmul_nan (.inl h)).symm.trans hfs) f hf)
      · exact .inl (nans ((fmul_nan (.inr h)).symm.trans hfs) f hf)
      · exact .inr h
    exact nans ((fadd_nan nan).symm.trans e) z hz
  have fused := nans ((fma_nan h).symm.trans h_once)
  rcases R : P.R_fmadd with ⟨i, rfl | rfl⟩ <;> rw [R] at e <;> unfold Spec.relaxed2 at e <;> split at e <;> cases e <;> assumption

theorem madd_as (digits : 2 ≤ M) (h : ∃ z ∈ [z_1, z_2, z_3], ¬Canonical z) :
    ∃ all all', Spec.nans_ P N [z_1, z_2, z_3] = some all ∧ Spec.frelaxed_madd_ P N z_1 z_2 z_3 = some all' ∧ ∀ z, z ∈ all' ↔ z ∈ all := by
  obtain ⟨x, hx, no⟩ := h
  have nan : IsNan z_1 ∨ IsNan z_2 ∨ IsNan z_3 := by
    have n := is_nan no
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [n]
  obtain ⟨out, e, ⟨z, rfl, n⟩ | ⟨all, hall, same⟩⟩ := Sentences.madd_gives (P := P) w digits z_1 z_2 z_3
  · exact absurd (madd_nan w nan e z (by simp)) n
  · exact ⟨all, out, hall, e, same⟩

theorem madd_same (digits : 2 ≤ M) : Same (computed P [z_1, z_2, z_3] fun _ => Spec.frelaxed_madd_ P N z_1 z_2 z_3) (Spec.frelaxed_madd_ P N z_1 z_2 z_3) :=
  computed_as w (madd_as w z_1 z_2 z_3 digits)

theorem nmadd_same (digits : 2 ≤ M) : Same (computed P [z_1, z_2, z_3] fun _ => Spec.frelaxed_nmadd_ P N z_1 z_2 z_3) (Spec.frelaxed_nmadd_ P N z_1 z_2 z_3) := by
  have canonical : Canonical (Spec.fminus_ N z_1) ↔ Canonical z_1 := by rw [← canonical_iff w, ← canonical_iff w, Symmetric.canonical_minus]
  have same : Spec.nans_ P N [z_1, z_2, z_3] = Spec.nans_ P N [Spec.fminus_ N z_1, z_2, z_3] := Symmetric.nans_congr (by simp [Symmetric.canonical_minus])
  refine computed_as w fun ⟨x, hx, no⟩ => ?_
  rw [same]
  refine madd_as w _ z_2 z_3 digits ?_
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨_, List.mem_cons_self, fun h => no (canonical.mp h)⟩
  · exact ⟨x, List.mem_cons_of_mem _ hx, no⟩

/-- The relaxed minimum and maximum of a NaN and another number: `$nans_`, or one of the two operands. -/
theorem relaxedOf_same (R : Relaxed4) {third : fN N} {out : Option (List (fN N))}
    (h_third : (match z_1 with | .POS (.NAN ..) | .NEG (.NAN ..) => some (Results.one z_2) | _ => some (Results.one z_1)) = some (.one third))
    (h : IsNan z_1 ∨ IsNan z_2 → out = (Spec.nans_ P N [z_1, z_2]).bind fun fs => Spec.relaxed4 P R fs [z_1] [z_2] [third]) :
    Same (relaxedOf P R z_1 z_2 fun _ => out) out := by
  unfold relaxedOf
  split
  · next c =>
    obtain ⟨x, hx, no⟩ := anyPayload_iff.mp c.2
    have nan : IsNan z_1 ∨ IsNan z_2 := by
      have n := is_nan no
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [n]
    obtain ⟨all, hall, _⟩ := Sentences.nans_all (P := P) w [z_1, z_2]
    have first := nansOf_same (P := P) w [z_1, z_2]
    rw [h nan]
    rw [hall] at first ⊢
    obtain ⟨i, hi⟩ := R
    simp only [Option.bind_some, Spec.relaxed4, c.1, ite_true]
    rcases hi with ((rfl | rfl) | rfl) | rfl
    · exact first
    · exact same_one z_1
    · exact same_one z_2
    · show Same (match z_1 with | .POS (.NAN ..) | .NEG (.NAN ..) => some (Results.one z_2) | _ => some (Results.one z_1)) _
      rw [h_third]
      exact same_one third
  · exact same_list _

omit w in
/-- The one that is no NaN, if one is not. -/
theorem third_operand : ∃ third, (match z_1 with | .POS (.NAN ..) | .NEG (.NAN ..) => some (Results.one z_2) | _ => some (Results.one z_1)) = some (.one third) ∧ (IsNan z_1 ∨ IsNan z_2 →
    Spec.frelaxed_min_ P N z_1 z_2 = (Spec.nans_ P N [z_1, z_2]).bind (fun fs => Spec.relaxed4 P P.R_fmin fs [z_1] [z_2] [third]) ∧
    Spec.frelaxed_max_ P N z_1 z_2 = (Spec.nans_ P N [z_1, z_2]).bind (fun fs => Spec.relaxed4 P P.R_fmax fs [z_1] [z_2] [third])) := by
  by_cases h_1 : IsNan z_1
  · refine ⟨z_2, ?_, fun h => ?_⟩
    · rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h_1
    · rw [← fmin_nan h]
      constructor
      · rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h_1
      · rw [(fmin_nan h).trans (fmax_nan h).symm]; rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h_1
  · refine ⟨z_1, ?_, fun h => ?_⟩
    · rcases z_1 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | exact absurd trivial h_1
    · have h_2 := h.resolve_left h_1
      rw [← fmin_nan h]
      constructor
      · rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exact absurd trivial h_1; done) | skip
        all_goals rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h_2
      · rw [(fmin_nan h).trans (fmax_nan h).symm]
        rcases z_1 with (_ | ⟨_ | _, _⟩ | _ | _) | (_ | ⟨_ | _, _⟩ | _ | _) <;> first | (exact absurd trivial h_1; done) | skip
        all_goals rcases z_2 with (_ | _ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases h_2

theorem relaxed_min_same : Same (relaxedOf P P.R_fmin z_1 z_2 fun _ => Spec.frelaxed_min_ P N z_1 z_2) (Spec.frelaxed_min_ P N z_1 z_2) := by
  obtain ⟨third, e, h⟩ := third_operand (P := P) z_1 z_2
  exact relaxedOf_same w z_1 z_2 _ e fun n => (h n).1

theorem relaxed_max_same : Same (relaxedOf P P.R_fmax z_1 z_2 fun _ => Spec.frelaxed_max_ P N z_1 z_2) (Spec.frelaxed_max_ P N z_1 z_2) := by
  obtain ⟨third, e, h⟩ := third_operand (P := P) z_1 z_2
  exact relaxedOf_same w z_1 z_2 _ e fun n => (h n).2

end

/-- spec 016 FR3, FR16: every operator with one operand. -/
theorem unop_same (nt : NumType) (op : UnOp nt) (c : Num_ nt) : Same (unop P nt op c) (Spec.unop_ P nt op c) := by
  cases nt with
  | I32 => exact same_list _
  | I64 => exact same_list _
  | F32 => cases op with
    | ABS => exact same_list (Spec.unop_ P .F32 .ABS c)
    | NEG => exact same_list (Spec.unop_ P .F32 .NEG c)
    | SQRT => exact fsqrt_same width_32 c
    | CEIL => exact fceil_same width_32 c
    | FLOOR => exact ffloor_same width_32 c
    | TRUNC => exact ftrunc_same width_32 c
    | NEAREST => exact fnearest_same width_32 c
  | F64 => cases op with
    | ABS => exact same_list (Spec.unop_ P .F64 .ABS c)
    | NEG => exact same_list (Spec.unop_ P .F64 .NEG c)
    | SQRT => exact fsqrt_same width_64 c
    | CEIL => exact fceil_same width_64 c
    | FLOOR => exact ffloor_same width_64 c
    | TRUNC => exact ftrunc_same width_64 c
    | NEAREST => exact fnearest_same width_64 c

/-- spec 016 FR3, FR16: every operator with two operands. -/
theorem binop_same (nt : NumType) (op : BinOp nt) (c_1 c_2 : Num_ nt) : Same (binop P nt op c_1 c_2) (Spec.binop_ P nt op c_1 c_2) := by
  cases nt with
  | I32 => exact same_list _
  | I64 => exact same_list _
  | F32 => cases op with
    | ADD => exact fadd_same width_32 c_1 c_2
    | SUB => exact fsub_same width_32 c_1 c_2
    | MUL => exact fmul_same width_32 c_1 c_2
    | DIV => exact fdiv_same width_32 c_1 c_2
    | MIN => exact fmin_same width_32 c_1 c_2
    | MAX => exact fmax_same width_32 c_1 c_2
    | COPYSIGN => exact same_list (Spec.binop_ P .F32 .COPYSIGN c_1 c_2)
  | F64 => cases op with
    | ADD => exact fadd_same width_64 c_1 c_2
    | SUB => exact fsub_same width_64 c_1 c_2
    | MUL => exact fmul_same width_64 c_1 c_2
    | DIV => exact fdiv_same width_64 c_1 c_2
    | MIN => exact fmin_same width_64 c_1 c_2
    | MAX => exact fmax_same width_64 c_1 c_2
    | COPYSIGN => exact same_list (Spec.binop_ P .F64 .COPYSIGN c_1 c_2)

/-- A number of another width, where a NaN with a payload gets any payload. -/
theorem resized_same (w' : Width N' M' E' B') {z : fN N} {out : Option (List (fN N'))}
    (h : IsNan z → out = Spec.nans_ P N' (if Canonical z then [] else [.POS (.NAN 1 (one_ok w'))])) : Same (resized P N' z fun _ => out) out := by
  unfold resized
  split
  · next c =>
    obtain ⟨x, hx, no⟩ := anyPayload_iff.mp c.2
    obtain rfl := List.mem_singleton.mp hx
    rw [h (is_nan no), ite_eq_right no, show nan? N' false 1 = some (.POS (.NAN 1 (one_ok w'))) from dite_eq_left (one_ok w')]
    exact nansOf_same w' _
  · exact same_list _

theorem promote_same (w' : Width N' M' E' B') (z : fN N) : Same (resized P N' z fun _ => Spec.promote__ P N N' z) (Spec.promote__ P N N' z) := resized_same w' fun n => (promote_nan w' n).1
theorem demote_same (w' : Width N' M' E' B') (z : fN N) : Same (resized P N' z fun _ => Spec.demote__ P N N' z) (Spec.demote__ P N N' z) := resized_same w' fun n => (promote_nan w' n).2

/-- spec 016 FR3, FR16: every conversion of a number. -/
theorem cvtop_same (nt_1 nt_2 : NumType) (op : CvtOp nt_1 nt_2) (c : Num_ nt_1) : Same (cvtop P nt_1 nt_2 op c) (Spec.cvtop__ P nt_1 nt_2 op c) := by
  cases nt_1 <;> cases nt_2
  case F32.F64 => cases op with
    | PROMOTE _ => exact promote_same width_64 c
    | DEMOTE _ => exact demote_same width_64 c
  case F64.F32 => cases op with
    | PROMOTE _ => exact promote_same width_32 c
    | DEMOTE _ => exact demote_same width_32 c
  all_goals exact same_list _

/-- With the first choice a relaxed truncation is what it is in the deterministic profile. -/
theorem first_truncation (h : 1 ≤ N') {sx : Sx} (z : fN N) (c : ¬(P.ND = true ∧ (truncation P sx).i ≠ 0)) :
    Spec.relaxed_trunc__ P N N' sx z = (Spec.trunc_sat__ N N' sx z).map Option.toList := by
  have first {X : Type} (R : Relaxed2) (hR : ¬(P.ND = true ∧ R.i ≠ 0)) (a b : X) : Spec.relaxed2 P R a b = some a := by
    by_cases nd : P.ND = true
    · have zero : R.i = 0 := Classical.byContradiction fun n => hR ⟨nd, n⟩
      simp [Spec.relaxed2, nd, zero]
    · simp [Spec.relaxed2, nd]
  have det {X : Type} (R : Relaxed2) (a b : X) : Spec.relaxed2 { P with ND := false } R a b = some a := by simp [Spec.relaxed2]
  rw [← Sentences.relaxed_trunc_is_sat (P := { P with ND := false }) (by simp) h sx z]
  cases sx
  · cases z <;> simp only [Spec.relaxed_trunc__, first P.R_trunc_u c, det]
  · cases z <;> simp only [Spec.relaxed_trunc__, first P.R_trunc_s c, det]

/-- spec 016 FR3, FR16: the relaxed truncation, for every number and every choice. -/
theorem relaxedTrunc_same (h : 1 ≤ N') (sx : Sx) (z : fN N) : Same (relaxedTrunc P N N' sx z) (Spec.relaxed_trunc__ P N N' sx z) := by
  unfold relaxedTrunc
  by_cases c : P.ND = true ∧ (truncation P sx).i ≠ 0
  · rw [ite_eq_left c]
    -- Only the choice for this sign counts.
    obtain ⟨R, hR, same⟩ : ∃ R : Relaxed2, R.i = 1 ∧ Spec.relaxed_trunc__ P N N' sx z = Spec.relaxed_trunc__ { P with R_trunc_u := R, R_trunc_s := R } N N' sx z :=
      ⟨truncation P sx, (truncation P sx).h.resolve_left c.2, by cases sx <;> cases z <;> rfl⟩
    obtain ⟨t, ht⟩ := trunc_defined h sx z
    rw [same, ht]
    cases t with
    | some i => rw [Sentences.relaxed_trunc_depends ht]; exact same_one i
    | none =>
      obtain ⟨out, e, all⟩ := (Sentences.relaxed_trunc_out_of_range (P := { P with R_trunc_u := R, R_trunc_s := R }) h sx ht).1 c.1 hR hR
      rw [e]
      exact fun a => ⟨fun _ => all a, fun _ => ⟨a.toNat, a.isLt, by simp⟩⟩
  · rw [ite_eq_right c, first_truncation h z c]
    cases Spec.trunc_sat__ N N' sx z with
    | none => trivial
    | some i? => exact fun _ => has_ofList

/-! ## The operators on vectors -/

theorem setproduct2_eq (a : α) (ls : List (List α)) : Spec.setproduct2_ a ls = ls.map (a :: ·) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [Spec.setproduct2_, ih]; rfl

theorem mem_setproduct1 {as : List α} {ls : List (List α)} {l : List α} : l ∈ Spec.setproduct1_ as ls ↔ ∃ a ∈ as, ∃ rest ∈ ls, l = a :: rest := by
  induction as with
  | nil => simp [Spec.setproduct1_]
  | cons a as ih =>
    rw [Spec.setproduct1_, List.mem_append, ih, setproduct2_eq]
    simp only [List.mem_map, List.mem_cons, exists_eq_or_imp]
    exact or_congr_left ⟨fun ⟨r, h, e⟩ => ⟨r, h, e.symm⟩, fun ⟨r, h, e⟩ => ⟨r, h, e.symm⟩⟩

theorem length_setproduct : ∀ {ls : List (List α)} {as : List α}, as ∈ Spec.setproduct_ ls → as.length = ls.length
  | [], as, h => by simp [Spec.setproduct_] at h; simp [h]
  | l :: ls, as, h => by
    obtain ⟨a, _, rest, hr, rfl⟩ := mem_setproduct1.mp h
    simp [length_setproduct hr]

/-- Lists that have the results of these, side by side. -/
def SameEach : List (Results α) → List (List α) → Prop
  | [], [] => True
  | r :: rs, l :: ls => (∀ a, r.Has a ↔ a ∈ l) ∧ SameEach rs ls
  | _, _ => False

theorem each_same : ∀ {rs : List (Results α)} {ls : List (List α)}, SameEach rs ls → ∀ as, (each rs).Has as ↔ as ∈ Spec.setproduct_ ls
  | [], [], _, as => by rw [has_each]; cases as <;> simp [OneOfEach, Spec.setproduct_]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | r :: rs, l :: ls, h, as => by
    rw [has_each, Spec.setproduct_, mem_setproduct1]
    cases as with
    | nil => simp [OneOfEach]
    | cons a as =>
      rw [OneOfEach, ← has_each, each_same h.2, h.1]
      constructor
      · rintro ⟨x, y⟩; exact ⟨a, x, as, y, rfl⟩
      · rintro ⟨_, x, _, y, e⟩; cases e; exact ⟨x, y⟩

theorem same_append : ∀ {rs rs' : List (Results α)} {ls ls' : List (List α)}, SameEach rs ls → SameEach rs' ls' → SameEach (rs ++ rs') (ls ++ ls')
  | [], _, [], _, _, h' => h'
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, same_append h.2 h'⟩

theorem same_replicate (a : α) : ∀ n, SameEach (List.replicate n (Results.one a)) (List.replicate n [a])
  | 0 => trivial
  | n + 1 => ⟨same_one a, same_replicate a n⟩

/-- The results of lanes, each by an operator that is the same. -/
theorem mapM_same {f : γ → Option (Results α)} {g : γ → Option (List α)} (h : ∀ c, Same (f c) (g c)) :
    ∀ cs : List γ, (cs.mapM f = none ∧ cs.mapM g = none) ∨ ∃ rs ls, cs.mapM f = some rs ∧ cs.mapM g = some ls ∧ SameEach rs ls ∧ ls.length = cs.length
  | [] => .inr ⟨[], [], rfl, rfl, trivial, rfl⟩
  | c :: cs => by
    have hc := h c
    simp only [List.mapM_cons, Option.bind_eq_bind]
    cases e_1 : f c with
    | none => cases e_2 : g c with
      | none => exact .inl ⟨rfl, rfl⟩
      | some l => rw [e_1, e_2] at hc; exact hc.elim
    | some r => cases e_2 : g c with
      | none => rw [e_1, e_2] at hc; exact hc.elim
      | some l =>
        rw [e_1, e_2] at hc
        rcases mapM_same h cs with ⟨n_1, n_2⟩ | ⟨rs, ls, s_1, s_2, each, len⟩
        · exact .inl ⟨by rw [n_1]; rfl, by rw [n_2]; rfl⟩
        · exact .inr ⟨r :: rs, l :: ls, by rw [s_1]; rfl, by rw [s_2]; rfl, ⟨hc, each⟩, by simp [len]⟩

theorem same_of {r : Results α} {l : Option (List α)} {vs : List α} (e : l = some vs) (h : ∀ a, r.Has a ↔ a ∈ vs) : Same (some r) l := by subst e; exact h

/-- The vectors of one result for each lane are those that the source lists, which has all of them where there are as many lanes as the shape says. -/
theorem ofLanes_same (sh : Shape) {rs : List (Results (Lane_ (Spec.lanetype sh)))} {ls : List (List (Lane_ (Spec.lanetype sh)))} (h : SameEach rs ls)
    (len : ls.length = (Spec.dim sh).i) : Same (some (ofLanes sh rs)) ((Spec.setproduct_ ls).mapM fun cs => Spec.inv_lanes_ sh cs) := by
  obtain ⟨vs, e, all⟩ := Nans.mapM_all (f := fun cs => Spec.inv_lanes_ sh cs) (xs := Spec.setproduct_ ls) fun cs hcs => by
    obtain ⟨v, hv⟩ := (Sentences.lanes_are_bijective sh).2.1 cs (by rw [length_setproduct hcs, len])
    exact ⟨v, lanes_iff.mp hv⟩
  refine same_of e fun v => Iff.trans ⟨?_, ?_⟩ (all v).symm
  · rintro ⟨k, small, hk⟩
    obtain ⟨cs, hcs, hv⟩ := Option.bind_eq_some_iff.mp hk
    exact ⟨cs, (each_same h cs).mp ⟨k, small, hcs⟩, hv⟩
  · rintro ⟨cs, hcs, hv⟩
    obtain ⟨k, small, hk⟩ := (each_same h cs).mpr hcs
    exact ⟨k, small, Option.bind_eq_some_iff.mpr ⟨cs, hk, hv⟩⟩

/-- An operator lane by lane. -/
theorem lanes_same (sh : Shape) {f : γ → Option (Results (Lane_ (Spec.lanetype sh)))} {g : γ → Option (List (Lane_ (Spec.lanetype sh)))} (h : ∀ c, Same (f c) (g c)) (cs : List γ)
    (len : cs.length = (Spec.dim sh).i) :
    Same ((cs.mapM f).bind fun rs => some (ofLanes sh rs)) ((cs.mapM g).bind fun ls => (Spec.setproduct_ ls).mapM fun cs => Spec.inv_lanes_ sh cs) := by
  rcases mapM_same h cs with ⟨n_1, n_2⟩ | ⟨rs, ls, s_1, s_2, each, l⟩
  · rw [n_1, n_2]; trivial
  · rw [s_1, s_2]; exact ofLanes_same sh each (l.trans len)

theorem lanes1_same (sh : Shape) {f : Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))} {g : Lane_ (Spec.lanetype sh) → Option (List (Lane_ (Spec.lanetype sh)))}
    (h : ∀ c, Same (f c) (g c)) (v : V128) :
    Same (lanes1 sh f v) ((Spec.lanes_ sh v).bind fun cs => (cs.mapM g).bind fun ls => (Spec.setproduct_ ls).mapM fun cs => Spec.inv_lanes_ sh cs) := by
  obtain ⟨cs, e, len⟩ := lanes_isSome sh v
  unfold lanes1
  simp only [Option.bind_eq_bind, e, Option.bind_some]
  exact lanes_same sh h cs len

theorem lanes2_same (sh : Shape) {f : Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))}
    {g : Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Option (List (Lane_ (Spec.lanetype sh)))} (h : ∀ a b, Same (f a b) (g a b)) (v_1 v_2 : V128) :
    Same (lanes2 sh f v_1 v_2) ((Spec.lanes_ sh v_1).bind fun lanes => (Spec.lanes_ sh v_2).bind fun lanes_1 => if lanes.length = lanes_1.length then
      ((List.zip lanes lanes_1).mapM fun (c_1, c_2) => g c_1 c_2).bind fun ls => (Spec.setproduct_ ls).mapM fun cs => Spec.inv_lanes_ sh cs else none) := by
  obtain ⟨cs_1, e_1, l_1⟩ := lanes_isSome sh v_1
  obtain ⟨cs_2, e_2, l_2⟩ := lanes_isSome sh v_2
  unfold lanes2
  simp only [Option.bind_eq_bind, e_1, e_2, Option.bind_some, l_1, l_2, ite_true]
  exact lanes_same sh (f := fun (c_1, c_2) => f c_1 c_2) (g := fun (c_1, c_2) => g c_1 c_2) (fun c => h c.1 c.2) (List.zip cs_1 cs_2)
    (by rw [List.length_zip, l_1, l_2, Nat.min_self])

theorem lanes3_same (sh : Shape) {f : Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))}
    {g : Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Option (List (Lane_ (Spec.lanetype sh)))} (h : ∀ a b c, Same (f a b c) (g a b c)) (v_1 v_2 v_3 : V128) :
    Same (lanes3 sh f v_1 v_2 v_3) ((Spec.lanes_ sh v_1).bind fun lanes => (Spec.lanes_ sh v_2).bind fun lanes_1 => (Spec.lanes_ sh v_3).bind fun lanes_2 =>
      if lanes.length = lanes_1.length ∧ lanes.length = lanes_2.length then
        ((List.zip lanes (List.zip lanes_1 lanes_2)).mapM fun (c_1, c_2, c_3) => g c_1 c_2 c_3).bind fun ls => (Spec.setproduct_ ls).mapM fun cs => Spec.inv_lanes_ sh cs else none) := by
  obtain ⟨cs_1, e_1, l_1⟩ := lanes_isSome sh v_1
  obtain ⟨cs_2, e_2, l_2⟩ := lanes_isSome sh v_2
  obtain ⟨cs_3, e_3, l_3⟩ := lanes_isSome sh v_3
  unfold lanes3
  simp only [Option.bind_eq_bind, e_1, e_2, e_3, Option.bind_some, l_1, l_2, l_3, and_self, ite_true]
  exact lanes_same sh (f := fun (c_1, c_2, c_3) => f c_1 c_2 c_3) (g := fun (c_1, c_2, c_3) => g c_1 c_2 c_3) (fun c => h c.1 c.2.1 c.2.2) (List.zip cs_1 (List.zip cs_2 cs_3))
    (by rw [List.length_zip, List.length_zip, l_1, l_2, l_3, Nat.min_self, Nat.min_self])

-- The lanes of a vector are not to be computed where two sides are compared.
attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ Spec.setproduct_ computed relaxedOf ofLanes

/-- spec 016 FR3, FR16: every operator with one vector. -/
theorem vunop_same (sh : Shape) (op : VUnOp sh) (v : V128) : Same (vunop P sh op v) (Spec.vunop_ P sh op v) := by
  obtain ⟨lt, M, h⟩ := sh
  cases lt with
  | I32 | I64 | I8 | I16 => exact same_list _
  | F32 =>
    cases op with
    | ABS => exact lanes1_same (.X .F32 M h) (fun c => same_list (some (Spec.fabs_ 32 c))) v
    | NEG => exact lanes1_same (.X .F32 M h) (fun c => same_list (some (Spec.fneg_ 32 c))) v
    | SQRT => exact lanes1_same (.X .F32 M h) (fsqrt_same width_32) v
    | CEIL => exact lanes1_same (.X .F32 M h) (fceil_same width_32) v
    | FLOOR => exact lanes1_same (.X .F32 M h) (ffloor_same width_32) v
    | TRUNC => exact lanes1_same (.X .F32 M h) (ftrunc_same width_32) v
    | NEAREST => exact lanes1_same (.X .F32 M h) (fnearest_same width_32) v
  | F64 =>
    cases op with
    | ABS => exact lanes1_same (.X .F64 M h) (fun c => same_list (some (Spec.fabs_ 64 c))) v
    | NEG => exact lanes1_same (.X .F64 M h) (fun c => same_list (some (Spec.fneg_ 64 c))) v
    | SQRT => exact lanes1_same (.X .F64 M h) (fsqrt_same width_64) v
    | CEIL => exact lanes1_same (.X .F64 M h) (fceil_same width_64) v
    | FLOOR => exact lanes1_same (.X .F64 M h) (ffloor_same width_64) v
    | TRUNC => exact lanes1_same (.X .F64 M h) (ftrunc_same width_64) v
    | NEAREST => exact lanes1_same (.X .F64 M h) (fnearest_same width_64) v

/-- spec 016 FR3, FR16: every operator with two vectors. -/
theorem vbinop_same (sh : Shape) (op : VBinOp sh) (v_1 v_2 : V128) : Same (vbinop P sh op v_1 v_2) (Spec.vbinop_ P sh op v_1 v_2) := by
  obtain ⟨lt, M, h⟩ := sh
  cases lt with
  | I32 | I64 | I8 | I16 => exact same_list _
  | F32 =>
    cases op with
    | ADD => exact lanes2_same (.X .F32 M h) (fadd_same width_32) v_1 v_2
    | SUB => exact lanes2_same (.X .F32 M h) (fsub_same width_32) v_1 v_2
    | MUL => exact lanes2_same (.X .F32 M h) (fmul_same width_32) v_1 v_2
    | DIV => exact lanes2_same (.X .F32 M h) (fdiv_same width_32) v_1 v_2
    | MIN => exact lanes2_same (.X .F32 M h) (fmin_same width_32) v_1 v_2
    | MAX => exact lanes2_same (.X .F32 M h) (fmax_same width_32) v_1 v_2
    | PMIN => exact lanes2_same (.X .F32 M h) (fun a b => same_list (Spec.fpmin_ 32 a b)) v_1 v_2
    | PMAX => exact lanes2_same (.X .F32 M h) (fun a b => same_list (Spec.fpmax_ 32 a b)) v_1 v_2
    | RELAXED_MIN => exact lanes2_same (.X .F32 M h) (relaxed_min_same width_32) v_1 v_2
    | RELAXED_MAX => exact lanes2_same (.X .F32 M h) (relaxed_max_same width_32) v_1 v_2
  | F64 =>
    cases op with
    | ADD => exact lanes2_same (.X .F64 M h) (fadd_same width_64) v_1 v_2
    | SUB => exact lanes2_same (.X .F64 M h) (fsub_same width_64) v_1 v_2
    | MUL => exact lanes2_same (.X .F64 M h) (fmul_same width_64) v_1 v_2
    | DIV => exact lanes2_same (.X .F64 M h) (fdiv_same width_64) v_1 v_2
    | MIN => exact lanes2_same (.X .F64 M h) (fmin_same width_64) v_1 v_2
    | MAX => exact lanes2_same (.X .F64 M h) (fmax_same width_64) v_1 v_2
    | PMIN => exact lanes2_same (.X .F64 M h) (fun a b => same_list (Spec.fpmin_ 64 a b)) v_1 v_2
    | PMAX => exact lanes2_same (.X .F64 M h) (fun a b => same_list (Spec.fpmax_ 64 a b)) v_1 v_2
    | RELAXED_MIN => exact lanes2_same (.X .F64 M h) (relaxed_min_same width_64) v_1 v_2
    | RELAXED_MAX => exact lanes2_same (.X .F64 M h) (relaxed_max_same width_64) v_1 v_2

/-- spec 016 FR3, FR16: every operator with three vectors. -/
theorem vternop_same (sh : Shape) (op : VTernOp sh) (v_1 v_2 v_3 : V128) : Same (vternop P sh op v_1 v_2 v_3) (Spec.vternop_ P sh op v_1 v_2 v_3) := by
  obtain ⟨lt, M, h⟩ := sh
  cases lt with
  | I32 | I64 | I8 | I16 => exact same_list _
  | F32 =>
    cases op with
    | RELAXED_MADD => exact lanes3_same (.X .F32 M h) (fun a b c => madd_same width_32 a b c (by decide)) v_1 v_2 v_3
    | RELAXED_NMADD => exact lanes3_same (.X .F32 M h) (fun a b c => nmadd_same width_32 a b c (by decide)) v_1 v_2 v_3
  | F64 =>
    cases op with
    | RELAXED_MADD => exact lanes3_same (.X .F64 M h) (fun a b c => madd_same width_64 a b c (by decide)) v_1 v_2 v_3
    | RELAXED_NMADD => exact lanes3_same (.X .F64 M h) (fun a b c => nmadd_same width_64 a b c (by decide)) v_1 v_2 v_3

/-- spec 016 FR3, FR16: every conversion of a lane. -/
theorem convertLane_same (sh_1 sh_2 : Shape) (op : VCvtOp sh_1 sh_2) (c : Lane_ (Spec.lanetype sh_1)) : Same (convertLane P sh_1 sh_2 op c) (Spec.lcvtop__ P sh_1 sh_2 op c) := by
  obtain ⟨lt_1, M_1, h_1⟩ := sh_1
  obtain ⟨lt_2, M_2, h_2⟩ := sh_2
  cases lt_1 <;> cases lt_2
  case F32.F64 => cases op with
    | DEMOTE zero _ => cases zero; exact demote_same width_64 c
    | PROMOTE_LOW _ => exact promote_same width_64 c
  case F64.F32 => cases op with
    | DEMOTE zero _ => cases zero; exact demote_same width_32 c
    | PROMOTE_LOW _ => exact promote_same width_32 c
  case F32.I32 => cases op with
    | TRUNC_SAT sx zero? h => exact same_list (Spec.lcvtop__ P (.X .F32 M_1 h_1) (.X .I32 M_2 h_2) (VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h) c)
    | RELAXED_TRUNC sx _ _ => exact relaxedTrunc_same (N' := 32) (by decide) sx c
  case F32.I64 => cases op with
    | TRUNC_SAT sx zero? h => exact same_list (Spec.lcvtop__ P (.X .F32 M_1 h_1) (.X .I64 M_2 h_2) (VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h) c)
    | RELAXED_TRUNC sx _ _ => exact relaxedTrunc_same (N' := 64) (by decide) sx c
  case F64.I32 => cases op with
    | TRUNC_SAT sx zero? h => exact same_list (Spec.lcvtop__ P (.X .F64 M_1 h_1) (.X .I32 M_2 h_2) (VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h) c)
    | RELAXED_TRUNC sx _ _ => exact relaxedTrunc_same (N' := 32) (by decide) sx c
  case F64.I64 => cases op with
    | TRUNC_SAT sx zero? h => exact same_list (Spec.lcvtop__ P (.X .F64 M_1 h_1) (.X .I64 M_2 h_2) (VCvtOp.Fnn_Inn.TRUNC_SAT sx zero? h) c)
    | RELAXED_TRUNC sx _ _ => exact relaxedTrunc_same (N' := 64) (by decide) sx c
  all_goals first
    | exact same_list _
    | exact nomatch op

end Wasm.Operators.Open
