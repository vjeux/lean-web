import Wasm.Steps.Types
import Wasm.Steps.Vectors

/-!
# References, locals and globals

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-- The values on a stack of which the first one is a reference. -/
theorem one_ref (vs : List Val) : (∃ (r : Ref) (below : List Val), vs = r.toVal :: below) ∨ ∀ (r : Ref) (below : List Val), vs ≠ r.toVal :: below := by
  rcases vs with _ | ⟨v, vs⟩
  · exact .inr (by simp)
  · cases v with
    | CONST nt n => exact .inr fun r b h => by cases r <;> cases h
    | VCONST vt n => exact .inr fun r b h => by cases r <;> cases h
    | REF_I31_NUM i => exact .inl ⟨.REF_I31_NUM i, vs, rfl⟩
    | REF_NULL_ADDR => exact .inl ⟨.REF_NULL_ADDR, vs, rfl⟩
    | REF_STRUCT_ADDR a => exact .inl ⟨.REF_STRUCT_ADDR a, vs, rfl⟩
    | REF_ARRAY_ADDR a => exact .inl ⟨.REF_ARRAY_ADDR a, vs, rfl⟩
    | REF_FUNC_ADDR a => exact .inl ⟨.REF_FUNC_ADDR a, vs, rfl⟩
    | REF_EXN_ADDR a => exact .inl ⟨.REF_EXN_ADDR a, vs, rfl⟩
    | REF_HOST_ADDR a => exact .inl ⟨.REF_HOST_ADDR a, vs, rfl⟩
    | REF_EXTERN r => exact .inl ⟨.REF_EXTERN r, vs, rfl⟩

@[simp] theorem ref?_toVal (r : Ref) : ref? r.toVal = some r := by cases r <;> rfl
@[simp] theorem isRef_toVal (r : Ref) : isRef r.toVal = true := by cases r <;> rfl

theorem toVal_inj {r q : Ref} (h : r.toVal = q.toVal) : r = q := Option.some.inj (by rw [← ref?_toVal r, h, ref?_toVal])

theorem ref?_some {v : Val} {r : Ref} (h : ref? v = some r) : v = r.toVal := by
  cases v <;> simp only [ref?, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

@[simp] theorem toInstr_of_toVal (r : Ref) : r.toVal.toInstr = r.toInstr := by cases r <;> rfl

/-- One reference, as what a rule gives. -/
theorem code_ref (r : Ref) : valueCode [r.toVal] = [r.toInstr] := by simp [valueCode]

theorem toVal_null {r : Ref} : r.toVal = .REF_NULL_ADDR ↔ r = .REF_NULL_ADDR := by cases r <;> simp [Ref.toVal]

/-- Without a reference on the stack. -/
theorem no_ref {vs : List Val} (no : ∀ (r : Ref) (below : List Val), vs ≠ r.toVal :: below) {v : Val} {ws : List Val} (e : vs = v :: ws) : isRef v = false ∧ ref? v = none := by
  cases v with
  | CONST nt n => exact ⟨rfl, rfl⟩
  | VCONST vt n => exact ⟨rfl, rfl⟩
  | REF_I31_NUM i => exact (no (.REF_I31_NUM i) ws e).elim
  | REF_NULL_ADDR => exact (no .REF_NULL_ADDR ws e).elim
  | REF_STRUCT_ADDR a => exact (no (.REF_STRUCT_ADDR a) ws e).elim
  | REF_ARRAY_ADDR a => exact (no (.REF_ARRAY_ADDR a) ws e).elim
  | REF_FUNC_ADDR a => exact (no (.REF_FUNC_ADDR a) ws e).elim
  | REF_EXN_ADDR a => exact (no (.REF_EXN_ADDR a) ws e).elim
  | REF_HOST_ADDR a => exact (no (.REF_HOST_ADDR a) ws e).elim
  | REF_EXTERN r => exact (no (.REF_EXTERN r) ws e).elim

theorem toInstr_inj {r q : Ref} (h : r.toInstr = q.toInstr) : r = q := by cases r <;> cases q <;> cases h <;> rfl

/-! ## When a rule before this one applies -/

theorem before_is_null {r : Ref} : Spec.Step_pure.before_ref_is_null_false [r.toInstr, .REF_IS_NULL] ↔ r = .REF_NULL_ADDR := by
  refine ⟨fun h => ?_, fun h => .ref_is_null_true h⟩
  generalize e : [r.toInstr, .REF_IS_NULL] = l at h
  cases h with | ref_is_null_true h => cases List.cons.inj e with | intro a _ => exact (toInstr_inj a).trans h

theorem before_non_null {r : Ref} : Spec.Step_pure.before_ref_as_non_null_addr [r.toInstr, .REF_AS_NON_NULL] ↔ r = .REF_NULL_ADDR := by
  refine ⟨fun h => ?_, fun h => .ref_as_non_null_null h⟩
  generalize e : [r.toInstr, .REF_AS_NON_NULL] = l at h
  cases h with | ref_as_non_null_null h => cases List.cons.inj e with | intro a _ => exact (toInstr_inj a).trans h

theorem before_eq {r q : Ref} : Spec.Step_pure.before_ref_eq_false [r.toInstr, q.toInstr, .REF_EQ] ↔ r = q := by
  refine ⟨fun h => ?_, fun h => .ref_eq_true h⟩
  generalize e : [r.toInstr, q.toInstr, .REF_EQ] = l at h
  cases h with | ref_eq_true h =>
    obtain ⟨a, b⟩ := List.cons.inj e
    exact (toInstr_inj a).trans (h.trans (toInstr_inj (List.cons.inj b).1).symm)

theorem before_convert {r : Ref} : Spec.Step_pure.before_extern_convert_any_addr [r.toInstr, .EXTERN_CONVERT_ANY] ↔ r = .REF_NULL_ADDR := by
  refine ⟨fun h => ?_, fun h => .extern_convert_any_null h⟩
  generalize e : [r.toInstr, .EXTERN_CONVERT_ANY] = l at h
  cases h with | extern_convert_any_null h => cases List.cons.inj e with | intro a _ => exact (toInstr_inj a).trans h

theorem before_test {s : Wasm.Store} {f : Wasm.Frame} {r : Ref} {rt : RefType} : Spec.Step_read.before_ref_test_false ⟨⟨s, f⟩, [r.toInstr, .REF_TEST rt]⟩ ↔ ∃ rt', Spec.inst_reftype f.MODULE rt = some rt' ∧ Spec.Ref_ok s r rt' := by
  refine ⟨fun h => ?_, fun ⟨rt', e, h⟩ => .ref_test_true e h⟩
  generalize e : [r.toInstr, .REF_TEST rt] = l at h
  cases h with | ref_test_true a b =>
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    cases toInstr_inj e₁; cases e₂; exact ⟨_, a, b⟩

theorem before_cast {s : Wasm.Store} {f : Wasm.Frame} {r : Ref} {rt : RefType} : Spec.Step_read.before_ref_cast_fail ⟨⟨s, f⟩, [r.toInstr, .REF_CAST rt]⟩ ↔ ∃ rt', Spec.inst_reftype f.MODULE rt = some rt' ∧ Spec.Ref_ok s r rt' := by
  refine ⟨fun h => ?_, fun ⟨rt', e, h⟩ => .ref_cast_succeed e h⟩
  generalize e : [r.toInstr, .REF_CAST rt] = l at h
  cases h with | ref_cast_succeed a b =>
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    cases toInstr_inj e₁; cases e₂; exact ⟨_, a, b⟩

/-- Without a reference on the stack there is no rule for an instruction that takes one. -/
macro "no_reference " no:ident : tactic => `(tactic| (refine right_none fun ws vs z' o e r => ?_; cases r <;> first
  | exact $no _ _ e
  | (rename_i r _; exact $no .REF_NULL_ADDR _ e)))

theorem right_ref_is_null : Right H P.choices c .REF_IS_NULL (exec P .REF_IS_NULL c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases one_ref va with ⟨r, below, rfl⟩ | no
  · have step : exec P .REF_IS_NULL ⟨s, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ = some (.step ((⟨s, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ : Config).put (bool (r.toVal == .REF_NULL_ADDR) :: below))) := by
      show (if isRef r.toVal then _ else _) = _
      rw [isRef_toVal]; rfl
    rw [step]
    by_cases null : r = .REF_NULL_ADDR
    · subst null
      refine right_one (vs := [Ref.REF_NULL_ADDR.toVal]) (rs := [.CONST .I32 (BitVec.ofNat 32 1)]) rfl (.ref_is_null_true _ rfl) (fun ws' vs' z' o e r => ?_) rfl rfl
      generalize h : Ref.toVal .REF_NULL_ADDR = v at e
      cases r
      case ref_is_null_true => cases e; exact ⟨rfl, rfl, rfl⟩
      case ref_is_null_false q no => cases e; exact (no (by rw [← toVal_inj h]; exact .ref_is_null_true rfl)).elim
    · have differs : (r.toVal == .REF_NULL_ADDR) = false := by rw [beq_eq_false_iff_ne]; exact fun h => null (toVal_null.mp h)
      refine right_one (vs := [r.toVal]) (rs := [.CONST .I32 (BitVec.ofNat 32 0)]) rfl (.ref_is_null_false _ fun b => null (before_is_null.mp b)) (fun ws' vs' z' o e r' => ?_) rfl (by rw [differs]; rfl)
      generalize h : r.toVal = v at e
      cases r'
      case ref_is_null_true q n => cases e; exact (null ((toVal_inj h).trans n)).elim
      case ref_is_null_false q no => cases e; exact ⟨rfl, rfl, rfl⟩
  · have step : exec P .REF_IS_NULL ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = none := by
      rcases va with _ | ⟨v, vs⟩
      · rfl
      · show (if isRef v then _ else _) = _
        rw [(no_ref no rfl).1]; rfl
    rw [step]
    no_reference no

theorem right_ref_as_non_null : Right H P.choices c .REF_AS_NON_NULL (exec P .REF_AS_NON_NULL c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases one_ref va with ⟨r, below, rfl⟩ | no
  · by_cases null : r = .REF_NULL_ADDR
    · subst null
      refine right_trap (vs := [Ref.REF_NULL_ADDR.toVal]) rfl (.ref_as_non_null_null _ rfl) (fun ws' vs' z' o e r => ?_) (why := .nullReference) rfl
      generalize h : Ref.toVal .REF_NULL_ADDR = v at e
      cases r
      case ref_as_non_null_null => exact ⟨rfl, rfl⟩
      case ref_as_non_null_addr q no => cases e; exact (no (by rw [← toVal_inj h]; exact .ref_as_non_null_null rfl)).elim
    · have step : exec P .REF_AS_NON_NULL ⟨s, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ = some (.step ((⟨s, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ : Config).put (r.toVal :: below))) := by
        show (if r.toVal = .REF_NULL_ADDR then _ else if isRef r.toVal then _ else _) = _
        rw [ite_eq_right (fun h => null (toVal_null.mp h)), isRef_toVal]; rfl
      rw [step]
      refine right_one (vs := [r.toVal]) (rs := [r.toVal]) rfl (by rw [code_ref]; exact .ref_as_non_null_addr _ fun b => null (before_non_null.mp b)) (fun ws' vs' z' o e r' => ?_) rfl rfl
      generalize h : r.toVal = v at e
      cases r'
      case ref_as_non_null_null q n => cases e; exact (null ((toVal_inj h).trans n)).elim
      case ref_as_non_null_addr q no => cases e; rw [toVal_inj h]; exact ⟨rfl, rfl, (code_ref _).symm⟩
  · have step : exec P .REF_AS_NON_NULL ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = none := by
      rcases va with _ | ⟨v, vs⟩
      · rfl
      · show (if v = .REF_NULL_ADDR then _ else if isRef v then _ else _) = _
        rw [ite_eq_right (fun h => no .REF_NULL_ADDR vs (by rw [h]; rfl)), (no_ref no rfl).1]; rfl
    rw [step]
    no_reference no

theorem right_ref_test {rt : RefType} (s : TypesIn c.store) (t : TypesOf c.frame.home) (w : SyntaxOnly rt.heaptype) : Right H P.choices c (.REF_TEST rt) (exec P (.REF_TEST rt) c) := by
  obtain ⟨st, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases one_ref va with ⟨r, below, rfl⟩ | no
  · have step : exec P (.REF_TEST rt) ⟨st, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ =
        some (.step ((⟨st, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ : Config).put (bool ((⟨st, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ : Config).isOf r rt) :: below))) := by
      show ((ref? r.toVal).bind fun r => _) = _
      rw [ref?_toVal]; rfl
    rw [step]
    have is := isOf_iff (c := ⟨st, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩) s t (r := r) w
    cases yes : (⟨st, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ : Config).isOf r rt with
    | true =>
      obtain ⟨rt', e₁, ok⟩ := is.mp yes
      refine right_one (vs := [r.toVal]) (rs := [.CONST .I32 (BitVec.ofNat 32 1)]) rfl (.ref_test_true e₁ ok) (fun ws' vs' z' o e r' => ?_) rfl rfl
      generalize h : r.toVal = v at e
      cases r'
      case ref_test_true => cases e; exact ⟨rfl, rfl, rfl⟩
      case ref_test_false q no => cases e; exact (no (by rw [← toVal_inj h]; exact before_test.mpr ⟨rt', e₁, ok⟩)).elim
    | false =>
      have none_ : ¬∃ rt', Spec.inst_reftype ho.spec rt = some rt' ∧ Spec.Ref_ok st.spec r rt' := fun h => by rw [is.mpr h] at yes; cases yes
      refine right_one (vs := [r.toVal]) (rs := [.CONST .I32 (BitVec.ofNat 32 0)]) rfl (.ref_test_false fun b => none_ (before_test.mp b)) (fun ws' vs' z' o e r' => ?_) rfl rfl
      generalize h : r.toVal = v at e
      cases r'
      case ref_test_true q rt' ok e₁ => cases e; exact (none_ ⟨rt', e₁, by rw [toVal_inj h]; exact ok⟩).elim
      case ref_test_false q no => cases e; exact ⟨rfl, rfl, rfl⟩
  · have step : exec P (.REF_TEST rt) ⟨st, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = none := by
      rcases va with _ | ⟨v, vs⟩
      · rfl
      · show ((ref? v).bind fun r => _) = _
        rw [(no_ref no rfl).2]; rfl
    rw [step]
    no_reference no

theorem right_ref_cast {rt : RefType} (s : TypesIn c.store) (t : TypesOf c.frame.home) (w : SyntaxOnly rt.heaptype) : Right H P.choices c (.REF_CAST rt) (exec P (.REF_CAST rt) c) := by
  obtain ⟨st, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases one_ref va with ⟨r, below, rfl⟩ | no
  · have step : exec P (.REF_CAST rt) ⟨st, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ =
        if (⟨st, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ : Config).isOf r rt then some (.step ((⟨st, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ : Config).put (r.toVal :: below))) else some (.done st (.trap .cast)) := by
      show ((ref? r.toVal).bind fun r => _) = _
      rw [ref?_toVal]; rfl
    rw [step]
    have is := isOf_iff (c := ⟨st, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩) s t (r := r) w
    cases yes : (⟨st, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ : Config).isOf r rt with
    | true =>
      obtain ⟨rt', e₁, ok⟩ := is.mp yes
      refine right_one (vs := [r.toVal]) (rs := [r.toVal]) rfl (by rw [code_ref]; exact .ref_cast_succeed e₁ ok) (fun ws' vs' z' o e r' => ?_) rfl rfl
      generalize h : r.toVal = v at e
      cases r'
      case ref_cast_succeed => cases e; rw [toVal_inj h]; exact ⟨rfl, rfl, (code_ref _).symm⟩
      case ref_cast_fail q no => cases e; exact (no (by rw [← toVal_inj h]; exact before_cast.mpr ⟨rt', e₁, ok⟩)).elim
    | false =>
      have none_ : ¬∃ rt', Spec.inst_reftype ho.spec rt = some rt' ∧ Spec.Ref_ok st.spec r rt' := fun h => by rw [is.mpr h] at yes; cases yes
      refine right_trap (vs := [r.toVal]) rfl (.ref_cast_fail fun b => none_ (before_cast.mp b)) (fun ws' vs' z' o e r' => ?_) (why := .cast) rfl
      generalize h : r.toVal = v at e
      cases r'
      case ref_cast_succeed q rt' ok e₁ => cases e; exact (none_ ⟨rt', e₁, by rw [toVal_inj h]; exact ok⟩).elim
      case ref_cast_fail q no => exact ⟨rfl, rfl⟩
  · have step : exec P (.REF_CAST rt) ⟨st, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = none := by
      rcases va with _ | ⟨v, vs⟩
      · rfl
      · show ((ref? v).bind fun r => _) = _
        rw [(no_ref no rfl).2]; rfl
    rw [step]
    no_reference no

/-- Two references on the stack, the second operand first. -/
theorem two_refs (vs : List Val) : (∃ (q r : Ref) (below : List Val), vs = q.toVal :: r.toVal :: below) ∨ ∀ (q r : Ref) (below : List Val), vs ≠ q.toVal :: r.toVal :: below := by
  rcases one_ref vs with ⟨q, below, rfl⟩ | no
  · rcases one_ref below with ⟨r, below, rfl⟩ | no
    · exact .inl ⟨q, r, below, rfl⟩
    · exact .inr fun q' r' b h => no _ _ (List.cons.inj h).2
  · exact .inr fun q' r' b h => no _ _ h

theorem right_ref_eq : Right H P.choices c .REF_EQ (exec P .REF_EQ c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases two_refs va with ⟨q, r, below, rfl⟩ | no
  · have step : exec P .REF_EQ ⟨s, ⟨ar, lo, ho, bl, q.toVal :: r.toVal :: below, co⟩, ca, de⟩ =
        some (.step ((⟨s, ⟨ar, lo, ho, bl, q.toVal :: r.toVal :: below, co⟩, ca, de⟩ : Config).put (bool (r.toVal == q.toVal) :: below))) := by
      show (if isRef r.toVal && isRef q.toVal then _ else _) = _
      rw [isRef_toVal, isRef_toVal]; rfl
    rw [step]
    by_cases same : r = q
    · refine right_one (vs := [r.toVal, q.toVal]) (rs := [.CONST .I32 (BitVec.ofNat 32 1)]) rfl (.ref_eq_true _ same) (fun ws' vs' z' o e r' => ?_) rfl (by rw [same, beq_self_eq_true]; rfl)
      generalize h : r.toVal = v at e
      generalize k : q.toVal = w at e
      cases r'
      case ref_eq_true => cases e; exact ⟨rfl, rfl, rfl⟩
      case ref_eq_false no => cases e; exact (no (by rw [← toVal_inj h, ← toVal_inj k]; exact before_eq.mpr same)).elim
    · have differs : (r.toVal == q.toVal) = false := by rw [beq_eq_false_iff_ne]; exact fun h => same (toVal_inj h)
      refine right_one (vs := [r.toVal, q.toVal]) (rs := [.CONST .I32 (BitVec.ofNat 32 0)]) rfl (.ref_eq_false _ fun b => same (before_eq.mp b)) (fun ws' vs' z' o e r' => ?_) rfl (by rw [differs]; rfl)
      generalize h : r.toVal = v at e
      generalize k : q.toVal = w at e
      cases r'
      case ref_eq_true n => cases e; exact (same ((toVal_inj h).trans (n.trans (toVal_inj k).symm))).elim
      case ref_eq_false no => cases e; exact ⟨rfl, rfl, rfl⟩
  · have step : exec P .REF_EQ ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = none := by
      rcases va with _ | ⟨v, _ | ⟨w, vs⟩⟩
      · rfl
      · rfl
      · show (if isRef w && isRef v then _ else _) = _
        rcases one_ref (v :: w :: vs) with ⟨q, b, h⟩ | no'
        · obtain ⟨rfl, rfl⟩ := List.cons.inj h
          rcases one_ref (w :: vs) with ⟨r, b, h⟩ | no'
          · obtain ⟨rfl, rfl⟩ := List.cons.inj h; exact (no q r vs rfl).elim
          · rw [(no_ref no' rfl).1]; rfl
        · rw [(no_ref no' rfl).1, Bool.and_false]; rfl
    rw [step]
    refine right_none fun ws vs z' o e r => ?_
    cases r <;> exact no _ _ _ e

theorem right_ref_func {x : FuncIdx} : Right H P.choices c (.REF_FUNC x) (exec P (.REF_FUNC x) c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  have step : exec P (.REF_FUNC x) ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = (ho.funcs[x.toNat]?).map fun a => .step ((⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ : Config).put (.REF_FUNC_ADDR a :: va)) := by
    show (ho.funcs[x.toNat]?).bind _ = _
    cases ho.funcs[x.toNat]? <;> rfl
  rw [step]
  have same : ((Instance.spec ho).FUNCS)[x.toNat]? = ho.funcs[x.toNat]? := Array.getElem?_toList
  cases e : ho.funcs[x.toNat]? with
  | none =>
    refine right_none fun ws vs z' o _ r => ?_
    cases r with | ref_func h => cases (same.trans e).symm.trans h
  | some a =>
    refine right_one (vs := []) (rs := [.REF_FUNC_ADDR a]) rfl (.ref_func (same.trans e)) (fun ws' vs' z' o e' r' => ?_) rfl rfl
    cases r' with | ref_func h => cases (same.trans e).symm.trans h; exact ⟨e'.symm, rfl, rfl⟩

theorem right_ref_i31 : Right H P.choices c .REF_I31 (exec P .REF_I31 c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  cases top32 va with
  | none_ no =>
    have : exec P .REF_I31 ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = none := by
      rcases va with _ | ⟨v, va⟩
      · rfl
      · cases v with
        | CONST nt n => cases nt <;> first | rfl | exact (no n va rfl).elim
        | _ => rfl
    rw [this]
    exact right_none fun ws vs z' o e r => by cases r; exact no _ _ e
  | nat n vs => one_rule [.CONST .I32 n] => [.REF_I31_NUM (Spec.wrap__ 32 31 n)] by .ref_i31 _

theorem right_i31_get {sx : Sx} : Right H P.choices c (.I31_GET sx) (exec P (.I31_GET sx) c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases va with _ | ⟨v, vs⟩
  · no_rule
  · cases v with
    | REF_NULL_ADDR => exact right_trap (vs := [.REF_NULL_ADDR]) rfl (.i31_get_null _) (fun ws' vs' z' o e r => by cases r <;> cases e; exact ⟨rfl, rfl⟩) (why := .nullI31) rfl
    | REF_I31_NUM n =>
      have ext := extend_nat (N := 31) (N' := 32) (by decide) (by decide) sx n
      refine right_one (vs := [.REF_I31_NUM n]) (rs := [i32 (extendNat 31 32 sx n.toNat)]) rfl (.i31_get_num _ ext) (fun ws' vs' z' o e r => ?_) rfl rfl
      cases r with
      | i31_get_num _ h => cases e; cases ext.symm.trans h; exact ⟨rfl, rfl, rfl⟩
      | i31_get_null => cases e
    | _ => exact right_none fun ws vs z' o e r => by cases r <;> cases e

theorem right_extern_convert_any : Right H P.choices c .EXTERN_CONVERT_ANY (exec P .EXTERN_CONVERT_ANY c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases one_ref va with ⟨r, below, rfl⟩ | no
  · by_cases null : r = .REF_NULL_ADDR
    · subst null
      refine right_one (vs := [Ref.REF_NULL_ADDR.toVal]) (rs := [.REF_NULL_ADDR]) (vals := .REF_NULL_ADDR :: below) rfl (.extern_convert_any_null _ rfl) (fun ws' vs' z' o e r => ?_) rfl rfl
      generalize h : Ref.toVal .REF_NULL_ADDR = v at e
      cases r
      case extern_convert_any_null => cases e; exact ⟨rfl, rfl, rfl⟩
      case extern_convert_any_addr q no => cases e; exact (no (by rw [← toVal_inj h]; exact .extern_convert_any_null rfl)).elim
    · have step : exec P .EXTERN_CONVERT_ANY ⟨s, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ = some (.step ((⟨s, ⟨ar, lo, ho, bl, r.toVal :: below, co⟩, ca, de⟩ : Config).put (.REF_EXTERN r :: below))) := by
        cases r <;> first | rfl | exact (null rfl).elim
      rw [step]
      refine right_one (vs := [r.toVal]) (rs := [.REF_EXTERN r]) rfl (.extern_convert_any_addr _ fun b => null (before_convert.mp b)) (fun ws' vs' z' o e r' => ?_) rfl rfl
      generalize h : r.toVal = v at e
      cases r'
      case extern_convert_any_null q n => cases e; exact (null ((toVal_inj h).trans n)).elim
      case extern_convert_any_addr q no => cases e; rw [toVal_inj h]; exact ⟨rfl, rfl, rfl⟩
  · have step : exec P .EXTERN_CONVERT_ANY ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = none := by
      rcases va with _ | ⟨v, vs⟩
      · rfl
      · have := (no_ref no rfl).1
        cases v <;> first | rfl | cases this
    rw [step]
    no_reference no

theorem right_any_convert_extern : Right H P.choices c .ANY_CONVERT_EXTERN (exec P .ANY_CONVERT_EXTERN c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases va with _ | ⟨v, vs⟩
  · no_rule
  · cases v with
    | REF_NULL_ADDR =>
      refine right_one (vs := [.REF_NULL_ADDR]) (rs := [.REF_NULL_ADDR]) (vals := .REF_NULL_ADDR :: vs) rfl (.any_convert_extern_null _) (fun ws' vs' z' o e r => ?_) rfl rfl
      cases r <;> cases e; exact ⟨rfl, rfl, rfl⟩
    | REF_EXTERN r =>
      refine right_one (vs := [.REF_EXTERN r]) (rs := [r.toVal]) rfl (by rw [code_ref]; exact .any_convert_extern_addr _) (fun ws' vs' z' o e r' => ?_) rfl rfl
      cases r' <;> cases e; exact ⟨rfl, rfl, (code_ref _).symm⟩
    | _ => exact right_none fun ws vs z' o e r => by cases r <;> cases e

/-! ## Locals and globals -/

theorem right_local_get {x : LocalIdx} : Right H P.choices c (.LOCAL_GET x) (exec P (.LOCAL_GET x) c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  have step : exec P (.LOCAL_GET x) ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ = (lo[x.toNat]?.join).map fun v => .step ((⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ : Config).put (v :: va)) := by
    show (lo[x.toNat]?).bind (fun v => v.bind _) = _
    cases lo[x.toNat]? with
    | none => rfl
    | some v => cases v <;> rfl
  rw [step]
  have same : Spec.local_ ⟨s.spec, ⟨lo.toList, ho.spec⟩⟩ x = lo[x.toNat]? := Array.getElem?_toList
  cases e : lo[x.toNat]? with
  | none =>
    refine right_none fun ws vs z' o _ r => ?_
    cases r with | local_get h => cases (same.trans e).symm.trans h
  | some v? =>
    cases v? with
    | none =>
      refine right_none fun ws vs z' o _ r => ?_
      cases r with | local_get h => cases (same.trans e).symm.trans h
    | some v =>
      refine right_one (vs := []) (rs := [v]) rfl (.local_get (same.trans e)) (fun ws' vs' z' o e' r' => ?_) rfl rfl
      cases r' with | local_get h => cases (same.trans e).symm.trans h; exact ⟨e'.symm, rfl, rfl⟩

/-- The state with another local. -/
theorem with_local_eq {s : Store} {lo : Array (Option Val)} {ho : Instance} {x : LocalIdx} {v : Val} :
    Spec.with_local ⟨s.spec, ⟨lo.toList, ho.spec⟩⟩ x v = if x.toNat < lo.size then some ⟨s.spec, ⟨(lo.set! x.toNat (some v)).toList, ho.spec⟩⟩ else none := by
  show (if x.toNat < lo.toList.length then some (State.mk s.spec { LOCALS := lo.toList.set x.toNat (some v), MODULE := ho.spec }) else none) = _
  rw [Array.length_toList, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]

theorem right_local_set {x : LocalIdx} : Right H P.choices c (.LOCAL_SET x) (exec P (.LOCAL_SET x) c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases va with _ | ⟨v, va⟩
  · no_rule
  · have step : exec P (.LOCAL_SET x) ⟨s, ⟨ar, lo, ho, bl, v :: va, co⟩, ca, de⟩ = if x.toNat < lo.size then some (.step ⟨s, ⟨ar, lo.set! x.toNat (some v), ho, bl, va, co⟩, ca, de⟩) else none := rfl
    rw [step]
    have same := with_local_eq (s := s) (lo := lo) (ho := ho) (x := x) (v := v)
    by_cases less : x.toNat < lo.size
    · rw [ite_eq_left less] at same ⊢
      refine ⟨fun ws' vs' z' o e r => ?_, fun _ _ _ => ⟨va, [v], _, _, rfl, .local_set same⟩, fun cs h => by cases h⟩
      cases r with | local_set h => cases e; cases same.symm.trans h; exact ⟨_, rfl, rfl, ⟨[], [], rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · rw [ite_eq_right less] at same ⊢
      refine right_none fun ws vs z' o e r => ?_
      cases r with | local_set h => cases e; cases same.symm.trans h

theorem right_global_get {x : GlobalIdx} : Right H P.choices c (.GLOBAL_GET x) (exec P (.GLOBAL_GET x) c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  have step : exec P (.GLOBAL_GET x) ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ =
      ((ho.globals[x.toNat]?).bind fun a => s.globals[a]?).map fun g => .step ((⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ : Config).put (g.VALUE :: va)) := by
    show (ho.globals[x.toNat]?).bind (fun a => (s.globals[a]?).bind _) = _
    cases ho.globals[x.toNat]? with
    | none => rfl
    | some a => simp only [Option.bind_some]; cases s.globals[a]? <;> rfl
  rw [step]
  have same : Spec.global_ ⟨s.spec, ⟨lo.toList, ho.spec⟩⟩ x = (ho.globals[x.toNat]?).bind fun a => s.globals[a]? := by
    show (ho.globals.toList[x.toNat]?).bind (fun a => s.globals.toList[a]?) = _
    rw [Array.getElem?_toList]
    cases ho.globals[x.toNat]? with
    | none => rfl
    | some a => exact Array.getElem?_toList
  cases e : (ho.globals[x.toNat]?).bind fun a => s.globals[a]? with
  | none =>
    refine right_none fun ws vs z' o _ r => ?_
    cases r with | global_get h _ => cases (same.trans e).symm.trans h
  | some g =>
    refine right_one (vs := []) (rs := [g.VALUE]) rfl (.global_get (same.trans e) rfl) (fun ws' vs' z' o e' r' => ?_) rfl rfl
    cases r' with | global_get h k => cases (same.trans e).symm.trans h; subst k; exact ⟨e'.symm, rfl, rfl⟩

/-- An array with one place changed, as a list. -/
theorem modify_toList {α : Type} {as : Array α} {f : α → α} {i : Nat} (h : i < as.size) : (as.modify i f).toList = as.toList.set i (f as[i]) := by
  apply List.ext_getElem?
  intro j
  rw [Array.getElem?_toList, Array.getElem?_modify, List.getElem?_set, Array.length_toList, Array.getElem?_toList]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e]

/-- A store with another value of a global. -/
theorem with_global_eq {s : Store} {lo : Array (Option Val)} {ho : Instance} {x : GlobalIdx} {v : Val} : Spec.with_global ⟨s.spec, ⟨lo.toList, ho.spec⟩⟩ x v =
    (ho.globals[x.toNat]?).bind fun a => if a < s.globals.size then some ⟨{ s with globals := s.globals.modify a fun ⟨type, _⟩ => ⟨type, v⟩ : Store }.spec, ⟨lo.toList, ho.spec⟩⟩ else none := by
  show (ho.globals.toList[x.toNat]?).bind (fun a => (s.globals.toList[a]?).bind fun g => some (State.mk { s.spec with GLOBALS := s.globals.toList.set a { g with VALUE := v } } ⟨lo.toList, ho.spec⟩)) = _
  rw [Array.getElem?_toList]
  cases ho.globals[x.toNat]? with
  | none => rfl
  | some a =>
    simp only [Option.bind_some, Array.getElem?_toList]
    by_cases less : a < s.globals.size
    · rw [ite_eq_left less, Array.getElem?_eq_getElem less]
      have := modify_toList (f := fun (g : GlobalInst) => match g with | ⟨type, _⟩ => ⟨type, v⟩) less
      simp only [Option.bind_some, Store.spec, this]
    · rw [ite_eq_right less, Array.getElem?_eq_none (Nat.le_of_not_lt less)]; rfl

theorem right_global_set {x : GlobalIdx} : Right H P.choices c (.GLOBAL_SET x) (exec P (.GLOBAL_SET x) c) := by
  obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  rcases va with _ | ⟨v, va⟩
  · no_rule
  · have step : exec P (.GLOBAL_SET x) ⟨s, ⟨ar, lo, ho, bl, v :: va, co⟩, ca, de⟩ =
        (ho.globals[x.toNat]?).bind fun a => if a < s.globals.size then some (.step ⟨{ s with globals := s.globals.modify a fun ⟨type, _⟩ => ⟨type, v⟩ }, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩) else none := rfl
    rw [step]
    have same := with_global_eq (s := s) (lo := lo) (ho := ho) (x := x) (v := v)
    cases e : ho.globals[x.toNat]? with
    | none =>
      rw [e] at same
      refine right_none fun ws vs z' o e' r => ?_
      cases r with | global_set h => cases e'; cases same.symm.trans h
    | some a =>
      rw [e] at same
      simp only [Option.bind_some] at same ⊢
      by_cases less : a < s.globals.size
      · rw [ite_eq_left less] at same ⊢
        refine ⟨fun ws' vs' z' o e r => ?_, fun _ _ _ => ⟨va, [v], _, _, rfl, .global_set same⟩, fun cs h => by cases h⟩
        cases r with | global_set h => cases e; cases same.symm.trans h; exact ⟨_, rfl, rfl, ⟨[], [], rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      · rw [ite_eq_right less] at same ⊢
        refine right_none fun ws vs z' o e' r => ?_
        cases r with | global_set h => cases e'; cases same.symm.trans h

end Wasm.Machine
