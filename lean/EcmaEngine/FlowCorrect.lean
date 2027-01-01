import EcmaEngine.Flow
import EcmaEngine.Safe

/-!
# Why the check of the code is enough

`flows_passes`: an algorithm whose code is as `flows` asks for it keeps what the invariants speak of, wherever its activation is, whatever its callees do.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {H : HostOps M} {P : Machine.Program} {S : Specs M} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' : Nat}

/-! ## Locals -/

theorem set_beyond {i : Nat} {v : Value M} (h : ¬ i < L.size) : setLocal L i v = L := by
  unfold setLocal
  rw [setNth_eq, List.set_eq_of_length_le (by simpa using Nat.le_of_not_lt h)]

theorem local_set {i j : Nat} {v : Value M} (h : i ≠ j) : local? (setLocal L i v) j = local? L j := by
  by_cases hi : i < L.size
  · rw [local?_setLocal L i j v hi, ite_eq_right h]
  · rw [set_beyond hi]

/-- A local that gets a value has it, or there is no such local. -/
theorem local_set_self {i : Nat} {v : Value M} : local? (setLocal L i v) i = v ∨ local? (setLocal L i v) i = .absent := by
  by_cases hi : i < L.size
  · left; rw [local?_setLocal L i i v hi, ite_eq_left rfl]
  · right
    rw [set_beyond hi, local?_eq]
    unfold localAt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]; rfl

/-! ## What is known of a local -/

/-- Everything is of the kind that it was. -/
def Kinds (σ σ' : M.Store) : Prop := ∀ r, M.kind σ r ≠ none → M.kind σ' r = M.kind σ r

theorem Kinds.refl (σ : M.Store) : Kinds σ σ := fun _ _ => rfl
theorem Kinds.trans (h : Kinds σ σ₁) (h' : Kinds σ₁ σ₂) : Kinds σ σ₂ := fun r hr => (h' r (by rw [h r hr]; exact hr)).trans (h r hr)
theorem Kinds.of_grows (h : Grows σ σ') : Kinds σ σ' := (Calm.of_grows h).kinds

/-- There is a Record at this address, and no object. -/
def IsRecord (σ : M.Store) (r : Ref) : Prop := M.kind σ r ≠ none ∧ M.kind σ r ≠ some n%"Object"

/-- What an entry says of a value, in the store `σ`; `b` is the store in which the activation got control. -/
def Known.Holds (b σ : M.Store) : Known → Value M → Prop
  | .new, v => v = .absent ∨ ∃ o, v = .obj o ∧ M.kind b o ≠ some n%"Object"
  | .record, v => v = .absent ∨ ∃ r, v = .record r ∧ IsRecord σ r
  | .completion, v => v = .absent ∨ ∃ t w x, v = .completion t w x ∧ (t = n%"normal" → ∃ r, w = .record r ∧ IsRecord σ r)

theorem IsRecord.kinds {r : Ref} (h : IsRecord σ r) (hc : Kinds σ σ') : IsRecord σ' r := by
  have := hc r h.1
  exact ⟨by rw [this]; exact h.1, by rw [this]; exact h.2⟩

theorem Known.Holds.kinds {k : Known} {v : Value M} (h : k.Holds b σ v) (hc : Kinds σ σ') : k.Holds b σ' v := by
  cases k with
  | new => exact h
  | record => exact h.imp id fun ⟨r, e, hr⟩ => ⟨r, e, hr.kinds hc⟩
  | completion => exact h.imp id fun ⟨t, w, x, e, hr⟩ => ⟨t, w, x, e, fun ht => by obtain ⟨r, e, hr⟩ := hr ht; exact ⟨r, e, hr.kinds hc⟩⟩

/-- Another activation has had control in between: what is there is there, but it isn't this activation's alone any more. -/
theorem Known.Holds.later {k : Known} {v : Value M} (h : k.Holds b σ v) (hc : Kinds σ σ') (hk : k ≠ .new) : k.Holds b' σ' v := by
  cases k with
  | new => exact absurd rfl hk
  | record => exact Known.Holds.kinds (k := .record) (b := b) h hc
  | completion => exact Known.Holds.kinds (k := .completion) (b := b) h hc

theorem Known.Holds.absent {k : Known} : k.Holds b σ (.absent : Value M) := by cases k <;> exact .inl rfl

/-- What all entries say at a line. -/
def AllHold (es : List Entry) (b : M.Store) (pc : Nat) (L : Locals M) (σ : M.Store) : Prop := ∀ e ∈ es, e.covers pc = true → e.known.Holds b σ (local? L e.var)

theorem AllHold.knows {es : List Entry} (h : AllHold es b pc L σ) {x : Nat} {k : Known} (hk : knows es pc x k = true) : k.Holds b σ (local? L x) := by
  unfold Invariants.knows at hk
  obtain ⟨e, he, h'⟩ := List.any_eq_true.1 hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨hc, hx⟩, rfl⟩ := h'
  have := Nat.eq_of_beq_eq_true hx
  subst this
  exact h e he hc

/-- A place that is the activation's own, or that of a Record: no object was there when it got control. -/
theorem AllHold.owned {es : List Entry} (h : AllHold es b pc L σ) (hs : Stays b σ) {x : Nat} (hx : isOwned es pc x = true) {r : Ref} (hr : local? L x = .obj r ∨ local? L x = .record r) :
    M.kind b r ≠ some n%"Object" := by
  unfold isOwned at hx
  rw [Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · rcases h.knows hx with e | ⟨o, e, ho⟩
    · rcases hr with hr | hr <;> (rw [e] at hr; cases hr)
    · rcases hr with hr | hr <;> rw [e] at hr <;> cases hr
      exact ho
  · rcases h.knows hx with e | ⟨s, e, hs₁, hs₂⟩
    · rcases hr with hr | hr <;> (rw [e] at hr; cases hr)
    · rcases hr with hr | hr <;> rw [e] at hr <;> cases hr
      intro hb
      exact hs₂ ((hs.kind r (by rw [hb]; exact nofun)).trans hb)

/-! ## Evaluations, read backwards -/

theorem eval_var_ok {E : Env M} {i : Nat} {v : Value M} (h : eval E L (.var i) σ = .ok v σ') : local? L i = v ∧ σ' = σ := by
  have h : readLocal (local? L i) σ = .ok v σ' := h
  unfold readLocal at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem prependTo_ok {v : Value M} {r : Res M (List (Value M))} {vs : List (Value M)} (h : prependTo v r = .ok vs σ') : ∃ ws, r = .ok ws σ' ∧ vs = v :: ws := by
  cases r with
  | ok ws _ => cases h; exact ⟨ws, rfl, rfl⟩
  | fail _ _ => cases h

theorem andThen_ok {rest : M.Store → Res M (List (Value M))} {r : Res M (Value M)} {vs : List (Value M)} (h : andThen rest r = .ok vs σ') :
    ∃ v σ₁ ws, r = .ok v σ₁ ∧ rest σ₁ = .ok ws σ' ∧ vs = v :: ws := by
  cases r with
  | ok v σ₁ => obtain ⟨ws, h₁, h₂⟩ := prependTo_ok h; exact ⟨v, σ₁, ws, rfl, h₁, h₂⟩
  | fail _ _ => cases h

theorem evalAll_cons_ok {E : Env M} {e : Exp} {es : List Exp} {vs : List (Value M)} (h : evalAll E L (e :: es) σ = .ok vs σ') :
    ∃ v σ₁ ws, eval E L e σ = .ok v σ₁ ∧ evalAll E L es σ₁ = .ok ws σ' ∧ vs = v :: ws := by
  unfold evalAll at h; exact andThen_ok h

theorem evalAll_nil_ok {E : Env M} {vs : List (Value M)} (h : evalAll E L [] σ = .ok vs σ') : vs = [] ∧ σ' = σ := by
  unfold evalAll at h; cases h; exact ⟨rfl, rfl⟩

/-- An argument is a local as it is, or the value of an expression. -/
theorem evalArgs_cons_ok {E : Env M} {e : Exp} {es : List Exp} {vs : List (Value M)} (h : evalArgs E L (e :: es) σ = .ok vs σ') :
    ∃ v σ₁ ws, ((∃ i, e = .var i ∧ local? L i = v ∧ σ₁ = σ) ∨ (∀ i, e ≠ .var i) ∧ eval E L e σ = .ok v σ₁) ∧ evalArgs E L es σ₁ = .ok ws σ' ∧ vs = v :: ws := by
  by_cases he : ∃ i, e = .var i
  · obtain ⟨i, rfl⟩ := he
    have h : prependTo (local? L i) (evalArgs E L es σ) = .ok vs σ' := by unfold evalArgs at h; exact h
    obtain ⟨ws, h₁, h₂⟩ := prependTo_ok h
    exact ⟨_, σ, ws, .inl ⟨i, rfl, rfl, rfl⟩, h₁, h₂⟩
  · have h : andThen (evalArgs E L es) (eval E L e σ) = .ok vs σ' := by
      cases e <;> first
        | exact absurd ⟨_, rfl⟩ he
        | (unfold evalArgs at h; exact h)
    obtain ⟨v, σ₁, ws, h₀, h₁, h₂⟩ := andThen_ok h
    exact ⟨v, σ₁, ws, .inr ⟨fun i hi => he ⟨i, hi⟩, h₀⟩, h₁, h₂⟩

theorem evalArgs_nil_ok {E : Env M} {vs : List (Value M)} (h : evalArgs E L [] σ = .ok vs σ') : vs = [] ∧ σ' = σ := by
  unfold evalArgs at h; cases h; exact ⟨rfl, rfl⟩

theorem evalArgs_var_ok {E : Env M} {i : Nat} {es : List Exp} {vs : List (Value M)} (h : evalArgs E L (.var i :: es) σ = .ok vs σ') :
    ∃ ws, evalArgs E L es σ = .ok ws σ' ∧ vs = local? L i :: ws := by
  obtain ⟨v, σ₁, ws, h₀, h₁, h₂⟩ := evalArgs_cons_ok h
  rcases h₀ with ⟨j, e, hv, rfl⟩ | ⟨hn, _⟩
  · cases e; subst hv; exact ⟨ws, h₁, h₂⟩
  · exact absurd rfl (hn i)

/-- A literal that has the same value everywhere. -/
theorem evalArgs_lit_ok {E : Env M} {l : Notation.Lit} {v : Value M} (hl : ∀ σ, Prim.literal E σ l = .ok v) {es : List Exp} {vs : List (Value M)} (h : evalArgs E L (.lit l :: es) σ = .ok vs σ') :
    ∃ ws, evalArgs E L es σ = .ok ws σ' ∧ vs = v :: ws := by
  obtain ⟨w, σ₁, ws, h₀, h₁, h₂⟩ := evalArgs_cons_ok h
  rcases h₀ with ⟨j, e, _⟩ | ⟨_, h₀⟩
  · cases e
  · have h₀ : readLiteral (Prim.literal E σ l) σ = .ok w σ₁ := h₀
    rw [hl] at h₀; cases h₀; exact ⟨ws, h₁, h₂⟩

/-! ## What an instruction that stays in its activation does -/

/-- What a host's answers keep: what the invariants speak of, and what waits. It goes on as no algorithm that is only named. -/
structure HostKeeps (H : HostOps M) : Prop where
  value : ∀ {a args k σ h v σ' h'}, H.op a args k σ h = .value v σ' h' → Stays σ σ' ∧ Calm σ σ'
  call : ∀ {a args k σ h b bs σ' h'}, H.op a args k σ h = .call b bs σ' h' → Stays σ σ' ∧ Calm σ σ' ∧ isOnlyNamed b = false
  choice : ∀ {a args k σ h answer x v σ' h'}, H.op a args k σ h = .choose answer → answer x = some (v, σ', h') → Stays σ σ' ∧ Calm σ σ'

theorem HostKeeps.calm (h : HostKeeps H) : HostIsCalm H := ⟨fun e => (h.value e).2, fun e => (h.call e).2.1, fun e e' => (h.choice e e').2⟩

theorem okAt_act {es : List Entry} {x : Notation.Action} {args : List Exp} (h : okAt es pc (.act x args) = true) :
    (isGuardedAction x = false ∧ ∀ vs : List (Value M), namesNothingGuarded x vs) ∨
    (∃ r m e, x = .setInternalMethod ∧ args = [r, .lit (.field m), e] ∧ (isGuarded m = false ∨ ∃ y, r = .var y ∧ knows es pc y .new = true)) ∨
    (∃ y rest, x = .setMethodsOf ∧ args = .var y :: rest ∧ knows es pc y .new = true) ∨
    (∃ k y e, x = .createDataProperty ∧ args = [k, .var y, e] ∧ knows es pc y .new = true) ∨
    (∃ r m e, x = .setComponent ∧ args = [r, .lit (.enum m), e] ∧ isGuarded m = false) ∨
    ∃ r m, x = .removeField ∧ args = [r, .lit (.enum m)] ∧ isGuarded m = false := by
  unfold okAt at h
  split at h
  case h_1 he => cases he
  case h_2 he => cases he
  · next r m e he =>
    cases he
    refine .inr (.inl ⟨r, m, e, rfl, rfl, ?_⟩)
    rw [Bool.or_eq_true, Bool.not_eq_true'] at h
    refine h.imp id fun h => ?_
    split at h
    · exact ⟨_, rfl, h⟩
    · cases h
  · next he => cases he; exact .inr (.inr (.inl ⟨_, _, rfl, rfl, h⟩))
  · next he => cases he; exact .inr (.inr (.inr (.inl ⟨_, _, _, rfl, rfl, h⟩)))
  · next he => cases he; exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, rfl, by simpa using h⟩))))
  · next he => cases he; exact .inr (.inr (.inr (.inr (.inr ⟨_, _, rfl, rfl, by simpa using h⟩))))
  · cases h
  · cases h
  · cases h
  · next h₁ h₂ h₃ he =>
    injection he with h₄ h₅
    subst h₄ h₅
    refine .inl ⟨by simpa using h, fun vs => ?_⟩
    cases x <;> first | exact trivial | exact (h₁ _ rfl).elim | exact (h₂ _ rfl).elim | exact (h₃ rfl).elim | exact (h₁ rfl).elim | exact (h₂ rfl).elim
  · next he => cases he
  · next h₁ _ => exact (h₁ _ _ rfl).elim

theorem okAt_setField {es : List Entry} {r e : Exp} {f : Name} (h : okAt es pc (.setField r f e) = true) :
    isGuarded f = false ∨ (∃ x, r = .var x ∧ isOwned es pc x = true) ∨ f = n%"Extensible" ∧ e = .lit (.bool false) := by
  unfold okAt at h
  split at h
  case h_1 he =>
    cases he
    rw [Bool.or_eq_true, Bool.not_eq_true'] at h
    exact h.imp id fun h => .inr ⟨Nat.eq_of_beq_eq_true h, rfl⟩
  case h_2 he =>
    cases he
    rw [Bool.or_eq_true, Bool.not_eq_true'] at h
    refine h.imp id fun h => .inl ?_
    split at h
    · exact ⟨_, rfl, h⟩
    · cases h
  case h_13 => exact (by assumption : ∀ (r₁ : Exp) (f₁ : Name) (e₁ : Exp), Instr.setField r f e = .setField r₁ f₁ e₁ → False) _ _ _ rfl |>.elim
  all_goals next he => cases he

theorem okAt_validates {es : List Entry} {d : Nat} {args : List Exp} (h : okAt es pc (.call d (.alg n%"ValidateAndApplyPropertyDescriptor") args) = true) : ∃ rest, args = .lit .undefined :: rest := by
  rcases args with _ | ⟨e, rest⟩
  · cases h
  · cases e <;> first | (cases h; done) | skip
    next l => cases l <;> first | exact ⟨_, rfl⟩ | cases h

theorem okAt_completes {es : List Entry} {d : Nat} {args : List Exp} (h : okAt es pc (.call d (.alg n%"CompletePropertyDescriptor") args) = true) : ∃ x, args = [.var x] ∧ knows es pc x .record = true := by
  rcases args with _ | ⟨e, rest⟩
  · cases h
  · cases e <;> first | (cases h; done) | skip
    rcases rest with _ | ⟨_, _⟩
    · exact ⟨_, rfl, h⟩
    · cases h

/-- What a call leaves, by the check. -/
theorem puts_call {es : List Entry} {d x : Nat} {k : Known} {f : Callee} {args : List Exp} (h : puts es pc x k (.call d f args) = true) :
    d = x ∧ (f = .alg n%"MakeBasicObject" ∧ k = .new ∨ f = .alg n%"ToPropertyDescriptor" ∧ k = .completion) := by
  unfold puts at h
  split at h
  case h_4 he =>
    cases he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨Nat.eq_of_beq_eq_true h.1, ?_⟩
    have h := h.2
    unfold leaves at h
    split at h
    · next hb => cases h; exact .inl ⟨by rw [Nat.eq_of_beq_eq_true hb], rfl⟩
    · next hb _ => cases h; exact .inr ⟨by rw [Nat.eq_of_beq_eq_true hb], rfl⟩
    · cases h
  all_goals first | (next he => cases he; done) | cases h

theorem setMethods_elsewhere {o : Ref} (hn : M.kind b o ≠ some n%"Object") : ∀ (ms : List (Name × AlgId)) {σ : M.Store}, Stays b σ → Stays b (Act.setFields o ms σ)
  | [], _, h => h
  | (_, _) :: ms, _, h => setMethods_elsewhere hn ms (setField_elsewhere h hn)

/-- An action that the check accepts. -/
theorem act_later (ha : Answers M) {es : List Entry} {x : Notation.Action} {args : List Exp} (hok : okAt es pc (.act x args) = true) (hal : AllHold es b pc L σ) (hs : Stays b σ) {E : Env M}
    {vs : List (Value M)} {cx cx' : List Ref} (he : evalArgs E L args σ = .ok vs σ₁) (h : Act.run x E vs σ₁ cx = .ok σ' cx') : Stays b σ' ∧ Kinds σ σ' := by
  have hg := grows_ok (evalArgs_adds ha _ _ _ _) he
  have hs₁ := hs.trans (.of_grows hg)
  have leave (h₁ : isGuardedAction x = false) (h₂ : namesNothingGuarded x vs) : Stays σ₁ σ' := by
    have := act_leaves (σ := σ₁) (cx := cx) (E := E) h₁ h₂
    rw [h] at this; exact this
  have calm (hne : x ≠ .setResumption) : Kinds σ σ' := by
    have := act_calm (σ := σ₁) (cx := cx) (E := E) (vs := vs) ha hne
    rw [h] at this; exact (Kinds.of_grows hg).trans this.kinds
  have new {y : Nat} (hy : knows es pc y .new = true) {o : Ref} (ho : local? L y = .obj o) : M.kind b o ≠ some n%"Object" := by
    rcases hal.knows hy with e | ⟨_, e, hn⟩ <;> rw [ho] at e <;> cases e
    exact hn
  rcases okAt_act (M := M) hok with ⟨h₁, h₂⟩ | ⟨r, m, e, rfl, rfl, hm⟩ | ⟨y, rest, rfl, rfl, hy⟩ | ⟨k, y, e, rfl, rfl, hy⟩ | ⟨r, m, e, rfl, rfl, hm⟩ | ⟨r, m, rfl, rfl, hm⟩
  · have := leave h₁ (h₂ vs); exact ⟨hs₁.trans this, (Kinds.of_grows hg).trans this.kind⟩
  · refine ⟨?_, calm nofun⟩
    obtain ⟨v, σ₂, ws, h₀, h₃, rfl⟩ := evalArgs_cons_ok he
    obtain ⟨ws, h₄, rfl⟩ := evalArgs_lit_ok (v := .enum m) (fun _ => rfl) h₃
    have h : Act.setInternalMethod E (v :: .enum m :: ws) σ₁ cx = .ok σ' cx' := h
    unfold Act.setInternalMethod at h
    split at h
    · next o m' g heq =>
      cases heq; cases h
      rcases hm with hm | ⟨y, rfl, hy⟩
      · exact hs₁.trans (setField_stays hm)
      · refine setField_elsewhere hs₁ (new hy ?_)
        rcases h₀ with ⟨i, hi, hv, _⟩ | ⟨hn, _⟩
        · cases hi; exact hv
        · exact absurd rfl (hn y)
    · cases h
  · refine ⟨?_, calm nofun⟩
    obtain ⟨ws, _, rfl⟩ := evalArgs_var_ok he
    have h : Act.setMethodsOf E (local? L y :: ws) σ₁ cx = .ok σ' cx' := h
    unfold Act.setMethodsOf at h
    split at h
    · next o kind heq =>
      split at h
      · cases h
        injection heq with ho _
        exact setMethods_elsewhere (new hy ho) _ hs₁
      · cases h
    · cases h
  · refine ⟨?_, calm nofun⟩
    obtain ⟨v, σ₂, ws, _, h₃, rfl⟩ := evalArgs_cons_ok he
    obtain ⟨ws, _, rfl⟩ := evalArgs_var_ok h₃
    have h : Act.createDataProperty E (v :: local? L y :: ws) σ₁ cx = .ok σ' cx' := h
    unfold Act.createDataProperty at h
    split at h
    · next k' o d heq =>
      injection heq with _ heq
      injection heq with ho _
      split at h
      · cases h; exact setProp_elsewhere hs₁ (new hy ho)
      · cases h
      · cases h
    · cases h
  · have names : namesNothingGuarded .setComponent vs := by
      obtain ⟨v, σ₂, ws, _, h₃, rfl⟩ := evalArgs_cons_ok he
      obtain ⟨ws, _, rfl⟩ := evalArgs_lit_ok (v := .enum m) (fun _ => rfl) h₃
      rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> first | exact hm | trivial
    have := leave rfl names; exact ⟨hs₁.trans this, (Kinds.of_grows hg).trans this.kind⟩
  · have names : namesNothingGuarded .removeField vs := by
      obtain ⟨v, σ₂, ws, _, h₃, rfl⟩ := evalArgs_cons_ok he
      obtain ⟨ws, _, rfl⟩ := evalArgs_lit_ok (v := .enum m) (fun _ => rfl) h₃
      rcases ws with _ | ⟨_, _⟩ <;> first | exact hm | trivial
    have := leave rfl names; exact ⟨hs₁.trans this, (Kinds.of_grows hg).trans this.kind⟩

/-- The store after an instruction that the check accepts is a later one. -/
theorem own_later (ha : Answers M) (hh : HostKeeps H) {es : List Entry} {i : Instr} (hok : okAt es pc i = true) (hal : AllHold es b pc L σ) (hs : Stays b σ)
    (h : Own P H i pc L σ pc' L' σ') : Stays b σ' ∧ Kinds σ σ' := by
  obtain ⟨E, _, h⟩ := h
  have grown {σ₁ : M.Store} (hg : Grows σ σ₁) : Stays b σ₁ ∧ Kinds σ σ₁ := ⟨hs.trans (.of_grows hg), .of_grows hg⟩
  cases i with
  | eval d e => obtain ⟨v, he, _, _⟩ := h; exact grown (grows_ok (eval_adds ha _ _ _ _) he)
  | setField r f e =>
    obtain ⟨v, σ₁, _, _, h⟩ := h
    obtain ⟨x, he, rfl⟩ : ∃ x, (evalAll E L [r, e] σ = .ok [.record x, v] σ₁ ∨ evalAll E L [r, e] σ = .ok [.obj x, v] σ₁) ∧ σ' = M.setField σ₁ x f v := by
      rcases h with ⟨x, he, e⟩ | ⟨x, he, _, e⟩
      · exact ⟨x, .inl he, e⟩
      · exact ⟨x, .inr he, e⟩
    have hg : Grows σ σ₁ := by rcases he with he | he <;> exact grows_ok (evalAll_adds ha _ _ _ _) he
    obtain ⟨hs₁, hk⟩ := grown hg
    refine ⟨?_, hk.trans (setField_calm _ _ _ _).kinds⟩
    rcases okAt_setField hok with hf | ⟨y, rfl, hy⟩ | ⟨rfl, rfl⟩
    · exact hs₁.trans (setField_stays hf)
    · refine setField_elsewhere hs₁ (hal.owned hs hy ?_)
      rcases he with he | he <;> obtain ⟨w, σ₂, ws, h₀, _, h₂⟩ := evalAll_cons_ok he <;> cases h₂
      · exact .inr (eval_var_ok h₀).1
      · exact .inl (eval_var_ok h₀).1
    · have hv : v = .bool false := by
        rcases he with he | he <;> obtain ⟨w, σ₂, ws, _, h₁, h₂⟩ := evalAll_cons_ok he <;> cases h₂ <;>
          (obtain ⟨w, σ₃, ws, h₃, _, h₂⟩ := evalAll_cons_ok h₁; cases h₂; cases h₃; rfl)
      subst hv
      exact hs₁.trans setExtensible_stays
  | setElem l j e =>
    obtain ⟨w, n, v, x, σ₁, he, rfl, _, _⟩ := h
    obtain ⟨hs₁, hk⟩ := grown (grows_ok (evalAll_adds ha _ _ _ _) he)
    exact ⟨hs₁.trans (setElem_stays _ _ _ _), hk.trans (setElem_stays _ _ _ _).kind⟩
  | act x args => obtain ⟨vs, σ₁, cx, cx', he, hr, _, _⟩ := h; exact act_later ha hok hal hs he hr
  | call d f args =>
    obtain ⟨_, v, vs, σ₁, _, he, h⟩ := h
    obtain ⟨hs₁, hk⟩ := grown (grows_ok (evalArgs_adds ha _ _ _ _) he)
    rcases h with ⟨t, k, h, h', _, _, ho | ⟨answer, x, ho, hx⟩⟩ | ⟨w, e, _, _, hg⟩
    · exact ⟨hs₁.trans (hh.value ho).1, hk.trans (hh.value ho).1.kind⟩
    · exact ⟨hs₁.trans (hh.choice ho hx).1, hk.trans (hh.choice ho hx).1.kind⟩
    · exact ⟨hs₁.trans (.of_grows hg), hk.trans (.of_grows hg)⟩
  | returnIfAbrupt d e | mustBeNormal d e => obtain ⟨v, w, he, _, _⟩ := h; exact grown (grows_ok (eval_adds ha _ _ _ _) he)
  | jump _ | loop _ => obtain ⟨_, _, rfl⟩ := h; exact ⟨hs, .refl _⟩
  | branch t skip => obtain ⟨_, ⟨ht, _⟩ | ⟨ht, _⟩⟩ := h <;> exact grown (grows_ok (test_adds ha _ _ _ _) ht)
  | next x r skip => obtain ⟨rfl, _⟩ := h; exact ⟨hs, .refl _⟩
  | nextSuch x r t skip => obtain ⟨_, o, he⟩ := h; exact grown (grows_ok (seekNext_adds ha _ _ _ _ _ _ _) he)
  | first x r xs t skip => obtain ⟨_, o, he⟩ := h; exact grown (grows_ok (lookForFirst_adds ha _ _ _ _ _ _ _) he)
  | search what d x xs t => obtain ⟨_, found, v, he, _⟩ := h; exact grown (grows_ok (lookFor_adds ha _ _ _ _ _ _ _) he)
  | assert t => obtain ⟨ht, _, _⟩ := h; exact grown (grows_ok (test_adds ha _ _ _ _) ht)
  | ret _ | resume _ _ _ | suspend _ _ _ _ | unsupported _ => exact h.elim

/-- It goes on at one of the lines that the check looks at. -/
theorem own_nexts {i : Instr} (h : Own P H i pc L σ pc' L' σ') : pc' ∈ nexts pc i := by
  obtain ⟨E, _, h⟩ := h
  cases i with
  | eval _ _ | returnIfAbrupt _ _ | mustBeNormal _ _ => obtain ⟨_, _, h⟩ := h; simp only [nexts, List.mem_singleton]; first | exact h.1 | exact h.2.1 | (obtain ⟨_, h, _⟩ := h; exact h)
  | setField r f e => obtain ⟨_, _, h, _, _⟩ := h; simpa [nexts] using h
  | setElem l j e => obtain ⟨_, _, _, _, _, _, _, h, _⟩ := h; simpa [nexts] using h
  | act x args => obtain ⟨_, _, _, _, _, _, h, _⟩ := h; simpa [nexts] using h
  | call d f args => simpa [nexts] using h.1
  | jump _ | loop _ => simpa [nexts] using h.1
  | branch t skip => obtain ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ := h <;> simp [nexts, h]
  | next x r skip => obtain ⟨_, ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩⟩ := h <;> simp [nexts, h]
  | nextSuch x r t skip => obtain ⟨h | h | h, _⟩ := h <;> simp [nexts, h]
  | first x r xs t skip => obtain ⟨h | h, _⟩ := h <;> simp [nexts, h]
  | search what d x xs t => simpa [nexts] using h.1
  | assert t => simpa [nexts] using h.2.1
  | ret _ | resume _ _ _ | suspend _ _ _ _ | unsupported _ => exact h.elim

theorem ne_of_not_beq {m n : Nat} (h : (!Nat.beq m n) = true) : m ≠ n := by
  rintro rfl; rw [Nat.beq_refl] at h; cases h

/-- A local that the check says it leaves alone. -/
theorem own_alone {i : Instr} {x : Nat} {k : Known} (hl : leavesAlone x k i = true) (h : Own P H i pc L σ pc' L' σ') : local? L' x = local? L x := by
  obtain ⟨E, _, h⟩ := h
  cases i with
  | eval d e => obtain ⟨_, _, _, rfl⟩ := h; exact local_set (ne_of_not_beq hl)
  | returnIfAbrupt d e | mustBeNormal d e => obtain ⟨_, _, _, _, rfl⟩ := h; exact local_set (ne_of_not_beq hl)
  | setField r f e => obtain ⟨_, _, _, rfl, _⟩ := h; rfl
  | setElem l j e => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; rfl
  | act y args => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h; rfl
  | call d f args =>
    obtain ⟨_, _, _, _, rfl, _⟩ := h
    have hl : (!Nat.beq d x && !decide (k = .new)) = true := hl
    rw [Bool.and_eq_true] at hl
    exact local_set (ne_of_not_beq hl.1)
  | jump _ | loop _ => obtain ⟨_, rfl, _⟩ := h; rfl
  | branch t skip => obtain ⟨rfl, _⟩ := h; rfl
  | next y r skip =>
    have hl : (!Nat.beq y x && !Nat.beq r x) = true := hl
    rw [Bool.and_eq_true] at hl
    obtain ⟨_, ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := h
    · rw [local_set (ne_of_not_beq hl.1), local_set (ne_of_not_beq hl.2)]
    · rfl
  | assert t => obtain ⟨_, _, rfl⟩ := h; rfl
  | nextSuch _ _ _ _ | first _ _ _ _ _ | search _ _ _ _ _ => cases hl
  | ret _ | resume _ _ _ | suspend _ _ _ _ | unsupported _ => exact h.elim

/-! ## What an instruction puts into a local -/

theorem not_object_of_new {r : Ref} (hs : Stays b σ) (h : M.kind σ r = none) : M.kind b r ≠ some n%"Object" := fun hb => by
  rw [hs.kind r (by rw [hb]; exact nofun), hb] at h; cases h

theorem alloc_fresh {k : Name} {fs : List (Name × Value M)} {x : Ref × M.Store} (h : M.alloc σ k fs = x) : M.kind σ x.1 = none ∧ M.kind x.2 x.1 = some k := by
  subst h
  exact ⟨congrArg Contents.kind (M.laws.alloc_new σ k fs), congrArg Contents.kind ((M.laws.alloc_contents σ k fs _).trans (ite_eq_left rfl))⟩

theorem newRecord_gives {E : Env M} {s : Name} {v : Value M} (hn : Nat.beq s n%"Object" = false) (h : Prim.newRecord E [.enum s] σ = .ok v σ') : ∃ r, v = .record r ∧ IsRecord σ' r := by
  have h : (match M.alloc σ s [] with | (r, σ) => Res.ok (Val.record r : Value M) σ) = .ok v σ' := h
  cases ha : M.alloc σ s [] with
  | mk r σ₁ =>
    rw [ha] at h
    cases h
    have hk : M.kind σ' r = some s := (alloc_fresh ha).2
    refine ⟨r, rfl, ?_, ?_⟩ <;> rw [hk]
    · exact nofun
    · intro e
      cases e; cases hn

theorem newObject_gives {E : Env M} {vs : List (Value M)} {v : Value M} (hs : Stays b σ) (h : Prim.newObject E vs σ = .ok v σ') : ∃ o, v = .obj o ∧ M.kind b o ≠ some n%"Object" := by
  unfold Prim.newObject at h
  split at h
  · split at h
    · split at h
      next o σ₁ ha => cases h; exact ⟨o, rfl, not_object_of_new hs (alloc_fresh ha).1⟩
    · cases h
  · cases h

theorem newBuiltinFunction_gives {E : Env M} {vs : List (Value M)} {v : Value M} (hs : Stays b σ) (h : Prim.newBuiltinFunction E vs σ = .ok v σ') : ∃ o, v = .obj o ∧ M.kind b o ≠ some n%"Object" := by
  unfold Prim.newBuiltinFunction at h
  split at h
  · split at h
    · simp only at h
      injection h with h _
      subst h
      refine ⟨_, rfl, ?_⟩
      unfold Prim.createObject
      split
      next l σ₂ ha =>
      have hg : Grows σ σ₂ := alloc_keeps ha
      exact not_object_of_new (hs.trans (.of_grows hg)) (alloc_fresh rfl).1
    · cases h
  · cases h

theorem eval_prim_ok {E : Env M} {p : Notation.Prim} {es : List Exp} {v : Value M} (h : eval E L (.prim p es) σ = .ok v σ') : ∃ vs σ₁, evalArgs E L es σ = .ok vs σ₁ ∧ Prim.run p E vs σ₁ = .ok v σ' := by
  unfold eval at h
  cases ha : evalArgs E L es σ with
  | ok vs σ₁ => rw [ha] at h; exact ⟨vs, σ₁, rfl, h⟩
  | fail _ _ => rw [ha] at h; cases h

/-- What `puts` says of an instruction that is no call. -/
theorem own_puts (ha : Answers M) {es : List Entry} {i : Instr} {x : Nat} {k : Known} (hp : puts es pc x k i = true) (hal : AllHold es b pc L σ) (hs : Stays b σ)
    (hc : ∀ d f args, i ≠ .call d f args) (h : Own P H i pc L σ pc' L' σ') : k.Holds b σ' (local? L' x) := by
  obtain ⟨E, _, h⟩ := h
  have put {d : Nat} {v : Value M} (hd : Nat.beq d x = true) (hv : k.Holds b σ' v) : k.Holds b σ' (local? (setLocal L d v) x) := by
    have := Nat.eq_of_beq_eq_true hd
    subst this
    rcases local_set_self (L := L) (i := d) (v := v) with e | e <;> rw [e]
    · exact hv
    · exact .absent
  unfold puts at hp
  split at hp
  · next d s =>
    obtain ⟨v, he, _, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    obtain ⟨⟨hd, rfl⟩, hn⟩ := hp
    obtain ⟨vs, σ₁, h₁, h₂⟩ := eval_prim_ok he
    obtain ⟨ws, h₃, rfl⟩ := evalArgs_lit_ok (v := .enum s) (fun _ => rfl) h₁
    obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok h₃
    exact put hd (.inr (newRecord_gives (E := E) hn h₂))
  · next d args =>
    obtain ⟨v, he, _, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hd, rfl⟩ := hp
    obtain ⟨vs, σ₁, h₁, h₂⟩ := eval_prim_ok he
    exact put hd (.inr (newObject_gives (E := E) (hs.trans (.of_grows (grows_ok (evalArgs_adds ha _ _ _ _) h₁))) h₂))
  · next d args =>
    obtain ⟨v, he, _, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hd, rfl⟩ := hp
    obtain ⟨vs, σ₁, h₁, h₂⟩ := eval_prim_ok he
    exact put hd (.inr (newBuiltinFunction_gives (E := E) (hs.trans (.of_grows (grows_ok (evalArgs_adds ha _ _ _ _) h₁))) h₂))
  · next d f args => exact absurd rfl (hc _ _ _)
  · next d y =>
    obtain ⟨v, w, he, _, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hd, rfl⟩, hy⟩ := hp
    obtain ⟨hl, rfl⟩ := eval_var_ok he
    rcases hal.knows hy with e | ⟨t, w', x', e, hr⟩ <;> rw [hl] at e <;> cases e
    exact put hd (.inr (hr rfl))
  · cases hp

/-! ## The check is enough -/

/-- The locals that an activation of an algorithm begins with: a value for each parameter. -/
def Begins (P : Machine.Program) (g : AlgId) (L : Locals M) : Prop := ∃ q ws, P.def? g = some (.proc q) ∧ ws.length = q.params.length ∧ L = initialLocals ws q.size

/-- What is known of the algorithms is enough for the check. -/
structure Fits (P : Machine.Program) (S : Specs M) : Prop where
  later : ∀ σ σ', S.later σ σ' ↔ Stays σ σ'
  quick : ∀ g, S.quick g ↔ g = n%"MakeBasicObject"
  /-- Only two operations ask for anything. -/
  free : ∀ g L σ, g ≠ n%"ValidateAndApplyPropertyDescriptor" → g ≠ n%"CompletePropertyDescriptor" → Begins P g L → S.pre g L σ
  validates : ∀ L σ, Begins P n%"ValidateAndApplyPropertyDescriptor" L → local? L 0 = .undefined → S.pre n%"ValidateAndApplyPropertyDescriptor" L σ
  completes : ∀ L σ, Begins P n%"CompletePropertyDescriptor" L → (S.pre n%"CompletePropertyDescriptor" L σ ↔ Known.record.Holds σ σ (local? L 0))
  /-- What two others leave. -/
  makes : ∀ L σ v σ', Begins P n%"MakeBasicObject" L → S.post n%"MakeBasicObject" L σ v σ' → Stays σ σ' ∧ Calm σ σ' ∧ Known.new.Holds σ σ' v
  describes : ∀ L σ v σ', Begins P n%"ToPropertyDescriptor" L → S.post n%"ToPropertyDescriptor" L σ v σ' → Known.completion.Holds σ' σ' v

/-- What the check has found of a program. -/
structure Checked (P : Machine.Program) : Prop where
  ids : ∀ g q, P.def? g = some (.proc q) → q.id = g
  flows : ∀ g q, P.def? g = some (.proc q) → byHand.any (Nat.beq g) = false → flows q (entriesOf g) = true
  rules : NamesItsRules P
  /-- Those that the check names have steps, and take their first argument as it is. -/
  named : ∀ g ∈ [n%"MakeBasicObject", n%"ToPropertyDescriptor", n%"CompletePropertyDescriptor", n%"ValidateAndApplyPropertyDescriptor"], ∃ q ps, P.def? g = some (.proc q) ∧ q.params = .required :: ps
  /-- MakeBasicObject makes no calls and returns no error at a limit. -/
  quick : ¬Throws P n%"MakeBasicObject" ∧ ∀ pc p i, Machine.fetch P n%"MakeBasicObject" pc = some ⟨p, i⟩ → isOwn i = true

theorem flowsFrom_at {es : List Entry} {i : Instr} {p : Notation.StepPath} : ∀ {ls : List Line} {n k : Nat}, flowsFrom es n ls = true → ls[k]? = some ⟨p, i⟩ →
    okAt es (n + k) i = true ∧ es.all (keepsEntry es (n + k) i) = true
  | [], _, _, _, h => by cases h
  | l :: ls, n, 0, hf, h => by
    cases h
    unfold flowsFrom at hf
    simp only [Bool.and_eq_true] at hf
    exact hf.1
  | l :: ls, n, k + 1, hf, h => by
    unfold flowsFrom at hf
    simp only [Bool.and_eq_true] at hf
    have := flowsFrom_at (n := n + 1) (k := k) hf.2 h
    rwa [show n + 1 + k = n + (k + 1) by omega] at this

theorem fetch_line {q : Proc} {p : Notation.StepPath} {i : Instr} (hq : P.def? a = some (.proc q)) (h : Machine.fetch P a pc = some ⟨p, i⟩) : q.code.toList[pc]? = some ⟨p, i⟩ := by
  unfold Machine.fetch at h
  rw [hq] at h
  have h : item? q.code pc = some ⟨p, i⟩ := h
  rw [item?_eq] at h
  rw [Array.getElem?_toList]; exact h

/-- A first parameter that is required has the first argument, as it is. -/
theorem bind_first {ps : List Notation.ParamMode} {lenient : Bool} {v : Value M} {args ws : List (Value M)} (h : bindArgs lenient (.required :: ps) (v :: args) σ = .ok ws σ') {size : Nat} :
    local? (initialLocals ws size) 0 = v := by
  have h : prependTo v (bindArgs lenient ps args σ) = .ok ws σ' := by unfold bindArgs at h; exact h
  obtain ⟨ws, _, rfl⟩ := prependTo_ok h
  rfl

theorem bindArgs_length {lenient : Bool} : ∀ {ps : List Notation.ParamMode} {args ws : List (Value M)} {σ σ' : M.Store}, bindArgs lenient ps args σ = .ok ws σ' → ws.length = ps.length := by
  intro ps
  induction ps with
  | nil =>
    intro args ws σ σ' h
    cases args with
    | nil => unfold bindArgs at h; cases h; rfl
    | cons _ _ => cases lenient <;> unfold bindArgs at h <;> cases h; rfl
  | cons p ps ih =>
    intro args ws σ σ' h
    have put {v : Value M} {args' : List (Value M)} {σ₁ : M.Store} (h : prependTo v (bindArgs lenient ps args' σ₁) = .ok ws σ') : ws.length = (p :: ps).length := by
      obtain ⟨ws', h', rfl⟩ := prependTo_ok h
      rw [List.length_cons, List.length_cons, ih h']
    cases p with
    | rest =>
      unfold bindArgs at h
      split at h
      · next hl => exact put h
      · cases h
    | required =>
      cases args with
      | nil => cases lenient <;> unfold bindArgs at h <;> first | exact put h | cases h
      | cons v args => unfold bindArgs at h; exact put h
    | optional =>
      cases args with
      | nil => unfold bindArgs at h; exact put h
      | cons v args => unfold bindArgs at h; exact put h
/-- What a call begins has a value for each parameter. -/
theorem CanBegin.begins {E : Env M} {f : Callee} {vs : List (Value M)} {q : Proc} {L₁ : Locals M} (hc : ∀ g q, P.def? g = some (.proc q) → q.id = g) (h : CanBegin P H E σ f vs q L₁ σ₂) :
    Begins P q.id L₁ := by
  obtain ⟨t, ws, _, rfl, ⟨hd, hb⟩ | ⟨_, k, h, h', c, as, σ₃, _, hd, hb⟩⟩ := h
  · exact ⟨q, ws, by rw [hc _ _ hd]; exact hd, bindArgs_length hb, rfl⟩
  · exact ⟨q, ws, by rw [hc _ _ hd]; exact hd, bindArgs_length hb, rfl⟩

/-- A call of an algorithm by its name begins that one. -/
theorem canBegin_alg {E : Env M} {g : AlgId} {vs : List (Value M)} {q q' : Proc} {L₁ : Locals M} (hq : P.def? g = some (.proc q')) (h : CanBegin P H E σ (.alg g) vs q L₁ σ₂) :
    q = q' ∧ ∃ ws, bindArgs false q.params vs σ = .ok ws σ₂ ∧ L₁ = initialLocals ws q.size := by
  obtain ⟨t, ws, ht, rfl, h⟩ := h
  cases ht
  rcases h with ⟨hd, hb⟩ | ⟨hd, _⟩
  · rw [hq] at hd; cases hd; exact ⟨rfl, ws, hb, rfl⟩
  · rw [hq] at hd; cases hd

/-- A call that names none of those that are only named begins nothing that asks for anything. -/
theorem CanBegin.free {E : Env M} {f : Callee} {vs : List (Value M)} {q : Proc} {L₁ : Locals M} (hh : HostKeeps H) (hc : Checked P) (fit : Fits P S) (hE : E.prog = P) (h : CanBegin P H E σ f vs q L₁ σ₂)
    (hf : ∀ g, f = .alg g → isOnlyNamed g = false) : S.pre q.id L₁ σ₂ := by
  have hn : isOnlyNamed q.id = false := by
    cases hq : isOnlyNamed q.id with
    | false => rfl
    | true =>
      obtain ⟨t, ws, ht, _, ⟨hd, _⟩ | ⟨_, k, h, h', c, as, σ₃, ho, hd, _⟩⟩ := h
      · have hid := hc.ids _ _ hd
        rw [hid] at hq
        rw [hf _ (resolve_named ht (fun op table n r n' h₁ h₂ => hc.rules op table n r n' (hE ▸ h₁) h₂) hq)] at hq
        exact hq.symm
      · have hid := hc.ids _ _ hd
        rw [hid, (hh.call ho).2.2] at hq; exact hq.symm
  refine fit.free _ _ _ ?_ ?_ (h.begins hc.ids) <;> (intro e; rw [e] at hn; exact absurd hn (by decide))

section
variable (ha : Answers M) (hh : HostKeeps H) (hp : HasNoShortcuts P) (hc : Checked P) (fit : Fits P S)
include ha hh hp hc fit

omit hp in
/-- What a call that the check accepts sees to. -/
theorem call_owes {es : List Entry} {d : Nat} {f : Callee} {args : List Exp} (hok : okAt es pc (.call d f args) = true) (hal : AllHold es b pc L σ) (hs : Stays b σ) {E : Env M} (hE : E.prog = P)
    {vs : List (Value M)} {q : Proc} {L₁ : Locals M} (he : evalArgs E L args σ = .ok vs σ₁) (hb : CanBegin P H E σ₁ f vs q L₁ σ₂) : Stays b σ₂ ∧ Kinds σ σ₂ ∧ S.pre q.id L₁ σ₂ := by
  have hg := grows_ok (evalArgs_adds ha _ _ _ _) he
  have hs₁ : Stays b σ₁ := hs.trans (.of_grows hg)
  obtain ⟨hs₂, hk₂⟩ : Stays b σ₂ ∧ Kinds σ σ₂ := by
    obtain ⟨t, ws, _, _, ⟨_, hbi⟩ | ⟨_, k, h, h', c, as, σ₃, ho, _, hbi⟩⟩ := hb
    · have := grows_ok (bindArgs_adds _ _ _) hbi
      exact ⟨hs₁.trans (.of_grows this), (Kinds.of_grows hg).trans (.of_grows this)⟩
    · have := grows_ok (bindArgs_adds _ _ _) hbi
      exact ⟨(hs₁.trans (hh.call ho).1).trans (.of_grows this), ((Kinds.of_grows hg).trans (hh.call ho).1.kind).trans (.of_grows this)⟩
  refine ⟨hs₂, hk₂, ?_⟩
  have hbe := hb.begins hc.ids
  -- an algorithm that is not only named asks for nothing
  by_cases hn : isOnlyNamed q.id = true
  case neg =>
    refine fit.free _ _ _ ?_ ?_ hbe <;> (intro e; rw [e] at hn; exact hn (by decide))
  -- the others are called by their names
  have hf : f = .alg q.id := by
    obtain ⟨t, ws, ht, _, ⟨hd, _⟩ | ⟨_, k, h, h', c, as, σ₃, ho, hd, _⟩⟩ := hb
    · have hid := hc.ids _ _ hd
      rw [hid] at hn ⊢
      exact resolve_named ht (fun op table n r n' h₁ h₂ => hc.rules op table n r n' (hE ▸ h₁) h₂) hn
    · have hid := hc.ids _ _ hd
      rw [hid, (hh.call ho).2.2] at hn; cases hn
  subst hf
  by_cases h₁ : q.id = n%"ValidateAndApplyPropertyDescriptor"
  · rw [h₁] at hok hb hbe ⊢
    obtain ⟨q', ps, hq', hps⟩ := hc.named n%"ValidateAndApplyPropertyDescriptor" (by decide)
    obtain ⟨rfl, ws, hbi, rfl⟩ := canBegin_alg hq' hb
    obtain ⟨rest, rfl⟩ := okAt_validates hok
    obtain ⟨vs, _, rfl⟩ := evalArgs_lit_ok (v := .undefined) (fun _ => rfl) he
    rw [hps] at hbi
    exact fit.validates _ _ hbe (bind_first hbi)
  by_cases h₂ : q.id = n%"CompletePropertyDescriptor"
  · rw [h₂] at hok hb hbe ⊢
    obtain ⟨q', ps, hq', hps⟩ := hc.named n%"CompletePropertyDescriptor" (by decide)
    obtain ⟨rfl, ws, hbi, rfl⟩ := canBegin_alg hq' hb
    obtain ⟨x, rfl, hx⟩ := okAt_completes hok
    obtain ⟨vs, _, rfl⟩ := evalArgs_var_ok he
    rw [hps] at hbi
    rw [fit.completes _ _ hbe, bind_first hbi]
    exact (hal.knows hx).later hk₂ nofun
  exact fit.free _ _ _ h₁ h₂ hbe

omit ha hh hp in
/-- What the entries say holds at the beginning. -/
theorem flows_start {q : Proc} (hq : P.def? a = some (.proc q)) (hf : flows q (entriesOf a) = true) (hb : ∀ L σ, S.pre a L σ → Begins P a L) (hpre : S.pre a L₀ σ₀) : AllHold (entriesOf a) σ₀ 0 L₀ σ₀ := by
  have hid := hc.ids _ _ hq
  have hf : ((entriesOf a).all (fun e => !e.covers 0 || isGiven q.id e) && flowsFrom (entriesOf a) 0 q.code.toList) = true := hf
  rw [Bool.and_eq_true] at hf
  · intro e he hcov
    have := List.all_eq_true.1 hf.1 e he
    rw [hcov] at this
    have : isGiven q.id e = true := this
    unfold isGiven at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := this
    have h₁ := Nat.eq_of_beq_eq_true h₁
    have h₂ := Nat.eq_of_beq_eq_true h₂
    rw [h₃, h₂]
    rw [hid] at h₁
    subst h₁
    exact (fit.completes _ _ (hb _ _ hpre)).1 hpre

omit hp in
/-- Each instruction keeps it, and sees to what it owes. -/
theorem flows_step {q : Proc} {p : Notation.StepPath} {i : Instr} (hq : P.def? a = some (.proc q)) (hf : flows q (entriesOf a) = true) (h₁ : S.later b σ) (hal : AllHold (entriesOf a) b pc L σ)
    (hfe : Machine.fetch P a pc = some ⟨p, i⟩) : Owes P H S i b L σ ∧ ∀ {b' pc' L' σ'}, After P H S i b pc L σ b' pc' L' σ' → S.later b' σ' ∧ AllHold (entriesOf a) b' pc' L' σ' := by
  have hid := hc.ids _ _ hq
  have hf : ((entriesOf a).all (fun e => !e.covers 0 || isGiven q.id e) && flowsFrom (entriesOf a) 0 q.code.toList) = true := hf
  rw [Bool.and_eq_true] at hf
  · have hs : Stays b σ := (fit.later _ _).1 h₁
    have hline := flowsFrom_at hf.2 (fetch_line hq hfe)
    rw [Nat.zero_add] at hline
    obtain ⟨hok, hkeep⟩ := hline
    -- an entry at the next line
    have entry {e : Entry} (he : e ∈ entriesOf a) {pc' : Nat} (hn : pc' ∈ nexts pc i) (hcov : e.covers pc' = true) :
        puts (entriesOf a) pc e.var e.known i = true ∨ e.covers pc = true ∧ leavesAlone e.var e.known i = true := by
      have := List.all_eq_true.1 (List.all_eq_true.1 hkeep e he) pc' hn
      simp only [hcov, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at this
      exact this
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro d f args E vs σ₁ q' L₁ σ₂ rfl hE he hb
      obtain ⟨h₂, _, h₃⟩ := call_owes ha hh hc fit hok hal hs hE he hb
      exact ⟨(fit.later _ _).2 h₂, h₃⟩
    · rintro args E r g vs q' ws σ₁ σ₂ rfl hE he hg hn hb
      have hg' := hc.ids _ _ hg
      refine ⟨fun hqu => ?_, fun σ' _ => fit.free _ _ _ ?_ ?_ ⟨q', ws, by rw [hg']; exact hg, bindArgs_length hb, rfl⟩⟩
      · rw [hg', fit.quick] at hqu; subst hqu; exact absurd hn (by decide)
      · intro e; rw [hg'] at e; subst e; exact absurd hn (by decide)
      · intro e; rw [hg'] at e; subst e; exact absurd hn (by decide)
    · rintro args E vs σ₁ cx w σ' rfl
      cases hok
    · intro b' pc' L' σ' hafter
      cases hafter with
      | own ho =>
        obtain ⟨hl, hk⟩ := own_later ha hh hok hal hs ho
        refine ⟨(fit.later _ _).2 hl, fun e he hcov => ?_⟩
        rcases entry he (own_nexts ho) hcov with hput | ⟨hc₀, hlone⟩
        · by_cases hcall : ∃ d f args, i = .call d f args
          · obtain ⟨d, f, args, rfl⟩ := hcall
            obtain ⟨E, _, _, v, vs, σ₁, _, _, h⟩ := ho
            have hproc {g : AlgId} (hg : g ∈ [n%"MakeBasicObject", n%"ToPropertyDescriptor", n%"CompletePropertyDescriptor", n%"ValidateAndApplyPropertyDescriptor"]) (hf : f = .alg g) : False := by
              subst hf
              obtain ⟨q', _, hq', _⟩ := hc.named g hg
              rcases h with ⟨t, _, _, _, ht, hd, _⟩ | ⟨w, _, hm, _⟩
              · cases ht; rw [hq'] at hd; cases hd
              · cases hm
            rcases (puts_call hput).2 with ⟨hf, _⟩ | ⟨hf, _⟩
            · exact (hproc (by decide) hf).elim
            · exact (hproc (by decide) hf).elim
          · exact own_puts ha hput hal hs (fun d f args e => hcall ⟨d, f, args, e⟩) ho
        · rw [own_alone hlone ho]; exact (hal e he hc₀).kinds hk
      | @call d f args E vs σ₁ q' L₁ σ₂ v σ' hi hE he hb hn hs' hv =>
        subst hi
        obtain ⟨_, hk, _⟩ := call_owes ha hh hc fit hok hal hs hE he hb
        have hk := hk.trans ((fit.later _ _).1 hs').kind
        refine ⟨S.refl _, fun e he₁ hcov => ?_⟩
        rcases entry he₁ (by simp [nexts]) hcov with hput | ⟨hc₀, hlone⟩
        · obtain ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, hkn⟩⟩ := puts_call hput
          · obtain ⟨q₀, _, hq₀, _⟩ := hc.named n%"MakeBasicObject" (by decide)
            obtain ⟨rfl, _⟩ := canBegin_alg hq₀ hb
            rw [hc.ids _ _ hq₀] at hn
            exact absurd ((fit.quick _).2 rfl) hn
          · obtain ⟨q₀, _, hq₀, _⟩ := hc.named n%"ToPropertyDescriptor" (by decide)
            obtain ⟨rfl, _⟩ := canBegin_alg hq₀ hb
            rw [hc.ids _ _ hq₀] at hv
            rw [hkn]
            have hv : Known.completion.Holds b' b' v := by
              rcases hv with ⟨⟨w, x, rfl⟩, _⟩ | hv
              · exact .inr ⟨_, _, _, rfl, fun e => absurd e (by decide)⟩
              · exact fit.describes _ _ _ _ (by have := hb.begins hc.ids; rw [hc.ids _ _ hq₀] at this; exact this) hv
            rcases local_set_self (L := L) (i := e.var) (v := v) with h | h <;> rw [h]
            · exact hv
            · exact .absent
        · have hlone : (!Nat.beq d e.var && !decide (e.known = .new)) = true := hlone
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hlone
          rw [local_set (ne_of_not_beq (by rw [hlone.1]; rfl))]
          exact (hal e he₁ hc₀).later hk hlone.2
      | @part d f args E vs σ₁ q' L₁ σ₂ v σ' hi hE he hb hq' hv =>
        subst hi
        obtain ⟨_, hk, _⟩ := call_owes ha hh hc fit hok hal hs hE he hb
        have hbe := hb.begins hc.ids
        rw [(fit.quick _).1 hq'] at hv hbe
        rcases hv with ⟨_, ht⟩ | hv
        · exact absurd ht hc.quick.1
        obtain ⟨hl, _, hnew⟩ := fit.makes _ _ _ _ hbe hv
        refine ⟨(fit.later _ _).2 hl, fun e he₁ hcov => ?_⟩
        rcases entry he₁ (by simp [nexts]) hcov with hput | ⟨hc₀, hlone⟩
        · obtain ⟨rfl, ⟨rfl, hkn⟩ | ⟨rfl, _⟩⟩ := puts_call hput
          · rw [hkn]
            rcases local_set_self (L := L) (i := e.var) (v := v) with h | h <;> rw [h]
            · exact hnew
            · exact .absent
          · obtain ⟨q₀, _, hq₀, _⟩ := hc.named n%"ToPropertyDescriptor" (by decide)
            obtain ⟨rfl, _⟩ := canBegin_alg hq₀ hb
            rw [hc.ids _ _ hq₀] at hq'
            exact absurd ((fit.quick _).1 hq') (by decide)
        · have hlone : (!Nat.beq d e.var && !decide (e.known = .new)) = true := hlone
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hlone
          rw [local_set (ne_of_not_beq (by rw [hlone.1]; rfl))]
          exact (hal e he₁ hc₀).later (hk.trans hl.kind) hlone.2
      | wait hi hs' =>
        refine ⟨S.refl _, fun e he₁ hcov => ?_⟩
        rcases hi with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rcases entry he₁ (by simp [nexts]) hcov with hput | ⟨_, hlone⟩ <;> first | cases hput | cases hlone

/-- What the entries say of the locals holds wherever an activation is. -/
theorem flows_holds {q : Proc} (hq : P.def? a = some (.proc q)) (hf : flows q (entriesOf a) = true) (hb : ∀ L σ, S.pre a L σ → Begins P a L) (h : From P H S a L₀ σ₀ b pc L σ) :
    S.pre a L₀ σ₀ ∧ S.later σ₀ b ∧ S.later b σ ∧ AllHold (entriesOf a) b pc L σ :=
  h.inv ha hp (fun _ _ b pc L σ => AllHold (entriesOf a) b pc L σ) (flows_start hc fit hq hf hb) fun _ _ h₁ hal hfe => flows_step ha hh hc fit hq hf h₁ hal hfe

/-- spec 010 FR12: an algorithm whose code the check accepts keeps what the invariants speak of, wherever its activation is. -/
theorem flows_passes {q : Proc} (hq : P.def? a = some (.proc q)) (hf : flows q (entriesOf a) = true) (hb : ∀ L σ, S.pre a L σ → Begins P a L) : PassesOn P H S a :=
  .of_inv ha hp (fun _ _ b pc L σ => AllHold (entriesOf a) b pc L σ) (fun hquick => by obtain rfl := (fit.quick a).1 hquick; exact hc.quick) (flows_start hc fit hq hf hb)
    fun _ _ h₁ hal hfe => flows_step ha hh hc fit hq hf h₁ hal hfe

end

end EcmaEngine.Invariants
