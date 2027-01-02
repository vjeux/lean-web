import EcmaEngine.Flow
import EcmaEngine.Safe

/-!
# Why the check of the code is enough

`flows_passes`: an algorithm whose code is as `flows` asks for it keeps what the invariants speak of, wherever its activation is, whatever its callees do.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {H : HostOps M} {P : Machine.Program} {S : Specs M} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' : Nat}

/-! ## What is known of a local -/

/-- Everything is of the kind that it was. -/
def Kinds (σ σ' : M.Store) : Prop := ∀ r, M.kind σ r ≠ none → M.kind σ' r = M.kind σ r

theorem Kinds.refl (σ : M.Store) : Kinds σ σ := fun _ _ => rfl
theorem Kinds.trans (h : Kinds σ σ₁) (h' : Kinds σ₁ σ₂) : Kinds σ σ₂ := fun r hr => (h' r (by rw [h r hr]; exact hr)).trans (h r hr)
theorem Kinds.of_grows (h : Grows σ σ') : Kinds σ σ' := (Calm.of_grows h).kinds

/-- The same, and no object has got other internal methods. -/
structure Firms (σ σ' : M.Store) : Prop where
  kinds : Kinds σ σ'
  methods : ∀ o f, IsObject σ o → isFirm f = true → M.field σ' o f = M.field σ o f

theorem Stays.firms (h : Stays P σ σ') : Firms σ σ' := ⟨h.kind, h.method⟩

theorem Firms.refl (σ : M.Store) : Firms σ σ := ⟨.refl σ, fun _ _ _ _ => rfl⟩

theorem Firms.trans (h : Firms σ σ₁) (h' : Firms σ₁ σ₂) : Firms σ σ₂ where
  kinds := h.kinds.trans h'.kinds
  methods o f ho hf := (h'.methods o f ((h.kinds o (by rw [show M.kind σ o = _ from ho]; exact nofun)).trans ho) hf).trans (h.methods o f ho hf)

/-- There is a Record at this address, and no object. -/
def IsRecord (σ : M.Store) (r : Ref) : Prop := M.kind σ r ≠ none ∧ M.kind σ r ≠ some n%"Object"

/-- What an entry says of a value, in the store `σ`; `b` is the store in which the activation got control. -/
def Known.Holds (b σ : M.Store) : Known → Value M → Prop
  | .new, v => v = .absent ∨ ∃ o, v = .obj o ∧ M.kind b o ≠ some n%"Object" ∧ M.kind σ o ≠ none
  | .record, v => v = .absent ∨ ∃ r, v = .record r ∧ IsRecord σ r
  | .completion, v => v = .absent ∨ ∃ t w x, v = .completion t w x ∧ (t = n%"normal" → ∃ r, w = .record r ∧ IsRecord σ r)
  | .seatless, v => ∀ r, recordIn v = some r → IsObject b r → Seatless b r
  | .foreign, v => v = .absent ∨ ∃ o, v = .obj o ∧ M.kind σ o ≠ none ∧ (IsObject σ o → ¬IsTyped σ o)

theorem IsRecord.kinds {r : Ref} (h : IsRecord σ r) (hc : Kinds σ σ') : IsRecord σ' r := by
  have := hc r h.1
  exact ⟨by rw [this]; exact h.1, by rw [this]; exact h.2⟩

theorem Kinds.there (h : Kinds σ σ') {o : Ref} (hk : M.kind σ o ≠ none) : M.kind σ' o ≠ none := by rw [h o hk]; exact hk

/-- What is known of a local while the activation has control, but for what an object is, which its own steps may change. -/
theorem Known.Holds.kinds {k : Known} {v : Value M} (h : k.Holds b σ v) (hc : Kinds σ σ') (hk : k ≠ .foreign) : k.Holds b σ' v := by
  cases k with
  | new => exact h.imp id fun ⟨o, e, h₁, h₂⟩ => ⟨o, e, h₁, hc.there h₂⟩
  | record => exact h.imp id fun ⟨r, e, hr⟩ => ⟨r, e, hr.kinds hc⟩
  | completion => exact h.imp id fun ⟨t, w, x, e, hr⟩ => ⟨t, w, x, e, fun ht => by obtain ⟨r, e, hr⟩ := hr ht; exact ⟨r, e, hr.kinds hc⟩⟩
  | seatless => exact h
  | foreign => exact absurd rfl hk

theorem foreign_firms {v : Value M} (h : Known.foreign.Holds b σ v) (hc : Firms σ σ') : Known.foreign.Holds b' σ' v := h.imp id fun ⟨o, e, hk, hn⟩ => ⟨o, e, hc.kinds.there hk, fun ho => by
  have ho : IsObject σ o := (hc.kinds o hk).symm.trans ho
  rw [typed_same fun f => hc.methods o f ho]; exact hn ho⟩

/-- Another activation has had control in between: what is there is there, but it isn't this activation's alone any more. -/
theorem Known.Holds.later {k : Known} {v : Value M} (h : k.Holds b σ v) (hc : Firms σ σ') (hk : k ≠ .new) (hk' : k ≠ .seatless) : k.Holds b' σ' v := by
  cases k with
  | new => exact absurd rfl hk
  | record => exact Known.Holds.kinds (k := .record) (b := b) h hc.kinds nofun
  | completion => exact Known.Holds.kinds (k := .completion) (b := b) h hc.kinds nofun
  | seatless => exact absurd rfl hk'
  | foreign => exact foreign_firms h hc

theorem Known.Holds.absent {k : Known} : k.Holds b σ (.absent : Value M) := by cases k <;> first | exact .inl rfl | exact nofun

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
theorem AllHold.owned {es : List Entry} (h : AllHold es b pc L σ) (hs : Stays P b σ) {x : Nat} (hx : isOwned es pc x = true) {r : Ref} (hr : local? L x = .obj r ∨ local? L x = .record r) :
    M.kind b r ≠ some n%"Object" := by
  unfold isOwned at hx
  rw [Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · rcases h.knows hx with e | ⟨o, e, ho, _⟩
    · rcases hr with hr | hr <;> (rw [e] at hr; cases hr)
    · rcases hr with hr | hr <;> rw [e] at hr <;> cases hr
      exact ho
  · rcases h.knows hx with e | ⟨s, e, hs₁, hs₂⟩
    · rcases hr with hr | hr <;> (rw [e] at hr; cases hr)
    · rcases hr with hr | hr <;> rw [e] at hr <;> cases hr
      intro hb
      exact hs₂ ((hs.kind r (by rw [hb]; exact nofun)).trans hb)

/-- An object that the activation has alone, or has had alone since it got control, had no buffer then. -/
theorem AllHold.seatless {a : AlgId} {es : List Entry} (h : AllHold es b pc L σ) (hs : Stays P b σ) (hsit : Seats σ a pc L) {x : Nat} (hx : isSeatless a es pc x = true) {r : Ref} (hr : recordIn (local? L x) = some r)
    (ho : IsObject b r) : Seatless b r := by
  unfold isSeatless at hx
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', or_assoc] at hx
  have alone (hh : hasHandedOn a pc L = false) (ha : isSeatless.hasAlone a pc x = true) : Seatless b r := by
    unfold isSeatless.hasAlone at ha
    rw [Bool.and_eq_true, Bool.not_eq_true'] at ha
    obtain ⟨hd, ha⟩ := ha
    split at ha
    · next y hy =>
      obtain rfl := Nat.eq_of_beq_eq_true ha
      have hc : claimOf a pc L = some r := by unfold claimOf; rw [hy, hh]; exact ownIn_record hr
      intro u hu
      exact hsit hd r hc u (((hs.slots r ho).seats u hu _ (by decide)).trans hu)
    · cases ha
  rcases hx with hx | ⟨hp, ha⟩ | ⟨hn, ha⟩
  · exact h.knows hx r hr ho
  · refine alone ?_ ha
    unfold hasHandedOn
    rw [show Nat.ble 15 pc = false from by rw [← Bool.not_eq_true]; exact fun e => absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt (Nat.le_of_ble_eq_true hp)), Bool.and_false]; rfl
  · refine alone ?_ ha
    unfold hasHandedOn; rw [hn]; rfl

/-! ## What an instruction that stays in its activation does -/

/-- What a host's answers keep: what the invariants speak of, what waits, and the descriptions that are there, and the buffers. It goes on as no algorithm that is only named. -/
structure HostKeeps (P : Machine.Program) (H : HostOps M) : Prop where
  value : ∀ {a args k σ h v σ' h'}, H.op a args k σ h = .value v σ' h' → Stays P σ σ'
  call : ∀ {a args k σ h b bs σ' h'}, H.op a args k σ h = .call b bs σ' h' → Stays P σ σ'
  choice : ∀ {a args k σ h answer x v σ' h'}, H.op a args k σ h = .choose answer → answer x = some (v, σ', h') → Stays P σ σ'
  spares : HostSpares H

theorem okAt_act {a : AlgId} {es : List Entry} {x : Notation.Action} {args : List Exp} (h : okAt a es pc (.act x args) = true) :
    (isGuardedAction x = false ∧ ∀ vs : List (Value M), namesNothingGuarded x vs) ∨
    (∃ r m e, x = .setInternalMethod ∧ args = [r, .lit (.field m), e] ∧ (isGuarded m = false ∨ ∃ y, r = .var y ∧ knows es pc y .new = true)) ∨
    (∃ y rest, x = .setMethodsOf ∧ args = .var y :: rest ∧ knows es pc y .new = true) ∨
    (∃ k y e, x = .createDataProperty ∧ args = [k, .var y, e] ∧ knows es pc y .new = true) ∨
    (∃ r m e, x = .setComponent ∧ args = [r, .lit (.enum m), e] ∧ isGuarded m = false) ∨
    ∃ r m, x = .removeField ∧ args = [r, .lit (.enum m)] ∧ isGuarded m = false := by
  unfold okAt at h
  split at h
  case h_1 he => cases he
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

theorem okAt_setField {es : List Entry} {r e : Exp} {f : Name} (h : okAt a es pc (.setField r f e) = true) :
    isGuarded f = false ∨ (∃ x, r = .var x ∧ isOwned es pc x = true) ∨ ∃ x, r = .var x ∧ isSeating f = true ∧ isSeatless a es pc x = true := by
  unfold okAt at h
  rw [Bool.or_eq_true, Bool.not_eq_true'] at h
  refine h.imp id fun h => ?_
  split at h
  · rw [Bool.or_eq_true, Bool.and_eq_true] at h; exact h.imp (fun h => ⟨_, rfl, h⟩) fun h => ⟨_, rfl, h⟩
  · cases h

theorem okAt_validates {es : List Entry} {d : Nat} {args : List Exp} (h : okAt a es pc (.call d (.alg n%"ValidateAndApplyPropertyDescriptor") args) = true) : ∃ rest, args = .lit .undefined :: rest := by
  rcases args with _ | ⟨e, rest⟩
  · cases h
  · cases e <;> first | (cases h; done) | skip
    next l => cases l <;> first | exact ⟨_, rfl⟩ | cases h

theorem okAt_completes {es : List Entry} {d : Nat} {args : List Exp} (h : okAt a es pc (.call d (.alg n%"CompletePropertyDescriptor") args) = true) : ∃ x, args = [.var x] ∧ knows es pc x .record = true := by
  rcases args with _ | ⟨e, rest⟩
  · cases h
  · cases e <;> first | (cases h; done) | skip
    rcases rest with _ | ⟨_, _⟩
    · exact ⟨_, rfl, h⟩
    · cases h

/-- An algorithm that wants an object that is no TypedArray gets a local of which that is known. -/
theorem okAt_foreign {es : List Entry} {d : Nat} {g : AlgId} {args : List Exp} (h : okAt a es pc (.call d (.alg g) args) = true)
    (hg : wantsForeign g = true) : ∃ x rest, args = .var x :: rest ∧ knows es pc x .foreign = true := by
  have n₁ : Nat.beq g n%"ValidateAndApplyPropertyDescriptor" = false := by
    rw [← Bool.not_eq_true]; intro e; rw [Nat.eq_of_beq_eq_true e] at hg; exact absurd hg (by decide)
  have n₂ : Nat.beq g n%"CompletePropertyDescriptor" = false := by
    rw [← Bool.not_eq_true]; intro e; rw [Nat.eq_of_beq_eq_true e] at hg; exact absurd hg (by decide)
  unfold okAt at h
  simp only [n₁, n₂, hg] at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · cases h
  · next h' => cases h'

/-- What a call leaves, by the check. -/
theorem puts_call {es : List Entry} {d x : Nat} {k : Known} {f : Callee} {args : List Exp} (h : puts a es pc x k (.call d f args) = true) :
    d = x ∧ (f = .alg n%"MakeBasicObject" ∧ k = .new ∨ f = .alg n%"ToPropertyDescriptor" ∧ k = .completion) := by
  have h : (match f with | .alg f => Nat.beq d x && decide (leaves f = some k) | _ => false) = true := by cases f <;> first | exact h | (exact (nomatch (show false = true from h)))
  split at h
  · next g =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨Nat.eq_of_beq_eq_true h.1, ?_⟩
    have h := h.2
    unfold leaves at h
    split at h
    · next hb => cases h; exact .inl ⟨by rw [Nat.eq_of_beq_eq_true hb], rfl⟩
    · next hb _ => cases h; exact .inr ⟨by rw [Nat.eq_of_beq_eq_true hb], rfl⟩
    · cases h
  · cases h

theorem setMethods_elsewhere {o : Ref} (hn : M.kind b o ≠ some n%"Object") : ∀ (ms : List (Name × AlgId)) {σ : M.Store}, Stays P b σ → Stays P b (Act.setFields o ms σ)
  | [], _, h => h
  | (_, _) :: ms, _, h => setMethods_elsewhere hn ms (setField_elsewhere h hn)

/-- An action that the check accepts. -/
theorem act_later (ha : Answers M) {es : List Entry} {x : Notation.Action} {args : List Exp} (hok : okAt a es pc (.act x args) = true) (hal : AllHold es b pc L σ) (hs : Stays P b σ) {E : Env M}
    {vs : List (Value M)} {cx cx' : List Ref} (he : evalArgs E L args σ = .ok vs σ₁) (h : Act.run x E vs σ₁ cx = .ok σ' cx') : Stays P b σ' ∧ Kinds σ σ' := by
  have hg := grows_ok (evalArgs_adds ha _ _ _ _) he
  have hs₁ := hs.trans (.of_grows hg)
  have leave (h₁ : isGuardedAction x = false) (h₂ : namesNothingGuarded x vs) : Stays P σ₁ σ' := by
    have := act_leaves ha (P := P) (σ := σ₁) (cx := cx) (E := E) h₁ h₂
    rw [h] at this; exact this
  have calm (hne : x ≠ .setResumption) : Kinds σ σ' := by
    have := act_calm (σ := σ₁) (cx := cx) (E := E) (vs := vs) ha hne
    rw [h] at this; exact (Kinds.of_grows hg).trans this.kinds
  have new {y : Nat} (hy : knows es pc y .new = true) {o : Ref} (ho : local? L y = .obj o) : M.kind b o ≠ some n%"Object" := by
    rcases hal.knows hy with e | ⟨_, e, hn, _⟩ <;> rw [ho] at e <;> cases e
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
theorem own_later (ha : Answers M) (hh : HostKeeps P H) {es : List Entry} {i : Instr} (hok : okAt a es pc i = true) (hal : AllHold es b pc L σ) (hs : Stays P b σ)
    (hsit : Seats σ a pc L) (h : Own P H i pc L σ pc' L' σ') : Stays P b σ' ∧ Kinds σ σ' := by
  obtain ⟨E, _, h⟩ := h
  have grown {σ₁ : M.Store} (hg : Grows σ σ₁) : Stays P b σ₁ ∧ Kinds σ σ₁ := ⟨hs.trans (.of_grows hg), .of_grows hg⟩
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
    -- the Record or the object is the one in a local
    have at_ {y : Nat} (e' : r = .var y) : recordIn (local? L y) = some x := by
      subst e'
      rcases he with he | he <;> obtain ⟨w, σ₂, ws, h₀, _, h₂⟩ := evalAll_cons_ok he <;> cases h₂ <;> rw [(eval_var_ok h₀).1] <;> rfl
    rcases okAt_setField hok with hf | ⟨y, rfl, hy⟩ | ⟨y, rfl, hf, hy⟩
    · exact hs₁.trans (setField_stays hf)
    · refine setField_elsewhere hs₁ (hal.owned hs hy ?_)
      have := at_ rfl
      cases hl : local? L y <;> rw [hl] at this <;> cases this
      · exact .inl rfl
      · exact .inr rfl
    · exact setSeat_later hs₁ hf fun ho u => hal.seatless hs hsit hy (at_ rfl) ho u
  | setElem l j e =>
    obtain ⟨w, n, v, x, σ₁, he, rfl, _, _⟩ := h
    obtain ⟨hs₁, hk⟩ := grown (grows_ok (evalAll_adds ha _ _ _ _) he)
    exact ⟨hs₁.trans (setElem_stays _ _ _ _), hk.trans (setElem_stays (P := P) _ _ _ _).kind⟩
  | act x args => obtain ⟨vs, σ₁, cx, cx', he, hr, _, _⟩ := h; exact act_later ha hok hal hs he hr
  | call d f args =>
    obtain ⟨_, v, vs, σ₁, _, he, h⟩ := h
    obtain ⟨hs₁, hk⟩ := grown (grows_ok (evalArgs_adds ha _ _ _ _) he)
    rcases h with ⟨t, k, h, h', _, _, ho | ⟨answer, x, ho, hx⟩⟩ | ⟨w, e, _, _, hg⟩
    · exact ⟨hs₁.trans (hh.value ho), hk.trans (hh.value ho).kind⟩
    · exact ⟨hs₁.trans (hh.choice ho hx), hk.trans (hh.choice ho hx).kind⟩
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

/-! ## What an instruction puts into a local -/

theorem not_object_of_new {r : Ref} (hs : Stays P b σ) (h : M.kind σ r = none) : M.kind b r ≠ some n%"Object" := fun hb => by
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

theorem newObject_gives {E : Env M} {vs : List (Value M)} {v : Value M} (hs : Stays P b σ) (h : Prim.newObject E vs σ = .ok v σ') : ∃ o, v = .obj o ∧ M.kind b o ≠ some n%"Object" ∧ M.kind σ' o ≠ none := by
  unfold Prim.newObject at h
  split at h
  · split at h
    · split at h
      next o σ₁ ha => cases h; exact ⟨o, rfl, not_object_of_new hs (alloc_fresh ha).1, by rw [(alloc_fresh ha).2]; exact nofun⟩
    · cases h
  · cases h

theorem createObject_kind {fs : List (Name × Value M)} : M.kind (Prim.createObject fs σ).2 (Prim.createObject fs σ).1 = some n%"Object" := by
  unfold Prim.createObject; split; exact (alloc_fresh rfl).2

theorem newBuiltinFunction_gives {E : Env M} {vs : List (Value M)} {v : Value M} (hs : Stays P b σ) (h : Prim.newBuiltinFunction E vs σ = .ok v σ') : ∃ o, v = .obj o ∧ M.kind b o ≠ some n%"Object" ∧ M.kind σ' o ≠ none := by
  unfold Prim.newBuiltinFunction at h
  split at h
  · split at h
    · simp only at h
      injection h with h h'
      subst h h'
      refine ⟨_, rfl, ?_, by rw [createObject_kind]; exact nofun⟩
      unfold Prim.createObject
      split
      next l σ₂ ha =>
      have hg : Grows σ σ₂ := alloc_keeps ha
      exact not_object_of_new (hs.trans (.of_grows hg)) (alloc_fresh rfl).1
    · cases h
  · cases h

/-- What `puts` says of an instruction that is no call. -/
theorem own_puts (ha : Answers M) {es : List Entry} {i : Instr} {x : Nat} {k : Known} (hp : puts a es pc x k i = true) (hal : AllHold es b pc L σ) (hs : Stays P b σ) (hsit : Seats σ a pc L)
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
  · obtain ⟨v, σ₁, _, rfl, _⟩ := h
    rw [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨rfl, hx⟩ := hp
    exact fun r hr ho => hal.seatless hs hsit hx hr ho
  · next y m g =>
    obtain ⟨vs, σ₁, cx, cx', he, hr, _, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    obtain ⟨⟨⟨⟨hy, rfl⟩, hnew⟩, hm⟩, hg⟩ := hp
    obtain rfl := Nat.eq_of_beq_eq_true hy
    obtain rfl := Nat.eq_of_beq_eq_true hm
    rcases hal.knows hnew with e | ⟨o, e, _, hk⟩
    · exact .inl e
    · refine .inr ⟨o, e, ?_, fun _ ht => ?_⟩
      · have := act_calm (σ := σ₁) (cx := cx) (E := E) (vs := vs) ha (a := .setInternalMethod) nofun
        rw [hr] at this
        rw [this.kinds o (by rw [(Kinds.of_grows (grows_ok (evalArgs_adds ha _ _ _ _) he)) o hk]; exact hk), (Kinds.of_grows (grows_ok (evalArgs_adds ha _ _ _ _) he)) o hk]; exact hk
      · obtain ⟨ws, h₁, rfl⟩ := evalArgs_var_ok he
        obtain ⟨ws, h₂, rfl⟩ := evalArgs_lit_ok (v := .enum n%"DefineOwnProperty") (fun _ => rfl) h₁
        obtain ⟨ws, h₃, rfl⟩ := evalArgs_lit_ok (v := .alg g) (fun _ => rfl) h₂
        obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok h₃
        rw [e] at hr
        have hr : (Acted.ok (M.setField _ o n%"DefineOwnProperty" (.alg g)) cx : Acted M) = .ok σ' cx' := hr
        cases hr
        have := ht.2.1
        rw [field_set, ite_eq_left ⟨rfl, rfl, hk⟩] at this
        cases this; cases hg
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

/-- An instruction that leaves it alone that an object is no TypedArray gives none other internal methods. -/
theorem own_firms (ha : Answers M) (hh : HostKeeps P H) {i : Instr} {x : Nat} (hl : leavesAlone x .foreign i = true) (h : Own P H i pc L σ pc' L' σ') : Firms σ σ' := by
  obtain ⟨E, _, h⟩ := h
  have grown {σ₁ : M.Store} (hg : Grows σ σ₁) : Firms σ σ₁ := (Stays.of_grows (P := P) hg).firms
  cases i with
  | eval d e => obtain ⟨v, he, _, _⟩ := h; exact grown (grows_ok (eval_adds ha _ _ _ _) he)
  | setField r f e =>
    have hf : isFirm f = false := by have : (!decide (Known.foreign = .foreign) || !isFirm f) = true := hl; simpa using this
    obtain ⟨v, σ₁, _, _, h⟩ := h
    obtain ⟨y, hg, rfl⟩ : ∃ y, Grows σ σ₁ ∧ σ' = M.setField σ₁ y f v := by
      rcases h with ⟨y, he, e⟩ | ⟨y, he, _, e⟩ <;> exact ⟨y, grows_ok (evalAll_adds ha _ _ _ _) he, e⟩
    refine (grown hg).trans ⟨(setField_calm _ _ _ _).kinds, fun o g _ hgf => ?_⟩
    rw [field_set]; exact ite_eq_right fun ⟨_, e, _⟩ => by subst e; rw [hf] at hgf; cases hgf
  | setElem l j e => obtain ⟨w, n, v, y, σ₁, he, rfl, _, _⟩ := h; exact (grown (grows_ok (evalAll_adds ha _ _ _ _) he)).trans (setElem_stays (P := P) _ _ _ _).firms
  | act _ _ => cases hl
  | call d f args =>
    obtain ⟨_, v, vs, σ₁, _, he, h⟩ := h
    have hg := grown (grows_ok (evalArgs_adds ha _ _ _ _) he)
    rcases h with ⟨t, k, h, h', _, _, ho | ⟨answer, x, ho, hx⟩⟩ | ⟨w, e, _, _, hg'⟩
    · exact hg.trans (hh.value ho).firms
    · exact hg.trans (hh.choice ho hx).firms
    · exact hg.trans (Stays.of_grows (P := P) hg').firms
  | returnIfAbrupt d e | mustBeNormal d e => obtain ⟨v, w, he, _, _⟩ := h; exact grown (grows_ok (eval_adds ha _ _ _ _) he)
  | jump _ | loop _ => obtain ⟨_, _, rfl⟩ := h; exact .refl _
  | branch t skip => obtain ⟨_, ⟨ht, _⟩ | ⟨ht, _⟩⟩ := h <;> exact grown (grows_ok (test_adds ha _ _ _ _) ht)
  | next x r skip => obtain ⟨rfl, _⟩ := h; exact .refl _
  | assert t => obtain ⟨ht, _, _⟩ := h; exact grown (grows_ok (test_adds ha _ _ _ _) ht)
  | nextSuch _ _ _ _ | first _ _ _ _ _ | search _ _ _ _ _ => cases hl
  | ret _ | resume _ _ _ | suspend _ _ _ _ | unsupported _ => exact h.elim

/-! ## The check is enough -/

/-- The locals that an activation of an algorithm begins with: a value for each parameter. -/
def Begins (P : Machine.Program) (g : AlgId) (L : Locals M) : Prop := ∃ q ws, P.def? g = some (.proc q) ∧ ws.length = q.params.length ∧ L = initialLocals ws q.size

/-- What is known of the algorithms is enough for the check. -/
structure Fits (P : Machine.Program) (S : Specs M) : Prop where
  later : ∀ σ σ', S.later σ σ' ↔ Stays P σ σ'
  quick : ∀ g, S.quick g ↔ g = n%"MakeBasicObject"
  /-- Few operations ask for anything. -/
  free : ∀ g L σ, g ≠ n%"ValidateAndApplyPropertyDescriptor" → g ≠ n%"CompletePropertyDescriptor" → wantsForeign g = false → Begins P g L → S.pre g L σ
  /-- Those that change an object without a look at what it is are content with one that is no TypedArray. -/
  foreign : ∀ g L σ, wantsForeign g = true → Begins P g L → Known.foreign.Holds σ σ (local? L 0) → S.pre g L σ
  gets : ∀ g L σ, getsForeign g = true → Begins P g L → S.pre g L σ → Known.foreign.Holds σ σ (local? L 0)
  /-- So they are with an object that has them: it is none. -/
  found : ∀ g L σ m r, isOfItsObject g = true → m = n%"DefineOwnProperty" ∨ m = n%"PreventExtensions" → Begins P g L → local? L 0 = .obj r →
    M.field σ r m = .alg g ∨ M.field σ r m = .absent ∧ getsForeign g = false → S.pre g L σ
  validates : ∀ L σ, Begins P n%"ValidateAndApplyPropertyDescriptor" L → local? L 0 = .undefined → S.pre n%"ValidateAndApplyPropertyDescriptor" L σ
  completes : ∀ L σ, Begins P n%"CompletePropertyDescriptor" L → (S.pre n%"CompletePropertyDescriptor" L σ ↔ Known.record.Holds σ σ (local? L 0))
  /-- What two others leave. -/
  makes : ∀ L σ v σ', Begins P n%"MakeBasicObject" L → S.post n%"MakeBasicObject" L σ v σ' → Stays P σ σ' ∧ Calm σ σ' ∧ Known.new.Holds σ σ' v
  describes : ∀ L σ v σ', Begins P n%"ToPropertyDescriptor" L → S.post n%"ToPropertyDescriptor" L σ v σ' → Known.completion.Holds σ' σ' v

/-- What the check has found of a program. -/
structure Checked (P : Machine.Program) : Prop where
  ids : ∀ g q, P.def? g = some (.proc q) → q.id = g
  flows : ∀ g q, P.def? g = some (.proc q) → byHand.any (Nat.beq g) = false → flows q (entriesOf g) = true
  rules : NamesItsRules P
  /-- Those that the check names have steps, and take their first argument as it is. -/
  named : ∀ g ∈ [n%"MakeBasicObject", n%"ToPropertyDescriptor", n%"CompletePropertyDescriptor", n%"ValidateAndApplyPropertyDescriptor"], ∃ q ps, P.def? g = some (.proc q) ∧ q.params = .required :: ps
  /-- No algorithm writes to a description that another activation has, or gives a buffer to an object that another one has (`Claims`). -/
  spares : ∀ g q, P.def? g = some (.proc q) → Invariants.minds q = true
  tables : tablesSpare P = true
  gives : ∀ g ∈ givers, ∃ q, P.def? g = some (.proc q)
  /-- Those that want an object that is no TypedArray take their arguments as they are, and ordinary objects have none that gets one that is there. -/
  exact_ : ∀ g q, wantsForeign g = true → P.def? g = some (.proc q) → q.params.all (· == .required) = true
  methods : ∀ ms, P.objects.find? n%"ordinary object" = some ms → ∀ m g, m = n%"DefineOwnProperty" ∨ m = n%"PreventExtensions" → find? m ms = some g → getsForeign g = false
  /-- MakeBasicObject makes no calls and returns no error at a limit. -/
  quick : ¬Throws P n%"MakeBasicObject" ∧ ∀ pc p i, Machine.fetch P n%"MakeBasicObject" pc = some ⟨p, i⟩ → isOwn i = true

theorem Checked.minds (h : Checked P) : Minds P := .of h.ids h.spares h.tables h.rules h.gives

theorem flowsFrom_at {a : AlgId} {es : List Entry} {i : Instr} {p : Notation.StepPath} : ∀ {ls : List Line} {n k : Nat}, flowsFrom a es n ls = true → ls[k]? = some ⟨p, i⟩ →
    okAt a es (n + k) i = true ∧ es.all (keepsEntry a es (n + k) i) = true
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

/-- Whether an algorithm asks for nothing that the check would have to find, and is no part of its caller. -/
def asksNothing (g : AlgId) : Bool := !(wantsForeign g || Nat.beq g n%"ValidateAndApplyPropertyDescriptor" || Nat.beq g n%"MakeBasicObject" || Nat.beq g n%"CompletePropertyDescriptor")

/-- An algorithm that wants such an object is only named, or found as the internal method of an object. -/
theorem wants_named {g : AlgId} (h : wantsForeign g = true) : isOfItsObject g = true ∨ isOnlyNamed g = true := by
  unfold wantsForeign asksForeign at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact .inl h
  all_goals right; rw [Nat.eq_of_beq_eq_true h]; decide

/-- An internal method that is found as that of an object gets the object that has it. -/
theorem CanBegin.found {E : Env M} {f : Callee} {vs : List (Value M)} {q : Proc} {L₁ : Locals M} (hh : HostKeeps P H) (hc : Checked P) (fit : Fits P S) (hE : E.prog = P) (h : CanBegin P H E σ f vs q L₁ σ₂)
    (hq : isOfItsObject q.id = true) : f = .alg q.id ∨ S.pre q.id L₁ σ₂ := by
  have hbe := h.begins hc.ids
  obtain ⟨t, ws, ht, rfl, ⟨hd, hb⟩ | ⟨_, k, h, h', c, as, σ₃, ho, hd, _⟩⟩ := h
  case inr => rw [hc.ids _ _ hd, (hh.spares.call ho).2.2] at hq; cases hq
  have hid := hc.ids _ _ hd
  rw [hid] at hq hbe ⊢
  rcases resolve_found ht (fun op table n r n' h₁ h₂ => (hc.rules op table n r n' (hE ▸ h₁) h₂).2) hq with e | ⟨m, r, args, rfl, hm, rfl, ha, hl, hi⟩
  · exact .inl e
  · right
    rw [ha, hl] at hb
    obtain ⟨rfl, rfl⟩ := bind_exact (hc.exact_ _ _ (by unfold wantsForeign asksForeign; rw [hq]; rfl) hd) hb
    refine fit.found _ _ _ m r hq hm hbe rfl ?_
    unfold internalMethodOf at hi
    split at hi
    · next hab =>
      refine .inr ⟨hab, ?_⟩
      unfold Prim.methodOf at hi
      rw [hE] at hi
      split at hi
      · next ms hms => split at hi <;> first | (next hg => cases hi; exact hc.methods ms hms m _ hm hg) | cases hi
      · cases hi
    · exact .inl hi

omit H in
theorem Fits.nothing (fit : Fits P S) {g : AlgId} {L : Locals M} (hn : asksNothing g = true) (hb : Begins P g L) : S.pre g L σ := by
  unfold asksNothing at hn
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hn
  refine fit.free _ _ _ (fun e => ?_) (fun e => ?_) hn.1.1.1 hb <;> subst e
  · exact absurd hn.1.1.2 (by decide)
  · exact absurd hn.2 (by decide)

/-- A call that names none of the others begins nothing that asks for anything. -/
theorem CanBegin.free {E : Env M} {f : Callee} {vs : List (Value M)} {q : Proc} {L₁ : Locals M} (hh : HostKeeps P H) (hc : Checked P) (fit : Fits P S) (hE : E.prog = P) (h : CanBegin P H E σ f vs q L₁ σ₂)
    (hf : ∀ g, f = .alg g → asksNothing g = true) : S.pre q.id L₁ σ₂ := by
  have hn (hq : isOnlyNamed q.id = true) : f = .alg q.id := by
    obtain ⟨t, ws, ht, _, ⟨hd, _⟩ | ⟨_, k, h, h', c, as, σ₃, ho, hd, _⟩⟩ := h
    · have hid := hc.ids _ _ hd
      rw [hid] at hq ⊢
      exact resolve_named ht (fun op table n r n' h₁ h₂ => (hc.rules op table n r n' (hE ▸ h₁) h₂).1) hq
    · have hid := hc.ids _ _ hd
      rw [hid, (hh.spares.call ho).2.1] at hq; cases hq
  cases hw : wantsForeign q.id with
  | true =>
    have no (e : f = .alg q.id) : S.pre q.id L₁ σ₂ := by have := hf _ e; unfold asksNothing at this; rw [hw] at this; cases this
    exact (wants_named hw).elim (fun h' => (h.found hh hc fit hE h').elim no id) fun h' => no (hn h')
  | false => refine fit.free _ _ _ ?_ ?_ hw (h.begins hc.ids) <;> (intro e; have := hf _ (hn (by rw [e]; decide)); rw [e] at this; exact absurd this (by decide))

section
variable (ha : Answers M) (hh : HostKeeps P H) (hp : HasNoShortcuts P) (hc : Checked P) (fit : Fits P S)
include ha hh hp hc fit

omit hp in
/-- What a call that the check accepts sees to. -/
theorem call_owes {es : List Entry} {d : Nat} {f : Callee} {args : List Exp} (hok : okAt a es pc (.call d f args) = true) (hal : AllHold es b pc L σ) (hs : Stays P b σ) {E : Env M} (hE : E.prog = P)
    {vs : List (Value M)} {q : Proc} {L₁ : Locals M} (he : evalArgs E L args σ = .ok vs σ₁) (hb : CanBegin P H E σ₁ f vs q L₁ σ₂) : Stays P b σ₂ ∧ Firms σ σ₂ ∧ S.pre q.id L₁ σ₂ := by
  have hg := grows_ok (evalArgs_adds ha _ _ _ _) he
  have hs₁ : Stays P b σ₁ := hs.trans (.of_grows hg)
  have hbegin : Stays P σ₁ σ₂ := by
    obtain ⟨t, ws, _, _, ⟨_, hbi⟩ | ⟨_, k, h, h', c, as, σ₃, ho, _, hbi⟩⟩ := hb
    · exact .of_grows (grows_ok (bindArgs_adds _ _ _) hbi)
    · exact (hh.call ho).trans (.of_grows (grows_ok (bindArgs_adds _ _ _) hbi))
  have hs₂ : Stays P b σ₂ := hs₁.trans hbegin
  have hk₂ : Firms σ σ₂ := ((Stays.of_grows (P := P) hg).trans hbegin).firms
  refine ⟨hs₂, hk₂, ?_⟩
  have hbe := hb.begins hc.ids
  -- one that wants an object that is no TypedArray
  cases hw : wantsForeign q.id with
  | true =>
    have byName (e : f = .alg q.id) : S.pre q.id L₁ σ₂ := by
      subst e
      obtain ⟨t, ws, ht, rfl, ⟨hd, hbi⟩ | ⟨hd, k, h, h', c, as, σ₃, ho, hd', _⟩⟩ := hb
      · cases ht
        obtain ⟨rfl, rfl⟩ := bind_exact (hc.exact_ _ _ hw hd) hbi
        obtain ⟨x, rest, rfl, hx⟩ := okAt_foreign hok hw
        obtain ⟨vs, _, rfl⟩ := evalArgs_var_ok he
        exact fit.foreign _ _ _ hw hbe (foreign_firms (hal.knows hx) hk₂)
      · rcases wants_named hw with h | h
        · rw [hc.ids _ _ hd', (hh.spares.call ho).2.2] at h; cases h
        · rw [hc.ids _ _ hd', (hh.spares.call ho).2.1] at h; cases h
    rcases wants_named hw with h | h
    · exact (hb.found hh hc fit hE h).elim byName id
    · refine byName ?_
      obtain ⟨t, ws, ht, _, ⟨hd, _⟩ | ⟨_, k, _, h', c, as, σ₃, ho, hd, _⟩⟩ := hb
      · have hid := hc.ids _ _ hd
        rw [hid] at h ⊢
        exact resolve_named ht (fun op table n r n' h₁ h₂ => (hc.rules op table n r n' (hE ▸ h₁) h₂).1) h
      · rw [hc.ids _ _ hd, (hh.spares.call ho).2.1] at h; cases h
  | false =>
  -- an algorithm that is not only named asks for nothing
  by_cases hn : isOnlyNamed q.id = true
  case neg =>
    refine fit.free _ _ _ ?_ ?_ hw hbe <;> (intro e; rw [e] at hn; exact hn (by decide))
  -- the others are called by their names
  have hf : f = .alg q.id := by
    obtain ⟨t, ws, ht, _, ⟨hd, _⟩ | ⟨_, k, h, h', c, as, σ₃, ho, hd, _⟩⟩ := hb
    · have hid := hc.ids _ _ hd
      rw [hid] at hn ⊢
      exact resolve_named ht (fun op table n r n' h₁ h₂ => (hc.rules op table n r n' (hE ▸ h₁) h₂).1) hn
    · have hid := hc.ids _ _ hd
      rw [hid, (hh.spares.call ho).2.1] at hn; cases hn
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
    exact (hal.knows hx).later hk₂ nofun nofun
  exact fit.free _ _ _ h₁ h₂ hw hbe

omit ha hh hp in
/-- What the entries say holds at the beginning. -/
theorem flows_start {q : Proc} (hq : P.def? a = some (.proc q)) (hf : flows q (entriesOf a) = true) (hb : ∀ L σ, S.pre a L σ → Begins P a L) (hpre : S.pre a L₀ σ₀) : AllHold (entriesOf a) σ₀ 0 L₀ σ₀ := by
  have hid := hc.ids _ _ hq
  have hf : ((entriesOf a).all (fun e => !e.covers 0 || isGiven q.id e) && flowsFrom q.id (entriesOf a) 0 q.code.toList) = true := hf
  rw [Bool.and_eq_true] at hf
  · intro e he hcov
    have := List.all_eq_true.1 hf.1 e he
    rw [hcov] at this
    have : isGiven q.id e = true := this
    unfold isGiven at this
    rw [Bool.and_eq_true] at this
    obtain ⟨h₂, h₃⟩ := this
    have h₂ := Nat.eq_of_beq_eq_true h₂
    rw [h₂]
    rw [hid] at h₃
    cases hk : e.known with
    | record =>
      simp only [hk] at h₃
      have h₁ := Nat.eq_of_beq_eq_true h₃
      subst h₁
      exact (fit.completes _ _ (hb _ _ hpre)).1 hpre
    | foreign => simp only [hk] at h₃; exact fit.gets _ _ _ h₃ (hb _ _ hpre) hpre
    | _ => simp only [hk] at h₃; cases h₃

omit hp in
/-- Each instruction keeps it, and sees to what it owes. -/
theorem flows_step {q : Proc} {p : Notation.StepPath} {i : Instr} (hq : P.def? a = some (.proc q)) (hf : flows q (entriesOf a) = true) (h₁ : S.later b σ) (hsit : Seats σ a pc L) (hal : AllHold (entriesOf a) b pc L σ)
    (hfe : Machine.fetch P a pc = some ⟨p, i⟩) : Owes P H S i b L σ ∧ ∀ {b' pc' L' σ'}, After P H S a i b pc L σ b' pc' L' σ' → S.later b' σ' ∧ AllHold (entriesOf a) b' pc' L' σ' := by
  have hid := hc.ids _ _ hq
  have hf : ((entriesOf a).all (fun e => !e.covers 0 || isGiven q.id e) && flowsFrom q.id (entriesOf a) 0 q.code.toList) = true := hf
  rw [hid, Bool.and_eq_true] at hf
  · have hs : Stays P b σ := (fit.later _ _).1 h₁
    have hline := flowsFrom_at hf.2 (fetch_line hq hfe)
    rw [Nat.zero_add] at hline
    obtain ⟨hok, hkeep⟩ := hline
    -- an entry at the next line
    have entry {e : Entry} (he : e ∈ entriesOf a) {pc' : Nat} (hn : pc' ∈ nexts pc i) (hcov : e.covers pc' = true) :
        puts a (entriesOf a) pc e.var e.known i = true ∨ e.covers pc = true ∧ leavesAlone e.var e.known i = true := by
      have := List.all_eq_true.1 (List.all_eq_true.1 hkeep e he) pc' hn
      simp only [hcov, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at this
      exact this
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro d f args E vs σ₁ q' L₁ σ₂ rfl hE he hb
      obtain ⟨h₂, _, h₃⟩ := call_owes ha hh hc fit hok hal hs hE he hb
      exact ⟨(fit.later _ _).2 h₂, h₃⟩
    · rintro args E r g vs q' ws σ₁ σ₂ rfl hE he hg hn hb
      have hg' := hc.ids _ _ hg
      rw [Bool.or_eq_false_iff] at hn
      obtain ⟨hn, hn'⟩ := hn
      refine ⟨fun hqu => ?_, fun σ' _ => fit.free _ _ _ ?_ ?_ ?_ ⟨q', ws, by rw [hg']; exact hg, bindArgs_length hb, rfl⟩⟩
      · rw [hg', fit.quick] at hqu; subst hqu; exact absurd hn (by decide)
      · intro e; rw [hg'] at e; subst e; exact absurd hn (by decide)
      · intro e; rw [hg'] at e; subst e; exact absurd hn (by decide)
      · rw [hg', ← Bool.not_eq_true]; exact fun hw => (wants_named hw).elim (fun h => by rw [hn'] at h; cases h) fun h => by rw [hn] at h; cases h
    · rintro args E vs σ₁ cx w σ' rfl
      cases hok
    · intro b' pc' L' σ' hafter
      cases hafter with
      | own ho =>
        obtain ⟨hl, hk⟩ := own_later ha hh hok hal hs hsit ho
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
          · exact own_puts ha hput hal hs hsit (fun d f args e => hcall ⟨d, f, args, e⟩) ho
        · rw [own_alone hlone ho]
          by_cases hfo : e.known = .foreign
          · have := hal e he hc₀; rw [hfo] at this hlone ⊢; exact foreign_firms this (own_firms ha hh hlone ho)
          · exact (hal e he hc₀).kinds hk hfo
      | @call d f args E vs σ₁ q' L₁ σ₂ v σ' hi hE he hb hn hs' _ hv =>
        subst hi
        obtain ⟨_, hk, _⟩ := call_owes ha hh hc fit hok hal hs hE he hb
        have hk := hk.trans ((fit.later _ _).1 hs').firms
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
              · exact fit.describes _ _ _ _ (by have := hb.begins hc.ids; rw [hc.ids _ _ hq₀] at this; exact this) hv.1
            rcases local_set_self (L := L) (i := e.var) (v := v) with h | h <;> rw [h]
            · exact hv
            · exact .absent
        · have hlone : (!Nat.beq d e.var && !decide (e.known = .new) && !decide (e.known = .seatless)) = true := hlone
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hlone
          rw [local_set (ne_of_not_beq (by rw [hlone.1.1]; rfl))]
          exact (hal e he₁ hc₀).later hk hlone.1.2 hlone.2
      | @part d f args E vs σ₁ q' L₁ σ₂ v σ' hi hE he hb hq' hv =>
        subst hi
        obtain ⟨_, hk, _⟩ := call_owes ha hh hc fit hok hal hs hE he hb
        have hbe := hb.begins hc.ids
        rw [(fit.quick _).1 hq'] at hv hbe
        rcases hv with ⟨_, ht⟩ | hv
        · exact absurd ht hc.quick.1
        obtain ⟨hl, _, hnew⟩ := fit.makes _ _ _ _ hbe hv.1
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
        · have hlone : (!Nat.beq d e.var && !decide (e.known = .new) && !decide (e.known = .seatless)) = true := hlone
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hlone
          rw [local_set (ne_of_not_beq (by rw [hlone.1.1]; rfl))]
          exact (hal e he₁ hc₀).later (hk.trans hl.firms) hlone.1.2 hlone.2
      | wait hi hs' =>
        refine ⟨S.refl _, fun e he₁ hcov => ?_⟩
        rcases hi with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rcases entry he₁ (by simp [nexts]) hcov with hput | ⟨_, hlone⟩ <;> first | cases hput | cases hlone

/-- What the entries say of the locals holds wherever an activation is. -/
theorem flows_holds {q : Proc} (hq : P.def? a = some (.proc q)) (hf : flows q (entriesOf a) = true) (hb : ∀ L σ, S.pre a L σ → Begins P a L) (h : From P H S a L₀ σ₀ b pc L σ) :
    S.pre a L₀ σ₀ ∧ S.later σ₀ b ∧ S.later b σ ∧ AllHold (entriesOf a) b pc L σ :=
  h.inv ha hp (fun _ _ b pc L σ => AllHold (entriesOf a) b pc L σ) (flows_start hc fit hq hf hb) fun _ _ h₁ hsit hal hfe => flows_step ha hh hc fit hq hf h₁ hsit hal hfe

/-- spec 010 FR12: an algorithm whose code the check accepts keeps what the invariants speak of, wherever its activation is. -/
theorem flows_passes {q : Proc} (hq : P.def? a = some (.proc q)) (hf : flows q (entriesOf a) = true) (hb : ∀ L σ, S.pre a L σ → Begins P a L) : PassesOn P H S a :=
  .of_inv ha hp (fun _ _ b pc L σ => AllHold (entriesOf a) b pc L σ) (fun hquick => by obtain rfl := (fit.quick a).1 hquick; exact hc.quick) (flows_start hc fit hq hf hb)
    fun _ _ h₁ hsit hal hfe => flows_step ha hh hc fit hq hf h₁ hsit hal hfe

end

end EcmaEngine.Invariants
