import EcmaEngine.Steps

/-!
# What evaluations say, read backwards

An expression that only reads gives the store back as it was (`eval_same`, `test_same`), and each lemma here says what a value or a truth value that came of one means for the store.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {H : HostOps M} {P : Machine.Program} {L : Locals M} {E : Env M} {σ σ' σ₁ σ₂ : M.Store}

/-! ## Expressions that only read -/

/-- An expression that makes nothing. -/
def makesNothing : Exp → Bool
  | .var _ | .lit _ | .closure _ _ => true
  | .field e _ | .asCompletion e => makesNothing e
  | .same _ a b => makesNothing a && makesNothing b
  | _ => false

mutual
/-- A condition that makes nothing. -/
def asksOnly : Test → Bool
  | .is a b => makesNothing a && makesNothing b
  | .isA e _ | .hasField e _ | .hasSlot e _ => makesNothing e
  | .not c => asksOnly c
  | .and cs | .or cs => allAsk cs
  | .pred _ es => es.all makesNothing
  | _ => false
def allAsk : List Test → Bool
  | [] => true
  | c :: cs => asksOnly c && allAsk cs
end

/-- The store that an evaluation gives. -/
def storeOf {α : Type} : Res M α → M.Store
  | .ok _ σ | .fail _ σ => σ

theorem storeOf_ok {α : Type} {r : Res M α} {v : α} (h : storeOf r = σ) (e : r = .ok v σ') : σ' = σ := by subst e; exact h

theorem eval_store : ∀ {e : Exp} {σ : M.Store}, makesNothing e = true → storeOf (eval E L e σ) = σ
  | .var i, σ, _ => by unfold eval readLocal; split <;> rfl
  | .lit l, σ, _ => by unfold eval readLiteral; split <;> rfl
  | .closure _ _, _, _ => rfl
  | .field e f, σ, h => by
    have ih := eval_store (e := e) (σ := σ) h
    unfold eval
    revert ih
    cases eval E L e σ with
    | fail _ _ => exact id
    | ok v σ₁ =>
      intro ih
      have ih : σ₁ = σ := ih
      subst ih
      unfold getField
      split <;> (next he => cases he <;> first | rfl | (unfold Prim.fieldOf; split <;> rfl) | (split <;> rfl) | (unfold completionField; (repeat' split) <;> rfl))
  | .asCompletion e, σ, h => by
    have ih := eval_store (e := e) (σ := σ) h
    unfold eval
    revert ih
    cases eval E L e σ with
    | fail _ _ => exact id
    | ok v σ₁ => intro ih; cases v <;> exact ih
  | .same how a b, σ, h => by
    have h : (makesNothing a && makesNothing b) = true := h
    rw [Bool.and_eq_true] at h
    have iha := eval_store (e := a) (σ := σ) h.1
    unfold eval
    revert iha
    cases eval E L a σ with
    | fail _ _ => exact id
    | ok v σ₁ =>
      intro iha
      have iha : σ₁ = σ := iha
      subst iha
      have ihb := eval_store (e := b) (σ := σ₁) h.2
      show storeOf (compareTwoValues how (prependTo v (andThen (.ok []) (eval E L b σ₁)))) = σ₁
      revert ihb
      cases eval E L b σ₁ with
      | fail _ _ => exact id
      | ok w σ₂ => exact id
  | .list _, _, h | .record _ _ _, _, h | .index _ _, _, h | .prim _ _, _, h | .elements _, _, h | .childNodes _, _, h | .parse _ _, _, h | .earlyErrors _, _, h | .byValue _ _, _, h => by cases h

theorem eval_same {e : Exp} (h : makesNothing e = true) {v : Value M} (he : eval E L e σ = .ok v σ') : σ' = σ := storeOf_ok (eval_store h) he

theorem evalAll_store : ∀ {es : List Exp} {σ : M.Store}, es.all makesNothing = true → storeOf (evalAll E L es σ) = σ
  | [], _, _ => rfl
  | e :: es, σ, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ih := eval_store (E := E) (L := L) (σ := σ) h.1
    unfold evalAll
    revert ih
    cases eval E L e σ with
    | fail _ _ => exact id
    | ok v σ₁ =>
      intro ih
      have ih : σ₁ = σ := ih
      subst ih
      have := evalAll_store (σ := σ₁) h.2
      show storeOf (prependTo v (evalAll E L es σ₁)) = σ₁
      revert this
      cases evalAll E L es σ₁ <;> exact id

theorem about_store {f : Value M → M.Store → Except Fault Bool} {r : Res M (Value M)} (h : storeOf r = σ) : storeOf (about f r) = σ := by
  cases r with
  | fail _ _ => exact h
  | ok v σ₁ => show storeOf (Res.ofExcept σ₁ (f v σ₁)) = σ; cases f v σ₁ <;> exact h

theorem aboutAll_store {f : List (Value M) → M.Store → Except Fault Bool} {r : Res M (List (Value M))} (h : storeOf r = σ) : storeOf (aboutAll f r) = σ := by
  cases r with
  | fail _ _ => exact h
  | ok v σ₁ => show storeOf (Res.ofExcept σ₁ (f v σ₁)) = σ; cases f v σ₁ <;> exact h

mutual
theorem test_store : ∀ {t : Test} {σ : M.Store}, asksOnly t = true → storeOf (test E L t σ) = σ
  | .is a b, σ, h => by
    unfold test
    exact aboutAll_store (evalAll_store (by unfold asksOnly at h; rw [Bool.and_eq_true] at h; simp [h.1, h.2]))
  | .isA e t, σ, h => by unfold test; exact about_store (eval_store (by unfold asksOnly at h; exact h))
  | .hasField e f, σ, h => by unfold test; exact about_store (eval_store (by unfold asksOnly at h; exact h))
  | .hasSlot e f, σ, h => by unfold test; exact about_store (eval_store (by unfold asksOnly at h; exact h))
  | .pred p es, σ, h => by unfold test; exact aboutAll_store (evalAll_store (by unfold asksOnly at h; exact h))
  | .not c, σ, h => by
    have := test_store (t := c) (σ := σ) (by unfold asksOnly at h; exact h)
    unfold test
    revert this
    cases test E L c σ <;> exact id
  | .and cs, σ, h => by unfold test; exact testAll_store (by unfold asksOnly at h; exact h)
  | .or cs, σ, h => by unfold test; exact testAny_store (by unfold asksOnly at h; exact h)
  | .isOneOf _ _, _, h | .compare _ _ _, _, h | .isPresent _, _, h | .hasInternalMethod _ _, _, h | .contains _ _, _, h | .isInstanceOf _ _, _, h | .isByValue _ _, _, h
  | .isAByValue _ _, _, h | .compareByValue _ _ _, _, h | .containsByValue _ _, _, h => by unfold asksOnly at h; cases h
theorem testAll_store : ∀ {cs : List Test} {σ : M.Store}, allAsk cs = true → storeOf (testAll E L cs σ) = σ
  | [], _, _ => by unfold testAll; rfl
  | c :: cs, σ, h => by
    unfold allAsk at h
    rw [Bool.and_eq_true] at h
    have ih := test_store (t := c) (σ := σ) h.1
    unfold testAll
    revert ih
    cases test E L c σ with
    | fail _ _ => exact id
    | ok b σ₁ =>
      intro ih
      have ih : σ₁ = σ := ih
      subst ih
      cases b with
      | false => rfl
      | true => exact testAll_store h.2
theorem testAny_store : ∀ {cs : List Test} {σ : M.Store}, allAsk cs = true → storeOf (testAny E L cs σ) = σ
  | [], _, _ => by unfold testAny; rfl
  | c :: cs, σ, h => by
    unfold allAsk at h
    rw [Bool.and_eq_true] at h
    have ih := test_store (t := c) (σ := σ) h.1
    unfold testAny
    revert ih
    cases test E L c σ with
    | fail _ _ => exact id
    | ok b σ₁ =>
      intro ih
      have ih : σ₁ = σ := ih
      subst ih
      cases b with
      | true => rfl
      | false => exact testAny_store h.2
end

theorem test_same {t : Test} (h : asksOnly t = true) {b : Bool} (ht : test E L t σ = .ok b σ') : σ' = σ := storeOf_ok (test_store h) ht

/-! ## What their values mean -/

/-- A field of a Record. -/
theorem field_ok {x : Nat} {d : Ref} {f : Name} {v : Value M} (hx : local? L x = .record d) (h : eval E L (.field (.var x) f) σ = .ok v σ') : v = M.field σ d f ∧ v ≠ .absent := by
  have h : getField E f (readLocal (local? L x) σ) = .ok v σ' := h
  rw [hx] at h
  have h : Prim.fieldOf σ d f = .ok v σ' := h
  unfold Prim.fieldOf at h
  split at h
  · cases h
  · next hn => cases h; exact ⟨rfl, hn⟩

theorem is_ok {a b : Exp} (ha : makesNothing a = true) (hb : makesNothing b = true) {r : Bool} (h : test E L (.is a b) σ = .ok r σ') :
    ∃ v w, eval E L a σ = .ok v σ ∧ eval E L b σ = .ok w σ ∧ r = isSame v w := by
  unfold test at h
  cases he : evalAll E L [a, b] σ with
  | fail _ _ => rw [he] at h; cases h
  | ok vs σ₁ =>
    rw [he] at h
    obtain ⟨v, σ₂, ws, h₁, h₂, rfl⟩ := evalAll_cons_ok he
    obtain rfl := eval_same ha h₁
    obtain ⟨w, σ₃, ws, h₃, h₄, rfl⟩ := evalAll_cons_ok h₂
    obtain rfl := eval_same hb h₃
    obtain ⟨rfl, rfl⟩ := evalAll_nil_ok h₄
    injection h with h _
    exact ⟨v, w, h₁, h₃, h.symm⟩

/-- "`x` has an [[f]] field", of a Record. -/
theorem hasField_ok {x : Nat} {d : Ref} {f : Name} (hx : local? L x = .record d) {r : Bool} (h : test E L (.hasField (.var x) f) σ = .ok r σ') : r = true ↔ M.field σ d f ≠ .absent := by
  have h : about (hasFieldOf f) (readLocal (local? L x) σ) = .ok r σ' := h
  rw [hx] at h
  have h : Res.ofExcept σ (Prim.hasField σ d f) = .ok r σ' := h
  unfold Prim.hasField at h
  split at h
  · next he =>
    split at h
    · cases h
    · cases h; exact ⟨nofun, fun hn => absurd he hn⟩
  · next hn => cases h; exact ⟨fun _ => hn, fun _ => rfl⟩

theorem not_ok {t : Test} {r : Bool} (h : test E L (.not t) σ = .ok r σ') : test E L t σ = .ok (!r) σ' := by
  unfold test at h
  cases ht : test E L t σ with
  | fail _ _ => rw [ht] at h; cases h
  | ok b σ₁ => rw [ht] at h; cases h; rw [Bool.not_not]

/-- Two conditions, one after the other. -/
theorem and_ok {s t : Test} (hs : asksOnly s = true) {r : Bool} (h : test E L (.and [s, t]) σ = .ok r σ') :
    (r = true ∧ test E L s σ = .ok true σ ∧ test E L t σ = .ok true σ') ∨ r = false ∧ (test E L s σ = .ok false σ ∨ test E L s σ = .ok true σ ∧ test E L t σ = .ok false σ') := by
  have h : ifTrue (fun σ => ifTrue (fun σ => .ok true σ) (test E L t σ)) (test E L s σ) = .ok r σ' := by
    unfold test at h
    unfold testAll at h
    have : (fun σ => testAll E L [t] σ) = fun σ => ifTrue (fun σ => .ok true σ) (test E L t σ) := by
      funext σ; conv => lhs; unfold testAll
      congr 1
    rw [← this]; exact h
  cases h₁ : test E L s σ with
  | fail _ _ => rw [h₁] at h; cases h
  | ok b σ₁ =>
    obtain rfl := test_same hs h₁
    rw [h₁] at h
    cases b with
    | false => cases h; exact .inr ⟨rfl, .inl rfl⟩
    | true =>
      have h : ifTrue (fun σ => .ok true σ) (test E L t σ₁) = .ok r σ' := h
      cases h₂ : test E L t σ₁ with
      | fail _ _ => rw [h₂] at h; cases h
      | ok c σ₂ =>
        rw [h₂] at h
        cases c with
        | false => cases h; exact .inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩
        | true => cases h; exact .inl ⟨rfl, rfl, rfl⟩

theorem isSame_bool {v : Value M} {b : Bool} (h : isSame v (.bool b) = true) : v = .bool b := by
  cases v <;> first
    | (rename_i c; cases b <;> cases c <;> first | rfl | cases h)
    | (unfold isSame isSameDeep isSameFlat at h; cases h; done)
    | (unfold isSame isSameFlat at h; cases h; done)
    | (cases h; done)
    | (rename_i o k; cases k <;> cases h)

theorem isSame_undefined' {v : Value M} (h : isSame v .undefined = true) : v = .undefined := by
  cases v <;> first
    | rfl
    | (unfold isSame isSameDeep isSameFlat at h; cases h; done)
    | (unfold isSame isSameFlat at h; cases h; done)
    | (cases h; done)
    | (rename_i o k; cases k <;> cases h)

theorem isSame_null {v : Value M} (h : isSame v .null = true) : v = .null := by
  cases v <;> first
    | rfl
    | (unfold isSame isSameDeep isSameFlat at h; cases h; done)
    | (unfold isSame isSameFlat at h; cases h; done)
    | (cases h; done)
    | (rename_i o k; cases k <;> cases h)

/-! ## Steps that only read -/

section
variable {S : Specs M} {a : AlgId} {L₀ : Locals M} {σ₀ b : M.Store} {pc n : Nat} {full : Prop} {p : Notation.StepPath} (ha : Answers M)
include ha

/-- A condition that only reads: the store is the same on both ways. -/
theorem FineFor.ask {t : Test} {skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .branch t skip⟩) (ht : asksOnly t = true)
    (yes : ∀ E, E.prog = P → test E L t σ = .ok true σ → FineFor P H S a full L₀ σ₀ n b (pc + 1) L σ)
    (no : ∀ E, E.prog = P → test E L t σ = .ok false σ → FineFor P H S a full L₀ σ₀ n b (pc + 1 + skip) L σ) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .branch ha hf (fun E σ' hE h => by obtain rfl := test_same ht h; exact yes E hE h) fun E σ' hE h => by obtain rfl := test_same ht h; exact no E hE h

theorem FineFor.sure {t : Test} (hf : Machine.fetch P a pc = some ⟨p, .assert t⟩) (ht : asksOnly t = true)
    (next : ∀ E, E.prog = P → test E L t σ = .ok true σ → FineFor P H S a full L₀ σ₀ n b (pc + 1) L σ) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .assert ha hf fun E σ' hE h => by obtain rfl := test_same ht h; exact next E hE h

theorem FineFor.read {d : Nat} {e : Exp} (hf : Machine.fetch P a pc = some ⟨p, .eval d e⟩) (he : makesNothing e = true)
    (next : ∀ E v, E.prog = P → Machine.eval E L e σ = .ok v σ → FineFor P H S a full L₀ σ₀ n b (pc + 1) (setLocal L d v) σ) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .eval ha hf fun E v σ' hE h => by obtain rfl := eval_same he h; exact next E v hE h

omit ha in
theorem FineFor.gives {e : Exp} (hf : Machine.fetch P a pc = some ⟨p, .ret e⟩) (he : makesNothing e = true)
    (h : ∀ E v, E.prog = P → Machine.eval E L e σ = .ok v σ → S.later σ₀ b → S.later b σ → S.post a L₀ σ₀ v σ) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .ret hf fun E v σ' hE h' h₀ h₁ => by obtain rfl := eval_same he h'; exact h E v hE h' h₀ h₁

/-- "? _x_" of a local: the value of a normal completion, and any other one is returned. -/
theorem FineFor.unwrap {d x : Nat} {v : Value M} (hf : Machine.fetch P a pc = some ⟨p, .returnIfAbrupt d (.var x)⟩) (hx : local? L x = v)
    (next : ∀ w t, v = .completion n%"normal" w t → FineFor P H S a full L₀ σ₀ n b (pc + 1) (setLocal L d w) σ)
    (abrupt : ∀ t w u, v = .completion t w u → t ≠ n%"normal" → Claims P S a L₀ σ₀ v σ) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .ria ha hf (fun E w t σ' _ h => by obtain ⟨h₁, rfl⟩ := eval_var_ok h; exact next w t (hx.symm.trans h₁)) fun E t w u σ' _ h ht => by
    obtain ⟨h₁, rfl⟩ := eval_var_ok h; exact (hx.symm.trans h₁) ▸ abrupt t w u (hx.symm.trans h₁) ht

/-- "! _x_" of a local. -/
theorem FineFor.surely {d x : Nat} {v : Value M} (hf : Machine.fetch P a pc = some ⟨p, .mustBeNormal d (.var x)⟩) (hx : local? L x = v)
    (next : ∀ w t, v = .completion n%"normal" w t → FineFor P H S a full L₀ σ₀ n b (pc + 1) (setLocal L d w) σ) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .mbn ha hf fun E w t σ' _ h => by obtain ⟨h₁, rfl⟩ := eval_var_ok h; exact next w t (hx.symm.trans h₁)

end

/-! ## Steps whose outcome is known -/

section
variable {S : Specs M} {a : AlgId} {L₀ : Locals M} {σ₀ b : M.Store} {pc n : Nat} {full : Prop} {p : Notation.StepPath} (ha : Answers M)
include ha

theorem FineFor.evals {d : Nat} {e : Exp} {v : Value M} (hf : Machine.fetch P a pc = some ⟨p, .eval d e⟩) (he : ∀ E : Env M, E.prog = P → Machine.eval E L e σ = .ok v σ₁)
    (next : FineFor P H S a full L₀ σ₀ n b (pc + 1) (setLocal L d v) σ₁) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .eval ha hf fun E v' σ' hE h => by rw [he E hE] at h; cases h; exact next

theorem FineFor.yes {t : Test} {skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E : Env M, E.prog = P → test E L t σ = .ok true σ)
    (next : FineFor P H S a full L₀ σ₀ n b (pc + 1) L σ) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .branch ha hf (fun E σ' hE h => by rw [ht E hE] at h; cases h; exact next) fun E σ' hE h => by rw [ht E hE] at h; cases h

theorem FineFor.no {t : Test} {skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E : Env M, E.prog = P → test E L t σ = .ok false σ)
    (next : FineFor P H S a full L₀ σ₀ n b (pc + 1 + skip) L σ) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .branch ha hf (fun E σ' hE h => by rw [ht E hE] at h; cases h) fun E σ' hE h => by rw [ht E hE] at h; cases h; exact next

/-- A write to a field of a Record. -/
theorem FineFor.puts {r e : Exp} {f : Name} {x : Ref} {v : Value M} (hf : Machine.fetch P a pc = some ⟨p, .setField r f e⟩) (he : ∀ E : Env M, E.prog = P → evalAll E L [r, e] σ = .ok [.record x, v] σ)
    (later : full → S.later b σ → S.later b (M.setField σ x f v)) (next : FineFor P H S a full L₀ σ₀ n b (pc + 1) L (M.setField σ x f v)) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .put ha hf fun E v' x' σ₁ hE h hl => by
    rw [he E hE] at h
    rcases h with h | ⟨h, _⟩ <;> cases h
    exact ⟨fun hfull => later hfull hl, next⟩

/-- An action with these arguments. -/
theorem FineFor.acts {x : Notation.Action} {args : List Exp} {vs : List (Value M)} (hf : Machine.fetch P a pc = some ⟨p, .act x args⟩) (h₁ : x ≠ .setResumption) (h₂ : x ≠ .createIntrinsics)
    (he : ∀ E : Env M, evalArgs E L args σ = .ok vs σ)
    (next : ∀ E cx σ' cx', Act.run x E vs σ cx = .ok σ' cx' → S.later b σ → (full → S.later b σ') ∧ FineFor P H S a full L₀ σ₀ n b (pc + 1) L σ') : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .act ha hf h₁ h₂ fun E vs₁ σ₁ cx σ' cx' _ he' hr hl => by rw [he E] at he'; cases he'; exact next E cx σ' cx' hr hl

omit ha in
/-- Locals as arguments. -/
theorem args_are {E : Env M} : ∀ xs : List Nat, evalArgs E L (xs.map .var) σ = .ok (xs.map (local? L)) σ
  | [] => rfl
  | x :: xs => by
    show prependTo (local? L x) (evalArgs E L (xs.map .var) σ) = _
    rw [args_are xs]; rfl

end

/-- Where nothing is said of what an algorithm returns, there is nothing to show. -/
theorem FineFor.anything {S : Specs M} {a : AlgId} {L₀ : Locals M} {σ₀ : M.Store} (h : ∀ v σ', S.post a L₀ σ₀ v σ') : ∀ {n : Nat} {b : M.Store} {pc : Nat} {L : Locals M} {σ : M.Store},
    FineFor P H S a False L₀ σ₀ n b pc L σ
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, _, _ => fun _ _ _ _ _ => ⟨⟨False.elim, fun _ _ _ => h _ _, fun _ _ _ _ => .inr (h _ _)⟩, fun _ _ _ _ _ => ⟨False.elim, fun _ => .anything h⟩⟩

/-- What is asked of everything is asked of less. -/
theorem FineFor.weaken {S : Specs M} {a : AlgId} {L₀ : Locals M} {σ₀ : M.Store} {full : Prop} : ∀ {n : Nat} {b : M.Store} {pc : Nat} {L : Locals M} {σ : M.Store},
    FineFor P H S a True L₀ σ₀ n b pc L σ → FineFor P H S a full L₀ σ₀ n b pc L σ
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, h => fun h₀ hl p i hf => by
    obtain ⟨h₁, h₂⟩ := h h₀ hl p i hf
    exact ⟨⟨fun _ => h₁.owes trivial, h₁.returns, h₁.propagates⟩, fun b' pc' L' σ' ha => ⟨fun _ => (h₂ b' pc' L' σ' ha).1 trivial, fun hl' => ((h₂ b' pc' L' σ' ha).2 hl').weaken⟩⟩

/-- "return ! _x_", and every other return that makes a Completion Record of a value. -/
theorem completion_ok {x : Nat} {v w : Value M} (h : eval E L (.asCompletion (.var x)) σ = .ok w σ') (hx : local? L x = v) : w = v ∧ (∃ t u r, v = .completion t u r) ∨ w = .normal v ∧ ∀ t u r, v ≠ .completion t u r := by
  have h : toCompletion (readLocal (local? L x) σ) = .ok w σ' := h
  rw [hx] at h
  cases v with
  | completion t u r => cases h; exact .inl ⟨rfl, _, _, _, rfl⟩
  | absent => cases h
  | _ => cases h; exact .inr ⟨rfl, nofun⟩

end EcmaEngine.Invariants
