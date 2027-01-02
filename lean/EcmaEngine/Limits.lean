import EcmaEngine.Calm

/-!
# What a step at a limit leaves (§9.4, spec 011 FR8)

An instruction that reaches a limit of the implementation has changed nothing but what an evaluation makes, and its error goes to the activation that an algorithm returns to (`exec_limit`). Here are
also the few facts about lists of activations that the steps need: which one a value comes to, and where a resumed context begins.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ₁ σ₂ σ' : M.Store}

/-! ## Activations that a value comes to -/

theorem deliver_length {d : Nat} {v : Value M} : ∀ {fs fs' : List (Frame M.toSorts)}, Machine.deliver fs d v = some fs' → fs'.length ≤ fs.length
  | [], _, h => by cases h
  | .alg _ _ _ _ :: fs, _, h => by cases h; exact Nat.le_refl _
  | .resumed _ _ :: fs, _, h => Nat.le_succ_of_le (deliver_length (fs := fs) h)

theorem deliver_ne {d : Nat} {v : Value M} : ∀ {fs fs' : List (Frame M.toSorts)}, Machine.deliver fs d v = some fs' → fs' ≠ []
  | [], _, h => by cases h
  | .alg _ _ _ _ :: _, _, h => by cases h; exact nofun
  | .resumed _ _ :: fs, _, h => deliver_ne (fs := fs) h

theorem split_length {r : Ref} {d' : Nat} {below : List (Frame M.toSorts)} : ∀ {fs acc above : List (Frame M.toSorts)}, Machine.split fs acc = some (above, r, d', below) → below.length < fs.length
  | [], _, _, h => by cases h
  | .alg _ _ _ _ :: fs, _, _, h => Nat.lt_succ_of_lt (split_length (fs := fs) h)
  | .resumed _ _ :: _, _, _, h => by cases h; exact Nat.lt_succ_self _

theorem suspended_set {r : Ref} {fs : List (Frame M.toSorts)} (s : Ref) : M.suspended (M.setSuspended σ r fs) s = M.suspended σ s ∨ s = r ∧ M.suspended (M.setSuspended σ r fs) s = fs := by
  by_cases hk : M.kind σ r = none
  · exact .inl (congrArg Contents.suspended ((M.laws.written_nowhere σ r hk).2.2.2.2.2.2.2.2.2.2 fs s))
  · have h := M.laws.setSuspended_eq σ r fs hk s
    by_cases e : s = r
    · subst e; rw [ite_eq_left rfl] at h; exact .inr ⟨rfl, congrArg Contents.suspended h⟩
    · rw [ite_eq_right e] at h; exact .inl (congrArg Contents.suspended h)

/-! ## Errors at limits -/

theorem errorWith_adds {E : Env M} {ctor : Name} {data : Value M} : Adds σ (Prim.errorWith E ctor data σ) := by
  unfold Prim.errorWith
  split
  · split
    next o σ₁ hc => exact (createObject_keeps hc).keeps
  · exact .refl _

theorem errorWith_grows {E : Env M} {ctor : Name} {data v : Value M} (h : Prim.errorWith E ctor data σ = .ok v σ') : Grows σ σ' := by
  have := errorWith_adds (σ := σ) (E := E) (ctor := ctor) (data := data)
  rw [h] at this
  exact this

theorem thrower_length {d : Nat} : ∀ {fs fs' : List (Frame M.toSorts)}, Machine.thrower P fs = some (fs', d) → fs'.length < fs.length
  | [], _, h => by cases h
  | .resumed _ _ :: _, _, h => by cases h
  | .alg _ _ _ _ :: fs, _, h => by
    unfold Machine.thrower at h
    split at h
    · split at h
      · cases h; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (thrower_length h)
      · cases h
    · cases h

/-- A step primitive that reaches a limit has changed nothing. -/
def LeavesAll (σ : M.Store) : Acted M → Prop
  | .fail (.limit _) σ' => σ' = σ
  | _ => True

/-- So it is for every one but the one that makes the intrinsic objects. -/
theorem act_limit {x : Notation.Action} {E : Env M} {vs : List (Value M)} {cx : List Ref} (h : x ≠ .createIntrinsics) : LeavesAll σ (Act.run x E vs σ cx) := by
  cases x
  case createIntrinsics => exact absurd rfl h
  case setResumption =>
    show LeavesAll σ (Act.setResumption E vs σ cx)
    unfold Act.setResumption
    split
    · split
      · next q _ _ =>
        rename_i captured _ _ _
        cases hb : bindArgs false q.params _ σ with
        | ok _ _ => trivial
        | fail why _ => obtain ⟨_, rfl⟩ := bindArgs_fail hb; trivial
      · trivial
    · trivial
  case addEvent =>
    show LeavesAll σ (Act.addEvent E vs σ cx)
    unfold Act.addEvent
    split
    · split
      · trivial
      · next why _ => cases why <;> first | rfl | trivial
    · trivial
  all_goals repeat' first | exact trivial | exact rfl | split | unfold_eval

/-- What is left at a limit of the store that an instruction began with. -/
def AtLimit (σ : M.Store) (E : Env M) (L : Locals M) (cx : List Ref) (i : Instr) (σ' : M.Store) : Prop :=
  Grows σ σ' ∨ ∃ args vs σ₁ w, i = .act .createIntrinsics args ∧ Machine.evalArgs E L args σ = .ok vs σ₁ ∧ Act.run .createIntrinsics E vs σ₁ cx = .fail (.limit w) σ'

/-- What an instruction leaves when it reaches a limit: the same activations, and every execution context waits as it did. -/
theorem exec_limit {alg : AlgId} {pc : Nat} {L : Locals M} {dst : Nat} {fs : List (Frame M.toSorts)} {cx : List Ref} {ag : Ref} {k : Nat} {p : Notation.StepPath} {h : H.State}
    {E : Env M} {i : Instr} {which : Name} {c₁ : Config M H} (ha : Answers M) (hs : exec alg pc L dst fs cx ag k p H h E σ i = .stop (.limit which) c₁) :
    AtLimit σ E L cx i c₁.store ∧ c₁.frames = .alg alg pc L dst :: fs := by
  have here : ∀ {why : Fault} {σ₁ : M.Store}, Grows σ σ₁ → stopHere (H := H) alg pc L dst fs cx ag h k p why σ₁ = .stop (.limit which) c₁ → AtLimit σ E L cx i c₁.store ∧ c₁.frames = .alg alg pc L dst :: fs := by
    intro why σ₁ hc he
    unfold stopHere at he
    injection he with _ he
    subst he; exact ⟨.inl hc, rfl⟩
  have value : ∀ {fs' : List (Frame M.toSorts)} {d : Nat} {v σ}, returnValue d fs' cx ag h k v σ ≠ .stop (.limit which) c₁ := by
    intro fs' d v σ hr
    unfold returnValue at hr
    split at hr <;> cases hr
  cases i with
  | unsupported what => exact here (.refl σ) hs
  | jump _ | loop _ => cases hs
  | next x r skip =>
    simp only [exec, nextOf] at hs
    split at hs <;> first | (cases hs; done) | exact here (.refl σ) hs
  | eval d e =>
    have hq := (eval_adds ha E L e σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.eval E L e σ with
    | ok _ _ => intro hs; cases hs
    | fail _ _ => intro hs hq; exact here hq hs
  | ret e =>
    have hq := (eval_adds ha E L e σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.eval E L e σ with
    | ok _ _ => intro hs; exact absurd hs value
    | fail _ _ => intro hs hq; exact here hq hs
  | returnIfAbrupt d e =>
    have hq := (eval_adds ha E L e σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.eval E L e σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [unwrapped] at hs
      split at hs
      · next he => cases he; split at hs <;> first | (cases hs; done) | exact absurd hs value
      · next he => cases he; exact here hq hs
      · next he => cases he
  | mustBeNormal d e =>
    have hq := (eval_adds ha E L e σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.eval E L e σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [normalOnly] at hs
      split at hs
      · next he => cases he; split at hs <;> first | (cases hs; done) | exact here hq hs
      · next he => cases he; exact here hq hs
      · next he => cases he
  | setField r f e =>
    have hq := (evalAll_adds ha E L [r, e] σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.evalAll E L [r, e] σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [putInField] at hs
      split at hs
      · cases hs
      · next he => cases he; split at hs <;> first | (cases hs; done) | exact here hq hs
      · next he => cases he; exact here hq hs
      · next he => cases he
  | setElem l j e =>
    have hq := (evalAll_adds ha E L [l, j, e] σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.evalAll E L [l, j, e] σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [putInList] at hs
      split at hs
      · next he => cases he; split at hs <;> first | exact here hq hs | (split at hs <;> first | (cases hs; done) | exact here hq hs)
      · next he => cases he; exact here hq hs
      · next he => cases he
  | act a args =>
    have hq := (evalArgs_adds ha E L args σ)
    simp only [exec] at hs; revert hs hq
    cases hv : Machine.evalArgs E L args σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok vs σ₁ =>
      intro hs hq
      simp only [actOn] at hs
      by_cases e : a = .setResumption
      · subst e
        revert hs
        show acted alg pc L dst fs cx ag h k p (Act.setResumption E vs σ₁ cx) = _ → _
        unfold Act.setResumption
        split
        · split
          · next captured _ _ q _ _ =>
            have hb := (bindArgs_adds (lenient := false) q.params captured σ₁)
            revert hb
            cases bindArgs false q.params captured σ₁ with
            | ok _ _ => intro _ hs; cases hs
            | fail _ _ => intro hb hs; exact here (hq.trans hb) hs
          · exact here hq
        · exact here hq
      · by_cases e' : a = .createIntrinsics
        · subst e'
          cases hr : Act.run .createIntrinsics E vs σ₁ cx with
          | ok _ _ => rw [hr] at hs; cases hs
          | fail why _ =>
            rw [hr] at hs
            simp only [acted, stopHere] at hs
            injection hs with h₁ h₂
            subst h₂
            cases why with
            | limit w => exact ⟨.inr ⟨args, vs, σ₁, w, rfl, hv, hr⟩, rfl⟩
            | stuck _ | unsupported _ => cases h₁
        · have hl := act_limit (σ := σ₁) (E := E) (vs := vs) (cx := cx) e'
          revert hs hl
          cases Act.run a E vs σ₁ cx with
          | ok _ _ => intro hs; cases hs
          | fail why _ =>
            intro hs hl
            cases why with
            | limit _ => cases hl; exact here hq hs
            | stuck _ | unsupported _ => cases hs
  | call d f args =>
    have hq := (evalArgs_adds ha E L args σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.evalArgs E L args σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok vs σ₁ =>
      intro hs hq
      have hq : Grows σ σ₁ := hq
      have bound : ∀ {lenient : Bool} {ps : List Notation.ParamMode} {args : List (Value M)} {σ₁ σ₂ : M.Store} {why : Fault}, bindArgs lenient ps args σ₁ = .fail why σ₂ → ∃ x, why = .stuck x := bindArgs_fail
      simp only [callWith] at hs
      split at hs
      · next w _ =>
        unfold callError at hs
        split at hs
        · next error _ =>
          have hr : Adds σ₁ (Prim.errorWith E error (.enum w) σ₁) := errorWith_adds
          revert hs hr
          cases Prim.errorWith E error (.enum w) σ₁ with
          | ok _ _ => intro hs; cases hs
          | fail _ _ => intro hs hr; exact here (hq.trans hr) hs
        · exact here hq hs
      · unfold enter at hs
        split at hs
        · split at hs
          · unfold Machine.asked at hs
            split at hs
            · split at hs <;> cases hs
            · next hb => obtain ⟨_, rfl⟩ := bound hb; cases hs
          · unfold answered at hs
            split at hs
            · cases hs
            · split at hs
              · unfold started at hs
                split at hs
                · cases hs
                · next hb => obtain ⟨_, rfl⟩ := bound hb; cases hs
              · cases hs
              · cases hs
            · cases hs
            · cases hs; exact ⟨.inl (.refl σ), rfl⟩
          · exact here hq hs
        · exact here hq hs
  | branch t skip =>
    have hq := (test_adds ha E L t σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.test E L t σ with
    | ok b _ => cases b <;> (intro hs; cases hs)
    | fail _ _ => intro hs hq; exact here hq hs
  | assert t =>
    have hq := (test_adds ha E L t σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.test E L t σ with
    | ok b _ => cases b <;> (intro hs; cases hs)
    | fail _ _ => intro hs hq; exact here hq hs
  | nextSuch x r t skip =>
    have hq := (seekNext_adds ha E t x r mostInAStep L σ)
    simp only [exec] at hs; revert hs hq
    cases seekNext E t x r mostInAStep L σ with
    | ok b _ => obtain ⟨b, _⟩ := b; cases b <;> (intro hs; cases hs)
    | fail _ _ => intro hs hq; exact here hq hs
  | first x r xs t skip =>
    have hq := (lookForFirst_adds ha E (c := t) (x := x) (r := r) L xs σ)
    simp only [exec] at hs; revert hs hq
    cases lookForFirst E L x r xs t σ with
    | ok b _ => obtain ⟨b, _⟩ := b; cases b <;> (intro hs; cases hs)
    | fail _ _ => intro hs hq; exact here hq hs
  | search what d x xs t =>
    have hq := (lookFor_adds ha E (c := t) (x := x) L what xs σ)
    simp only [exec] at hs; revert hs hq
    cases lookFor E L what x xs t σ with
    | ok b _ => intro hs; simp only [searched] at hs; split at hs <;> cases hs
    | fail _ _ => intro hs hq; exact here hq hs
  | resume d e₁ e₂ =>
    have hq := (evalAll_adds ha E L [e₁, e₂] σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.evalAll E L [e₁, e₂] σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [resumeWith, runContext] at hs
      split at hs
      · next he =>
        cases he
        split at hs
        · split at hs <;> first | (cases hs; done) | exact here hq hs
        · cases hs
        · exact here hq hs
      · next he => cases he; exact here hq hs
      · next he => cases he
  | suspend d e₁ e₂ e₃ =>
    have hq := (evalAll_adds ha E L [e₁, e₂, e₃] σ)
    simp only [exec] at hs; revert hs hq
    cases Machine.evalAll E L [e₁, e₂, e₃] σ with
    | fail _ _ => intro hs hq; exact here hq hs
    | ok _ _ =>
      intro hs hq
      simp only [suspendWith] at hs
      split at hs
      · next he =>
        cases he
        split at hs
        · split at hs <;> first | exact absurd hs value | exact here hq hs
        · exact here hq hs
      · next he => cases he; exact here hq hs
      · next he => cases he

/-- Every execution context waits at a limit as it did. -/
theorem AtLimit.calm (ha : Answers M) {E : Env M} {L : Locals M} {cx : List Ref} {i : Instr} (h : AtLimit σ E L cx i σ') : Calm σ σ' := by
  rcases h with h | ⟨args, vs, σ₁, w, _, he, hr⟩
  · exact .of_grows h
  · have hl := act_calm (cx := cx) ha (E := E) (vs := vs) (σ := σ₁) (a := .createIntrinsics) nofun
    have hq := evalArgs_adds ha E L args σ
    rw [hr] at hl; rw [he] at hq
    exact (Calm.of_grows hq).trans hl

/-- No algorithm of the program has an answer in the place of its steps. -/
def HasNoShortcuts (P : Machine.Program) : Prop := ∀ a q, P.def? a = some (.proc q) → q.shortcut = none

theorem calm_ok {α : Type} {r : Res M α} {v : α} (h : Adds σ r) (e : r = .ok v σ') : Calm σ σ' := by subst e; exact .of_grows h

end EcmaEngine.Invariants
