import EcmaEngine.Evaluated
import EcmaEngine.Flow
import EcmaEngine.Limits

/-!
# What an instruction does that stays in its activation

`Own` says what comes of each instruction that neither calls nor returns, when it reaches no limit: the next line, the locals and the store. Every step that leaves the activations below as they are is
one (`step_own`), it goes on at a line that the check of the code looks at (`own_nexts`), and it leaves the locals alone that the check says (`own_alone`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L L' : Locals M} {σ σ₁ σ₂ σ' : M.Store} {pc pc' : Nat}

/-- What a call of `f` with these values can begin: an algorithm with these locals, in this store. It is the one that the call finds, or the one that the host goes on as. -/
def CanBegin (P : Machine.Program) (H : HostOps M) (E : Env M) (σ : M.Store) (f : Callee) (vs : List (Value M)) (q : Proc) (L₁ : Locals M) (σ₂ : M.Store) : Prop :=
  ∃ t ws, resolve E σ f vs = .ok t ∧ L₁ = initialLocals ws q.size ∧
    ((P.def? t.alg = some (.proc q) ∧ bindArgs t.lenient q.params t.args σ = .ok ws σ₂) ∨
      P.def? t.alg = some .host ∧ ∃ (k : Nat) (h h' : H.State) (c : AlgId) (as : List (Value M)) (σ₁ : M.Store),
        H.op t.alg t.args k σ h = .call c as σ₁ h' ∧ P.def? c = some (.proc q) ∧ bindArgs false q.params as σ₁ = .ok ws σ₂)

/-- What comes of an instruction that stays in its activation, when it reaches no limit. -/
def Own (P : Machine.Program) (H : HostOps M) (i : Instr) (pc : Nat) (L : Locals M) (σ : M.Store) (pc' : Nat) (L' : Locals M) (σ' : M.Store) : Prop :=
  ∃ E : Env M, E.prog = P ∧ match i with
    | .eval d e => ∃ v, eval E L e σ = .ok v σ' ∧ pc' = pc + 1 ∧ L' = setLocal L d v
    | .setField r f e => ∃ v σ₁, pc' = pc + 1 ∧ L' = L ∧ ((∃ x, evalAll E L [r, e] σ = .ok [.record x, v] σ₁ ∧ σ' = M.setField σ₁ x f v) ∨
        ∃ x, evalAll E L [r, e] σ = .ok [.obj x, v] σ₁ ∧ isThere (M.field σ₁ x f) = true ∧ σ' = M.setField σ₁ x f v)
    | .setElem l j e => ∃ w n v x σ₁, evalAll E L [l, j, e] σ = .ok [w, .math (.int (.ofNat n)), v] σ₁ ∧ σ' = M.setElem σ₁ x n v ∧ pc' = pc + 1 ∧ L' = L
    | .act x args => ∃ vs σ₁ cx cx', evalArgs E L args σ = .ok vs σ₁ ∧ Act.run x E vs σ₁ cx = .ok σ' cx' ∧ pc' = pc + 1 ∧ L' = L
    | .call d f args => pc' = pc + 1 ∧ ∃ v vs σ₁, L' = setLocal L d v ∧ evalArgs E L args σ = .ok vs σ₁ ∧
        ((∃ t k h h', resolve E σ₁ f vs = .ok t ∧ P.def? t.alg = some .host ∧
            (H.op t.alg t.args k σ₁ h = .value v σ' h' ∨ ∃ answer x, H.op t.alg t.args k σ₁ h = .choose answer ∧ answer x = some (v, σ', h'))) ∨
          ∃ w e, tooMuch σ₁ E.context f vs = some w ∧ v = thrownAt w e ∧ Grows σ₁ σ')
    | .returnIfAbrupt d e | .mustBeNormal d e => ∃ v w, eval E L e σ = .ok (.completion n%"normal" v w) σ' ∧ pc' = pc + 1 ∧ L' = setLocal L d v
    | .jump skip => pc' = pc + 1 + skip ∧ L' = L ∧ σ' = σ
    | .loop back => pc' = pc - back ∧ L' = L ∧ σ' = σ
    | .branch t skip => L' = L ∧ (test E L t σ = .ok true σ' ∧ pc' = pc + 1 ∨ test E L t σ = .ok false σ' ∧ pc' = pc + 1 + skip)
    | .next x r skip => σ' = σ ∧ ((∃ v rest, (local? L r).visit = some (some (v, rest)) ∧ pc' = pc + 1 ∧ L' = setLocal (setLocal L r rest) x v) ∨
        (local? L r).visit = some none ∧ pc' = pc + 1 + skip ∧ L' = L)
    | .nextSuch x r t skip => (pc' = pc + 1 ∨ pc' = pc + 1 + skip ∨ pc' = pc) ∧ ∃ o, seekNext E t x r mostInAStep L σ = .ok (o, L') σ'
    | .first x r xs t skip => (pc' = pc + 1 ∨ pc' = pc + 1 + skip) ∧ ∃ o, lookForFirst E L x r xs t σ = .ok (o, L') σ'
    | .search what d x xs t => pc' = pc + 1 ∧ ∃ found v, lookFor E L what x xs t σ = .ok found σ' ∧ L' = setLocal (setFound L x found) d v
    | .assert t => test E L t σ = .ok true σ' ∧ pc' = pc + 1 ∧ L' = L
    | .ret _ | .resume .. | .suspend .. | .unsupported _ => False

theorem frames_length {c' : Config M H} {fs fs' : List (Frame M.toSorts)} (h : c'.frames = fs) (h' : c'.frames = fs') (hl : fs.length ≠ fs'.length) : False := hl (by rw [← h, h'])

/-- A call that doesn't name what it runs runs none of those that are only named. -/
theorem resolve_named {E : Env M} {f : Callee} {vs : List (Value M)} {t : Target M} (h : resolve E σ f vs = .ok t) (hs : ∀ op table n r n', E.prog.sdos.find? op = some table → findRule table n = some (r, n') →
    isOnlyNamed r.proc = false) : isOnlyNamed t.alg = true → f = .alg t.alg := by
  intro hn
  have no {t' : Target M} (h : notOfItsObject t' = .ok t) : False := by
    obtain ⟨rfl, hf, _⟩ := notOfItsObject_ok h
    rw [hf] at hn; cases hn
  have no' {m : Name} {t' : Target M} (h : ofItsObject m t' = .ok t) : False := by
    obtain ⟨rfl, hf, _⟩ := ofItsObject_ok h
    rw [hf] at hn; cases hn
  unfold resolve at h
  split at h
  · cases h; rfl
  · split at h
    · split at h <;> first | exact (no h).elim | cases h
    · cases h
  · split at h <;> first | exact (no h).elim | exact (no' h).elim | cases h
  · split at h <;> first | exact (no h).elim | cases h
  · exact (no h).elim
  · split at h
    · next table ht =>
      split at h
      · next r n' hr =>
        cases h
        have hp := hs _ _ _ _ _ ht hr
        unfold ruleTarget at hn
        simp only at hn
        split at hn
        · split at hn
          · split at hn
            · rw [hp] at hn; cases hn
            · next hc => rw [Bool.or_eq_false_iff] at hc; rw [hc.1] at hn; cases hn
          · rw [hp] at hn; cases hn
        · rw [hp] at hn; cases hn
      · cases h
    · cases h
  · split at h <;> first | exact (no h).elim | cases h
  · cases h

/-- And an internal method that is found only as that of its object is called by its name, or as the [[DefineOwnProperty]] or [[PreventExtensions]] of the object that it gets first. -/
theorem resolve_found {E : Env M} {f : Callee} {vs : List (Value M)} {t : Target M} (h : resolve E σ f vs = .ok t) (hs : ∀ op table n r n', E.prog.sdos.find? op = some table → findRule table n = some (r, n') →
    isOfItsObject r.proc = false) (hn : isOfItsObject t.alg = true) : f = .alg t.alg ∨ ∃ m r args, f = .internalMethod m ∧ (m = n%"DefineOwnProperty" ∨ m = n%"PreventExtensions") ∧ vs = .obj r :: args ∧
      t.args = vs ∧ t.lenient = false ∧ internalMethodOf E σ r m = .alg t.alg := by
  have no {t' : Target M} (h : notOfItsObject t' = .ok t) : False := by
    obtain ⟨rfl, _, hf⟩ := notOfItsObject_ok h
    rw [hf] at hn; cases hn
  unfold resolve at h
  split at h
  · cases h; exact .inl rfl
  · split at h
    · split at h <;> first | exact (no h).elim | cases h
    · cases h
  · split at h
    · next hm =>
      obtain ⟨rfl, _, hf⟩ := ofItsObject_ok h
      exact .inr ⟨_, _, _, rfl, hf hn, rfl, rfl, rfl, hm⟩
    · exact (no h).elim
    · cases h
  · split at h <;> first | exact (no h).elim | cases h
  · exact (no h).elim
  · split at h
    · next table ht =>
      split at h
      · next r n' hr =>
        cases h
        have hp := hs _ _ _ _ _ ht hr
        unfold ruleTarget at hn
        simp only at hn
        split at hn
        · split at hn
          · split at hn
            · rw [hp] at hn; cases hn
            · next hc => rw [Bool.or_eq_false_iff] at hc; rw [hc.2] at hn; cases hn
          · rw [hp] at hn; cases hn
        · rw [hp] at hn; cases hn
      · cases h
    · cases h
  · split at h <;> first | exact (no h).elim | cases h
  · cases h

/-- A step that stays in an activation, above the same ones, is one of these. -/
theorem step_own (ha : Answers M) (hp : HasNoShortcuts P) {c c' : Config M H} {x : Option H.Choice} {dst : Nat} {fs : List (Frame M.toSorts)} (s : Step P H c x c') (hf : c.frames = .alg a pc L dst :: fs)
    (hf' : c'.frames = .alg a pc' L' dst :: fs) : ∃ p i, Machine.fetch P a pc = some ⟨p, i⟩ ∧ Own P H i pc L c.store pc' L' c'.store := by
  have same {e : Instr} {p : Notation.StepPath} {alg pc₁ L₁ dst₁ fs₁} (i : Runs1 P c alg pc₁ L₁ dst₁ fs₁ p e) : alg = a ∧ pc₁ = pc ∧ L₁ = L ∧ dst₁ = dst ∧ fs₁ = fs := by
    have he := hf.symm.trans i.frames
    injection he with he hfs
    injection he with h₁ h₂ h₃ h₄
    exact ⟨h₁.symm, h₂.symm, h₃.symm, h₄.symm, hfs.symm⟩
  have at_ {e : Instr} {p : Notation.StepPath} {pc₁ L₁ alg₂ dst₂ fs₂} (i : Runs1 P c a pc L dst fs p e) (hc : (Frame.alg alg₂ pc₁ L₁ dst₂ :: fs₂ : List (Frame M.toSorts)) = .alg a pc' L' dst :: fs)
      (ho : Own P H e pc L c.store pc₁ L₁ c'.store) : ∃ p i, Machine.fetch P a pc = some ⟨p, i⟩ ∧ Own P H i pc L c.store pc' L' c'.store := by
    injection hc with hc _
    injection hc with _ h₂ h₃ _
    subst h₂ h₃
    exact ⟨_, _, i.fetch, ho⟩
  have short {e : Instr} {p : Notation.StepPath} {fs₁ : List (Frame M.toSorts)} (_ : Runs1 P c a pc L dst fs p e) (hc : c'.frames = fs₁) (hl : fs₁.length ≤ fs.length) : False :=
    frames_length hc hf' (by simp only [List.length_cons]; omega)
  cases s with
  | eval i he => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, _, he, rfl, rfl⟩
  | setFieldRecord i he => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, _, _, rfl, rfl, .inl ⟨_, he, rfl⟩⟩
  | setFieldObject i he ht => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, _, _, rfl, rfl, .inr ⟨_, he, ht, rfl⟩⟩
  | setElem i he _ _ => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, _, _, _, _, _, he, rfl, rfl, rfl⟩
  | act i he hact => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, _, _, _, _, he, hact, rfl, rfl⟩
  | call i _ _ _ _ _ _ => exact (frames_length rfl hf' (by obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; simp)).elim
  | known i _ _ _ hd _ hk => exact absurd ((known_plain (hp _ _ hd) ..).symm.trans hk) nofun
  | @callTooMuch alg pc L dst fs p d f args vs σ₁ which e σ₂ i he hm hce =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i
    refine at_ i hf' ⟨_, rfl, rfl, _, _, _, rfl, he, .inr ⟨_, _, hm, rfl, ?_⟩⟩
    unfold callError at hce
    split at hce
    · exact errorWith_grows hce
    · cases hce
  | host i he _ ht hd ho => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, rfl, _, _, _, rfl, he, .inl ⟨_, _, _, _, ht, hd, .inl ho⟩⟩
  | hostCall i _ _ _ _ _ _ _ => exact (frames_length rfl hf' (by obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; simp)).elim
  | hostChoice i he _ ht hd ho hx => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, rfl, _, _, _, rfl, he, .inl ⟨_, _, _, _, ht, hd, .inr ⟨_, _, ho, hx⟩⟩⟩
  | ret i _ hd => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact (short i rfl (deliver_length hd)).elim
  | unwrap i he => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, _, _, he, rfl, rfl⟩
  | propagate i _ _ hd => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact (short i rfl (deliver_length hd)).elim
  | mustBeNormal i he => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, _, _, he, rfl, rfl⟩
  | jump i => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨env P c [], rfl, rfl, rfl, rfl⟩
  | loop i => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨env P c [], rfl, rfl, rfl, rfl⟩
  | branchYes i ht => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, rfl, .inl ⟨ht, rfl⟩⟩
  | branchNo i ht => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, rfl, .inr ⟨ht, rfl⟩⟩
  | nextElement i hx => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨env P c [], rfl, rfl, .inl ⟨_, _, hx, rfl, rfl⟩⟩
  | noElement i hx => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨env P c [], rfl, rfl, .inr ⟨hx, rfl, rfl⟩⟩
  | nextSuch i hx => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, .inl rfl, _, hx⟩
  | noneSuch i hx => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, .inr (.inl rfl), _, hx⟩
  | noneYet i hx => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, .inr (.inr rfl), _, hx⟩
  | first i hx => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, .inl rfl, _, hx⟩
  | notFirst i hx => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, .inr rfl, _, hx⟩
  | search i hx _ => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, rfl, _, _, hx, rfl⟩
  | assert i ht => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact at_ i hf' ⟨_, rfl, ht, rfl, rfl⟩
  | resume i _ _ hd => exact (frames_length rfl hf' (by obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; simp only [List.length_append, List.length_cons]; omega)).elim
  | resumeStart i _ _ => exact (frames_length rfl hf' (by obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; simp only [List.length_append, List.length_cons]; omega)).elim
  | limit i hx hl hd =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i
    obtain ⟨_, hfr⟩ := exec_limit ha hx
    refine (short i rfl ?_).elim
    unfold limitError at hl
    rw [hfr] at hl
    simp only at hl
    split at hl
    · next hth =>
      split at hl
      · cases hl; exact Nat.le_trans (deliver_length hd) (Nat.le_of_lt_succ (thrower_length hth))
      · cases hl
    · cases hl
  | suspend i _ _ hsp hd => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact (short i rfl (Nat.le_trans (deliver_length hd) (Nat.le_of_lt (split_length hsp)))).elim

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
    have hl : (!Nat.beq d x && !decide (k = .new) && !decide (k = .seatless)) = true := hl
    rw [Bool.and_eq_true, Bool.and_eq_true] at hl
    exact local_set (ne_of_not_beq hl.1.1)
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

end EcmaEngine.Invariants
