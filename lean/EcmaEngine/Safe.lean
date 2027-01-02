import EcmaEngine.Paths

/-!
# The instructions, one by one, for what holds on every path

`After` says what comes after each instruction of an activation: the next one, its locals and the store; a whole call is one step of it. `Owes` says what an instruction has to see to. So a claim
about an algorithm is one about its code: `PassesOn` is what its activations see to on their way, `ReturnsWell` what they return, and both are all that is asked of it (`IsVerified.of`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {H : HostOps M} {P : Machine.Program} {S : Specs M} {a : AlgId} {L₀ : Locals M} {σ₀ b σ σ₁ σ₂ σ' : M.Store} {pc : Nat} {L : Locals M}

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

/-- From an instruction of the algorithm `a` to the next one that its activation runs. `b` is the store in which it got control. -/
inductive After (P : Machine.Program) (H : HostOps M) (S : Specs M) (i : Instr) (b : M.Store) (pc : Nat) (L : Locals M) (σ : M.Store) : M.Store → Nat → Locals M → M.Store → Prop where
  | own {pc' L' σ'} (h : Own P H i pc L σ pc' L' σ') : After P H S i b pc L σ b pc' L' σ'
  | call {d f args E vs σ₁ q L₁ σ₂ v σ'} (hi : i = .call d f args) (hE : E.prog = P) (he : evalArgs E L args σ = .ok vs σ₁) (hb : CanBegin P H E σ₁ f vs q L₁ σ₂) (hn : ¬S.quick q.id)
      (hs : S.later σ₂ σ') (hv : Gives P S q.id L₁ σ₂ v σ') : After P H S i b pc L σ σ' (pc + 1) (setLocal L d v) σ'
  | part {d f args E vs σ₁ q L₁ σ₂ v σ'} (hi : i = .call d f args) (hE : E.prog = P) (he : evalArgs E L args σ = .ok vs σ₁) (hb : CanBegin P H E σ₁ f vs q L₁ σ₂) (hq : S.quick q.id)
      (hv : Gives P S q.id L₁ σ₂ v σ') : After P H S i b pc L σ σ₂ (pc + 1) (setLocal L d v) σ'
  | wait {d v σ'} (hi : (∃ e e', i = .resume d e e') ∨ ∃ e e' e'', i = .suspend d e e' e'') (hs : S.later b σ') : After P H S i b pc L σ σ' (pc + 1) (setLocal L d v) σ'

theorem frames_length {c' : Config M H} {fs fs' : List (Frame M.toSorts)} (h : c'.frames = fs) (h' : c'.frames = fs') (hl : fs.length ≠ fs'.length) : False := hl (by rw [← h, h'])

/-- A call that doesn't name what it runs runs none of those that are only named. -/
theorem resolve_named {E : Env M} {f : Callee} {vs : List (Value M)} {t : Target M} (h : resolve E σ f vs = .ok t) (hs : ∀ op table n r n', E.prog.sdos.find? op = some table → findRule table n = some (r, n') →
    isOnlyNamed r.proc = false) : isOnlyNamed t.alg = true → f = .alg t.alg := by
  intro hn
  have no {t' : Target M} (h : notNamed t' = .ok t) : False := by
    obtain ⟨rfl, hf⟩ := notNamed_ok h
    rw [hf] at hn; cases hn
  unfold resolve at h
  split at h
  · cases h; rfl
  · split at h
    · split at h <;> first | exact (no h).elim | cases h
    · cases h
  · split at h <;> first | exact (no h).elim | cases h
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
            · next hc => rw [hc] at hn; cases hn
          · rw [hp] at hn; cases hn
        · rw [hp] at hn; cases hn
      · cases h
    · cases h
  · split at h <;> first | exact (no h).elim | cases h
  · cases h

/-- What a program's rules are: none of them is an algorithm that is only named. -/
def NamesItsRules (P : Machine.Program) : Prop := ∀ op table n r n', P.sdos.find? op = some table → findRule table n = some (r, n') → isOnlyNamed r.proc = false

/-- A step that begins an algorithm is a call of it. -/
theorem step_begins (ha : Answers M) (hp : HasNoShortcuts P) {c c' : Config M H} {x dst fs b₁ L₁ d} (s : Step P H c x c') (hf : c.frames = .alg a pc L dst :: fs)
    (hf' : c'.frames = .alg b₁ 0 L₁ d :: .alg a (pc + 1) L dst :: fs) : ∃ p f args E vs σ₁ q, Machine.fetch P a pc = some ⟨p, .call d f args⟩ ∧ E = env P c fs ∧ evalArgs E L args c.store = .ok vs σ₁ ∧
      q.id = b₁ ∧ CanBegin P H E σ₁ f vs q L₁ c'.store := by
  have same {e : Instr} {p : Notation.StepPath} {alg pc₁ L₁ dst₁ fs₁} (i : Runs1 P c alg pc₁ L₁ dst₁ fs₁ p e) : alg = a ∧ pc₁ = pc ∧ L₁ = L ∧ dst₁ = dst ∧ fs₁ = fs := by
    have he := hf.symm.trans i.frames
    injection he with he hfs
    injection he with h₁ h₂ h₃ h₄
    exact ⟨h₁.symm, h₂.symm, h₃.symm, h₄.symm, hfs.symm⟩
  -- a step that leads to other activations than these two
  have short {fs₁ : List (Frame M.toSorts)} (hc : c'.frames = fs₁) (hl : fs₁.length ≠ fs.length + 2) : False := frames_length hc hf' hl
  have stays {e : Instr} {p : Notation.StepPath} {alg pc₁ L₂ dst₁ fs₁ pc₂ L₃} (i : Runs1 P c alg pc₁ L₂ dst₁ fs₁ p e) (hc : c'.frames = .alg alg pc₂ L₃ dst₁ :: fs₁) : False := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact short hc (by simp)
  have back {e : Instr} {p : Notation.StepPath} {alg pc₁ L₂ dst₁ fs₁ fs₂} (i : Runs1 P c alg pc₁ L₂ dst₁ fs₁ p e) (hc : c'.frames = fs₂) (hl : fs₂.length ≤ fs₁.length) : False := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact short hc (by omega)
  cases s with
  | call i he hd ht hpr hb hk =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i
    have hk : (none, _) = _ := (known_plain (hp _ _ hpr) ..).symm.trans hk
    cases hk
    injection hf' with h₁ _
    injection h₁ with h₁ _ h₃ h₄
    subst h₁ h₃ h₄
    exact ⟨_, _, _, _, _, _, _, i.fetch, rfl, he, rfl, _, _, ht, rfl, .inl ⟨hpr, hb⟩⟩
  | hostCall i he _ ht hpr ho hq hb =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i
    injection hf' with h₁ _
    injection h₁ with h₁ _ h₃ h₄
    subst h₁ h₃ h₄
    exact ⟨_, _, _, _, _, _, _, i.fetch, rfl, he, rfl, _, _, ht, rfl, .inr ⟨hpr, _, _, _, _, _, _, ho, hq, hb⟩⟩
  | known i _ _ _ hd _ hk => exact absurd ((known_plain (hp _ _ hd) ..).symm.trans hk) nofun
  | eval i | setFieldRecord i | setFieldObject i | setElem i | act i | callTooMuch i | host i | hostChoice i | unwrap i | mustBeNormal i | jump i | loop i | branchYes i | branchNo i | nextElement i
  | noElement i | nextSuch i | noneSuch i | noneYet i | first i | notFirst i | search i | assert i => exact (stays i rfl).elim
  | ret i _ hd | propagate i _ _ hd => exact (back i rfl (deliver_length hd)).elim
  | suspend i _ _ hsp hd => exact (back i rfl (Nat.le_trans (deliver_length hd) (Nat.le_of_lt (split_length hsp)))).elim
  | @resume alg pc₁ L₂ dst₁ fs₁ p d e₁ e₂ r v σ₁ m d' above above' i _ _ hd =>
    have : above'.length ≠ 0 := fun h => deliver_ne hd (List.eq_nil_of_length_eq_zero h)
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i
    exact (short rfl (by simp only [List.length_append, List.length_cons]; omega)).elim
  | resumeStart i _ _ => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact (short rfl (by simp only [List.length_append, List.length_cons]; omega)).elim
  | limit i hx hl hd =>
    obtain ⟨_, hfr⟩ := exec_limit ha hx
    refine (back i rfl ?_).elim
    unfold limitError at hl
    rw [hfr] at hl
    simp only at hl
    split at hl
    · next hth =>
      split at hl
      · cases hl; exact Nat.le_trans (deliver_length hd) (Nat.le_of_lt_succ (thrower_length hth))
      · cases hl
    · cases hl

/-- Every step that leads to a next instruction of the activation is one of these. -/
theorem next_after (ha : Answers M) (hp : HasNoShortcuts P) {b' : M.Store} {pc' : Nat} {L' : Locals M} {σ' : M.Store} (h : Next P H S a b pc L σ b' pc' L' σ') :
    ∃ p i, Machine.fetch P a pc = some ⟨p, i⟩ ∧ After P H S i b pc L σ b' pc' L' σ' := by
  cases h with
  | wait hf hi hs => exact ⟨_, _, hf, .wait hi hs⟩
  | @own c c' x _ _ dst fs _ _ s hf hf' =>
    have same {e : Instr} {p : Notation.StepPath} {alg pc₁ L₁ dst₁ fs₁} (i : Runs1 P c alg pc₁ L₁ dst₁ fs₁ p e) : alg = a ∧ pc₁ = pc ∧ L₁ = L ∧ dst₁ = dst ∧ fs₁ = fs := by
      have he := hf.symm.trans i.frames
      injection he with he hfs
      injection he with h₁ h₂ h₃ h₄
      exact ⟨h₁.symm, h₂.symm, h₃.symm, h₄.symm, hfs.symm⟩
    have at_ {e : Instr} {p : Notation.StepPath} {pc₁ L₁ alg₂ dst₂ fs₂} (i : Runs1 P c a pc L dst fs p e) (hc : (Frame.alg alg₂ pc₁ L₁ dst₂ :: fs₂ : List (Frame M.toSorts)) = .alg a pc' L' dst :: fs)
        (ho : Own P H e pc L c.store pc₁ L₁ c'.store) : ∃ p i, Machine.fetch P a pc = some ⟨p, i⟩ ∧ After P H S i b pc L c.store b pc' L' c'.store := by
      injection hc with hc _
      injection hc with _ h₂ h₃ _
      subst h₂ h₃
      exact ⟨_, _, i.fetch, .own ho⟩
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
  | call s hf hf' hn hs hv =>
    obtain ⟨p, f, args, E, vs, σ₁, q, hi, rfl, he, rfl, hb⟩ := step_begins ha hp s hf hf'
    exact ⟨_, _, hi, .call rfl rfl he hb hn hs hv⟩
  | part s hf hf' hq hv =>
    obtain ⟨p, f, args, E, vs, σ₁, q, hi, rfl, he, rfl, hb⟩ := step_begins ha hp s hf hf'
    exact ⟨_, _, hi, .part rfl rfl he hb hq hv⟩

/-! ## What the steps of an algorithm lead to -/

/-- There is one way for such an instruction. -/
theorem moves_only {i : Instr} {pc₁ pc₂ : Nat} {L₁ L₂ : Locals M} (h : Moves P i pc L σ pc₁ L₁ σ₁) (h' : Own P H i pc L σ pc₂ L₂ σ₂) : pc₁ = pc₂ ∧ L₁ = L₂ ∧ σ₁ = σ₂ := by
  obtain ⟨E, hE, h'⟩ := h'
  cases i with
  | eval d e =>
    obtain ⟨v, h, rfl, rfl⟩ := h
    obtain ⟨w, h', rfl, rfl⟩ := h'
    rw [h E hE] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩
  | returnIfAbrupt d e | mustBeNormal d e =>
    obtain ⟨v, w, h, rfl, rfl⟩ := h
    obtain ⟨v', w', h', rfl, rfl⟩ := h'
    rw [h E hE] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩
  | act x args =>
    obtain ⟨_, vs, τ, h, h₁, rfl, rfl⟩ := h
    obtain ⟨vs', τ', cx, cx', h', h₁', rfl, rfl⟩ := h'
    rw [h E hE] at h'; cases h'
    rw [h₁ E cx hE] at h₁'; cases h₁'; exact ⟨rfl, rfl, rfl⟩
  | jump | loop => obtain ⟨rfl, rfl, rfl⟩ := h; obtain ⟨rfl, rfl, rfl⟩ := h'; exact ⟨rfl, rfl, rfl⟩
  | branch t skip =>
    obtain ⟨rfl, r, h, rfl⟩ := h
    obtain ⟨rfl, h'⟩ := h'
    rw [h E hE] at h'
    rcases h' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> cases h' <;> exact ⟨rfl, rfl, rfl⟩
  | assert t =>
    obtain ⟨h, rfl, rfl⟩ := h
    obtain ⟨h', rfl, rfl⟩ := h'
    rw [h E hE] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩
  | next x r skip =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h'⟩ := h'
    rcases h with ⟨v, t, h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;> rcases h' with ⟨v', t', h', rfl, rfl⟩ | ⟨h', rfl, rfl⟩ <;> rw [h] at h' <;> cases h' <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact h.elim

/-- Where an activation is that has come from there: where the steps lead, or at `?` or `!` of an error at a limit. -/
def LeadsTo (P : Machine.Program) (a : AlgId) (pc : Nat) (L : Locals M) (σ : M.Store) (v : Value M) (τ : M.Store) : Prop := Straight P σ a pc L v τ ∨ ∃ d, Unwraps P a pc d ∧ IsLimit (local? L d)

/-- A store or an activation that gets further. -/
theorem LeadsTo.after {v : Value M} {τ : M.Store} (h : LeadsTo P a pc L σ v τ) {p : Notation.StepPath} {i : Instr}
    (hf : Machine.fetch P a pc = some ⟨p, i⟩) {b' : M.Store} {pc' : Nat} {L' : Locals M} (ha : After P H S i b pc L σ b' pc' L' σ') : LeadsTo P a pc' L' σ' v τ := by
  rcases h with h | ⟨d, ⟨p', d', hu⟩, w, e, hl⟩
  case inr =>
    -- an error is no normal completion
    have no {E : Env M} {x : Value M} {y : Value M} (he : eval E L (.var d) σ = .ok (.completion n%"normal" x y) σ') : False := by
      obtain ⟨he, _⟩ := eval_var_ok he
      rw [hl] at he
      unfold thrownAt at he
      injection he with he _ _; exact absurd he (by decide)
    rcases hu with hu | hu <;> (rw [hu] at hf; cases hf; cases ha with
      | own h => obtain ⟨E, _, x, y, he, _⟩ := h; exact (no he).elim
      | call hi | part hi => cases hi
      | wait hi => rcases hi with ⟨_, _, hi⟩ | ⟨_, _, _, hi⟩ <;> cases hi)
  cases h with
  | goes hf' h next =>
    rw [hf'] at hf; cases hf
    cases ha with
    | own h' => obtain ⟨rfl, rfl, rfl⟩ := moves_only h h'; exact .inl next
    | call hi | part hi => subst hi; exact h.elim
    | wait hi => rcases hi with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact h.elim
  | ret hf' h =>
    rw [hf'] at hf; cases hf
    cases ha with
    | own h' => obtain ⟨_, _, h'⟩ := h'; exact h'.elim
    | call hi | part hi => cases hi
    | wait hi => rcases hi with ⟨_, _, hi⟩ | ⟨_, _, _, hi⟩ <;> cases hi
  | @call _ _ _ _ _ _ _ d f args vs σ₁ g ws q us σ₂ w σ₃ hf' he hm hr hd hs hb inner quiet next =>
    rw [hf'] at hf; cases hf
    -- what the call begins
    have begins {E : Env M} {vs' σ₁' q' L₁ σ₂'} (hE : E.prog = P) (he' : evalArgs E L args σ = .ok vs' σ₁') (hc : CanBegin P H E σ₁' f vs' q' L₁ σ₂') : q' = q ∧ L₁ = initialLocals us q.size ∧ σ₂' = σ₂ := by
      rw [he E hE] at he'; cases he'
      obtain ⟨t, ws', ht, rfl, hc⟩ := hc
      rw [hr E hE] at ht; cases ht
      rcases hc with ⟨hq, hb'⟩ | ⟨hq, _⟩
      · rw [hd] at hq; cases hq
        rw [hb] at hb'; cases hb'; exact ⟨rfl, rfl, rfl⟩
      · rw [hd] at hq; cases hq
    -- and what comes back
    have back {x : Value M} {τ' : M.Store} (hg : Gives P S q.id (initialLocals us q.size) σ₂ x τ') : LeadsTo P a (pc + 1) (setLocal L d x) τ' v τ := by
      have limit (hl : IsLimit x) (ht : ¬IsSilent P q) : LeadsTo P a (pc + 1) (setLocal L d x) τ' v τ :=
        .inr ⟨d, (quiet.resolve_left ht).1, by rw [local?_same _ (quiet.resolve_left ht).2]; exact hl⟩
      rcases hg with ⟨hl, ht⟩ | hg
      · exact limit hl fun h => h.1 ht
      · rcases hg.2.1 _ _ inner with ⟨rfl, rfl⟩ | ⟨hl, ht⟩
        · exact .inl next
        · exact limit hl fun h => h.2 ht
    cases ha with
    | own h' =>
      obtain ⟨E, hE, _, x, vs', σ₁', _, he', h'⟩ := h'
      rw [he E hE] at he'; cases he'
      rcases h' with ⟨t, k, h, h', ht, hq, _⟩ | ⟨w, e, ht, _⟩
      · rw [hr E hE] at ht; cases ht; rw [hd] at hq; cases hq
      · rw [hm] at ht; cases ht
    | call hi hE he' hc _ _ hv => cases hi; obtain ⟨rfl, rfl, rfl⟩ := begins hE he' hc; exact back hv
    | part hi hE he' hc _ hv => cases hi; obtain ⟨rfl, rfl, rfl⟩ := begins hE he' hc; exact back hv
    | wait hi => rcases hi with ⟨_, _, hi⟩ | ⟨_, _, _, hi⟩ <;> cases hi

/-- Wherever an activation is, its steps lead on from there. -/
theorem From.leadsTo (ha : Answers M) (hp : HasNoShortcuts P) {v : Value M} {τ : M.Store} (h : From P H S a L₀ σ₀ b pc L σ)
    (hs : Straight P σ₀ a 0 L₀ v τ) : LeadsTo P a pc L σ v τ := by
  induction h with
  | start => exact .inl hs
  | next _ hn ih =>
    obtain ⟨p, i, hf, hafter⟩ := next_after ha hp hn
    exact ih.after hf hafter

/-- So what it returns is what the steps lead to. -/
theorem From.swift_return (ha : Answers M) (hp : HasNoShortcuts P) (h : From P H S a L₀ σ₀ b pc L σ) {p : Notation.StepPath} {e : Exp}
    (hf : Machine.fetch P a pc = some ⟨p, .ret e⟩) {E : Env M} (hE : E.prog = P) {v : Value M} (he : eval E L e σ = .ok v σ') : Swift P a L₀ σ₀ v σ' := fun w τ hs => by
  rcases h.leadsTo ha hp hs with hs | ⟨d, ⟨p', d', hu⟩, _⟩
  · cases hs with
    | goes hf' h => rw [hf'] at hf; cases hf; exact h.elim
    | ret hf' h => rw [hf'] at hf; cases hf; rw [h E hE] at he; cases he; exact .inl ⟨rfl, rfl⟩
    | call hf' => rw [hf'] at hf; cases hf
  · rcases hu with hu | hu <;> (rw [hu] at hf; cases hf)

/-- And what it hands on is an error at a limit. -/
theorem From.swift_abrupt (ha : Answers M) (hp : HasNoShortcuts P) (h : From P H S a L₀ σ₀ b pc L σ) {p : Notation.StepPath} {d : Nat}
    {e : Exp} (hf : Machine.fetch P a pc = some ⟨p, .returnIfAbrupt d e⟩) {E : Env M} (hE : E.prog = P) {t : Name} {v w : Value M} (he : eval E L e σ = .ok (.completion t v w) σ') (ht : t ≠ n%"normal") :
    Swift P a L₀ σ₀ (.completion t v w) σ' := fun w' τ hs => by
  rcases h.leadsTo ha hp hs with hs | ⟨x, ⟨p', d', hu⟩, hl⟩
  · cases hs with
    | goes hf' h =>
      rw [hf'] at hf; cases hf
      obtain ⟨_, _, h, _⟩ := h
      rw [h E hE] at he; cases he; exact absurd rfl ht
    | ret hf' => rw [hf'] at hf; cases hf
    | call hf' => rw [hf'] at hf; cases hf
  · refine .inr ⟨?_, pc, p, d, e, hf⟩
    rcases hu with hu | hu <;> (rw [hu] at hf; cases hf)
    obtain ⟨he, _⟩ := eval_var_ok he
    exact he ▸ hl

/-- What is called in such an algorithm is a part of what it has come to. -/
theorem closed_calls {S' : AlgId → Prop} (hS : Closed P S') (hc : ∀ g q, S' g → P.def? g = some (.proc q) → q.onLimit ≠ .throws) (hs : S' a) {p : Notation.StepPath} {i : Instr} (hf : Machine.fetch P a pc = some ⟨p, i⟩)
    {d : Nat} {f : Callee} {args : List Exp} (hi : i = .call d f args) {E : Env M} (hE : E.prog = P) {vs : List (Value M)} {t : Target M} (ht : resolve E σ₁ f vs = .ok t) :
    S' t.alg ∧ t.lenient = false ∧ ∀ q, P.def? t.alg = some (.proc q) → Steady P q.id := by
  obtain ⟨hi', hcalls⟩ := hS.steps _ _ _ _ hs hf
  subst hi
  have steady (h : S' t.alg) (q : Proc) (hq : P.def? t.alg = some (.proc q)) : Steady P q.id := ⟨S', hS, by rw [(hS.ids _ _ h hq).1]; exact h, hc⟩
  cases f with
  | alg g => cases ht; exact ⟨hcalls, rfl, steady hcalls⟩
  | sdo op =>
    unfold resolve at ht
    split at ht <;> first | (rename_i h; cases h; done) | skip
    · next u n rest heq =>
      cases heq
      rw [hE] at ht
      split at ht
      · next table htab =>
        split at ht
        · next r n' hr =>
          have he : ruleTarget σ₁ op u rest r n' = ⟨r.proc, .node u n' :: kidArgs u n'.kids r.kids ++ rest, false⟩ := by unfold ruleTarget; rw [hcalls.1]
          rw [he] at ht
          cases ht
          have hp := hcalls.2 _ _ _ _ htab hr
          exact ⟨hp, rfl, steady hp⟩
        · cases ht
      · cases ht
    · cases ht
  | _ => unfold isComparable at hi'; cases hi'

/-- What the rest of the steps of such an algorithm comes to is what all of them came to. -/
theorem From.ran (ha : Answers M) (hp : HasNoShortcuts P) (hsteady : Steady P a) (h : From P H S a L₀ σ₀ b pc L σ) {v : Value M} {τ : M.Store} (hr : Ran P σ a pc L v τ) : Ran P σ₀ a 0 L₀ v τ := by
  obtain ⟨S', hS, hs, hc⟩ := hsteady
  induction h with
  | start => exact hr
  | @next pc L pc' L' b b' σ σ' _ hn ih =>
    obtain ⟨p, i, hf, hafter⟩ := next_after ha hp hn
    obtain ⟨hi, _⟩ := hS.steps _ _ _ _ hs hf
    refine ih ?_
    -- a call, whatever began it
    have called {d : Nat} {f : Callee} {args : List Exp} {E : Env M} {vs : List (Value M)} {σ₁ : M.Store} {q : Proc} {L₁ : Locals M} {σ₂ : M.Store} {w : Value M} (hi : i = .call d f args) (hE : E.prog = P)
        (he : evalArgs E L args σ = .ok vs σ₁) (hb : CanBegin P H E σ₁ f vs q L₁ σ₂) (hg : Gives P S q.id L₁ σ₂ w σ') (hr : Ran P σ' a (pc + 1) (setLocal L d w) v τ) : Ran P σ a pc L v τ := by
      obtain ⟨t, ws, ht, rfl, hb⟩ := hb
      obtain ⟨hst, hl, hsteady⟩ := closed_calls hS hc hs hf hi hE ht
      obtain ⟨g, us, lenient⟩ := t
      simp only at hl hst hsteady hb
      subst hl
      subst hi
      rcases hb with ⟨hd, hbi⟩ | ⟨hd, _⟩
      · rcases hg with ⟨_, q', hq', hth⟩ | hg
        · rw [(hS.ids _ _ hst hd).1, hd] at hq'; cases hq'
          exact absurd hth (hc _ _ hst hd)
        · exact .call hf hE he ht hd hbi (hg.2.2 (hsteady _ hd)) hr
      · obtain ⟨_, hd'⟩ := hS.there _ hst
        rw [hd'] at hd; cases hd
    cases hafter with
    | own h =>
      obtain ⟨E, hE, h⟩ := h
      cases i with
      | eval d e => exact .own hf ⟨E, hE, h⟩ hr
      | branch t skip =>
        obtain ⟨rfl, h⟩ := h
        exact .own hf ⟨E, hE, rfl, h⟩ hr
      | assert t => exact .own hf ⟨E, hE, h⟩ hr
      | jump skip => exact .own hf ⟨E, hE, h⟩ hr
      | call d f args =>
        obtain ⟨_, w, vs, σ₁, _, _, ⟨t, _, _, _, ht, hd, _⟩ | ⟨_, _, ht, _⟩⟩ := h
        · obtain ⟨_, hd'⟩ := hS.there _ (closed_calls hS hc hs hf rfl hE ht).1
          rw [hd'] at hd; cases hd
        · cases f with
          | alg _ | sdo _ => cases ht
          | _ => cases hi
      | returnIfAbrupt _ _ | mustBeNormal _ _ => cases hi
      | _ => first | (exact h.elim) | (cases hi; done)
    | call hi hE he hb _ _ hv => exact called hi hE he hb hv hr
    | part hi hE he hb _ hv => exact called hi hE he hb hv hr
    | wait hw => rcases hw with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hi

/-- So what it returns is what its steps have come to. -/
theorem From.ran_return (ha : Answers M) (hp : HasNoShortcuts P) (hs : Steady P a) (h : From P H S a L₀ σ₀ b pc L σ) {p : Notation.StepPath} {e : Exp} (hf : Machine.fetch P a pc = some ⟨p, .ret e⟩) {E : Env M}
    (hE : E.prog = P) {v : Value M} (he : eval E L e σ = .ok v σ') : Ran P σ₀ a 0 L₀ v σ' := h.ran ha hp hs (.ret hf hE he)

/-! ## What an algorithm sees to -/

/-- What an instruction has to see to: an algorithm that it calls, or that a new execution context begins with, gets what it asks for, and control passes on in a later store. -/
structure Owes (P : Machine.Program) (H : HostOps M) (S : Specs M) (i : Instr) (b : M.Store) (L : Locals M) (σ : M.Store) : Prop where
  calls : ∀ {d f args E vs σ₁ q L₁ σ₂}, i = .call d f args → E.prog = P → evalArgs E L args σ = .ok vs σ₁ → CanBegin P H E σ₁ f vs q L₁ σ₂ → S.later b σ₂ ∧ S.pre q.id L₁ σ₂
  starts : ∀ {args E r g vs q ws σ₁ σ₂}, i = .act .setResumption args → E.prog = P → evalArgs E L args σ = .ok [.record r, .closure g vs] σ₁ → P.def? g = some (.proc q) → isOnlyNamed g = false →
    bindArgs false q.params vs σ₁ = .ok ws σ₂ → ¬S.quick q.id ∧ ∀ σ', S.later b σ' → S.pre q.id (initialLocals ws q.size) σ'
  makes : ∀ {args E vs σ₁ cx w σ'}, i = .act .createIntrinsics args → E.prog = P → evalArgs E L args σ = .ok vs σ₁ → Act.run .createIntrinsics E vs σ₁ cx = .fail (.limit w) σ' → S.later b σ'

/-- Wherever an activation of `a` is, the store is a later one than that in which it got control, and it does what its callees rely on. -/
structure PassesOn (P : Machine.Program) (H : HostOps M) (S : Specs M) (a : AlgId) : Prop where
  later : ∀ {L₀ σ₀ b pc L σ}, From P H S a L₀ σ₀ b pc L σ → S.later σ₀ b ∧ S.later b σ
  owes : ∀ {L₀ σ₀ b pc L σ p i}, From P H S a L₀ σ₀ b pc L σ → Machine.fetch P a pc = some ⟨p, i⟩ → Owes P H S i b L σ
  quick : S.quick a → ¬Throws P a ∧ ∀ pc p i, Machine.fetch P a pc = some ⟨p, i⟩ → isOwn i = true

/-- What is to be shown of a value that an algorithm returns. -/
def Claims (P : Machine.Program) (S : Specs M) (a : AlgId) (L₀ : Locals M) (σ₀ : M.Store) (v : Value M) (σ : M.Store) : Prop := IsLimit v ∧ Throws P a ∨ S.post a L₀ σ₀ v σ

/-- What an activation of `a` returns is what is known of it. -/
structure ReturnsWell (P : Machine.Program) (H : HostOps M) (S : Specs M) (a : AlgId) : Prop where
  returns : ∀ {L₀ σ₀ b pc L σ p e E v σ'}, From P H S a L₀ σ₀ b pc L σ → E.prog = P → Machine.fetch P a pc = some ⟨p, .ret e⟩ → eval E L e σ = .ok v σ' → S.post a L₀ σ₀ v σ'
  propagates : ∀ {L₀ σ₀ b pc L σ p d e E t v w σ'}, From P H S a L₀ σ₀ b pc L σ → E.prog = P → Machine.fetch P a pc = some ⟨p, .returnIfAbrupt d e⟩ →
    eval E L e σ = .ok (.completion t v w) σ' → t ≠ n%"normal" → Claims P S a L₀ σ₀ (.completion t v w) σ'

theorem grows_ok {α : Type} {r : Res M α} {v : α} (h : Adds σ r) (e : r = .ok v σ') : Grows σ σ' := by subst e; exact h

/-- Both are all that an algorithm has to see to. -/
theorem IsVerified.of (ha : Answers M) (hp : HasNoShortcuts P) (h : PassesOn P H S a) (h' : ReturnsWell P H S a) : IsVerified P H S a where
  quick := h.quick
  returns hf _ hi he := ⟨h'.returns hf rfl hi he, hf.swift_return ha hp hi rfl he, fun hs => hf.ran_return ha hp hs hi rfl he⟩
  propagates hf _ hi he ht := (h'.propagates hf rfl hi he ht).imp id fun h => ⟨h, hf.swift_abrupt ha hp hi rfl he ht, fun ⟨_, hS, hs, _⟩ => by have := (hS.steps _ _ _ _ hs hi).1; cases this⟩
  starts hf _ hi he hd hn hb := (h.owes hf hi).starts rfl rfl he hd hn hb
  calls hf hfr hs hf' := by
    obtain ⟨p, f, args, E, vs, σ₁, q, hi, hE, he, rfl, hb⟩ := step_begins ha hp hs hfr hf'
    exact ((h.owes hf hi).calls rfl (hE ▸ rfl) he hb).2
  later := by
    intro c c' x L₀ σ₀ b pc L dst fs hf hfr hs _
    have hb := (h.later hf).2
    have same {e : Instr} {p : Notation.StepPath} {alg pc₁ L₁ dst₁ fs₁} (i : Runs1 P c alg pc₁ L₁ dst₁ fs₁ p e) : alg = a ∧ pc₁ = pc ∧ L₁ = L ∧ dst₁ = dst ∧ fs₁ = fs := by
      have he := hfr.symm.trans i.frames
      injection he with he hfs
      injection he with h₁ h₂ h₃ h₄
      exact ⟨h₁.symm, h₂.symm, h₃.symm, h₄.symm, hfs.symm⟩
    -- an instruction that stays in its activation
    have own {e : Instr} {p : Notation.StepPath} {pc₂ L₂} (i : Runs1 P c a pc L dst fs p e) (hc : c'.frames = .alg a pc₂ L₂ dst :: fs) : S.later b c'.store := (h.later (.next hf (.own hs hfr hc))).2
    have grows {σ' : M.Store} (hg : Grows c.store σ') : S.later b σ' := S.trans hb (S.grows hg)
    cases hs with
    | eval i | setFieldRecord i | setFieldObject i | setElem i | act i | callTooMuch i | host i | hostChoice i | unwrap i | mustBeNormal i | jump i | loop i | branchYes i | branchNo i | nextElement i
    | noElement i | nextSuch i | noneSuch i | noneYet i | first i | notFirst i | search i | assert i | known i => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact own i rfl
    | call i he hd ht hpr hbi hk =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i
      have hk : (none, _) = _ := (known_plain (hp _ _ hpr) ..).symm.trans hk
      cases hk
      exact ((h.owes hf i.fetch).calls rfl rfl he ⟨_, _, ht, rfl, .inl ⟨hpr, hbi⟩⟩).1
    | hostCall i he _ ht hpr ho hq hbi =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i
      exact ((h.owes hf i.fetch).calls rfl rfl he ⟨_, _, ht, rfl, .inr ⟨hpr, _, _, _, _, _, _, ho, hq, hbi⟩⟩).1
    | ret i he _ => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact grows (grows_ok (eval_adds ha _ _ _ _) he)
    | propagate i he _ _ => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact grows (grows_ok (eval_adds ha _ _ _ _) he)
    | resume i he _ _ | resumeStart i he _ | suspend i he _ _ _ =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i; exact S.trans (grows (grows_ok (evalAll_adds ha _ _ _ _) he)) (S.suspends _ _ _)
    | @limit alg pc₁ L₁ dst₁ fs₁ p instr which c₁ e σ₁ fs₂ d fs' i hx hl hd =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same i
      obtain ⟨hat, hfr'⟩ := exec_limit ha hx
      unfold limitError at hl
      rw [hfr'] at hl
      simp only at hl
      split at hl
      · split at hl
        · next hn =>
          cases hl
          refine S.trans ?_ (S.grows (errorWith_grows hn))
          rcases hat with hg | ⟨args, vs, σ₂, w, rfl, he, hr⟩
          · exact grows hg
          · exact (h.owes hf i.fetch).makes rfl rfl he hr
        · cases hl
      · cases hl

/-- A claim about every point that an activation comes to: it holds at the beginning, and each instruction keeps it. -/
theorem From.inv (ha : Answers M) (hp : HasNoShortcuts P) (Inv : Locals M → M.Store → M.Store → Nat → Locals M → M.Store → Prop)
    (start : ∀ {L₀ σ₀}, S.pre a L₀ σ₀ → Inv L₀ σ₀ σ₀ 0 L₀ σ₀)
    (step : ∀ {L₀ σ₀ b pc L σ p i}, S.pre a L₀ σ₀ → S.later σ₀ b → S.later b σ → Inv L₀ σ₀ b pc L σ → Machine.fetch P a pc = some ⟨p, i⟩ →
      Owes P H S i b L σ ∧ ∀ {b' pc' L' σ'}, After P H S i b pc L σ b' pc' L' σ' → S.later b' σ' ∧ Inv L₀ σ₀ b' pc' L' σ') {b : M.Store} (hf : From P H S a L₀ σ₀ b pc L σ) :
    S.pre a L₀ σ₀ ∧ S.later σ₀ b ∧ S.later b σ ∧ Inv L₀ σ₀ b pc L σ := by
  induction hf with
  | start h => exact ⟨h, S.refl _, S.refl _, start h⟩
  | next _ hn ih =>
    obtain ⟨hpre, h₀, h₁, hi⟩ := ih
    obtain ⟨p, i, hfe, hafter⟩ := next_after ha hp hn
    obtain ⟨ho, hnext⟩ := step hpre h₀ h₁ hi hfe
    obtain ⟨hl, hi'⟩ := hnext hafter
    refine ⟨hpre, S.trans h₀ ?_, hl, hi'⟩
    cases hafter with
    | own _ => exact S.refl _
    | call hi hE he hb _ hs _ => exact S.trans (ho.calls hi hE he hb).1 hs
    | part hi hE he hb _ _ => exact (ho.calls hi hE he hb).1
    | wait _ hs => exact hs

/-- So an activation owes what the claim sees to. -/
theorem PassesOn.of_inv (ha : Answers M) (hp : HasNoShortcuts P) (Inv : Locals M → M.Store → M.Store → Nat → Locals M → M.Store → Prop) (hq : S.quick a → ¬Throws P a ∧ ∀ pc p i, Machine.fetch P a pc = some ⟨p, i⟩ → isOwn i = true)
    (start : ∀ {L₀ σ₀}, S.pre a L₀ σ₀ → Inv L₀ σ₀ σ₀ 0 L₀ σ₀)
    (step : ∀ {L₀ σ₀ b pc L σ p i}, S.pre a L₀ σ₀ → S.later σ₀ b → S.later b σ → Inv L₀ σ₀ b pc L σ → Machine.fetch P a pc = some ⟨p, i⟩ →
      Owes P H S i b L σ ∧ ∀ {b' pc' L' σ'}, After P H S i b pc L σ b' pc' L' σ' → S.later b' σ' ∧ Inv L₀ σ₀ b' pc' L' σ') : PassesOn P H S a :=
  ⟨fun hf => ⟨(hf.inv ha hp Inv start step).2.1, (hf.inv ha hp Inv start step).2.2.1⟩, fun hf hi => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hf.inv ha hp Inv start step; exact (step h₁ h₂ h₃ h₄ hi).1, hq⟩

end EcmaEngine.Invariants
