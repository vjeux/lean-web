import EcmaEngine.FlowCorrect

/-!
# Steps looked at one by one

`FineFor` says that everything is as it has to be wherever an activation gets in a number of steps, and has one rule for each instruction. What comes of an instruction is a hypothesis of its rule:
that an expression has a value, that a condition holds, that a call has come back. So these proofs say nothing of whether a run ends, and a run that is stuck is no counterexample.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {H : HostOps M} {P : Machine.Program} {S : Specs M} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat}

/-- What an instruction has to see to here. `passes` is whether what control passes on is asked as well, and not only what is returned. -/
structure Good (P : Machine.Program) (H : HostOps M) (S : Specs M) (a : AlgId) (passes : Prop) (L₀ : Locals M) (σ₀ : M.Store) (i : Instr) (b : M.Store) (L : Locals M) (σ : M.Store) : Prop where
  owes : passes → Owes P H S i b L σ
  returns : ∀ {E : Env M} {e v σ'}, i = .ret e → E.prog = P → eval E L e σ = .ok v σ' → S.post a L₀ σ₀ v σ'
  propagates : ∀ {E : Env M} {d e t v w σ'}, i = .returnIfAbrupt d e → E.prog = P → eval E L e σ = .ok (.completion t v w) σ' → t ≠ n%"normal" → Claims P S a L₀ σ₀ (.completion t v w) σ'

/-- Everything is as it has to be wherever the activation gets in less than `n` steps. -/
def FineFor (P : Machine.Program) (H : HostOps M) (S : Specs M) (a : AlgId) (passes : Prop) (L₀ : Locals M) (σ₀ : M.Store) : Nat → M.Store → Nat → Locals M → M.Store → Prop
  | 0, _, _, _, _ => True
  | n + 1, b, pc, L, σ => S.later σ₀ b → S.later b σ → ∀ p i, Machine.fetch P a pc = some ⟨p, i⟩ → Good P H S a passes L₀ σ₀ i b L σ ∧
      ∀ b' pc' L' σ', After P H S a i b pc L σ b' pc' L' σ' → (passes → S.later b' σ') ∧ (S.later b' σ' → FineFor P H S a passes L₀ σ₀ n b' pc' L' σ')

variable {full : Prop}

theorem FineFor.less : ∀ {n : Nat} {b : M.Store} {pc : Nat} {L : Locals M} {σ : M.Store}, FineFor P H S a full L₀ σ₀ (n + 1) b pc L σ → FineFor P H S a full L₀ σ₀ n b pc L σ
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, h => fun h₀ hl p i hf => by
    obtain ⟨h₁, h₂⟩ := h h₀ hl p i hf
    exact ⟨h₁, fun b' pc' L' σ' ha => ⟨(h₂ b' pc' L' σ' ha).1, fun hl' => ((h₂ b' pc' L' σ' ha).2 hl').less⟩⟩

/-- The store in which the activation got control is a later one than that it began with, and the store is a later one than that. -/
theorem FineFor.know (h : S.later σ₀ b → S.later b σ → FineFor P H S a full L₀ σ₀ n b pc L σ) : FineFor P H S a full L₀ σ₀ n b pc L σ := by
  cases n with
  | zero => trivial
  | succ n => exact fun h₀ hl => h h₀ hl h₀ hl

/-- Steps that are all as they have to be, wherever the activation is. -/
theorem ReturnsWell.of_fine (ha : Answers M) (hp : HasNoShortcuts P) (hl : PassesOn P H S a) (h : ∀ L₀ σ₀, S.pre a L₀ σ₀ → ∀ n, FineFor P H S a False L₀ σ₀ n σ₀ 0 L₀ σ₀) : ReturnsWell P H S a := by
  have at_ : ∀ {L₀ σ₀ b pc L σ}, From P H S a L₀ σ₀ b pc L σ → ∀ n, FineFor P H S a False L₀ σ₀ n b pc L σ := by
    intro L₀ σ₀ b pc L σ hf
    induction hf with
    | start hpre => exact h _ _ hpre
    | next hf hn hsit ih =>
      intro n
      obtain ⟨p, i, hfe, hafter⟩ := next_after ha hp hn
      exact ((ih (n + 1) (hl.later hf).1 (hl.later hf).2 p i hfe).2 _ _ _ _ hafter).2 (hl.later (.next hf hn hsit)).2
  exact ⟨fun hf hE hi he => ((at_ hf 1 (hl.later hf).1 (hl.later hf).2 _ _ hi).1).returns rfl hE he,
    fun hf hE hi he ht => ((at_ hf 1 (hl.later hf).1 (hl.later hf).2 _ _ hi).1).propagates rfl hE he ht⟩

theorem PassesOn.of_fine (ha : Answers M) (hp : HasNoShortcuts P) (hq : ¬S.quick a) (h : ∀ L₀ σ₀, S.pre a L₀ σ₀ → ∀ n, FineFor P H S a True L₀ σ₀ n σ₀ 0 L₀ σ₀) : PassesOn P H S a :=
  .of_inv ha hp (fun L₀ σ₀ b pc L σ => ∀ n, FineFor P H S a True L₀ σ₀ n b pc L σ) (fun h => absurd h hq) (fun hpre => h _ _ hpre) fun _ h₀ h₁ _ hi hf => by
    refine ⟨((hi 1 h₀ h₁ _ _ hf).1).owes trivial, fun hafter => ?_⟩
    have hl := ((hi 1 h₀ h₁ _ _ hf).2 _ _ _ _ hafter).1 trivial
    exact ⟨hl, fun n => ((hi (n + 1) h₀ h₁ _ _ hf).2 _ _ _ _ hafter).2 hl⟩

/-! ## The rules -/

/-- One step of an instruction whose every outcome stays in the activation. -/
theorem FineFor.step {p : Notation.StepPath} {i : Instr} (hf : Machine.fetch P a pc = some ⟨p, i⟩) (hi : isOwn i = true) (hr : ∀ e, i ≠ .ret e) (hc : ∀ args, i ≠ .act .createIntrinsics args)
    (next : S.later b σ → ∀ pc' L' σ', Own P H i pc L σ pc' L' σ' → (full → S.later b σ') ∧ FineFor P H S a full L₀ σ₀ n b pc' L' σ') : FineFor P H S a full L₀ σ₀ (n + 1) b pc L σ := by
  intro _ hl p' i' hf'
  rw [hf] at hf'; cases hf'
  refine ⟨⟨fun _ => ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro d f args E vs σ₁ q L₁ σ₂ rfl; cases hi
  · rintro args E r g vs q ws σ₁ σ₂ rfl; cases hi
  · rintro args E vs σ₁ cx w σ' rfl; exact absurd rfl (hc _)
  · rintro E e v σ' rfl; exact absurd rfl (hr _)
  · rintro E d e t v w σ' rfl; cases hi
  · intro b' pc' L' σ' ha
    cases ha with
    | own ho => exact ⟨(next hl _ _ _ ho).1, fun _ => (next hl _ _ _ ho).2⟩
    | call hi' _ _ _ _ _ _ _ => subst hi'; cases hi
    | part hi' _ _ _ _ _ => subst hi'; cases hi
    | wait hi' _ => rcases hi' with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hi

section
variable {p : Notation.StepPath} (ha : Answers M)
include ha

theorem FineFor.eval {d : Nat} {e : Exp} (hf : Machine.fetch P a pc = some ⟨p, .eval d e⟩)
    (next : ∀ E v σ', E.prog = P → Machine.eval E L e σ = .ok v σ' → FineFor P H S a full L₀ σ₀ n b (pc + 1) (setLocal L d v) σ') : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .less (.step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, v, he, e₁, e₂⟩ => by
    subst e₁ e₂; exact ⟨fun _ => S.trans hl (S.grows (grows_ok (eval_adds ha _ _ _ _) he)), next E v σ' hE he⟩)

theorem FineFor.branch {t : Test} {skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .branch t skip⟩)
    (yes : ∀ E σ', E.prog = P → test E L t σ = .ok true σ' → FineFor P H S a full L₀ σ₀ n b (pc + 1) L σ')
    (no : ∀ E σ', E.prog = P → test E L t σ = .ok false σ' → FineFor P H S a full L₀ σ₀ n b (pc + 1 + skip) L σ') : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .less (.step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, e₂, h⟩ => by
    subst e₂
    rcases h with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact ⟨fun _ => S.trans hl (S.grows (grows_ok (test_adds ha _ _ _ _) ht)), yes E σ' hE ht⟩
    · exact ⟨fun _ => S.trans hl (S.grows (grows_ok (test_adds ha _ _ _ _) ht)), no E σ' hE ht⟩)

theorem FineFor.assert {t : Test} (hf : Machine.fetch P a pc = some ⟨p, .assert t⟩)
    (next : ∀ E σ', E.prog = P → test E L t σ = .ok true σ' → FineFor P H S a full L₀ σ₀ n b (pc + 1) L σ') : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .less (.step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, ht, e₁, e₂⟩ => by
    subst e₁ e₂; exact ⟨fun _ => S.trans hl (S.grows (grows_ok (test_adds ha _ _ _ _) ht)), next E σ' hE ht⟩)

theorem FineFor.mbn {d : Nat} {e : Exp} (hf : Machine.fetch P a pc = some ⟨p, .mustBeNormal d e⟩)
    (next : ∀ E v w σ', E.prog = P → Machine.eval E L e σ = .ok (.completion n%"normal" v w) σ' → FineFor P H S a full L₀ σ₀ n b (pc + 1) (setLocal L d v) σ') :
    FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .less (.step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, v, w, he, e₁, e₂⟩ => by
    subst e₁ e₂; exact ⟨fun _ => S.trans hl (S.grows (grows_ok (eval_adds ha _ _ _ _) he)), next E v w σ' hE he⟩)

/-- A write to a field: what it changes has to be allowed. -/
theorem FineFor.put {r e : Exp} {f : Name} (hf : Machine.fetch P a pc = some ⟨p, .setField r f e⟩)
    (next : ∀ E v x σ₁, E.prog = P → (evalAll E L [r, e] σ = .ok [.record x, v] σ₁ ∨ evalAll E L [r, e] σ = .ok [.obj x, v] σ₁ ∧ isThere (M.field σ₁ x f) = true) → S.later b σ₁ →
      (full → S.later b (M.setField σ₁ x f v)) ∧ FineFor P H S a full L₀ σ₀ n b (pc + 1) L (M.setField σ₁ x f v)) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .less (.step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, v, σ₁, e₁, e₂, h⟩ => by
    subst e₁ e₂
    have grow {vs : List (Value M)} {L : Locals M} (he : evalAll E L [r, e] σ = .ok vs σ₁) : S.later b σ₁ := S.trans hl (S.grows (grows_ok (evalAll_adds ha _ _ _ _) he))
    rcases h with ⟨x, he, rfl⟩ | ⟨x, he, ht, rfl⟩
    · exact next E v x σ₁ hE (.inl he) (grow he)
    · exact next E v x σ₁ hE (.inr ⟨he, ht⟩) (grow he))

theorem FineFor.act {x : Notation.Action} {args : List Exp} (hf : Machine.fetch P a pc = some ⟨p, .act x args⟩) (h₁ : x ≠ .setResumption) (h₂ : x ≠ .createIntrinsics)
    (next : ∀ E vs σ₁ cx σ' cx', E.prog = P → evalArgs E L args σ = .ok vs σ₁ → Act.run x E vs σ₁ cx = .ok σ' cx' → S.later b σ₁ →
      (full → S.later b σ') ∧ FineFor P H S a full L₀ σ₀ n b (pc + 1) L σ') : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .less (.step hf (by cases x <;> first | rfl | exact absurd rfl h₁) nofun (fun args e => by cases e; exact h₂ rfl) fun hl pc' L' σ' ⟨E, hE, vs, σ₁, cx, cx', he, hr, e₁, e₂⟩ => by
    subst e₁ e₂; exact next E vs σ₁ cx σ' cx' hE he hr (S.trans hl (S.grows (grows_ok (evalArgs_adds ha _ _ _ _) he))))

omit ha in
theorem FineFor.jump {skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .jump skip⟩) (next : FineFor P H S a full L₀ σ₀ n b (pc + 1 + skip) L σ) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .less (.step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, e₁, e₂, e₃⟩ => by subst e₁ e₂ e₃; exact ⟨fun _ => hl, next⟩)

omit ha in
/-- Another turn of a loop: what is so of it is so for one step less. -/
theorem FineFor.loop {back : Nat} (hf : Machine.fetch P a pc = some ⟨p, .loop back⟩) (next : FineFor P H S a full L₀ σ₀ n b (pc - back) L σ) : FineFor P H S a full L₀ σ₀ (n + 1) b pc L σ :=
  .step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, e₁, e₂, e₃⟩ => by subst e₁ e₂ e₃; exact ⟨fun _ => hl, next⟩

omit ha in
theorem FineFor.next {x r skip : Nat} (hf : Machine.fetch P a pc = some ⟨p, .next x r skip⟩)
    (more : ∀ v rest, (local? L r).visit = some (some (v, rest)) → FineFor P H S a full L₀ σ₀ n b (pc + 1) (setLocal (setLocal L r rest) x v) σ)
    (done : (local? L r).visit = some none → FineFor P H S a full L₀ σ₀ n b (pc + 1 + skip) L σ) : FineFor P H S a full L₀ σ₀ n b pc L σ :=
  .less (.step hf rfl nofun nofun fun hl pc' L' σ' ⟨E, hE, e₃, h⟩ => by
    subst e₃
    rcases h with ⟨v, rest, hv, rfl, rfl⟩ | ⟨hv, rfl, rfl⟩
    · exact ⟨fun _ => hl, more v rest hv⟩
    · exact ⟨fun _ => hl, done hv⟩)

omit ha in
theorem FineFor.ret {e : Exp} (hf : Machine.fetch P a pc = some ⟨p, .ret e⟩) (h : ∀ E v σ', E.prog = P → Machine.eval E L e σ = .ok v σ' → S.later σ₀ b → S.later b σ → S.post a L₀ σ₀ v σ') :
    FineFor P H S a full L₀ σ₀ n b pc L σ := by
  refine FineFor.less (fun h₀ hl p' i' hf' => ?_)
  rw [hf] at hf'; cases hf'
  refine ⟨⟨fun _ => ⟨nofun, nofun, nofun⟩, ?_, nofun⟩, ?_⟩
  · rintro E e' v σ' hi hE he; cases hi; exact h E v σ' hE he h₀ hl
  · intro b' pc' L' σ' ha
    cases ha with
    | own ho => exact ho.elim (fun _ h => h.2.elim)
    | call hi' _ _ _ _ _ _ _ => cases hi'
    | part hi' _ _ _ _ _ => cases hi'
    | wait hi' _ => rcases hi' with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

theorem FineFor.ria {d : Nat} {e : Exp} (hf : Machine.fetch P a pc = some ⟨p, .returnIfAbrupt d e⟩)
    (next : ∀ E v w σ', E.prog = P → Machine.eval E L e σ = .ok (.completion n%"normal" v w) σ' → FineFor P H S a full L₀ σ₀ n b (pc + 1) (setLocal L d v) σ')
    (abrupt : ∀ E t v w σ', E.prog = P → Machine.eval E L e σ = .ok (.completion t v w) σ' → t ≠ n%"normal" → Claims P S a L₀ σ₀ (.completion t v w) σ') :
    FineFor P H S a full L₀ σ₀ n b pc L σ := by
  refine FineFor.less (fun h₀ hl p' i' hf' => ?_)
  rw [hf] at hf'; cases hf'
  refine ⟨⟨fun _ => ⟨nofun, nofun, nofun⟩, nofun, ?_⟩, ?_⟩
  · rintro E d' e' t v w σ' hi hE he ht; cases hi; exact abrupt E t v w σ' hE he ht
  · intro b' pc' L' σ' hafter
    cases hafter with
    | own ho =>
      obtain ⟨E, hE, v, w, he, rfl, rfl⟩ := ho
      exact ⟨fun _ => S.trans hl (S.grows (grows_ok (eval_adds ha _ _ _ _) he)), fun _ => next E v w σ' hE he⟩
    | call hi' _ _ _ _ _ _ _ => cases hi'
    | part hi' _ _ _ _ _ => cases hi'
    | wait hi' _ => rcases hi' with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

end

/-! ### Calls -/

/-- What can come back from a call of `f` with these values in the store `σ₁`: what an algorithm returns, what a host answers, or an error at a limit. -/
def Comes (P : Machine.Program) (H : HostOps M) (S : Specs M) (E : Env M) (f : Callee) (vs : List (Value M)) (σ₁ : M.Store) (v : Value M) (σ' : M.Store) : Prop :=
  (∃ q L₁ σ₂, CanBegin P H E σ₁ f vs q L₁ σ₂ ∧ S.later σ₂ σ' ∧ Gives P S q.id L₁ σ₂ v σ') ∨
    (∃ t, resolve E σ₁ f vs = .ok t ∧ P.def? t.alg = some .host) ∨ ∃ w, tooMuch σ₁ E.context f vs = some w

section
variable {p : Notation.StepPath} (ha : Answers M) (hh : HostKeeps P H) (hc : Checked P) (fit : Fits P S)
include ha hh hc fit

/-- A call, and what is so when it has come back: what the activation has alone while it waits is what it was. This one counts the step, for an induction. -/
theorem FineFor.calls_step {d : Nat} {f : Callee} {args : List Exp} (hf : Machine.fetch P a pc = some ⟨p, .call d f args⟩) (hq : f ≠ .alg n%"MakeBasicObject")
    (pre : full → ∀ E vs σ₁ q L₁ σ₂, E.prog = P → evalArgs E L args σ = .ok vs σ₁ → CanBegin P H E σ₁ f vs q L₁ σ₂ → S.pre q.id L₁ σ₂)
    (next : ∀ E vs σ₁ v σ' b', E.prog = P → evalArgs E L args σ = .ok vs σ₁ → S.later b σ₁ → S.later σ₁ σ' → (∀ r, There σ₁ r → claimOf a (pc + 1) (setLocal L d .absent) = some r → Holds r σ₁ σ') → Comes P H S E f vs σ₁ v σ' →
      FineFor P H S a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H S a full L₀ σ₀ (n + 1) b pc L σ := by
  intro h₀ hl p' i' hf'
  rw [hf] at hf'; cases hf'
  have grows {E : Env M} {vs : List (Value M)} {σ₁ : M.Store} (he : evalArgs E L args σ = .ok vs σ₁) : S.later b σ₁ := S.trans hl (S.grows (grows_ok (evalArgs_adds ha _ _ _ _) he))
  -- what is there when a callee begins
  have begins {E : Env M} {vs : List (Value M)} {σ₁ σ₂ : M.Store} {q : Proc} {L₁ : Locals M} (hb : CanBegin P H E σ₁ f vs q L₁ σ₂) : S.later σ₁ σ₂ := by
    obtain ⟨t, ws, _, _, ⟨_, hbi⟩ | ⟨_, k, h, h', c, as, σ₃, ho, _, hbi⟩⟩ := hb
    · exact S.grows (grows_ok (bindArgs_adds _ _ _) hbi)
    · exact S.trans ((fit.later _ _).2 (hh.call ho)) (S.grows (grows_ok (bindArgs_adds _ _ _) hbi))
  have spares {E : Env M} {vs : List (Value M)} {σ₁ σ₂ : M.Store} {q : Proc} {L₁ : Locals M} (hb : CanBegin P H E σ₁ f vs q L₁ σ₂) : Spares σ₁ σ₂ := by
    obtain ⟨t, ws, _, _, ⟨_, hbi⟩ | ⟨_, k, h, h', c, as, σ₃, ho, _, hbi⟩⟩ := hb
    · exact .of_grows (grows_ok (bindArgs_adds _ _ _) hbi)
    · exact (hh.spares.call ho).1.2.trans (.of_grows (grows_ok (bindArgs_adds _ _ _) hbi))
  refine ⟨⟨fun hfull => ⟨?_, nofun, nofun⟩, nofun, nofun⟩, ?_⟩
  · rintro d' f' args' E vs σ₁ q L₁ σ₂ hi hE he hb
    cases hi
    exact ⟨S.trans (grows he) (begins hb), pre hfull E vs σ₁ q L₁ σ₂ hE he hb⟩
  · intro b' pc' L' σ' hafter
    cases hafter with
    | own ho =>
      obtain ⟨E, hE, rfl, v, vs, σ₁, rfl, he, h⟩ := ho
      have hs : S.later σ₁ σ' := by
        rcases h with ⟨t, k, h, h', _, _, ho | ⟨answer, x, ho, hx⟩⟩ | ⟨w, e, _, _, hg⟩
        · exact (fit.later _ _).2 (hh.value ho)
        · exact (fit.later _ _).2 (hh.choice ho hx)
        · exact S.grows hg
      have hsp : Spares σ₁ σ' := by
        rcases h with ⟨t, k, h, h', _, _, ho | ⟨answer, x, ho, hx⟩⟩ | ⟨w, e, _, _, hg⟩
        · exact (hh.spares.value ho).2
        · exact (hh.spares.choice ho hx).2
        · exact .of_grows hg
      refine ⟨fun _ => S.trans (grows he) hs, fun _ => next E vs σ₁ v σ' b hE he (grows he) hs (fun r hr _ => hsp.2 r hr) ?_⟩
      rcases h with ⟨t, k, h, h', ht, hd, _⟩ | ⟨w, e, hm, _⟩
      · exact .inr (.inl ⟨t, ht, hd⟩)
      · exact .inr (.inr ⟨w, hm⟩)
    | call hi hE he hb hn hs hm hv =>
      cases hi
      exact ⟨fun _ => S.refl _, fun _ => next _ _ _ _ _ _ hE he (grows he) (S.trans (begins hb) hs) (fun r hr hcl => ((spares hb).2 r hr).trans (hm r hcl)) (.inl ⟨_, _, _, hb, hs, hv⟩)⟩
    | part hi hE he hb hqu hv =>
      cases hi
      exfalso
      -- only the one that is named is a part of its caller
      have hid := (fit.quick _).1 hqu
      obtain ⟨t, ws, ht, _, ⟨hd, _⟩ | ⟨_, k, h, h', c, as, σ₃, ho, hd, _⟩⟩ := hb
      · have he' := hc.ids _ _ hd
        rw [hid] at he'
        refine hq ?_
        have := resolve_named ht (fun op table n r n' h₁ h₂ => (hc.rules op table n r n' (hE ▸ h₁) h₂).1) (by rw [← he']; decide)
        rw [this, ← he']
      · have he' := hc.ids _ _ hd
        have := (hh.spares.call ho).2.1
        rw [← he', hid] at this; exact absurd this (by decide)
    | wait hi _ => rcases hi with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

omit ha hh in
/-- A call of the algorithm that is a part of its caller, where only what is returned is looked at. -/
theorem FineFor.calls_part {d : Nat} {args : List Exp} (hf : Machine.fetch P a pc = some ⟨p, .call d (.alg n%"MakeBasicObject") args⟩) (hq : ∃ q, P.def? n%"MakeBasicObject" = some (.proc q))
    (next : ∀ E vs σ₁ q L₁ σ₂ v σ' b', E.prog = P → evalArgs E L args σ = .ok vs σ₁ → CanBegin P H E σ₁ (.alg n%"MakeBasicObject") vs q L₁ σ₂ → Gives P S n%"MakeBasicObject" L₁ σ₂ v σ' → FineFor P H S a False L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H S a False L₀ σ₀ n b pc L σ := by
  obtain ⟨q₀, hq₀⟩ := hq
  refine FineFor.less (fun h₀ hl p' i' hf' => ?_)
  rw [hf] at hf'; cases hf'
  refine ⟨⟨False.elim, nofun, nofun⟩, ?_⟩
  intro b' pc' L' σ' hafter
  cases hafter with
  | own ho =>
    obtain ⟨E, hE, rfl, v, vs, σ₁, rfl, he, h⟩ := ho
    rcases h with ⟨t, k, h, h', ht, hd, _⟩ | ⟨w, e, hm, _⟩
    · cases ht; rw [hq₀] at hd; cases hd
    · cases hm
  | call hi hE he hb hn hs hm hv =>
    cases hi
    have hid := hc.ids _ _ hq₀
    obtain ⟨rfl, _⟩ := canBegin_alg hq₀ hb
    exact absurd ((fit.quick _).2 hid) hn
  | part hi hE he hb hqu hv =>
    cases hi
    refine ⟨False.elim, fun _ => next _ _ _ _ _ _ _ _ _ hE he hb ?_⟩
    rw [(fit.quick _).1 hqu] at hv; exact hv
  | wait hi _ => rcases hi with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

theorem FineFor.calls_alone {d : Nat} {f : Callee} {args : List Exp} (hf : Machine.fetch P a pc = some ⟨p, .call d f args⟩) (hq : f ≠ .alg n%"MakeBasicObject")
    (pre : full → ∀ E vs σ₁ q L₁ σ₂, E.prog = P → evalArgs E L args σ = .ok vs σ₁ → CanBegin P H E σ₁ f vs q L₁ σ₂ → S.pre q.id L₁ σ₂)
    (next : ∀ E vs σ₁ v σ' b', E.prog = P → evalArgs E L args σ = .ok vs σ₁ → S.later b σ₁ → S.later σ₁ σ' → (∀ r, There σ₁ r → claimOf a (pc + 1) (setLocal L d .absent) = some r → Holds r σ₁ σ') → Comes P H S E f vs σ₁ v σ' →
      FineFor P H S a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H S a full L₀ σ₀ n b pc L σ := .less (.calls_step ha hh hc fit hf hq pre next)

theorem FineFor.calls {d : Nat} {f : Callee} {args : List Exp} (hf : Machine.fetch P a pc = some ⟨p, .call d f args⟩) (hq : f ≠ .alg n%"MakeBasicObject")
    (pre : full → ∀ E vs σ₁ q L₁ σ₂, E.prog = P → evalArgs E L args σ = .ok vs σ₁ → CanBegin P H E σ₁ f vs q L₁ σ₂ → S.pre q.id L₁ σ₂)
    (next : ∀ E vs σ₁ v σ' b', E.prog = P → evalArgs E L args σ = .ok vs σ₁ → S.later b σ₁ → S.later σ₁ σ' → Comes P H S E f vs σ₁ v σ' → FineFor P H S a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H S a full L₀ σ₀ n b pc L σ :=
  FineFor.calls_alone ha hh hc fit hf hq pre fun E vs σ₁ v σ' b' hE he h₁ h₂ _ h => next E vs σ₁ v σ' b' hE he h₁ h₂ h

end

end EcmaEngine.Invariants
