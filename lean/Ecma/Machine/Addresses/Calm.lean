import Ecma.Machine.Addresses.Steps
import Ecma.Machine.Relation

/-!
# Nothing else goes on while a collection asks for its jobs

§9.9.3: an implementation "may perform the following steps atomically". Here these are steps of `#collectGarbage`, and the last of them ask the host for a job for each registry. `undisturbed_step` says
that until they are done only algorithms run that the program or the host starts for that (`Quiet`, `HostStays`). So no other collection runs then, and no context is suspended (`calm_of_undisturbed`).
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Reach

variable {M : Model} {H : HostOps M} {P : Program} {S : AlgId → Bool}

/-- Whether an activation is one of an algorithm that `S` names. -/
def isIn (S : AlgId → Bool) : Frame M.toSorts → Bool
  | .alg a _ _ _ => S a
  | .resumed _ _ => false

/-- Above a collection that asks for its jobs there are only activations of algorithms that `S` names. -/
def Undisturbed (S : AlgId → Bool) (fs : List (Frame M.toSorts)) : Prop := fs.Pairwise fun f g => isAsking g = true → isIn S f = true

/-- Where an algorithm that `S` names calls one that the host has, the host goes on as one that `S` names, if it goes on as an algorithm at all. -/
def HostStays (P : Program) (H : HostOps M) (S : AlgId → Bool) : Prop :=
  ∀ {a args k σ h b vs τ s}, S a = true → P.def? a = some .host → H.op a args k σ h = .call b vs τ s → S b = true

/-! ## Stacks -/

section
variable {fs gs : List (Frame M.toSorts)}

theorem undisturbed_of (h : NoneAsks fs) : Undisturbed S fs := List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun _ hg _ ha => absurd ((h _ hg).symm.trans ha) nofun) (List.pairwise_of_forall fun _ _ => trivial)

theorem undisturbed_top {a : AlgId} {pc pc' dst dst' : Nat} {L L' : Locals M} (h : Undisturbed S (.alg a pc L dst :: fs)) : Undisturbed S (.alg a pc' L' dst' :: fs) :=
  List.pairwise_cons.2 (List.pairwise_cons.1 h)

theorem undisturbed_deliver : ∀ {fs gs : List (Frame M.toSorts)} {d : Nat} {v : Value M}, Undisturbed S fs → deliver fs d v = some gs → Undisturbed S gs
  | [], _, _, _, _, h => by cases h
  | .alg .. :: _, _, _, _, hf, h => by unfold deliver at h; cases h; exact undisturbed_top hf
  | .resumed .. :: _, _, _, _, hf, h => by unfold deliver at h; exact undisturbed_deliver (List.pairwise_cons.1 hf).2 h

theorem undisturbed_thrower : ∀ {fs gs : List (Frame M.toSorts)} {d : Nat}, Undisturbed S fs → thrower P fs = some (gs, d) → Undisturbed S gs
  | [], _, _, _, h => by cases h
  | .resumed .. :: _, _, _, _, h => by cases h
  | .alg .. :: _, _, _, hf, h => by
    unfold thrower at h
    split at h
    · split at h
      · cases h; exact (List.pairwise_cons.1 hf).2
      · exact undisturbed_thrower (List.pairwise_cons.1 hf).2 h
      · cases h
    · cases h

theorem undisturbed_split : ∀ {fs above : List (Frame M.toSorts)} {q : List (Frame M.toSorts) × Ref × Nat × List (Frame M.toSorts)}, Undisturbed S fs → split fs above = some q → Undisturbed S q.2.2.2
  | [], _, _, _, h => by cases h
  | .resumed .. :: _, _, _, hf, h => by unfold Machine.split at h; cases h; exact (List.pairwise_cons.1 hf).2
  | .alg .. :: _, _, _, hf, h => by unfold Machine.split at h; exact undisturbed_split (List.pairwise_cons.1 hf).2 h

theorem noneAsks_deliver {V : View} {fs gs : List (Frame M.toSorts)} {d : Nat} {v : Value M} (hn : V.NoneBusy fs) (h : deliver fs d v = some gs) : V.NoneBusy gs := by
  induction fs generalizing d with
  | nil => cases h
  | cons f fs ih =>
    cases f with
    | alg a pc L d' =>
      unfold deliver at h; cases h
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hn (.alg a pc L d') (.head _)
      · exact hn g (.tail _ hg)
    | resumed c d' => unfold deliver at h; exact ih (fun g hg => hn g (.tail _ hg)) h

end

/-! ## A step -/

section
variable {alg : AlgId} {pc dst : Nat} {L : Locals M} {fs : List (Frame M.toSorts)} {p : Notation.StepPath} {i : Instr}

/-- Below the activation that runs, or in it, a collection asks for its jobs: then the instruction is one of its last, or one of an algorithm that `S` names. -/
theorem line_of_asking (hP : Keeps P) (hS : Quiet P S) (hu : Undisturbed S (.alg alg pc L dst :: fs)) (hf : fetch P alg pc = some ⟨p, i⟩) {g : Frame M.toSorts}
    (hg : g ∈ Frame.alg alg (pc + 1) L dst :: fs) (ha : isAsking g = true) : (alg = collector ∧ 5 ≤ pc ∧ isCollectorLine pc i = true) ∨ staysQuiet S i = true := by
  rcases List.mem_cons.1 hg with rfl | hg
  · change (Nat.beq alg collector && Nat.ble 6 (pc + 1)) = true at ha
    rw [Bool.and_eq_true] at ha
    have hc := Nat.eq_of_beq_eq_true ha.1
    have h6 : 5 ≤ pc := Nat.le_of_succ_le_succ (Nat.le_of_ble_eq_true ha.2)
    exact .inl ⟨hc, h6, hP.asks (hc ▸ hf)⟩
  · exact .inr (hS.lines ((List.pairwise_cons.1 hu).1 g hg ha) hf)

/-- What is called then. -/
theorem called_of_asking (hP : Keeps P) (hS : Quiet P S) (hu : Undisturbed S (.alg alg pc L dst :: fs)) {d : Nat} {f : Callee} {args : List Exp} (hf : fetch P alg pc = some ⟨p, .call d f args⟩)
    {g : Frame M.toSorts} (hg : g ∈ Frame.alg alg (pc + 1) L dst :: fs) (ha : isAsking g = true) : ∃ b, f = .alg b ∧ S b = true := by
  rcases line_of_asking hP hS hu hf hg ha with ⟨rfl, h6, h⟩ | h
  · unfold isCollectorLine at h
    split at h <;> first
      | exact absurd h6 (by decide)
      | (next he => cases he; exact ⟨_, rfl, hS.first hf rfl⟩)
      | (next he => cases he)
      | cases h
  · cases f with
    | alg b => exact ⟨b, rfl, h⟩
    | _ => cases h

/-- Nothing that asks is there when a context goes on. -/
theorem none_of_resume (hP : Keeps P) (hS : Quiet P S) (hu : Undisturbed S (.alg alg pc L dst :: fs)) {d : Nat} {a b : Exp} (hf : fetch P alg pc = some ⟨p, .resume d a b⟩) :
    NoneAsks (Frame.alg alg (pc + 1) L dst :: fs) := fun g hg => by
  rw [← Bool.not_eq_true]
  intro ha
  rcases line_of_asking hP hS hu hf hg ha with ⟨_, _, h⟩ | h
  · unfold isCollectorLine at h; split at h <;> first | contradiction | cases h
  · cases h

theorem isQuiet_of {i : Instr} (h : staysQuiet S i = true) : isQuiet i = true := by
  cases i <;> first | exact h | rfl | cases h

/-- spec 013 FR5: then nothing looks for garbage and no context is suspended while a collection asks for its jobs. -/
theorem calm_of_undisturbed (hS : Quiet P S) {c : Config M H} (hu : Undisturbed S c.frames) : IsCalm P c := fun hb g hg => by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  rw [← Bool.not_eq_true]
  intro ha
  unfold looksBelow at hb
  split at hb
  · next a pc L dst fs' he =>
    change fs = _ at he
    subst he
    split at hb
    · next l hl =>
      rw [isQuiet_of (hS.lines ((List.pairwise_cons.1 hu).1 g hg ha) hl)] at hb
      cases hb
    · cases hb
  · cases hb

/-- An instruction that reaches a limit has not changed the activations. -/
theorem exec_limit_frames {alg pc L dst} {fs : List (Frame M.toSorts)} {cx ag k p} {h : H.State} {E : Env M} {σ : M.Store} {i : Instr}
    {which : Name} {c₁ : Config M H} (hs : exec alg pc L dst fs cx ag k p H h E σ i = .stop (.limit which) c₁) : c₁.frames = .alg alg pc L dst :: fs := by
  have value : ∀ {fs' : List (Frame M.toSorts)} {d : Nat} {v σ}, returnValue d fs' cx ag h k v σ ≠ .stop (.limit which) c₁ := by
    intro fs' d v σ hr
    unfold returnValue at hr
    split at hr <;> cases hr
  have start : ∀ {q d} {s : H.State} {ps lenient args σ}, started alg pc L dst fs cx ag s k p q d (bindArgs lenient ps args σ) ≠ .stop (.limit which) c₁ := by
    intro q d s ps lenient args σ hr
    unfold started at hr
    split at hr
    · cases hr
    · next hb => obtain ⟨x, rfl⟩ := bindArgs_fail hb; cases hr
  have ask : ∀ {P : Program} {q d} {s : H.State} {ps lenient args σ}, asked alg pc L dst fs cx ag s k p P q d (bindArgs lenient ps args σ) ≠ .stop (.limit which) c₁ := by
    intro P q d s ps lenient args σ hr
    unfold asked at hr
    split at hr
    · split at hr <;> cases hr
    · next hb => obtain ⟨x, rfl⟩ := bindArgs_fail hb; cases hr
  cases i with
  | call d f args =>
    simp only [exec, callWith] at hs
    split at hs
    · split at hs
      · unfold refused at hs
        split at hs
        · cases hs
        · next why _ _ => cases why <;> cases hs; rfl
      · unfold enter at hs
        split at hs
        · split at hs
          · exact absurd hs ask
          · unfold answered at hs
            split at hs
            · cases hs
            · split at hs
              · exact absurd hs start
              · cases hs
              · cases hs
            · cases hs
            · cases hs; rfl
          · cases hs
        · next why _ => cases why <;> cases hs; rfl
    · next why _ _ => cases why <;> cases hs; rfl
  | _ =>
    simp only [exec, putIn, putInField, putInList, actOn, acted, returned, unwrapped, normalOnly, branchOn,
      nextOf, nextFound, firstFound, searched, assertThat, resumeWith, runContext, suspendWith] at hs
    repeat' (first | exact absurd hs value | (cases hs; done) | (cases hs; rfl) | split at hs)
    all_goals (next why _ _ => cases why <;> cases hs; rfl)

variable [Holds H.State] {G : Reach M}

/-- What waits in the context that goes on, and nothing of it asks. -/
theorem waits_of_resume (hV : G.V = afterwards) (hP : Keeps P) {c : Config M H} (hc : G.Fine c) (hr : Runs1 P c alg pc L dst fs p i) {d : Nat} {e₁ e₂ : Exp} (hi : i = .resume d e₁ e₂) {r : Ref} {v : Value M} {σ : M.Store}
    (he : evalAll (env P c fs) L [e₁, e₂] c.store = .ok [.record r, v] σ) : NoneAsks (M.suspended σ r) := by
  have hf := hc.frames
  rw [hr.frames, kept_alg] at hf
  have hne : ¬(alg = collector ∧ 7 ≤ pc) := fun h => by
    have := hP.asks (h.1 ▸ hr.fetch)
    rw [show (⟨p, i⟩ : Line).instr = .resume d e₁ e₂ from hi] at this
    unfold isCollectorLine at this
    split at this <;> first | (next he => cases he) | cases this
  have fine := hP.lines hr.fetch
  rw [show (⟨p, i⟩ : Line).instr = .resume d e₁ e₂ from hi] at fine
  have hp : e₁.isPlain afterwards.hides = true ∧ e₂.isPlain afterwards.hides = true := by simpa [Instr.isFine, Instr.isPlain, looksForGarbage] using fine
  have hE : G.Around c.store (env P c fs) := ⟨fun _ hv => nodeOfFrames_in (hV ▸ hP.suits).nodes hf.2 hv, hc.context, hc.agent, hc.whole⟩
  have hg := evalAll_gives (G := G) [e₁, e₂] (by rw [hV]; unfold allPlain allPlain allPlain; rw [hp.1, hp.2]; rfl) hE (hf.1.all fun i r => by rw [hV]; exact drops_none hne) hc.good
  rw [he] at hg
  have hv := hg.2.2
  rw [in_cons, in_record] at hv
  have := G.waits hg.1 hv.1
  rw [hV] at this; exact this

/-- spec 013 FR5: each step keeps it so. -/
theorem undisturbed_step (hV : G.V = afterwards) (hP : Keeps P) (hS : Quiet P S) (hH : HostStays P H S) {c c' : Config M H} (hc : G.Fine c) (hu : Undisturbed S c.frames) {x : Option H.Choice} (h : Step P H c x c') :
    Undisturbed S c'.frames := by
  have top {c : Config M H} {alg pc L dst fs p i} (hr : Runs1 P c alg pc L dst fs p i) (hu : Undisturbed S c.frames) : Undisturbed S (.alg alg pc L dst :: fs) := hr.frames ▸ hu
  have below {c : Config M H} {alg pc L dst fs p i} (hr : Runs1 P c alg pc L dst fs p i) (hu : Undisturbed S c.frames) : Undisturbed S fs := (List.pairwise_cons.1 (top hr hu)).2
  -- a call puts an activation on top
  have push {c : Config M H} {alg pc L dst fs p d f args} {q : Proc} {L' : Locals M} (hr : Runs1 P c alg pc L dst fs p (.call d f args)) (hu : Undisturbed S c.frames) (hq : ∀ b, f = .alg b → S b = true → S q.id = true) :
      Undisturbed S (.alg q.id 0 L' d :: .alg alg (pc + 1) L dst :: fs) :=
    List.pairwise_cons.2 ⟨fun g hg ha => have ⟨b, hb, hs⟩ := called_of_asking hP hS (top hr hu) hr.fetch hg ha; hq b hb hs, undisturbed_top (top hr hu)⟩
  have alg_of {E : Env M} {σ : M.Store} {b : AlgId} {vs : List (Value M)} {t : Target M} (ht : resolve E σ (.alg b) vs = .ok t) : t.alg = b := by cases ht; rfl
  cases h with
  | eval i | setFieldRecord i | setFieldObject i | setElem i | act i | known i | callTooMuch i | host i | hostChoice i | unwrap i | mustBeNormal i | jump i | loop i | branchYes i | branchNo i
  | nextElement i | noElement i | nextSuch i | noneSuch i | noneYet i | first i | notFirst i | search i | assert i => exact undisturbed_top (top i hu)
  | call i _ _ ht hp => exact push i hu fun b hb hs => by subst hb; exact hS.ids hs (alg_of ht ▸ hp)
  | hostCall i _ _ ht hp ho ha => exact push i hu fun b hb hs => by subst hb; rw [alg_of ht] at hp ho; exact hS.ids (hH hs hp ho) ha
  | ret i _ hr => exact undisturbed_deliver (below i hu) hr
  | propagate i _ _ hr => exact undisturbed_deliver (below i hu) hr
  | resume i he hs hv =>
    have hw := waits_of_resume hV hP hc i rfl he
    rw [hs] at hw
    have hn := none_of_resume hP hS (top i hu) i.fetch
    refine undisturbed_of fun f hf => ?_
    rcases List.mem_append.1 hf with hf | hf
    · exact noneAsks_deliver (fun g hg => hw g (.tail _ hg)) hv f hf
    · rcases List.mem_cons.1 hf with rfl | hf
      · rfl
      · exact hn f hf
  | resumeStart i he hs =>
    have hw := waits_of_resume hV hP hc i rfl he
    rw [hs] at hw
    have hn := none_of_resume hP hS (top i hu) i.fetch
    refine undisturbed_of fun f hf => ?_
    rcases List.mem_append.1 hf with hf | hf
    · exact hw f hf
    · rcases List.mem_cons.1 hf with rfl | hf
      · rfl
      · exact hn f hf
  | limit i hx he hr =>
    unfold limitError at he
    rw [exec_limit_frames hx] at he
    simp only at he
    split at he
    · next ht =>
      split at he
      · cases he; exact undisturbed_deliver (undisturbed_thrower (top i hu) ht) hr
      · cases he
    · cases he
  | suspend i _ _ hs hr => exact undisturbed_deliver (undisturbed_split (below i hu) hs) hr

end

end Ecma.Machine.Addresses
