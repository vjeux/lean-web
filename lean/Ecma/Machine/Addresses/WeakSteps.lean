import Ecma.Machine.Addresses.WeakLines

/-!
# What one instruction does before a collection

`Goes` says that a step comes to a configuration that keeps to `Before`. `ordinary_goes` shows it of the instructions that do not name what is held weakly, and the others follow one by one.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Notation Reach

variable {M : Model} {H : HostOps M} [Holds H.State] {P : Program} {S : Value M → Prop} {out T : Ref → Prop} {hM : CellLaws M} {hA : AnswersAdd M}

/-- What a program asks of this view. -/
theorem Weakly.suits (h : Weakly P) : Suits P (beforehand (refsOf S) out) where
  nodes hq hn pc i r := drops_nothing (h.nodes hq hn pc).1 (h.nodes hq hn pc).2 i r
  intrinsics := h.intrinsics

/-- The host's answers go no further in this view either. -/
theorem before_busy {a : AlgId} {pc : Nat} (h : (beforehand (refsOf S) out).busy a pc = true) : a = collector ∧ (pc = 6 ∨ pc = 7) := by
  change (Nat.beq a collector && (Nat.beq pc 6 || Nat.beq pc 7)) = true at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] using h

theorem not_busy {a : AlgId} {pc : Nat} (h : isLooking a pc = false) : (beforehand (refsOf S) out).busy a pc = false := by
  rw [← Bool.not_eq_true]
  intro hb
  obtain ⟨rfl, rfl | rfl⟩ := before_busy hb <;> exact absurd h (by decide)

/-- Some configuration is as it has to be, with whatever can be got to. -/
def Comes (hM : CellLaws M) (hA : AnswersAdd M) (S : Value M → Prop) (out T : Ref → Prop) (c : Config M H) : Prop := ∃ T', (∀ r, T r → T' r) ∧ Before hM hA S out T' c

section
variable {c c' : Config M H} {alg : AlgId} {pc dst : Nat} {L : Locals M} {fs : List (Frame M.toSorts)} {p : StepPath} {i : Instr}

/-- The locals that count at an instruction can be got to, now. -/
abbrev Top (S : Value M → Prop) (out T : Ref → Prop) (a : AlgId) (pc : Nat) (L : Locals M) : Prop := ∀ i, ∀ r ∈ (local? L i).refs, (beforehand (refsOf S) out).drops a pc i r = false → T r

theorem Before.top (b : Before hM hA S out T c) (r : Runs1 P c alg pc L dst fs p i) : Top S out T alg pc L := fun i t ht hd => by
  have := b.fine.frames
  rw [r.frames, kept_alg] at this
  exact now_has.1 (this.1 i t ht hd)

theorem Before.under (b : Before hM hA S out T c) (r : Runs1 P c alg pc L dst fs p i) : (now hM hA S out T c.store).Kept c.store fs := by
  have := b.fine.frames
  rw [r.frames, kept_alg] at this
  exact this.2

theorem Before.fineAt (b : Before hM hA S out T c) (r : Runs1 P c alg pc L dst fs p i) :
    (now hM hA S out T c.store).Fine (H := H) ⟨.alg alg pc L dst :: fs, c.context, c.agent, c.store, c.host, c.steps + 1⟩ :=
  ⟨b.fine.good, r.frames ▸ b.fine.frames, b.fine.context, b.fine.agent, b.fine.whole, b.fine.host⟩

/-- What a step does of an instruction that goes no further than what can be got to. -/
theorem Before.goes (b : Before hM hA S out T c) (hP : Suits P (beforehand (refsOf S) out)) (r : Runs1 P c alg pc L dst fs p i) {x : Option H.Choice} (h : Step P H c x c')
    (he : (now hM hA S out T c.store).Ends c.store (exec alg pc L dst fs c.context c.agent (c.steps + 1) p H c.host (env P c fs) c.store i))
    (hn : ∀ pc' ∈ nexts i pc, (beforehand (refsOf S) out).busy alg pc' = false)
    (hw : ∀ d e₁ e₂ r v σ, i = .resume d e₁ e₂ → evalAll (env P c fs) L [e₁, e₂] c.store = .ok [.record r, v] σ → (now hM hA S out T c.store).Good σ ∧ (now hM hA S out T c.store).Has σ r) :
    Comes hM hA S out T c' := by
  have hs := seenByProgram_ends (k := c.steps + 1) hP he
  rw [← step_of_runs1 r] at hs
  have fine : (now hM hA S out T c.store).Fine c' := by
    rcases step_spec.1 h with ⟨e, _⟩ | ⟨k, y, e, _, hy⟩
    · rw [e] at hs; exact hs.1
    · rw [e] at hs; exact (hs y c' hy).1
  have same {alg' pc' L' dst' fs' p' i'} (r' : Runs1 P c alg' pc' L' dst' fs' p' i') : alg' = alg ∧ pc' = pc ∧ L' = L ∧ fs' = fs ∧ i' = i := by
    have hf := r'.frames.symm.trans r.frames
    cases hf
    have hl := r'.fetch.symm.trans r.fetch
    cases hl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have quiet := quiet_step h b.below (fun r' pc' hp => by obtain ⟨rfl, rfl, _, _, rfl⟩ := same r'; exact hn pc' hp) fun r' hv => by
    obtain ⟨_, _, rfl, rfl, hi⟩ := same r'
    have := hw _ _ _ _ _ _ hi.symm hv
    exact (now hM hA S out T c.store).waits this.1 this.2
  exact ⟨_, fun _ => .inl, b.next fine quiet⟩

/-- All of an activation counts at an ordinary instruction. -/
theorem Before.ready (b : Before hM hA S out T c) (r : Runs1 P c alg pc L dst fs p i) (h₁ : Top S out T alg (pc + 1) L) : (now hM hA S out T c.store).Ready alg pc L fs c.context c.agent c.host c.store :=
  ⟨b.fine.good, fun i t ht hd => now_has.2 (b.top r i t ht hd), fun i t ht hd => now_has.2 (h₁ i t ht hd), b.under r, b.fine.context, b.fine.agent, b.fine.whole, b.fine.host⟩

/-- Only the running activation is another one, with what can be got to now, and the host's state. -/
theorem Before.put (b : Before hM hA S out T c) (r : Runs1 P c alg pc L dst fs p i) {pc' : Nat} {L' : Locals M} {σ : M.Store} {s : H.State} (hs : Sound S out T σ) (h₁ : Top S out T alg pc' L')
    (hw : ∀ r, Has c.store r → Has σ r) (hk : ∀ t ∈ Holds.refs (M.fields σ c.agent), T t) (hh : ∀ t ∈ Holds.refs s, T t) (ho : OwnList T out σ (.alg alg pc' L' dst :: fs)) :
    Comes hM hA S out T { tick c with frames := .alg alg pc' L' dst :: fs, store := σ, host := s } := by
  have under : (beforehand (refsOf S) out).NoneBusy fs := by have := b.below; rw [r.frames] at this; exact this
  refine ⟨T, fun _ h => h, hs, ⟨hs.good, kept_alg.2 ⟨fun i t ht hd => now_has.2 (h₁ i t ht hd), fun t ht => now_has.2 (now_has.1 (b.under r t ht))⟩, fun t ht => now_has.2 (now_has.1 (b.fine.context t ht)),
    now_has.2 (now_has.1 b.fine.agent), ⟨hw _ b.fine.whole.1, fun t ht => now_has.2 (hk t ht)⟩, fun t ht => now_has.2 (hh t ht)⟩, under, ho⟩

theorem Before.agentFields (b : Before hM hA S out T c) : ∀ t ∈ Holds.refs (M.fields c.store c.agent), T t := fun t ht => now_has.1 (b.fine.whole.2 t ht)

/-- The same, when nobody is busy. -/
theorem Before.same (b : Before hM hA S out T c) (r : Runs1 P c alg pc L dst fs p i) {pc' : Nat} {L' : Locals M} {σ : M.Store} (hs : Sound S out T σ) (h₁ : Top S out T alg pc' L')
    (hw : ∀ r, Has c.store r → Has σ r) (hk : ∀ r, T r → M.fields σ r = M.fields c.store r) (hp : (beforehand (refsOf S) out).busy alg pc' = false) :
    Comes hM hA S out T { tick c with frames := .alg alg pc' L' dst :: fs, store := σ } :=
  b.put r (s := c.host) hs h₁ hw (by rw [hk _ (now_has.1 b.fine.agent)]; exact b.agentFields) (fun t ht => now_has.1 (b.fine.host t ht)) (own_quiet (busy_cons hp (by have := b.below; rw [r.frames] at this; exact this)))

/-- Some values that an evaluation gives can be got to, and so can what is in a local that it is put into. -/
theorem top_set {a : AlgId} {pc' d : Nat} {v : Value M} (h : ∀ i, i ≠ d → ∀ r ∈ (local? L i).refs, (beforehand (refsOf S) out).drops a pc' i r = false → T r) (hv : ∀ r ∈ v.refs, T r) :
    Top S out T a pc' (setLocal L d v) := fun i r hr hd => (mem_setLocal hr).elim (hv r) fun hr => h i hr.1 r hr.2 hd

/-- spec 013 FR5: an ordinary instruction. -/
theorem ordinary_goes (b : Before hM hA S out T c) (hP : Weakly P) (hH : HostKeeps H) (r : Runs1 P c alg pc L dst fs p i) (hi : isOrdinary alg pc i = true) {x : Option H.Choice} (h : Step P H c x c') :
    Comes hM hA S out T c' := by
  unfold isOrdinary at hi
  rw [Bool.and_eq_true] at hi
  have clear {pc' : Nat} (hp : pc' ∈ pc :: nexts i pc) := allClear_spec hi.2 hp
  have all (j : Nat) : ∀ t ∈ (local? L j).refs, T t := fun t ht => b.top r j t ht (drops_nothing (clear (.head _)).1 (clear (.head _)).2 j t)
  have here : (now hM hA S out T c.store).Here c.store L := fun t ht => by
    obtain ⟨j, hj⟩ := mem_locals.1 (mem_refs_vals.1 ht)
    exact now_has.2 (all j t hj)
  have ready := b.ready r fun j t ht _ => all j t ht
  have under : (beforehand (refsOf S) out).NoneBusy fs := by have := b.below; rw [r.frames] at this; exact this
  refine b.goes hP.suits r h (plain_ends hP.suits hH ready here i hi.1 fun d e₁ e₂ e₃ he => ⟨under, ?_⟩) (fun pc' hp => not_busy (clear (.tail _ hp)).1) fun d e₁ e₂ c₀ v σ he hv => ?_
  · subst he; exact not_busy (clear (.tail _ (.head _))).1
  · subst he
    have hp : e₁.isPlain weakly = true ∧ e₂.isPlain weakly = true := by have := hi.1; unfold Instr.isPlain at this; rwa [Bool.and_eq_true] at this
    have g := evalAll_gives (G := now hM hA S out T c.store) (E := env P c fs) [e₁, e₂] (show allPlain weakly [e₁, e₂] = true by unfold allPlain allPlain allPlain; rw [hp.1, hp.2]; rfl) (ready.around hP.suits) here b.fine.good
    rw [hv] at g
    have h3 := g.2.2
    rw [in_cons, in_record] at h3
    exact ⟨g.1, h3.1⟩

/-! ## What a search has left -/

/-- The same locals, but for one that has nothing. -/
theorem sameBut_cleared (L : Locals M) (x : Nat) : SameBut x L (setLocal L x .absent) :=
  ⟨(size_setLocal L x .absent).symm, fun _ hi => (local?_apart .absent fun e => hi e.symm).symm⟩

theorem cleared_here {x : Nat} (h : ∀ j, j ≠ x → ∀ t ∈ (local? L j).refs, T t) {σ : M.Store} : ∀ t ∈ Holds.refs (setLocal L x (.absent : Value M)).toList, (now hM hA S out T σ).Has σ t := fun t ht => by
  obtain ⟨j, hj⟩ := mem_locals.1 (mem_refs_vals.1 ht)
  exact (mem_setLocal hj).elim (fun h => by cases h) fun hj => now_has.2 (h j hj.1 t hj.2)

theorem left_collector (pc : Nat) : left collector pc = none := by
  unfold left
  split <;> first | rfl | contradiction

theorem Fine.goes {G : Reach M} {c : Config M H} (f : G.Fine c) {τ : M.Store} (hg : G.Goes c.store τ) : G.Fine { c with store := τ } :=
  ⟨hg.1, hg.2.kept f.frames, hg.2.all f.context, hg.2.has f.agent, hg.2.whole f.agent f.whole, hg.2.in f.host⟩

/-- An instruction that puts a value into a local, and may return it. What it does is the same whatever that local had, when the value is put into it. -/
theorem put_ends {G : Reach M} {σ : M.Store} {cx : List Ref} {ag : Ref} {s : H.State} {k d : Nat} {y : Res M (Value M)} (hg : G.Gives σ y) (r : G.Fine (H := H) ⟨.alg alg pc L dst :: fs, cx, ag, σ, s, k⟩)
    (h₁ : ∀ v τ, G.Later σ τ → G.In τ v → G.TopIn τ alg (pc + 1) (setLocal L d v)) :
    G.Ends σ (putIn (H := H) alg pc L dst fs cx ag s k p d y) ∧ G.Ends σ (unwrapped (H := H) alg pc L dst fs cx ag s k p d y) := by
  cases y with
  | fail => exact ⟨⟨Fine.goes r hg, hg.2⟩, ⟨Fine.goes r hg, hg.2⟩⟩
  | ok v τ =>
    obtain ⟨hτ, hl, hv⟩ := hg
    have r := Fine.goes r ⟨hτ, hl⟩
    have below := (kept_alg.1 r.frames).2
    have put {v : Value M} (hv : G.In τ v) : G.Ends τ (goOnWith (H := H) alg pc L dst fs cx ag s k d v τ) :=
      ⟨⟨r.good, kept_alg.2 ⟨h₁ _ τ hl hv, below⟩, r.context, r.agent, r.whole, r.host⟩, .refl τ⟩
    refine ⟨(put hv).before hl, Ends.before ?_ hl⟩
    unfold unwrapped
    split
    · next heq =>
      cases heq
      split
      · rw [in_completion] at hv; exact put hv.1
      · exact returnValue_ends r.good below r.context r.agent r.whole r.host hv
    · next heq => cases heq; exact ⟨r, .refl τ⟩
    · next heq => cases heq

/-- spec 013 FR5: something else happens while a search has left something, which no step reads. -/
theorem leaves_goes (b : Before hM hA S out T c) (hP : Weakly P) (hH : HostKeeps H) (r : Runs1 P c alg pc L dst fs p i) {y : Nat} {isSet : Bool}
    (hl : isLooking alg pc = false ∧ ∀ pc' ∈ nexts i pc, isLooking alg pc' = false) (h₀ : left alg pc = some (y, isSet)) (hp : i.isPlain weakly = true)
    (hk : (∃ e, i = .ret e ∧ e.reads y = false ∧ left alg (pc + 1) = some (y, isSet)) ∨
      (∃ d e, (i = .eval d e ∨ i = .returnIfAbrupt d e) ∧ e.reads y = false ∧ (left alg (pc + 1) = some (y, isSet) ∨ left alg (pc + 1) = none ∧ d = y)) ∨
      (∃ d f es, i = .call d f es ∧ Exp.anyReads y es = false ∧ left alg (pc + 1) = some (y, isSet)))
    {x : Option H.Choice} (h : Step P H c x c') : Comes hM hA S out T c' := by
  have drops (j : Nat) (t : Ref) (hj : j ≠ y) : (beforehand (refsOf S) out).drops alg pc j t = false := by
    show (isLooking alg pc && _ || match left alg pc with | some (x, isSet) => Nat.beq j x && _ | none => false) = false
    rw [hl.1, h₀]; simp only [Bool.false_and, Bool.false_or]; rw [beq_false hj]; rfl
  have others : ∀ j, j ≠ y → ∀ t ∈ (local? L j).refs, T t := fun j hj t ht => b.top r j t ht (drops j t hj)
  have clear : (now hM hA S out T c.store).Here c.store (setLocal L y .absent) := cleared_here others
  have around : (now hM hA S out T c.store).Around c.store (env P c fs) := ⟨fun _ hv => nodeOfFrames_in hP.suits.nodes (b.under r) hv, b.fine.context, b.fine.agent, b.fine.whole⟩
  have evals {e : Exp} (he : e.reads y = false) (hp : e.isPlain weakly = true) : (now hM hA S out T c.store).Gives c.store (eval (env P c fs) L e c.store) := by
    rw [eval_same (sameBut_cleared L y) e c.store he]; exact eval_gives e hp around clear b.fine.good
  -- while the local still has it, it counts as little as before
  have stays (h₁ : left alg (pc + 1) = some (y, isSet)) (hl₁ : isLooking alg (pc + 1) = false) : Top S out T alg (pc + 1) L := fun j t ht hd => by
    refine b.top r j t ht ?_
    change (isLooking alg (pc + 1) && _ || match left alg (pc + 1) with | some (x, isSet) => Nat.beq j x && _ | none => false) = false at hd
    show (isLooking alg pc && _ || match left alg pc with | some (x, isSet) => Nat.beq j x && _ | none => false) = false
    rw [hl₁, h₁] at hd; rw [hl.1, h₀]; exact hd
  have busy₁ (hl₁ : isLooking alg (pc + 1) = false) := not_busy (S := S) (out := out) (M := M) hl₁
  rcases hk with ⟨e, rfl, hr, h₁⟩ | ⟨d, e, hi, hr, h₁⟩ | ⟨d, f, es, rfl, hr, h₁⟩
  · have hp' : e.isPlain weakly = true := hp
    have looks : isLooking alg (pc + 1) = false := by
      cases hh : isLooking alg (pc + 1) with
      | false => rfl
      | true =>
        unfold isLooking at hh
        rw [Bool.and_eq_true] at hh
        rw [Nat.eq_of_beq_eq_true hh.1, left_collector] at h₀
        cases h₀
    exact b.goes hP.suits r h (returned_ends (b.ready r (stays h₁ looks)) (evals hr hp')) nofun (fun _ _ _ _ _ _ e => by cases e)
  · have hp' : e.isPlain weakly = true := by rcases hi with rfl | rfl <;> exact hp
    have looks : isLooking alg (pc + 1) = false := by rcases hi with rfl | rfl <;> exact hl.2 _ (.head _)
    have g := evals hr hp'
    have top₁ : Top S out T alg (pc + 1) (setLocal L d (.absent : Value M)) := by
      rcases h₁ with h₁ | ⟨_, rfl⟩
      · exact top_set (fun j _ t ht hd => stays h₁ looks j t ht hd) nofun
      · exact top_set (fun j hj t ht _ => others j hj t ht) nofun
    -- the value is put over what was there
    have over (v : Value M) (τ : M.Store) (hlater : (now hM hA S out T c.store).Later c.store τ) (hv : (now hM hA S out T c.store).In τ v) :
        (now hM hA S out T c.store).TopIn τ alg (pc + 1) (setLocal L d v) := fun j t ht hd => by
      rcases mem_setLocal ht with ht | ⟨hj, ht⟩
      · exact hv t ht
      · refine hlater.has (now_has.2 (top₁ j t ?_ hd))
        rw [local?_apart _ fun e => hj e.symm]; exact ht
    have quiet (pc' : Nat) (hm : pc' ∈ nexts i pc) : (beforehand (refsOf S) out).busy alg pc' = false := by
      rcases hi with rfl | rfl <;> (rw [List.mem_singleton.1 hm]; exact busy₁ looks)
    have now_ := b.fineAt r
    exact b.goes hP.suits r h (by rcases hi with rfl | rfl <;> first | exact (put_ends g now_ over).1 | exact (put_ends g now_ over).2) quiet (fun _ _ _ _ _ _ e => by rcases hi with rfl | rfl <;> cases e)
  · have hp' := both (show (callsWell weakly f && allPlain weakly es) = true from hp)
    have looks := hl.2 _ (.head _)
    have g : (now hM hA S out T c.store).Gives c.store (evalArgs (env P c fs) L es c.store) := by
      rw [evalArgs_same (sameBut_cleared L y) es c.store hr]; exact evalArgs_gives es hp'.2 around clear b.fine.good
    exact b.goes hP.suits r h (callWith_ends (b.ready r (stays h₁ looks)) hP.suits hH hp'.1 g) (fun pc' hp => by rw [List.mem_singleton.1 hp]; exact busy₁ looks) (fun _ _ _ _ _ _ e => by cases e)

/-! ## What reads or changes a weak field -/

/-- A step is known when its instruction goes no further than what can be got to, or when the next configuration is. -/
theorem Before.either (b : Before hM hA S out T c) (hP : Suits P (beforehand (refsOf S) out)) (r : Runs1 P c alg pc L dst fs p i) {x : Option H.Choice} (h : Step P H c x c')
    (he : (now hM hA S out T c.store).Ends c.store (exec alg pc L dst fs c.context c.agent (c.steps + 1) p H c.host (env P c fs) c.store i) ∨
      (∃ c₁, exec alg pc L dst fs c.context c.agent (c.steps + 1) p H c.host (env P c fs) c.store i = .next c₁ ∧ Comes hM hA S out T c₁) ∨
      ∃ c₀ f, exec alg pc L dst fs c.context c.agent (c.steps + 1) p H c.host (env P c fs) c.store i = .needs c₀ f ∧ ∀ y c₁, f y = some c₁ → Comes hM hA S out T c₁)
    (hn : ∀ pc' ∈ nexts i pc, (beforehand (refsOf S) out).busy alg pc' = false) (hw : ∀ d e₁ e₂, i ≠ .resume d e₁ e₂) : Comes hM hA S out T c' := by
  rcases he with he | ⟨c₁, he, hc⟩ | ⟨c₀, f, he, hc⟩
  · exact b.goes hP r h he hn fun d e₁ e₂ _ _ _ e => absurd e (hw d e₁ e₂)
  · have hs := step_of_runs1 (H := H) r
    rw [he] at hs
    rcases step_spec.1 h with ⟨e, _⟩ | ⟨k, y, e, _, _⟩
    · rw [e] at hs; cases hs; exact hc
    · rw [e] at hs; cases hs
  · have hs := step_of_runs1 (H := H) r
    rw [he] at hs
    rcases step_spec.1 h with ⟨e, _⟩ | ⟨k, y, e, _, hy⟩
    · rw [e] at hs; cases hs
    · rw [e] at hs; cases hs; exact hc y c' hy

/-- A field of what is in a local, when what stands in it can be got to. -/
theorem weakField_gives {G : Reach M} {σ : M.Store} {E : Env M} (hσ : G.Good σ) {j : Nat} {f : Name} (hl : G.In σ (local? L j)) (hf : ∀ r ∈ (local? L j).refs, G.In σ (M.field σ r f)) :
    G.Gives σ (eval E L (.field (.var j) f) σ) := by
  rw [eval, eval]
  unfold readLocal
  split
  · exact ⟨hσ, .refl σ⟩
  · generalize local? L j = v at hl hf
    have field (r : Ref) (hr : r ∈ v.refs) : G.Gives σ (Prim.fieldOf σ r f) := by
      unfold Prim.fieldOf; split
      · exact ⟨hσ, .refl σ⟩
      · exact ⟨hσ, .refl σ, hf r hr⟩
    cases v with
    | record r => exact field r (.head _)
    | sym r => exact field r (.head _)
    | obj r =>
      unfold getField
      simp only
      have : G.In σ (internalMethodOf E σ r f) := by
        unfold internalMethodOf; split
        · grind
        · exact hf r (.head _)
      split
      · exact ⟨hσ, .refl σ⟩
      · exact ⟨hσ, .refl σ, this⟩
    | completion t v w => rw [in_completion] at hl; exact completionField_gives hσ hl.1 hl.2
    | _ => exact ⟨hσ, .refl σ⟩

/-- spec 013 FR5 (§9.9.2): when WeakRefDeref reads a target, it is none of those that the execution is oblivious to. -/
theorem target_goes (b : Before hM hA S out T c) (hP : Weakly P) (r : Runs1 P c n%"WeakRefDeref" 1 L dst fs p (.eval 1 (.field (.var 0) n%"WeakRefTarget")))
    (hb : ∀ o ∈ (local? L 0).refs, ¬S (M.field c.store o n%"WeakRefTarget")) {x : Option H.Choice} (h : Step P H c x c') : Comes hM hA S out T c' := by
  have clear (pc : Nat) : isLooking n%"WeakRefDeref" pc = false ∧ left n%"WeakRefDeref" pc = none := ⟨rfl, by unfold left; split <;> first | rfl | contradiction⟩
  have all (j : Nat) : ∀ t ∈ (local? L j).refs, T t := fun t ht => b.top r j t ht (drops_nothing (clear 1).1 (clear 1).2 j t)
  refine b.goes hP.suits r h (putIn_ends (b.ready r fun j t ht _ => all j t ht) (weakField_gives b.fine.good (fun t ht => now_has.2 (all 0 t ht)) fun o ho t ht => now_has.2 ?_))
    (fun pc' _ => not_busy (clear pc').1) (fun _ _ _ _ _ _ e => by cases e)
  have hm : (n%"WeakRefTarget", M.field c.store o n%"WeakRefTarget") ∈ M.fields c.store o := mem_fields_of_field rfl fun e => by rw [e] at ht; cases ht
  rcases b.sound.aside o _ (all 0 o ho) hm rfl with h' | h' | ⟨_, h' | h'⟩ | ⟨h', _⟩ | ⟨h', _⟩
  · exact h' t ht
  · cases h'
  · exact absurd h' (hb o ho)
  · rw [show M.field c.store o n%"WeakRefTarget" = Garbage.empty from h'] at ht; cases ht
  · cases h'
  · cases h'

/-- A store stays as it has to be when a List gets elements that can be got to. -/
theorem Sound.written {σ τ : M.Store} (h : Sound S out T σ) {l : Ref} {f : Cell M → Cell M} (hc : Changes σ τ l f) (hf : ∀ c, f c = { c with elems := (f c).elems })
    (hv : ∀ c, ∀ v ∈ (f c).elems, v ∈ c.elems ∨ ∀ t ∈ v.refs, T t) : Sound S out T τ := by
  have new {r : Ref} {v : Value M} (hm : v ∈ M.elems τ r) : v ∈ M.elems σ r ∨ ∀ t ∈ v.refs, T t := by
    rw [elems_at, hc.cells r] at hm
    rw [elems_at]
    split at hm
    · cases hx : cellAt σ r with
      | none => rw [hx] at hm; cases hm
      | some c => rw [hx] at hm; exact hv c v hm
    · exact .inl hm
  refine h.elems (.of_changes hc hf) (fun r hr v hm => (new hm).elim (fun hm t ht => ?_) id) (fun r l _ _ _ hw w hm => (new hm).elim (hw w) .inl) (fun r l _ _ _ hw w hm => (new hm).elim (hw w) .inl)
  obtain ⟨x, hx, ht⟩ := mem_cell_elems (V := beforehand (refsOf S) out) (σ := σ) (r := r) (t := t) (List.mem_flatMap.2 ⟨v, hm, ht⟩)
  exact h.shut hr hx t ht

/-- `evalArgs` of the two that `append` has: what is in a local, and the List of what is in another one. -/
theorem appendArgs {E : Env M} {v m : Nat} {isSet : Bool} {σ : M.Store} : (∃ why, evalArgs E L [.var v, .field (.var m) (dataOf isSet)] σ = .fail why σ) ∨
    ∃ w, evalArgs E L [.var v, .field (.var m) (dataOf isSet)] σ = .ok [local? L v, w] σ ∧ eval E L (.field (.var m) (dataOf isSet)) σ = .ok w σ := by
  have hs : Stays σ (eval E L (.field (.var m) (dataOf isSet)) σ) := by rw [eval, eval]; exact getField_stays (readLocal_stays _)
  rw [evalArgs, evalArgs]
  · cases he : eval E L (.field (.var m) (dataOf isSet)) σ with
    | fail why τ => rw [he] at hs; obtain rfl : τ = σ := hs; exact .inl ⟨why, rfl⟩
    | ok w τ => rw [he] at hs; obtain rfl : τ = σ := hs; exact .inr ⟨w, by simp only [andThen, evalArgs, prependTo], rfl⟩
  · exact fun _ e => by cases e

/-- spec 013 FR5: what comes into the List of a WeakMap or a WeakSet can be got to. -/
theorem append_goes (b : Before hM hA S out T c) (hP : Weakly P) {isSet : Bool} {v m : Nat} (r : Runs1 P c alg pc L dst fs p (.act .append [.var v, .field (.var m) (dataOf isSet)]))
    (hl : isLooking alg pc = false ∧ isLooking alg (pc + 1) = false) (h₁ : left alg pc = left alg (pc + 1)) (hv : ∀ b, left alg pc ≠ some (v, b))
    {x : Option H.Choice} (h : Step P H c x c') : Comes hM hA S out T c' := by
  have top₁ : Top S out T alg (pc + 1) L := fun j t ht hd => b.top r j t ht (by
    change (isLooking alg (pc + 1) && _ || match left alg (pc + 1) with | some (x, isSet) => Nat.beq j x && _ | none => false) = false at hd
    show (isLooking alg pc && _ || match left alg pc with | some (x, isSet) => Nat.beq j x && _ | none => false) = false
    rw [hl.2, ← h₁] at hd; rw [hl.1]; exact hd)
  have value : ∀ t ∈ (local? L v).refs, T t := fun t ht => b.top r v t ht (by
    show (isLooking alg pc && _ || match left alg pc with | some (x, isSet) => Nat.beq v x && _ | none => false) = false
    rw [hl.1]
    cases hh : left alg pc with
    | none => rfl
    | some y =>
      obtain ⟨y, s⟩ := y
      have hne : v ≠ y := fun e => hv s (by rw [hh, e])
      simp only [Bool.false_and, Bool.false_or]; rw [beq_false hne]; rfl)
  have ready := b.ready r top₁
  refine b.either hP.suits r h ?_ (fun pc' hp => by rw [List.mem_singleton.1 hp]; exact not_busy hl.2) nofun
  simp only [exec]
  rcases appendArgs (E := env P c fs) (L := L) (σ := c.store) (v := v) (m := m) (isSet := isSet) with ⟨why, he⟩ | ⟨w, he, _⟩
  · rw [he]; exact .inl ready.stops
  · rw [he]
    show (now hM hA S out T c.store).Ends _ (acted alg pc L dst fs c.context c.agent c.host (c.steps + 1) p (Act.append (env P c fs) [local? L v, w] c.store c.context)) ∨
      (∃ c₁, acted alg pc L dst fs c.context c.agent c.host (c.steps + 1) p (Act.append (env P c fs) [local? L v, w] c.store c.context) = .next c₁ ∧ _) ∨ _
    cases w with
    | list l =>
      have change := hM.push c.store l (local? L v)
      have hs := b.sound.written change (fun _ => rfl) fun c w hw => (List.mem_append.1 hw).imp id fun hw => by rw [List.mem_singleton.1 hw]; exact value
      have same := ElemsOnly.of_changes change fun _ => rfl
      exact .inr (.inl ⟨_, rfl, b.same r hs top₁ (fun _ => same.has.2) (fun r _ => same.fields r) (not_busy hl.2)⟩)
    | _ => exact .inl ready.stops

/-- spec 013 FR5: a member that goes out of a WeakSet is replaced by ~empty~. -/
theorem replace_goes (b : Before hM hA S out T c) (hP : Weakly P) {isSet : Bool} {v m : Nat} {e : Name} (r : Runs1 P c alg pc L dst fs p (.act .replace [.var v, .field (.var m) (dataOf isSet), .lit (.enum e)]))
    (hl : isLooking alg pc = false ∧ isLooking alg (pc + 1) = false) (h₀ : left alg pc = none) {x : Option H.Choice} (h : Step P H c x c') : Comes hM hA S out T c' := by
  have all (j : Nat) : ∀ t ∈ (local? L j).refs, T t := fun t ht => b.top r j t ht (drops_nothing hl.1 h₀ j t)
  have top₁ : Top S out T alg (pc + 1) L := fun j t ht _ => all j t ht
  have ready := b.ready r top₁
  refine b.either hP.suits r h ?_ (fun pc' hp => by rw [List.mem_singleton.1 hp]; exact not_busy hl.2) nofun
  have args : (∃ why, evalArgs (env P c fs) L [.var v, .field (.var m) (dataOf isSet), .lit (.enum e)] c.store = .fail why c.store) ∨
      ∃ w, evalArgs (env P c fs) L [.var v, .field (.var m) (dataOf isSet), .lit (.enum e)] c.store = .ok [local? L v, w, .enum e] c.store := by
    have hs : Stays c.store (eval (env P c fs) L (.field (.var m) (dataOf isSet)) c.store) := by rw [eval, eval]; exact getField_stays (readLocal_stays _)
    have lit : eval (env P c fs) L (.lit (.enum e)) c.store = .ok (.enum e) c.store := by rw [eval]; rfl
    rw [evalArgs, evalArgs]
    · cases he : eval (env P c fs) L (.field (.var m) (dataOf isSet)) c.store with
      | fail why τ => rw [he] at hs; obtain rfl : τ = c.store := hs; exact .inl ⟨why, rfl⟩
      | ok w τ =>
        rw [he] at hs; obtain rfl : τ = c.store := hs
        refine .inr ⟨w, ?_⟩
        simp only [andThen]
        rw [evalArgs, lit]
        · simp only [andThen, evalArgs, prependTo]
        · exact fun _ e => by cases e
    · exact fun _ e => by cases e
  simp only [exec]
  rcases args with ⟨why, he⟩ | ⟨w, he⟩
  · rw [he]; exact .inl ready.stops
  · rw [he]
    show (now hM hA S out T c.store).Ends _ (acted alg pc L dst fs c.context c.agent c.host (c.steps + 1) p (Act.replace (env P c fs) [local? L v, w, .enum e] c.store c.context)) ∨
      (∃ c₁, acted alg pc L dst fs c.context c.agent c.host (c.steps + 1) p (Act.replace (env P c fs) [local? L v, w, .enum e] c.store c.context) = .next c₁ ∧ _) ∨ _
    cases w with
    | list l =>
      show _ ∨ (∃ c₁, acted alg pc L dst fs c.context c.agent c.host (c.steps + 1) p (match positionOf (local? L v) l 0 c.store with
        | (some i, σ) => .ok (M.setElem σ l i (.enum e)) c.context
        | (none, σ) => .ok σ c.context) = .next c₁ ∧ _) ∨ _
      unfold positionOf
      cases positionIn (isSame (local? L v)) 0 ((M.elems c.store l).drop 0) with
      | none => exact .inr (.inl ⟨_, rfl, b.same r b.sound top₁ (fun _ h => h) (fun _ _ => rfl) (not_busy hl.2)⟩)
      | some i =>
        have change := hM.setElem c.store l i (.enum e)
        have hs := b.sound.written change (fun _ => rfl) fun c w hw => (List.mem_or_eq_of_mem_set hw).imp id fun hw => by rw [hw]; exact nofun
        have same := ElemsOnly.of_changes change fun _ => rfl
        exact .inr (.inl ⟨_, rfl, b.same r hs top₁ (fun _ => same.has.2) (fun r _ => same.fields r) (not_busy hl.2)⟩)
    | _ => exact .inl ready.stops

/-! ## A search -/

/-- Two values of the language that are the same have the same addresses. -/
theorem compared_refs {v w : Value M} (h : compared .value v w = true) : v.refs = w.refs := by
  unfold compared at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  cases v <;> cases w <;> first
    | (cases h₁; done)
    | rfl
    | (simp only [isSame, isSameFlat, Nat.beq_eq] at h₂; rw [h₂])

/-- The List is in a field that holds something weakly, which is not the token of a cell nor the target of a WeakRef. -/
theorem dataOf_apart (isSet : Bool) : isAside (dataOf isSet) = true ∧ dataOf isSet ≠ n%"UnregisterToken" ∧ dataOf isSet ≠ n%"WeakRefTarget" ∧
    (dataOf isSet = n%"WeakMapData" → isSet = false) ∧ (dataOf isSet = n%"WeakSetData" → isSet = true) := by cases isSet <;> decide

/-- What an element of the List of a WeakMap or a WeakSet can be, when it can be got to what has the List. -/
theorem Sound.element {σ : M.Store} (h : Sound S out T σ) {isSet : Bool} {o l : Ref} (ho : T o) (hl : M.field σ o (dataOf isSet) = .list l) {w : Value M} (hw : w ∈ M.elems σ l) :
    (∀ t ∈ w.refs, T t) ∨ isSet = true ∧ S w ∨ isSet = false ∧ ∃ q, w = .record q ∧ ¬refsOf S q ∧ (S (M.field σ q n%"Key") ∨ M.field σ q n%"Key" = Garbage.empty) := by
  have here : T l → ∀ t ∈ w.refs, T t := fun hT t ht => by
    obtain ⟨x, hx, ht⟩ := mem_cell_elems (V := beforehand (refsOf S) out) (σ := σ) (r := l) (t := t) (List.mem_flatMap.2 ⟨w, hw, ht⟩)
    exact h.shut hT hx t ht
  have hm : (dataOf isSet, .list l) ∈ M.fields σ o := mem_fields_of_field hl nofun
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := dataOf_apart isSet
  rcases h.aside o _ ho hm h₀ with h' | h' | ⟨h', _⟩ | ⟨h', l', e, _, he⟩ | ⟨h', l', e, _, he⟩
  · exact .inl (here (h' l (.head _)))
  · exact absurd h' h₁
  · exact absurd h' h₂
  · cases e; exact (he w hw).imp id fun ⟨q, e, hq, _, hk⟩ => .inr ⟨h₃ h', q, e, hq, hk⟩
  · cases e; exact (he w hw).imp id fun hs => .inl ⟨h₄ h', hs⟩

open Classical in
/-- spec 013 FR5 (§24.3.3): what a search finds can be got to, for the program has its key. When it finds nothing, the last element is left. -/
theorem search_goes (b : Before hM hA S out T c) (hP : Weakly P) {isSet : Bool} {y k m q skip : Nat} (r : Runs1 P c alg pc L dst fs p (.first y q (.field (.var m) (dataOf isSet)) (isWanted isSet y k) skip))
    (hk : y ≠ k) (hr : y ≠ q) (hm : y ≠ m) (hl : isLooking alg pc = false ∧ isLooking alg (pc + 1) = false ∧ isLooking alg (pc + 1 + skip) = false)
    (h₀ : left alg pc = none ∨ left alg pc = some (y, isSet)) (h₂ : left alg (pc + 1 + skip) = some (y, isSet)) {x : Option H.Choice} (h : Step P H c x c') : Comes hM hA S out T c' := by
  have others (j : Nat) (hj : j ≠ y) : ∀ t ∈ (local? L j).refs, T t := fun t ht => b.top r j t ht (by
    show (isLooking alg pc && _ || match left alg pc with | some (x, isSet) => Nat.beq j x && _ | none => false) = false
    rw [hl.1]
    rcases h₀ with h₀ | h₀ <;> rw [h₀]
    · rfl
    · simp only [Bool.false_and, Bool.false_or]; rw [beq_false hj]; rfl)
  have lit {v : Value M} (hv : isSame v (.enum n%"empty") = false) : v ≠ Garbage.empty := fun e => by rw [e] at hv; cases hv
  refine b.either hP.suits r h ?_ (fun pc' hp => ?_) nofun
  · simp only [exec]
    cases hs : lookForFirst (env P c fs) L y q (.field (.var m) (dataOf isSet)) (isWanted isSet y k) c.store with
    | fail why τ =>
      have := lookForFirst_keeps (E := env P c fs) (L := L) (σ := c.store) (isSet := isSet) (m := m) (x := y) (r := q) (k := k)
      rw [hs] at this
      obtain rfl : τ = c.store := this
      exact .inl ⟨b.fineAt r, .refl _⟩
    | ok f τ =>
      obtain ⟨found, L'⟩ := f
      obtain ⟨rfl, same, rest, elem, key⟩ := search_spec hk hr hs
      have around (j : Nat) (hj : j ≠ y) : ∀ t ∈ (local? L' j).refs, T t := fun t ht => by
        by_cases hq : j = q
        · rw [hq, rest] at ht; cases ht
        · rw [same j hj hq] at ht; exact others j hj t ht
      refine .inr (.inl ?_)
      cases found with
      | true =>
        -- the key is one that the program has, so the element can be got to
        have here : ∀ t ∈ (local? L' y).refs, T t := by
          rcases elem with ⟨e, _⟩ | h' | ⟨o, ho, l, hf, hw⟩
          · cases e
          · rw [h']; exact nofun
          · rcases b.sound.element (others m (fun e => hm e.symm) o ho) hf hw with h' | ⟨rfl, hsw⟩ | ⟨rfl, e', e, hq, hkey⟩
            · exact h'
            · obtain ⟨v, hv, _, hc⟩ := key rfl
              unfold keyOf at hv
              rw [eval] at hv
              have := (readLocal_ok hv).1
              subst this
              rw [compared_refs hc]; exact others k (fun e => hk e.symm)
            · obtain ⟨v, hv, hn, hc⟩ := key rfl
              have hv : v = M.field c.store e' n%"Key" := by
                unfold keyOf at hv
                rw [eval, eval, e] at hv
                change Prim.fieldOf c.store e' n%"Key" = _ at hv
                unfold Prim.fieldOf at hv
                split at hv
                · cases hv
                · exact (Res.ok.inj hv).1.symm
              rcases hkey with hsk | hsk
              · obtain ⟨t, ht⟩ := Garbage.refs_of_isTarget (b.sound.targets _ hsk)
                have ht : t ∈ (M.field c.store e' n%"Key").refs := by rw [ht]; exact .head _
                exact absurd (others k (fun e => hk e.symm) t (by rw [← compared_refs hc, hv]; exact ht)) (b.sound.apart t ⟨_, hsk, ht⟩)
              · exact absurd (hv.trans hsk) (lit hn)
        exact ⟨_, rfl, b.same r b.sound (fun j t ht _ => by by_cases hj : j = y; (· subst hj; exact here t ht); exact around j hj t ht) (fun _ h => h) (fun _ _ => rfl) (not_busy hl.2.1)⟩
      | false =>
        -- an entry of a WeakMap is none of the values itself
        refine ⟨_, rfl, b.same r b.sound (fun j t ht hd => ?_) (fun _ h => h) (fun _ _ => rfl) (not_busy hl.2.2)⟩
        by_cases hj : j = y
        · subst hj
          change (isLooking alg (pc + 1 + skip) && _ || match left alg (pc + 1 + skip) with | some (x, isSet) => Nat.beq j x && (isSet || !decide (refsOf S t)) | none => false) = false at hd
          rw [hl.2.2, h₂] at hd
          simp only [Bool.false_and, Bool.false_or, Nat.beq_refl, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hd
          rcases elem with ⟨_, e⟩ | h' | ⟨o, ho, l, hf, hw⟩
          · rw [e] at ht
            refine b.top r j t ht ?_
            show (isLooking alg pc && _ || match left alg pc with | some (x, isSet) => Nat.beq j x && (isSet || !decide (refsOf S t)) | none => false) = false
            rw [hl.1]
            rcases h₀ with h₀ | h₀ <;> rw [h₀]
            · rfl
            · simp only [Bool.false_and, Bool.false_or, Nat.beq_refl, Bool.true_and, hd.1, decide_eq_true hd.2, Bool.not_true]
          · rw [h'] at ht; cases ht
          · rcases b.sound.element (others m (fun e => hm e.symm) o ho) hf hw with h' | ⟨e, _⟩ | ⟨_, e', e, hq, _⟩
            · exact h' t ht
            · rw [hd.1] at e; cases e
            · rw [e] at ht; rw [List.mem_singleton.1 ht] at hd; exact absurd hd.2 hq
        · exact around j hj t ht
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact not_busy hl.2.1
    · rw [List.mem_singleton.1 hp]; exact not_busy hl.2.2

end

end Ecma.Machine.Addresses
