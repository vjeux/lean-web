import Ecma.Machine.Addresses.WeakCollect
import Ecma.Machine.Liveness

/-!
# Executions that are oblivious to some values never get to them

`step_before` (spec 013 FR5, §9.9.2): each step of such an execution keeps to `Before`, or it asks the host for the job of a registry that is out of reach.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Notation Reach Ecma.Machine.Liveness

variable {M : Model} {H : HostOps M} [Holds H.State] {P : Program} {S : Value M → Prop} {out T : Ref → Prop} {hM : CellLaws M} {hA : AnswersAdd M} {c c' : Config M H}

/-- The lines of the algorithm that collects are the only ones at their places. -/
theorem collects_goes (b : Before hM hA S out T c) (hP : Weakly P) (hH : HostKeeps H) (hC : ChoosesBlindly H) {pc dst : Nat} {L : Locals M} {fs : List (Frame M.toSorts)} {p : StepPath} {i : Instr}
    (r : Runs1 P c collector pc L dst fs p i) (hp : 1 ≤ pc) (hi : isCollectorLine pc i = true) {x : Option H.Choice} (h : Step P H c x c') : Comes hM hA S out T c' ∨ ∃ t, Asks P c t ∧ out t := by
  unfold isCollectorLine at hi
  split at hi
  · exact absurd hp (by decide)
  · exact .inl (collects_start b hP h r (by decide) ⟨_, .inr ⟨rfl, rfl⟩⟩)
  · exact .inl (collects_start b hP h r (by decide) ⟨_, .inl rfl⟩)
  · exact .inl (collects_garbage b hP h r)
  · exact .inl (collects_list b h r)
  · rw [Nat.eq_of_beq_eq_true hi] at r; exact .inl (collects_choice b hP h hC r)
  · exact .inl (collects_taking b hP h r)
  · exact .inl (collects_elements b hP h r)
  · exact .inl (collects_next b hP h r)
  · exact .inl (collects_loop b hP h r)
  · exact .inl (collects_end b hP h r)
  · rw [Nat.eq_of_beq_eq_true hi] at r; exact collects_asks b hP h hH r
  · cases hi

omit [Holds H.State] in
/-- A step is one of an instruction. -/
theorem runs_of {x : Option H.Choice} (h : Step P H c x c') : ∃ a pc L dst fs p i, Runs1 P c a pc L dst fs p i := by
  cases h <;> exact ⟨_, _, _, _, _, _, _, by assumption⟩

/-- spec 013 FR5 (§9.9.2): a step of the machine, when WeakRefDeref is not about to read one of these values. -/
theorem machine_before (b : Before hM hA S out T c) (hP : Weakly P) (hH : HostKeeps H) (hC : ChoosesBlindly H) (hb : ¬HasBegun S c) {x : Option H.Choice} (h : Step P H c x c') :
    Comes hM hA S out T c' ∨ ∃ t, Asks P c t ∧ out t := by
  obtain ⟨a, pc, L, dst, fs, p, i, r⟩ := runs_of h
  have hs := hP.shape r.fetch
  change Shape a pc i at hs
  cases hs with
  | ordinary hi => exact .inl (ordinary_goes b hP hH r hi h)
  | collects ha hp hi => subst ha; exact collects_goes b hP hH hC r hp hi h
  | target ha hp => subst ha; subst hp; exact .inl (target_goes b hP r (fun o ho hs => hb ⟨_, _, _, _, r.frames, o, ho, hs⟩) h)
  | search hx hr hm hl h₀ h₁ h₂ => exact .inl (search_goes b hP r hx hr hm hl h₀ h₂ h)
  | append hl h₁ hv hm => exact .inl (append_goes b hP r hl h₁ hv h)
  | replace hl h₀ h₁ => exact .inl (replace_goes b hP r hl h₀ h)
  | leaves hl h₀ hp hk => exact .inl (leaves_goes b hP hH r hl h₀ hp hk h)

/-! ## The steps that only such an execution has -/

omit [Holds H.State] in
/-- The arguments of a call by name can be got to, if it isn't the algorithm that collects that calls. -/
theorem called_plain (hP : Weakly P) {a pc L dst fs p d g args} (r : Runs1 P c a pc L dst fs p (.call d (.alg g) args)) (ha : isLooking a pc = false) :
    allPlain weakly args = true ∧ isLooking a (pc + 1) = false ∧ (left a pc = none ∧ left a (pc + 1) = none ∨ ∃ y s, left a pc = some (y, s) ∧ left a (pc + 1) = some (y, s) ∧ Exp.anyReads y args = false) := by
  have hs := hP.shape r.fetch
  change Shape a pc (.call d (.alg g) args) at hs
  cases hs with
  | ordinary hi =>
    unfold isOrdinary at hi
    rw [Bool.and_eq_true] at hi
    have h₀ := allClear_spec hi.2 (.head _)
    have h₁ := allClear_spec hi.2 (.tail _ (.head _))
    exact ⟨(both (show (callsWell weakly (.alg g) && allPlain weakly args) = true from hi.1)).2, h₁.1, .inl ⟨h₀.2, h₁.2⟩⟩
  | collects hc hp hi =>
    subst hc
    unfold isCollectorLine at hi
    split at hi <;> first
      | contradiction
      | (next he => cases he)
      | (next he => cases he; exact absurd ha (by decide))
      | (exact absurd ha (by decide))
      | cases hi
  | leaves hl h₀ hp hk =>
    rcases hk with ⟨e, he, _⟩ | ⟨d', e, he, _⟩ | ⟨d', f, es, he, hr, h₁⟩
    · cases he
    · rcases he with he | he <;> cases he
    · cases he
      exact ⟨(both (show (callsWell weakly (.alg g) && allPlain weakly args) = true from hp)).2, hl.2 _ (.head _), .inr ⟨_, _, h₀, h₁, hr⟩⟩

/-- A call that returns at once, with a value that has nothing in it. -/
theorem skipped_goes (b : Before hM hA S out T c) (hP : Weakly P) {a pc L dst fs p d g args vs} {σ : M.Store} {v : Value M} (r : Runs1 P c a pc L dst fs p (.call d (.alg g) args))
    (h : evalArgs (env P c fs) L args c.store = .ok vs σ) (hv : v.refs = [])
    (hk : isLooking a pc = false ∨ a = collector ∧ pc = 9 ∧ args = [.var 5]) :
    Comes hM hA S out T { tick c with frames := .alg a (pc + 1) (setLocal L d v) dst :: fs, store := σ } := by
  have under : (beforehand (refsOf S) out).NoneBusy fs := by have := b.below; rw [r.frames] at this; exact this
  rcases hk with hl | ⟨rfl, rfl, rfl⟩
  · obtain ⟨hp, hl₁, hk⟩ := called_plain hP r hl
    have around : (now hM hA S out T c.store).Around c.store (env P c fs) := ⟨fun _ hv => nodeOfFrames_in hP.suits.nodes (b.under r) hv, b.fine.context, b.fine.agent, b.fine.whole⟩
    -- what counts here counts at the next instruction
    have top₁ : Top S out T a (pc + 1) L := fun j t ht hd => b.top r j t ht (by
      change (isLooking a (pc + 1) && _ || match left a (pc + 1) with | some (x, isSet) => Nat.beq j x && _ | none => false) = false at hd
      show (isLooking a pc && _ || match left a pc with | some (x, isSet) => Nat.beq j x && _ | none => false) = false
      rw [hl]
      rcases hk with ⟨h₀, _⟩ | ⟨y, s, h₀, h₁, _⟩
      · rw [h₀]; rfl
      · rw [hl₁, h₁] at hd; rw [h₀]; exact hd)
    have g : (now hM hA S out T c.store).Gives c.store (evalArgs (env P c fs) L args c.store) := by
      rcases hk with ⟨h₀, _⟩ | ⟨y, s, h₀, _, hr⟩
      · exact evalArgs_gives args hp around (fun t ht => by
          obtain ⟨j, hj⟩ := mem_locals.1 (mem_refs_vals.1 ht)
          exact now_has.2 (b.top r j t hj (drops_nothing hl h₀ j t))) b.fine.good
      · rw [evalArgs_same (sameBut_cleared L y) args c.store hr]
        refine evalArgs_gives args hp around (cleared_here fun j hj t ht => b.top r j t ht ?_) b.fine.good
        show (isLooking a pc && _ || match left a pc with | some (x, isSet) => Nat.beq j x && _ | none => false) = false
        rw [hl, h₀]; simp only [Bool.false_and, Bool.false_or]; rw [beq_false hj]; rfl
    rw [h] at g
    have f := Fine.goes b.fine ⟨g.1, g.2.1⟩
    have hf := kept_alg.1 (r.frames ▸ f.frames)
    have quiet : (beforehand (refsOf S) out).NoneBusy (.alg a (pc + 1) (setLocal L d v) dst :: fs) := busy_cons (not_busy hl₁) under
    refine ⟨_, fun _ => .inl, b.next (c' := { tick c with frames := .alg a (pc + 1) (setLocal L d v) dst :: fs, store := σ }) ⟨f.good, kept_alg.2 ⟨fun j t ht hd => ?_, hf.2⟩, f.context, f.agent, f.whole, f.host⟩ quiet⟩
    rcases mem_setLocal ht with ht | ⟨_, ht⟩
    · rw [hv] at ht; cases ht
    · exact g.2.1.has (now_has.2 (top₁ j t ht hd))
  · simp only [evalArgs, prependTo] at h
    cases h
    exact b.same r b.sound ((top_iff (by decide)).2 fun i hi t ht => (local_cases ht).elim (fun h => by rw [hv] at h; cases h.2) fun h => (top_iff (by decide)).1 (b.top r) i hi t h.2) (fun _ h => h) (fun _ _ => rfl)
      (not_six (by decide) (by decide))

/-- spec 013 FR5 (§9.9.2): a call of WeakRefDeref that has begun returns *undefined*. -/
theorem begun_goes (b : Before hM hA S out T c) {pc dst : Nat} {L : Locals M} {fs fs' : List (Frame M.toSorts)} (hf : c.frames = .alg n%"WeakRefDeref" pc L dst :: fs) (hv : deliver fs dst .undefined = some fs') :
    Comes hM hA S out T { tick c with frames := fs' } := by
  have under : (beforehand (refsOf S) out).NoneBusy fs := by have := b.below; rw [hf] at this; exact this
  have kept := (kept_alg.1 (hf ▸ b.fine.frames)).2
  exact ⟨_, fun _ => .inl, b.next (c' := { tick c with frames := fs' }) ⟨b.fine.good, deliver_in (by rw [in_undefined]; trivial) kept hv, b.fine.context, b.fine.agent, b.fine.whole, b.fine.host⟩ (noneAsks_deliver under hv)⟩

omit [Holds H.State] in
/-- Who calls one of these two by name: the algorithm that collects does it at one place only. -/
theorem calls_apart (hP : Weakly P) {a pc L dst fs p d g args} (r : Runs1 P c a pc L dst fs p (.call d (.alg g) args)) (hg : g ≠ n%"#garbageToTake") :
    isLooking a pc = false ∨ a = collector ∧ pc = 9 ∧ args = [.var 5] := by
  by_cases hl : isLooking a pc = false
  · exact .inl hl
  · refine .inr ?_
    have hs := hP.shape r.fetch
    change Shape a pc (.call d (.alg g) args) at hs
    cases hs with
    | ordinary hi => unfold isOrdinary at hi; rw [Bool.and_eq_true] at hi; exact absurd (allClear_spec hi.2 (.head _)).1 hl
    | collects hc hp hi =>
      subst hc
      unfold isCollectorLine at hi
      split at hi <;> first
        | contradiction
        | (next he => cases he; exact absurd (Nat.eq_of_beq_eq_true hi) hg)
        | (next he => cases he; exact ⟨rfl, rfl, rfl⟩)
        | (next he => cases he; exact absurd rfl hl)
        | (next he => cases he)
        | cases hi
    | leaves hl' _ _ _ => exact absurd hl'.1 hl

/-- spec 013 FR5 (§9.9.2): each step of an execution that is oblivious to some values. -/
theorem oblivious_before (b : Before hM hA S out T c) (hP : Weakly P) (hH : HostKeeps H) (hC : ChoosesBlindly H) {x : Option H.Choice} (h : ObliviousStep P H S c x c') :
    Comes hM hA S out T c' ∨ ∃ t, Asks P c t ∧ out t := by
  cases h with
  | deref i h hd hb => exact .inl (skipped_goes b hP i h rfl (calls_apart hP i (by decide)))
  | begun hf hr hs hv => exact .inl (begun_goes b hf hv)
  | other h hd hb => exact machine_before b hP hH hC hb h

end Ecma.Machine.Addresses
