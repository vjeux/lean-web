import Ecma.Machine.Addresses.Before
import Ecma.Machine.Liveness

/-!
# The steps of an execution before a collection

`Before` says what holds of each configuration of such an execution, and `Before.next` what a step has to keep for it to hold of the next one. `WeakSteps` and `WeakCollect` show that of the instructions.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Notation Reach

variable {M : Model} {H : HostOps M} {P : Program}

/-! ## Where an activation goes on -/

/-- The instructions that can be next after one, in the same activation. -/
def nexts : Instr → Nat → List Nat
  | .ret _, _ => []
  | .jump skip, pc => [pc + 1 + skip]
  | .loop back, pc => [pc - back]
  | .branch _ skip, pc | .first _ _ _ _ skip, pc | .next _ _ skip, pc => [pc + 1, pc + 1 + skip]
  | .nextSuch _ _ _ skip, pc => [pc, pc + 1, pc + 1 + skip]
  | _, pc => [pc + 1]

section
variable {V : View}

theorem busy_cons {f : Frame M.toSorts} {fs : List (Frame M.toSorts)} (h : V.isBusy f = false) (hf : V.NoneBusy fs) : V.NoneBusy (f :: fs) := fun g hg => (List.mem_cons.1 hg).elim (fun e => e ▸ h) (hf g)

theorem thrower_sub : ∀ {fs gs : List (Frame M.toSorts)} {d : Nat}, thrower P fs = some (gs, d) → ∀ g ∈ gs, g ∈ fs.drop 1
  | [], _, _, h => by cases h
  | .resumed .. :: _, _, _, h => by cases h
  | .alg a pc L d' :: fs, gs, d, h => by
    unfold thrower at h
    split at h
    · split at h
      · cases h; exact fun _ h => h
      · exact fun g hg => List.mem_of_mem_drop (thrower_sub h g hg)
      · cases h
    · cases h

/-- No activation is busy after a step, when none below the running one was, and it does not get to an instruction where it is. -/
theorem quiet_step {c c' : Config M H} {x : Option H.Choice} (h : Step P H c x c') (hf : V.NoneBusy (c.frames.drop 1))
    (hn : ∀ {alg pc L dst fs p i}, Runs1 P c alg pc L dst fs p i → ∀ pc' ∈ nexts i pc, V.busy alg pc' = false)
    (hw : ∀ {alg pc L dst fs p d e₁ e₂ r v σ}, Runs1 P c alg pc L dst fs p (.resume d e₁ e₂) → evalAll (env P c fs) L [e₁, e₂] c.store = .ok [.record r, v] σ → V.NoneBusy (M.suspended σ r)) :
    V.NoneBusy c'.frames := by
  have below {alg pc L dst fs p i} (hr : Runs1 P c alg pc L dst fs p i) : V.NoneBusy fs := by have := hf; rw [hr.frames] at this; exact this
  have top {alg pc L dst fs p i pc' L'} (hr : Runs1 P c alg pc L dst fs p i) (hp : pc' ∈ nexts i pc) : V.NoneBusy (.alg alg pc' L' dst :: fs) := busy_cons (hn hr pc' hp) (below hr)
  cases h with
  | eval i | setFieldRecord i | setFieldObject i | setElem i | act i | known i | callTooMuch i | host i | hostChoice i | unwrap i | mustBeNormal i | search i | assert i | jump i | loop i => exact top i (.head _)
  | branchYes i | nextElement i | first i => exact top i (.head _)
  | branchNo i | noElement i | notFirst i => exact top i (.tail _ (.head _))
  | noneYet i => exact top i (.head _)
  | nextSuch i => exact top i (.tail _ (.head _))
  | noneSuch i => exact top i (.tail _ (.tail _ (.head _)))
  | call i | hostCall i => exact busy_cons V.rests (top i (.head _))
  | ret i _ hr => exact noneAsks_deliver (below i) hr
  | propagate i _ _ hr => exact noneAsks_deliver (below i) hr
  | resume i he hs hv =>
    have hw := hw i he
    rw [hs] at hw
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact noneAsks_deliver (fun g hg => hw g (.tail _ hg)) hv f hf
    · exact busy_cons rfl (top i (.head _)) f hf
  | resumeStart i he hs =>
    have hw := hw i he
    rw [hs] at hw
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact hw f hf
    · exact busy_cons rfl (top i (.head _)) f hf
  | limit i hx he hr =>
    unfold limitError at he
    rw [exec_limit_frames hx] at he
    simp only at he
    split at he
    · next ht =>
      split at he
      · cases he; exact noneAsks_deliver (fun g hg => below i g (thrower_sub ht g hg)) hr
      · cases he
    · cases he
  | suspend i _ _ hs hr => exact noneAsks_deliver (fun g hg => below i g ((split_sub hs).2 g hg)) hr

end

/-! ## A configuration -/

section
variable [Holds H.State] {S : Value M → Prop} {out T : Ref → Prop} {σ τ : M.Store} (hM : CellLaws M) (hA : AnswersAdd M)

/-- What the algorithm that collects knows of its List for the registries: nobody else has it while it is empty, and then it has registries. -/
def OwnList (T out : Ref → Prop) (σ : M.Store) : List (Frame M.toSorts) → Prop
  | .alg a pc L _ :: _ => a = collector →
    (pc = 6 → ∀ q, local? L 4 = .list q → ¬T q ∧ M.elems σ q = [] ∧ ∀ r f, T r → f = n%"WeakMapData" ∨ f = n%"WeakSetData" → (f, .list q) ∉ M.fields σ r) ∧
    (pc = 7 → ∀ q, local? L 4 = .list q → ∀ v ∈ M.elems σ q, ∀ r ∈ v.refs, T r ∨ out r)
  | _ => True

/-- What such an execution keeps to. `S` are the values that it is oblivious to, and `T` is what it can get to now. -/
structure Before (S : Value M → Prop) (out T : Ref → Prop) (c : Config M H) : Prop where
  sound : Sound S out T c.store
  fine : (now hM hA S out T c.store).Fine c
  below : (beforehand (refsOf S) out).NoneBusy (c.frames.drop 1)
  own : OwnList T out c.store c.frames

variable {hM hA}

theorem now_has {r : Ref} : (now hM hA S out T σ).Has σ r ↔ T r := by show AndNew T σ σ r ↔ _; rw [andNew_self]

/-- The list of the collector is known where it isn't busy. -/
theorem own_quiet {fs : List (Frame M.toSorts)} (h : (beforehand (refsOf S) out).NoneBusy fs) : OwnList T out σ fs := by
  cases fs with
  | nil => trivial
  | cons f fs =>
    cases f with
    | resumed => trivial
    | alg a pc L d =>
      intro ha
      have hb : (Nat.beq a collector && (Nat.beq pc 6 || Nat.beq pc 7)) = false := h _ (.head _)
      subst ha
      constructor <;> (rintro rfl; exact absurd hb (by decide))

/-- When all goes no further than what could be got to, and nobody is busy, the next configuration is so, too. -/
theorem Before.next {c c' : Config M H} (b : Before hM hA S out T c) (hf : (now hM hA S out T c.store).Fine c') (hq : (beforehand (refsOf S) out).NoneBusy c'.frames) :
    Before hM hA S out (AndNew T c.store c'.store) c' := by
  have hs := b.sound.next hf.good
  have has {r : Ref} (hr : (now hM hA S out T c.store).Has c'.store r) : (now hM hA S out (AndNew T c.store c'.store) c'.store).Has c'.store r := now_has.2 hr
  exact ⟨hs, ⟨hs.good, fun r hr => has (hf.frames r hr), fun r hr => has (hf.context r hr), has hf.agent, ⟨hf.whole.1, fun t ht => has (hf.whole.2 t ht)⟩, fun r hr => has (hf.host r hr)⟩,
    fun f hm => hq f (List.mem_of_mem_drop hm), own_quiet hq⟩

end

end Ecma.Machine.Addresses
