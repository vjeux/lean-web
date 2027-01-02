import Ecma.Machine.TakenLater
import EcmaEngine.CollectionCorrect

/-!
# What ES2026 collects was not live

`taken_was_not_live` (spec 013 FR5) is `Ecma.Machine.Liveness.not_live` for the exact model and the steps of ES2026, with and without Annex B. What that asks of the store's operations, of the answers
about calendars and of the program is shown. What it asks of the host and of the configuration is left.
-/

namespace EcmaEngine.LiveCorrect

open Ecma Ecma.Machine Ecma.Machine.Garbage Ecma.Machine.Addresses Ecma.Machine.Liveness EcmaEngine.CollectionKeeps

section
variable {p : Profile} {answers : Answers} [Own answers] {H : HostOps (withAnswers p answers)} [Holds H.State] {P : Machine.Program}
  {c₀ c : Config (withAnswers p answers) H} {L : Locals (withAnswers p answers)} {dst : Nat} {fs : List (Frame (withAnswers p answers).toSorts)} {home : Name} {held : Ref} {chosen : List (Value (withAnswers p answers))}
  {agents : List Ref}

/-- What a run has to come with to the moment at which `#collectGarbage` is about to look for garbage. The steps of the standard see to it, but that is not proved of every run. -/
structure Ready (c : Config (withAnswers p answers) H) (L : Locals (withAnswers p answers)) (dst : Nat) (fs : List (Frame (withAnswers p answers).toSorts)) (home : Name) (held : Ref)
    (chosen : List (Value (withAnswers p answers))) (agents : List Ref) : Prop where
  at_ : AboutToLook c L dst fs home held
  /-- The places that hold something weakly have what belongs there, no Record of another agent can be got to, and no Record has a field twice. -/
  collectable : Collectable home c.store (usedBy c fs held) chosen c.agent
  /-- All addresses were given out, nothing holds an entry of a WeakMap weakly, and the Agent Record and the Records in [[Intrinsics]] hold nothing weakly. -/
  startable : Startable c.store c.agent (usedBy c fs held)
  /-- Nothing that is taken is in the [[KeptAlive]] List of another agent. -/
  others : ∀ a ∈ agents, a = c.agent ∨ KeepsNone c.store (Taken home c.store (usedBy c fs held) chosen) a

/-- The same for any program that keeps to both. -/
theorem not_live_in (hk : Keeps P) (hw : Weakly P) (hH : Reach.HostKeeps H) (hC : ChoosesBlindly H) (hJ : CollectsAtomically P H) (ht₃ : haveCollector P.defs = true) (rest : AtRest c₀) {cs : List H.Choice} (run : Reaches P H c₀ cs c)
    (ready : Ready c L dst fs home held chosen agents) :
    (∀ omits, Live P H agents omits (Taken home c.store (usedBy c fs held) chosen) c →
      ∃ e r, FutureReaches P H (Taken home c.store (usedBy c fs held) chosen) omits c e ∧ Asks P e r ∧ OutOfReach home c.store (usedBy c fs held) chosen r ∧ ¬omits r) ∧
    ¬Live P H agents (OutOfReach home c.store (usedBy c fs held) chosen) (Taken home c.store (usedBy c fs held) chosen) c := by
  have fine := (reaches_fine rfl hk hH run (rest.fine (exact_cells p answers) (answers_add p answers)) fun _ _ => hJ rest).1
  have waits (r : Ref) : NoneAsks ((withAnswers p answers).suspended c.store r) := fine.good.2.2.1 r (.inl trivial)
  -- no collection waits below one that looks for garbage
  have below : NoneAsks fs := by
    obtain ⟨p, hl⟩ := looks_at_three ht₃
    have := hJ rest run (by unfold Reach.looksBelow; rw [ready.at_.frames]; simp only [hl]; rfl)
    rw [ready.at_.frames] at this; exact this
  exact ⟨fun omits => not_live_or_asked hw hH hC (exact_cells p answers) (answers_add p answers) ready.at_ ready.collectable ready.startable waits below ready.others,
    not_live hw hH hC (exact_cells p answers) (answers_add p answers) ready.at_ ready.collectable ready.startable waits below ready.others⟩

/-- spec 013 FR5 (§9.9.2, §9.9.3): **what a run of ES2026 collects was not live before.** `c` is a configuration that a run comes to, in which `#collectGarbage` is about to look for garbage. Whatever the
host chooses then (`chosen`), the values that the collection takes (`Taken`) are not live in `c`, in the words of §9.9.2: none of them is in any agent's [[KeptAlive]] List, and no execution observes one of
them that could follow and in which WeakRefDeref gives none of them.

§9.9.2 and the note of §9.9.3 say different things about callbacks that an implementation may omit, so there are two sentences. By the letter of §9.9.2 the values are not live unless an execution asks the
host for the job of a registry that is out of reach itself. When those callbacks are omitted, they are not live at all.

It asks for what is not proved of every run:

- **Of the host** (`hH`, `hC`, `hJ`): it gives away and keeps only what it was given, and keeps nothing of the garbage that it is shown to choose from. And it collects atomically (`es2026_atomic`).
- **Of the configuration** (`ready`): it is as the steps of the standard leave it, and nothing that is taken is in the [[KeptAlive]] List of another agent.
- **Of the implementation** (`Own`): what it answers changes nothing that is there. That is shown of calendars, and not of time zones and locales.

To observe a value is to have it in a local here (`Observes`), which is more than the standard names. An execution is one of a single agent. What others do that share the store is not in it. -/
theorem taken_was_not_live (parser : ParserOps) (hH : Reach.HostKeeps H) (hC : ChoosesBlindly H) (hJ : CollectsAtomically (lower Gen.Es2026.program parser) H) (rest : AtRest c₀) {cs : List H.Choice}
    (run : Reaches (lower Gen.Es2026.program parser) H c₀ cs c) (ready : Ready c L dst fs home held chosen agents) :
    (∀ omits, Live (lower Gen.Es2026.program parser) H agents omits (Taken home c.store (usedBy c fs held) chosen) c →
      ∃ e r, FutureReaches (lower Gen.Es2026.program parser) H (Taken home c.store (usedBy c fs held) chosen) omits c e ∧ Asks (lower Gen.Es2026.program parser) e r ∧
        OutOfReach home c.store (usedBy c fs held) chosen r ∧ ¬omits r) ∧
    ¬Live (lower Gen.Es2026.program parser) H agents (OutOfReach home c.store (usedBy c fs held) chosen) (Taken home c.store (usedBy c fs held) chosen) c :=
  not_live_in (es2026_keeps parser) (es2026_weakly parser) hH hC hJ (es2026_collects parser) rest run ready

/-- spec 013 FR5 (§9.9.2): "Colloquially, we say that an individual object or symbol is live if every set containing it is live." So nothing that a collection takes is live by itself either. -/
theorem nothing_taken_was_live (parser : ParserOps) (hH : Reach.HostKeeps H) (hC : ChoosesBlindly H) (hJ : CollectsAtomically (lower Gen.Es2026.program parser) H) (rest : AtRest c₀) {cs : List H.Choice}
    (run : Reaches (lower Gen.Es2026.program parser) H c₀ cs c) (ready : Ready c L dst fs home held chosen agents) {v : Value (withAnswers p answers)} (hv : Taken home c.store (usedBy c fs held) chosen v) :
    ¬IsLive (lower Gen.Es2026.program parser) H agents (OutOfReach home c.store (usedBy c fs held) chosen) v c := fun h =>
  (taken_was_not_live parser hH hC hJ rest run ready).2 (h _ hv)

/-- spec 013 FR5 (§9.9.3): what `#collectGarbage` takes, three steps after it has looked for garbage (`d`), is what was not live then (`c`). In between the host chooses, and that changes nothing of it. -/
theorem taken_then_was_not_live (parser : ParserOps) (hH : Reach.HostKeeps H) (hC : ChoosesBlindly H) (hJ : CollectsAtomically (lower Gen.Es2026.program parser) H) (rest : AtRest c₀) {cs : List H.Choice}
    (run : Reaches (lower Gen.Es2026.program parser) H c₀ cs c) (ready : Ready c L dst fs home held chosen agents) {c₁ c₂ d : Config (withAnswers p answers) H} {L₁ L₂ L₃ : Locals (withAnswers p answers)}
    {x₁ x₂ x₃ : Option H.Choice} (h₁ : Step (lower Gen.Es2026.program parser) H c x₁ c₁) (h₂ : Step (lower Gen.Es2026.program parser) H c₁ x₂ c₂) (h₃ : Step (lower Gen.Es2026.program parser) H c₂ x₃ d)
    (f₁ : c₁.frames = .alg collector 4 L₁ dst :: fs) (f₂ : c₂.frames = .alg collector 5 L₂ dst :: fs) (f₃ : d.frames = .alg collector 6 L₃ dst :: fs) :
    ¬Live (lower Gen.Es2026.program parser) H agents (OutOfReach home c.store (usedBy c fs held) chosen) (Taken home d.store (usedBy d fs held) chosen) c := by
  rw [taken_is_the_same (exact_cells p answers) (es2026_weakly parser) hC ready.at_ ready.startable h₁ h₂ h₃ f₁ f₂ f₃ (collector_line (es2026_collects parser))]
  exact (taken_was_not_live parser hH hC hJ rest run ready).2

/-- spec 013 FR5: the same with Annex B. -/
theorem taken_was_not_live_annexB (parser : ParserOps) (hH : Reach.HostKeeps H) (hC : ChoosesBlindly H) (hJ : CollectsAtomically (lower Gen.Es2026.AnnexB.program parser) H) (rest : AtRest c₀)
    {cs : List H.Choice} (run : Reaches (lower Gen.Es2026.AnnexB.program parser) H c₀ cs c) (ready : Ready c L dst fs home held chosen agents) :
    (∀ omits, Live (lower Gen.Es2026.AnnexB.program parser) H agents omits (Taken home c.store (usedBy c fs held) chosen) c →
      ∃ e r, FutureReaches (lower Gen.Es2026.AnnexB.program parser) H (Taken home c.store (usedBy c fs held) chosen) omits c e ∧ Asks (lower Gen.Es2026.AnnexB.program parser) e r ∧
        OutOfReach home c.store (usedBy c fs held) chosen r ∧ ¬omits r) ∧
    ¬Live (lower Gen.Es2026.AnnexB.program parser) H agents (OutOfReach home c.store (usedBy c fs held) chosen) (Taken home c.store (usedBy c fs held) chosen) c :=
  not_live_in (annexB_keeps parser) (annexB_weakly parser) hH hC hJ (annexB_collects parser) rest run ready

end

end EcmaEngine.LiveCorrect
