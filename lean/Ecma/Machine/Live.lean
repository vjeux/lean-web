import Ecma.Machine.Addresses.WeakRuns

/-!
# Which sets of objects are live (§9.9.2)

`Live` has the two conditions of the text. The second one asks for an execution "that observes the identity of any value in _S_", and `Observes` says when a configuration of an execution does.

A collection asks the host for the jobs of registries that lost something, and that is optional: "Implementations may omit FinalizationRegistry callbacks for any reason" (§9.9.3). The text of §9.9.2 counts
executions with such a callback, and the note of §9.9.3 says that registered objects "do not necessarily hold that FinalizationRegistry live". So there are two readings. `omits` are the registries whose
callbacks are left out: with none it is the letter of §9.9.2, and with those that are out of reach it is what the note says, and what engines do.
-/

namespace Ecma.Machine.Liveness

open Ecma.Notation Ecma.Machine.Addresses

variable {M : Model} {H : HostOps M}

/-- The next step asks the host for a job for a registry whose callbacks are left out. -/
def AsksFor (P : Program) (omits : Ref → Prop) (c : Config M H) : Prop := ∃ r, Asks P c r ∧ omits r

/-- A step of an execution that is oblivious to `S` and leaves out these callbacks: such a request returns ~unused~ at once, and every other step is an oblivious one. -/
inductive FutureStep (P : Program) (H : HostOps M) (S : Value M → Prop) (omits : Ref → Prop) : Config M H → Option H.Choice → Config M H → Prop where
  | unasked {c alg pc L dst fs p d args vs σ} (i : Runs1 P c alg pc L dst fs p (.call d (.alg n%"HostEnqueueFinalizationRegistryCleanupJob") args)) (h : evalArgs (env P c fs) L args c.store = .ok vs σ)
      (ha : AsksFor P omits c) : FutureStep P H S omits c none { tick c with frames := .alg alg (pc + 1) (setLocal L d (.enum n%"unused")) dst :: fs, store := σ }
  | other {c x c'} (h : ObliviousStep P H S c x c') (ha : ¬AsksFor P omits c) : FutureStep P H S omits c x c'

/-- Such an execution, from one configuration to another. -/
inductive FutureReaches (P : Program) (H : HostOps M) (S : Value M → Prop) (omits : Ref → Prop) : Config M H → Config M H → Prop where
  | refl {c} : FutureReaches P H S omits c c
  | step {c x c' c''} (h : FutureStep P H S omits c x c') (hr : FutureReaches P H S omits c' c'') : FutureReaches P H S omits c c''

/-- The locals that have something which no program sees there. "For each element _e_ of _S_.[[WeakSetData]], do: if _e_ is not ~empty~ and SameValue(_e_, _value_) is *true*" (§24.4.3) has each member in
a local, and when none is the value, the last one stays there. It is compared there with a value that the caller has, so a member that nobody else has is equal to none of them, and where one is equal the
caller's own local counts. The algorithm that collects has in its locals what it finds, and the registries for which it asks for no job (§9.9.3); these are no steps of a program. -/
def isUnseen (a : AlgId) (pc i : Nat) : Bool := Nat.beq a collector || match left a pc with
  | some (x, isSet) => isSet && Nat.beq i x
  | none => false

/-- "A value's identity may be observed by observing a strict equality comparison or observing the value being used as key in a Map" (§9.9.2). Whoever does one of these has the value in a local, and here to
have it there is enough, in any activation. So `Observes` says yes at least as often as the note, and more sets are live. What `isUnseen` names does not count. -/
def Observes (S : Value M → Prop) (c : Config M H) : Prop := ∃ a pc L dst, Frame.alg a pc L dst ∈ c.frames ∧ ∃ i, isUnseen a pc i = false ∧ ∃ o ∈ (local? L i).refs, refsOf S o

/-- A value is in the [[KeptAlive]] List of one of these agents. -/
def IsKept (σ : M.Store) (agents : List Ref) (v : Value M) : Prop := ∃ a ∈ agents, ∃ l, M.field σ a n%"KeptAlive" = .list l ∧ v ∈ M.elems σ l

/-- §9.9.2: "At any point during evaluation, a set of objects and/or symbols _S_ is considered live if either of the following conditions is met": "Any element in _S_ is included in any agent's
[[KeptAlive]] List", or "There exists a valid future hypothetical WeakRef-oblivious execution with respect to _S_ that observes the identity of any value in _S_". -/
def Live (P : Program) (H : HostOps M) (agents : List Ref) (omits : Ref → Prop) (S : Value M → Prop) (c : Config M H) : Prop :=
  (∃ v, S v ∧ IsKept c.store agents v) ∨ ∃ d, FutureReaches P H S omits c d ∧ Observes S d

/-- §9.9.2, to the letter: an execution counts also when a callback that could be left out is what observes the value (`by_the_letter`). -/
abbrev LiveByTheLetter (P : Program) (H : HostOps M) (agents : List Ref) (S : Value M → Prop) (c : Config M H) : Prop := Live P H agents (fun _ => False) S c

/-- "Colloquially, we say that an individual object or symbol is live if every set containing it is live." -/
def IsLive (P : Program) (H : HostOps M) (agents : List Ref) (omits : Ref → Prop) (v : Value M) (c : Config M H) : Prop := ∀ S : Value M → Prop, S v → Live P H agents omits S c

/-- With no callback left out, the executions are those of `ObliviousReaches`. -/
theorem by_the_letter {P : Program} {S : Value M → Prop} {c d : Config M H} : FutureReaches P H S (fun _ => False) c d ↔ ∃ cs, ObliviousReaches P H S c cs d := by
  have hn (c : Config M H) : ¬AsksFor P (fun _ => False) c := fun ⟨_, _, h⟩ => h
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], .refl⟩
    | step h _ ih =>
      obtain ⟨cs, ih⟩ := ih
      cases h with
      | unasked _ _ ha => exact absurd ha (hn _)
      | other h _ => exact ⟨_, .step h ih⟩
  · rintro ⟨cs, h⟩
    induction h with
    | refl => exact .refl
    | step h _ ih => exact .step (.other h (hn _)) ih

section
variable [Holds H.State] {P : Program} {S : Value M → Prop} {out T omits : Ref → Prop} {hM : CellLaws M} {hA : AnswersAdd M} {c d : Config M H}

/-- Nothing of these values is observed in a configuration that keeps to `Before`. -/
theorem not_observed (b : Before hM hA S out T c) : ¬Observes S c := by
  rintro ⟨a, pc, L, dst, hf, i, hi, o, ho, hs⟩
  refine b.sound.apart o hs (now_has.1 (b.fine.frames o (List.mem_flatMap.2 ⟨_, hf, View.mem_still.2 ⟨i, ho, ?_⟩⟩)))
  unfold isUnseen at hi
  rw [Bool.or_eq_false_iff] at hi
  have hl : isLooking a pc = false := by unfold isLooking; rw [hi.1]; rfl
  classical
  show (isLooking a pc && _ || match left a pc with | some (x, isSet) => Nat.beq i x && (isSet || !decide (refsOf S o)) | none => false) = false
  rw [hl]
  cases h : left a pc with
  | none => rfl
  | some y =>
    obtain ⟨x, isSet⟩ := y
    have hi := hi.2
    rw [h] at hi
    simp only [Bool.and_eq_false_iff] at hi
    simp only [Bool.false_and, Bool.false_or, decide_eq_true hs, Bool.not_true, Bool.or_false, Bool.and_eq_false_iff]
    exact hi.symm

/-- spec 013 FR5 (§9.9.2): an execution that is oblivious to some values keeps to `Before`, or it asks at some point for a callback that is not left out, of a registry that is out of reach. -/
theorem future_before (hP : Weakly P) (hH : Reach.HostKeeps H) (hC : ChoosesBlindly H) (run : FutureReaches P H S omits c d) : ∀ {T : Ref → Prop}, Before hM hA S out T c →
    Comes hM hA S out T d ∨ ∃ e r, FutureReaches P H S omits c e ∧ Asks P e r ∧ out r ∧ ¬omits r := by
  induction run with
  | refl => exact fun b => .inl ⟨_, fun _ h => h, b⟩
  | @step c x c' d h run ih =>
    intro T b
    have one : Comes hM hA S out T c' ∨ ∃ r, Asks P c r ∧ out r ∧ ¬omits r := by
      cases h with
      | unasked i h ha => exact .inl (skipped_goes b hP i h rfl (calls_apart hP i (by decide)))
      | other h ha =>
        rcases oblivious_before b hP hH hC h with h | ⟨r, hr, ho⟩
        · exact .inl h
        · exact .inr ⟨r, hr, ho, fun hn => ha ⟨r, hr, hn⟩⟩
    rcases one with ⟨T', hT, b'⟩ | ⟨r, hr⟩
    · rcases ih b' with ⟨T'', hT', b''⟩ | ⟨e, r, hr, h'⟩
      · exact .inl ⟨T'', fun r hr => hT' r (hT r hr), b''⟩
      · exact .inr ⟨e, r, .step h hr, h'⟩
    · exact .inr ⟨c, r, .refl, hr⟩

end

end Ecma.Machine.Liveness
