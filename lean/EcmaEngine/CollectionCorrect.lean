import Ecma.Machine.Addresses.Starts
import EcmaEngine.CollectionKeeps
import EcmaEngine.ExactAnswers

/-!
# What a collection took is gone for every run of ES2026

`gone_for_good` (spec 013 FR5) is `Ecma.Machine.Addresses.never_again` for the exact model and the steps of ES2026, with and without Annex B. What that asks of the store's operations, of the answers
about calendars and of the program is shown here. What it asks of the host and of the configuration is left.
-/

namespace EcmaEngine.CollectionCorrect

open Ecma Ecma.Machine Ecma.Machine.Garbage Ecma.Machine.Addresses EcmaEngine.CollectionKeeps

/-- Whether an engine throws no error where a search for garbage ends without an answer, so that the run stops there. -/
def stopsThere (p : Profile) : Bool := p.limits.error? n%"garbage" collector == none

/-- All of them do. -/
theorem all_stop_there : [Profile.v8, .spidermonkey, .javascriptcore, .test262, .strictSpec].all stopsThere = true := by decide +kernel

section
variable {p : Profile} {answers : Answers} [Own answers] {H : HostOps (withAnswers p answers)} [Holds H.State] {P : Machine.Program}
  {c₀ c c' d : Config (withAnswers p answers) H} {L : Locals (withAnswers p answers)} {dst : Nat} {fs : List (Frame (withAnswers p answers).toSorts)} {home : Name} {held chosen list : Ref}

/-- The same for any program that keeps to `Keeps` and has the algorithm that collects. -/
theorem gone_in (hk : Keeps P) (ht : haveCollector P.defs = true) (hp : stopsThere p = true) (hH : Reach.HostKeeps H) (hJ : CollectsAtomically P H)
    (rest : AtRest c₀) {cs₀ : List H.Choice} (before : Reaches P H c₀ cs₀ c) (at_ : AboutToTake c L dst fs home held chosen list)
    (hc : Collectable home c.store (roots fs c.context c.agent ++ Val.refsOfList ((withAnswers p answers).elems c.store held)) ((withAnswers p answers).elems c.store chosen) c.agent)
    {x : Option H.Choice} (h : Step P H c x c') {cs : List H.Choice} (run : Reaches P H c' cs d)
    {o : Ref} (ho : Has c.store o) (out : ¬There c fs home held chosen o) (hne : o ≠ list) : IsGone o c' d :=
  have ⟨_, hl⟩ := takes_at_six ht
  never_again (exact_cells p answers) (answers_add p answers) hk hH hJ (eq_of_beq hp) hl rest before at_ hc h run ho out hne

/-- spec 013 FR5 (§9.9.2, §9.9.3): **after a collection no run of ES2026 gets to what was out of reach.** `c` is a configuration in which `#collectGarbage` is about to take what was chosen, `c'` the next
one, and `d` any one that a run comes to from there, whatever the program does and whatever is chosen. `o` is an object, or something else with an address, that the agent could not get to in `c`, also
not through something that is held weakly and was not chosen (`There`). Then nothing in `d` has `o` (`IsGone`): no activation in a local that is still read, no context, and not the host; and it is as
it was in `c'`. An [[UnregisterToken]] can still have it, and is only compared.

It asks for four things that are not proved of every run:

- **Of the host's store** (`hH`): it gives away and keeps only what it was given, or what is new. Which addresses its state has is what `Holds` says.
- **Of the host's requests** (`hJ`): "an ECMAScript implementation may perform the following steps atomically" (§9.9.3), and to ask the host for the job of a registry is one of them. So nothing else may
  go on then: no other collection, and no context is suspended. `es2026_atomic` has what a host has to keep to for that.
- **Of the configuration `c`** (`at_`, `hc`): it is as the steps of the standard leave it. The places that hold something weakly have what belongs there. No Record of another agent can be got to. No
  Record has a field twice. The agent's Record and those in [[Intrinsics]] have no [[UnregisterToken]]. The List for the registries is new, and what the host keeps is in the List that it gave.
- **Of the implementation** (`Own`): what it answers changes nothing that is there, and has nothing in it but what is new. That is shown of calendars, and not of time zones and locales.

`c₀` is where the run began, with no collection at its last steps: `start_atRest` shows that of the first run of an agent, and `done_atRest` with `next_atRest` of each job after it.

The run is one of a single agent. Where several share a store, what the others do in between is not in it.

It is about what `c'` leads to. That what is taken was not live before, in the words of §9.9.2, is `EcmaEngine.LiveCorrect.taken_was_not_live`. -/
theorem gone_for_good (hp : stopsThere p = true) (parser : ParserOps) (hH : Reach.HostKeeps H) (hJ : CollectsAtomically (lower Gen.Es2026.program parser) H)
    (rest : AtRest c₀) {cs₀ : List H.Choice} (before : Reaches (lower Gen.Es2026.program parser) H c₀ cs₀ c) (at_ : AboutToTake c L dst fs home held chosen list)
    (hc : Collectable home c.store (roots fs c.context c.agent ++ Val.refsOfList ((withAnswers p answers).elems c.store held)) ((withAnswers p answers).elems c.store chosen) c.agent)
    {x : Option H.Choice} (h : Step (lower Gen.Es2026.program parser) H c x c') {cs : List H.Choice} (run : Reaches (lower Gen.Es2026.program parser) H c' cs d)
    {o : Ref} (ho : Has c.store o) (out : ¬There c fs home held chosen o) (hne : o ≠ list) : IsGone o c' d :=
  gone_in (es2026_keeps parser) (es2026_collects parser) hp hH hJ rest before at_ hc h run ho out hne

/-- spec 013 FR5: the same with Annex B. -/
theorem gone_for_good_annexB (hp : stopsThere p = true) (parser : ParserOps) (hH : Reach.HostKeeps H) (hJ : CollectsAtomically (lower Gen.Es2026.AnnexB.program parser) H)
    (rest : AtRest c₀) {cs₀ : List H.Choice} (before : Reaches (lower Gen.Es2026.AnnexB.program parser) H c₀ cs₀ c) (at_ : AboutToTake c L dst fs home held chosen list)
    (hc : Collectable home c.store (roots fs c.context c.agent ++ Val.refsOfList ((withAnswers p answers).elems c.store held)) ((withAnswers p answers).elems c.store chosen) c.agent)
    {x : Option H.Choice} (h : Step (lower Gen.Es2026.AnnexB.program parser) H c x c') {cs : List H.Choice} (run : Reaches (lower Gen.Es2026.AnnexB.program parser) H c' cs d)
    {o : Ref} (ho : Has c.store o) (out : ¬There c fs home held chosen o) (hne : o ≠ list) : IsGone o c' d :=
  gone_in (annexB_keeps parser) (annexB_collects parser) hp hH hJ rest before at_ hc h run ho out hne

end

end EcmaEngine.CollectionCorrect
