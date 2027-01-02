**ID**: `011-machine-and-model` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: machine · **Builds on**: spec 001, spec 005, spec 010

# Machine and model

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The machine runs the transcribed algorithms (spec 010) one step at a time. It is generic in a **model** (what a Number, a String, an object store is) and a **host** (spec 014), and every model must satisfy stated **laws**. The concrete model of L0 is exact (spec 012); L3 is a second model refined to it (spec 032). This is the definition of what a JavaScript program does; every other layer is proved to agree with it.

## Terms

- **Model**: a structure of carriers and operations, one per sort of the spec (Number, BigInt, String, Symbol, Object, property descriptor, environment record, list, record, mathematical value), plus a store of objects and environments.
- **Laws**: propositions a model must satisfy (for example: `Number::add` is IEEE 754 addition rounded to nearest, ties to even; a store returns what was last written at an address). The abstract model is the laws; a concrete model proves them.
- **Configuration**: the machine's whole state: the algorithm frames (an algorithm id, its step, its local bindings), the execution context stack, the agent record, the store, the host's state (which holds the job and task queues, the effects log and the causes: spec 014 FR10), and a step counter. The choice stream is an argument of a run, not part of the configuration.
- **Step**: one transition of the machine. A run is a sequence of steps.
- **Budget**: a number of steps after which the runner stops with `outOfSteps`; it is how divergence shows in an executable run.

## The shape in Lean

```lean
namespace Ecma

/-- The sorts of the spec and their operations, with the laws they satisfy. Mathematical values are
    not a model sort: `Ecma.Math` (exact rationals and the two infinities) is the same for every
    model (FR2). -/
structure Model extends Ops where
  laws   : Laws toOps            -- FR3

/-- How a host-defined operation answers: one atomic step (FR12). -/
inductive HostAnswer (M : Model) (State Choice : Type) where
  | value  (v : Value M) (σ : M.Store) (s : State)
  | call   (alg : AlgId) (args : List (Value M)) (σ : M.Store) (s : State)  -- into the program
  | choose (answer : Choice → Option (Value M × M.Store × State))           -- none: not allowed
  | stop   (why : Stop)

/-- All the machine knows about its host; spec 014's `Host.Host` provides it (spec 014 FR10). -/
structure HostOps (M : Model) where
  State  : Type
  Choice : Type
  op     : AlgId → List (Value M) → (step : Nat) → M.Store → State → HostAnswer M State Choice

namespace Machine
/-- First-order data: no functions inside (FR13). -/
structure Config (M : Model) (H : HostOps M) where
  frames  : List (Frame M)       -- algorithm id, step, locals; the innermost first
  context : List Ref             -- the execution context stack (§9.4): contexts have identity,
                                 -- so they are addresses in the store
  agent   : Ref                  -- the Agent Record (§9.6), in the store
  store   : M.Store
  host    : H.State              -- queues, effects log, causes, environment state (spec 014)
  steps   : Nat

inductive StepResult (M : Model) (H : HostOps M) where
  | next  (c : Config M H)
  | needs (c : Config M H) (k : H.Choice → Option (Config M H))  -- c: the configuration that asks;
                                                                -- k: none where the choice is not allowed
  | done  (v : Value M) (c : Config M H)          -- the main algorithm returned v
  | stop  (why : Stop) (c : Config M H)          -- limits, failed assertions, invalid choices

inductive RunResult (M : Model) (H : HostOps M) where
  | done        (v : Value M) (c : Config M H) (rest : List H.Choice)
  | stop        (why : Stop) (c : Config M H) (rest : List H.Choice)
  | needsChoice (c : Config M H)                 -- the choices ran out
  | outOfSteps  (c : Config M H) (rest : List H.Choice)

/-- One step. Total, structurally defined, and reducible by the kernel (FR5, FR14). -/
def step (P : Program) (H : HostOps M) : Config M H → StepResult M H

/-- The relation proofs use; `none` for a step that takes no choice. -/
inductive Step (P) (H) : Config M H → Option H.Choice → Config M H → Prop

theorem step_spec :
    Step P H c ch c' ↔ (step P H c = .next c' ∧ ch = none) ∨
                       (∃ k x, step P H c = .needs c k ∧ ch = some x ∧ k x = some c')
def run (budget : Nat) (P) (H) : Config M H → List H.Choice → RunResult M H
inductive Runs (P) (H) : Config M H → List H.Choice → RunResult M H → Prop
theorem Run.deterministic : Runs P H c cs r₁ → Runs P H c cs r₂ → r₁ = r₂
theorem run_spec : run n P H c cs = r → r.ended → Runs P H c cs r
```

## Requirements

- **FR1 — A generic machine.** The machine MUST be generic in the model and the host: `Machine.step` and `Machine.Step` take `(M : Model) (H : HostOps M)` as parameters (FR12), and nothing in `lean/Ecma/` refers to a concrete model or to spec 014's types. It MUST also take the edition's program data as a parameter (`P : Program`), so one machine runs every edition (spec 010 FR9).
- **FR2 — Primitives.** The notation's primitives (comparisons, list and record operations, the store's reads and writes, conversions between mathematical values and Numbers, string concatenation and code unit access) MUST be defined as model operations, each with a one-line reference to the clause of §5.2 or §6 that defines it, except mathematical values and their arithmetic, which are the same for every model (`Ecma.Math`: exact rationals and the two infinities).
- **FR3 — Laws.** For each primitive the spec constrains, the model's laws MUST state the constraint as a proposition (`Ecma.Laws`), quoting the sentence of the spec it comes from in its doc comment. The concrete model of L0 (spec 012) MUST prove every law: `theorem EcmaEngine.laws : Ecma.Laws EcmaEngine.ops`.
- **FR4 — Lowering.** The algorithms of the transcription MUST be lowered to the machine's code by one function (`Ecma.lower`), which expands the notation's shorthands (`?`, `!`, `ReturnIfAbrupt`, implicit completion wrapping) exactly as §5.2.3 defines them, and makes every implicit choice of the spec text explicit.
- **FR5 — Total step, explicit divergence.** `Machine.step` MUST be total and structurally defined; a loop in a program shows as a run that keeps stepping. `Machine.run` takes a step budget and returns `outOfSteps` when it runs out. No `partial` definition MAY appear in `lean/Ecma/` or `lean/EcmaEngine/` (spec 005 FR6).
- **FR6 — Step function and step relation agree.** `theorem Machine.step_spec` MUST state that the executable step function and the step relation proofs use are the same transition.
- **FR7 — Determinism.** `theorem Run.deterministic` MUST hold: a configuration and a choice stream determine the run (spec 001 FR2).
- **FR8 — Implementation limits are explicit.** Where engines stop for lack of resources (call stack depth, string length, array length beyond 2^32 − 1 where the spec allows less, memory), the machine MUST stop with a named limit or raise the error the profile says engines raise (for example `RangeError` for call stack overflow in the `v8` profile, spec 012 FR8); the limits are profile parameters, not constants buried in code.
- **FR9 — Assertions.** A failed `Assert` MUST stop the run with `assertionFailed clauseId step`; such a stop is never an observation of a correct program (spec 010 FR6). Where proved, `theorem Assert.holds_<clause>` removes the check from L1 (spec 030 FR6).
- **FR10 — Tracing and stepping.** The runner MUST be able to record each step (algorithm, step number, locals that changed) and to stop at a step, an algorithm or a source position, for a debugger that shows a program running through the spec's algorithms. Tracing MUST NOT change results (spec 005 FR5).
- **FR11 — Realm setup is part of the semantics.** `InitializeHostDefinedRealm` and the creation of intrinsics MUST run through the machine from the transcription; a snapshot of a set-up realm MAY be cached by the runner only if loading it is proved to give the same configuration as running the set-up (`theorem Realm.snapshot_eq`).
- **FR12 — The host seam (DEC-3).** The machine MUST know its host only through `Ecma.HostOps` (the shape above). An algorithm a program declares without steps is host-defined, and calling it is one call of `HostOps.op`; ECMA-262's host hooks are declared that way, and a standard that defines one (HTML) gives it steps by linking (spec 010 FR11). A host operation is atomic: behavior with several steps (a host's main loop, its job loop, the HTML event loop) MUST be algorithms in the program, so a run is one frame for the host's main algorithm, stepped until it returns, needs a choice, or stops; the machine has no job loop of its own.
- **FR13 — First-order configurations.** Configurations, frames, closures, the store and the host state MUST be first-order data, with decidable equality: no Lean functions inside them. An abstract closure is an algorithm or step id with its captured values. The checker compares, canonicalizes, fingerprints and prints configurations (spec 050 FR5). What a model has in the place of a value that is not in memory (FR15) is no part of a configuration: two that say the same are equal.
- **FR14 — The kernel can run it.** Every definition on the path of `Machine.step` and `Machine.run`, of the exact model (spec 012) and of the parser (spec 015) MUST reduce in Lean's kernel, so certificates and theorems about concrete runs are checked by kernel evaluation without `native_decide` (spec 050 FR10): structural recursion only (no well-founded recursion), ids and property keys as `Nat` with name tables kept for printing, and no `Std.HashMap`, `USize`, `Float` or `String` operations on those paths (strings are lists or arrays of code units).
- **FR15 — A run needs memory only for what it can reach (DEC-5).** The standard gives an identity to every Reference Record, Property Descriptor, List of arguments and environment, so nearly everything that a run creates is never looked at again. A model MAY therefore have only a part of a store in memory, when it can compute the rest again (`Ops.forget`), and the store MUST be the same one, by a law (FR3): which values are in memory is no part of it, so every theorem and every answer is as before. The runner MUST let go of what neither the configuration, the host's state nor the runner itself can reach, after a number of steps that grows with what there is to look at. It MUST look at what several values have in common once, however many have it: a closure has other closures in it, and thousands of activations can have most of one in common, as those of a regular expression do. What is asked for after all MUST come from the same run: from its start, with the choices that it took (`Machine.Again`). Every answer MUST say how often it came to that (`recomputed`, spec 004 FR18). Only a search that missed something can make it more than 0, and then it costs time and changes no answer; a suite reports it as a crash.
- **FR16 — A Number beside a mathematical value (DEC-6).** "Numeric operators applied to mixed-type operands (such as a Number and a mathematical value) are not defined" in ECMA-262 (§5.2.6), and the machine MUST keep the two apart there: neither is ever the other, and an operator with both stops the run. The standards of the web have them together: a `double` of Web IDL is a Number, and "If _iterationCount_ is less than zero" compares it with a mathematical value. An algorithm of such a text MUST say so (`Notation.Alg.quantities`), with the closures in it, and there a Number beside a mathematical value MUST count by its extended mathematical value (§5.2.6): when the text asks whether one is the other, or is among some, in a List, in a table or in an interval; when it compares them; and in arithmetic, whose result is a mathematical value without rounding. *NaN* has no such value: it is only itself, every comparison with it is false but ≠, and arithmetic with it stops the run, as an indeterminate form does. A type still says what a value is: a Number is an “integer from 0 to 255” or a “Number from 0 to 1” when its value is there, and never a “mathematical value from 0 to 1”. The functions that are defined for mathematical values only (abs, floor, truncate, min, max, modulo, clamping, square root and the like) MUST take a Number as its value there also when no mathematical value is beside it. Two Numbers with each other stay as they are everywhere.
- **FR17 — As deep as the text, and never as long as the data.** Compiled code takes a stack frame for a call that is not the last thing a function does. A List, a String or a set of characters of a program can have millions of elements, so no function that the runner reaches may take a frame for each of them: it MUST go on in a loop, and where its definition says better what is meant than the loop does, the loop MUST be proved to give the same. A frame for each part of an expression, of an algorithm or of a source text's tree is right. Each build MUST check this for everything that the runner's `main` reaches, and MUST name the functions that do take frames, by what they go through.
- **FR18 — What is found by its key is not looked for one by one (DEC-7).** An object can have millions of properties, an Environment Record thousands of bindings, and a Map, Set, WeakMap or WeakSet millions of entries, and nearly every step of the text asks for one of them. To find, add, replace or remove one MUST take a time that hardly grows with their number: with its digits, and not with itself. The same holds of every List that steps ask for an element by its key, such as the private names of a class (DEC-8). What a regular expression asks of all characters of a text for each place MUST take, for all places together, a time in step with the length of the text. How the model keeps them MUST be no part of the store (FR13): the laws (FR3) are about the pairs in the order in which their keys were added, and about the elements of a List in theirs, and the kernel (FR14) can have them in a list.
- **FR19 — A text is parsed once while its tree is there (DEC-10).** A program makes the same regular expression again and again: a literal in a loop has its pattern parsed every time that it is evaluated (§13.2.7.3, §22.2.3.3), and a pattern can have millions of characters. Compiled code MUST keep the texts that were parsed last, each with its Parse Nodes, and MUST NOT parse one of these again. Which ones are kept MUST be no part of a configuration (FR13) and MUST change neither a step nor an answer: that MUST be a theorem for every run and every choice of texts. "New Parse Nodes are instantiated for each invocation of the parser" (§5.1.4), so each parse MUST have a Record of its own by which its nodes are told from those of another one. A tree can be as deep as its text is long, and hundreds of bytes for each character: what has it in another form MUST go as soon as it is used, and a run MUST NOT leave an activation behind for each node that an operation goes through without doing anything else.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask deps` (no import of `EcmaEngine` from `Ecma`) | integration |
| FR2 | `theorem Ecma.Machine.TreeTest.delete_errors` | unit |
| FR2 | `theorem Ecma.Machine.TreeTest.nesting` | unit |
| FR2 | `theorem Ecma.Val.reverse_integers` | unit |
| FR2 | `theorem Ecma.Val.visit_interval` | unit |
| FR2 | `theorem EcmaEngine.BytesTest.blocks` | unit |
| FR2 | `theorem EcmaEngine.BytesTest.floats_as_bytes` | unit |
| FR2 | `theorem EcmaEngine.BytesTest.integers_as_bytes` | unit |
| FR2 | `theorem EcmaEngine.DateTest.dates_of_the_standard` | unit |
| FR2 | `theorem EcmaEngine.ListCorrect.concatenates` | unit |
| FR2 | `theorem EcmaEngine.ListCorrect.first_and_last` | unit |
| FR2 | `theorem EcmaEngine.MathTest.integral_numbers` | unit |
| FR2 | `theorem EcmaEngine.MathTest.real_numbers` | unit |
| FR2 | `theorem EcmaEngine.PatternTest.char_sets` | unit |
| FR2 | `theorem EcmaEngine.PrimTest.intervals` | unit |
| FR2 | `theorem EcmaEngine.PrimTest.list_primitives` | unit |
| FR2 | `theorem EcmaEngine.PrimTest.text_primitives` | unit |
| FR2 | `theorem EcmaEngine.TextTest.repeats` | unit |
| FR2 | `TODO primitives_cite_clauses` (each primitive's doc names a clause) | unit |
| FR3 | `theorem EcmaEngine.laws`; `theorem EcmaEngine.TextTest.laws_refuse_wrong_strings`, `theorem EcmaEngine.TextTest.laws_refuse_two_strings_with_the_same_units`, `theorem EcmaEngine.TurnTest.laws_refuse_two_numbers_with_one_value`, `theorem EcmaEngine.ListCorrect.laws_refuse_a_shared_block`, `theorem EcmaEngine.ListCorrect.laws_refuse_a_lost_block` | proof |
| FR4 | `EcmaEngine.LoopTest.the_long_loop_gives_the_same` | proof, unit, conformance |
| FR4 | `suite test262` | proof, unit, conformance |
| FR4 | `theorem Ecma.Lower.lowerCond_implies` | proof, unit, conformance |
| FR4 | `theorem Ecma.Lower.once_is_each` | proof, unit, conformance |
| FR4 | `theorem Ecma.Lower.question_is_the_body` | proof, unit, conformance |
| FR4 | `theorem Ecma.Lower.such_is_each` | proof, unit, conformance |
| FR4 | `theorem Ecma.Lower.Test.host_defined_operations_have_their_default` | proof, unit, conformance |
| FR4 | `theorem Ecma.Lower.Test.lower_evaluation_order` | proof, unit, conformance |
| FR4 | `theorem Ecma.Lower.Test.lower_modification_functions` | proof, unit, conformance |
| FR4 | `theorem Ecma.Lower.Test.lower_shorthands` (one case per shorthand of §5.2.4) | proof, unit, conformance |
| FR4 | `theorem Ecma.Lower.Test.lower_values_from_branches` | proof, unit, conformance |
| FR4 | `theorem Ecma.Machine.childNodes_are_children` | proof, unit, conformance |
| FR4 | `theorem Ecma.Machine.seek_finds_the_first` | proof, unit, conformance |
| FR4 | `theorem Ecma.Machine.seekOne_finds_the_only_one` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.aliases_refer` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.chain_productions` (§5.2 with the text's own examples) | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.closures` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.conditions` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.evaluation_order` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.exclamation_mark` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.implicit_normal_completion` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.in_another_context` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.iterations` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.list_literals` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.outline` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.question_mark` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.record_literals` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.AlgorithmConventionsTest.throw_an_exception` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ArgumentsTest.made_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ArgumentsTest.made_with_fewer` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ArgumentsTest.not_every_parameter` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ArgumentsTest.not_one_function_for_both` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ArgumentsTest.not_the_first_of_a_name` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ArgumentsTest.not_without_an_argument` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ComparisonCorrect.gives_compared` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ComparisonCorrect.not_one_for_another` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ComparisonCorrect.the_standard_has_them` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.DigitsTest.digits_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.DigitsTest.not_another_number` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.JsonTest.found_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.JsonTest.not_into_functions` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.JsonTest.not_the_first_of_the_text` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.JsonTest.not_the_number_alone` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.LoopTest.loops_with_one_question` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.LoopTest.more_elements_than_a_step_looks_at` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.OnceTest.a_guard_stays_in_front` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.OnceTest.names_only_make_lists` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.OnceTest.not_once_for_every_condition` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.OnceTest.others_are_refused` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.PrimTest.missing_arguments` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.PrimTest.rest_leaves_the_last` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.PropertyTest.elements_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.PropertyTest.not_by_the_object_alone` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.PropertyTest.not_every_number` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.PropertyTest.not_on_a_closed_object` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.PropertyTest.not_the_element_alone` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.PropertyTest.written_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.SaySameTest.another_address_says_the_same` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.SaySameTest.not_an_old_one_for_a_new_one` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.SaySameTest.not_two_for_one` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.SaySameTest.not_with_something_else` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.SearchTest.searches_in_one_step_and_in_loops` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.SeekTest.not_does` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.answers_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Arguments.arguments_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Dates.dates_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.hexes_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Json.values_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Keys.index_numbers_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Keys.index_of` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.names_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.names_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.not_another_name` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Numbers.less_is_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Numbers.numeric_is_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Numbers.sum_is_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Points.indices_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Points.points_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Properties.properties_are_written` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Properties.sets_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Properties.writes_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.SaySame.nobody` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.tails_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.the_later_texts_have_dates` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.the_later_texts_have_resources` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.the_standard_has_names` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.the_standard_has_shortcuts` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Turns.turns_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Variables.evaluations_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Variables.references_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Variables.values_are_the_steps` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.ShortcutCorrect.Variables.variables_are_written` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.StoredValuesTest.no_property_has_one` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.StoredValuesTest.no_slot_is_added` (what a property, a variable and an internal slot can have) | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.StoredValuesTest.no_variable_has_one` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TailTest.not_the_last_statement_alone` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TailTest.tails_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TurnTest.calculated_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TurnTest.not_a_point_for_each_unit` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TurnTest.not_false_for_nan` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TurnTest.not_the_number_of_the_sum` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TurnTest.not_the_same_variables` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TurnTest.not_without_resources` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TurnTest.points_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TurnTest.turned_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.TurnTest.turned_both_ways_in_later_texts` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.UntilTest.dates_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.UntilTest.not_by_the_fields_alone` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.VariableTest.found_both_ways` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.VariableTest.not_past_an_object` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.VariableTest.not_without_a_value_nor_to_a_constant` | proof, unit, conformance |
| FR4 | `theorem EcmaEngine.VariableTest.read_and_written_both_ways` | proof, unit, conformance |
| FR4 | `theorem Run.ShortcutsTest.an_amendment_is_noticed` | proof, unit, conformance |
| FR4 | `theorem Run.ShortcutsTest.what_runs_has_the_steps` | proof, unit, conformance |
| FR5 | `xtask axioms`; `theorem EcmaEngine.Test.run_reports_out_of_steps`, `theorem EcmaEngine.PrimTest.generators_resume`; `theorem Ecma.Machine.run_eq`, `theorem EcmaEngine.WalkTest.walks_take_steps`, `theorem EcmaEngine.WalkTest.not_takesSteps`, `theorem EcmaEngine.WalkTest.the_standard's_walks`, `theorem EcmaEngine.WalkTest.walks_are_the_same_runs`, `theorem EcmaEngine.WalkTest.walks_are_one_step`; `theorem EcmaEngine.AlgorithmConventionsTest.parameters` | proof, unit |
| FR6 | `theorem Ecma.Machine.step_spec` | proof |
| FR7 | `theorem Ecma.Machine.Run.deterministic` | proof |
| FR8 | `theorem EcmaEngine.DecimalCorrect.powers_of_ten`, `theorem EcmaEngine.DecimalCorrect.products`, `theorem EcmaEngine.DecimalCorrect.sums`, `theorem EcmaEngine.DecimalCorrect.digits_decided`, `theorem EcmaEngine.DecimalCorrect.digits_rounded`, `theorem EcmaEngine.DecimalCorrect.gives_numbers` (a decimal number with any exponent), `theorem EcmaEngine.DecimalCorrect.profiles_write_out_powers`, `theorem EcmaEngine.BigIntRoom.sum_refuses`, `theorem EcmaEngine.BigIntRoom.product_refuses`, `theorem EcmaEngine.BigIntRoom.power_refuses` (an engine refuses early only what needs all digits), `theorem EcmaEngine.BigIntCorrect.shifts_left`, `theorem EcmaEngine.BigIntCorrect.shifts_right`, `theorem EcmaEngine.BigIntCorrect.profiles_have_large_bigints`, `theorem EcmaEngine.StringCorrect.concatenates`, `theorem EcmaEngine.StringCorrect.joins`, `theorem EcmaEngine.StringCorrect.repeats`, `theorem EcmaEngine.StringCorrect.repeats_within`, `theorem EcmaEngine.DecimalTest.large_powers_are_kept`, `theorem EcmaEngine.DecimalTest.numbers_with_many_digits`, `theorem EcmaEngine.BigIntTest.shifts_by_many_bits`; `theorem EcmaEngine.LimitTest.thrower_spec` (which algorithm throws), `theorem EcmaEngine.LimitTest.limits_are_thrown`, `theorem EcmaEngine.LimitTest.half_done_changes_stop`, `theorem EcmaEngine.LimitTest.errors_depend_on_the_algorithm`, `theorem EcmaEngine.LimitTest.limits_pass_what_never_throws`, `theorem EcmaEngine.LimitTest.critical_sections_are_half_done`, `theorem EcmaEngine.Test.limits_are_profile_parameters`, `theorem EcmaEngine.Test.arguments_are_a_profile_parameter`, `theorem EcmaEngine.Test.tail_calls_are_a_profile_parameter`; `suite test262` (stack overflow tests per profile) | unit, conformance |
| FR9 | `theorem EcmaEngine.Test.machine_stops_on_failed_assert` | unit |
| FR10 | `theorem Ecma.Machine.trace_does_not_change_results`; `TODO` every conformance test run with and without tracing, same observations | proof, integration |
| FR11 | `TODO theorem Realm.snapshot_eq` | proof |
| FR12 | `theorem EcmaEngine.Test.host_defined_calls_go_through_op`; `xtask deps` (no import of `Host` from `Ecma`) | unit, integration |
| FR13 | `theorem EcmaEngine.Test.configurations_are_compared`, `theorem EcmaEngine.Memory.ext` (two stores that say the same are equal) | unit, proof |
| FR14 | `theorem Ecma.Meta.Test.computed`, `theorem EcmaEngine.Test.Kernel.runs_small` (a small concrete run evaluated by `decide` in the kernel); `theorem EcmaEngine.KernelTest.creates_a_realm` (the kernel creates a realm of the whole standard); `theorem Ecma.lower_eq` (and in every build the command kernel_reducible, in EcmaEngine.ReducibleTest: nothing that the machine and the exact model compute with is defined by well-founded recursion) | proof |
| FR15 | `theorem EcmaEngine.Store.forget_eq`, `theorem Ecma.Machine.Again.forget_state`, `theorem Run.Live.state_drop`, `theorem Run.LettingGo.runLettingGo_eq`; `theorem EcmaEngine.ForgetTest.forgets_what_nothing_reaches`, `theorem EcmaEngine.ForgetTest.what_is_gone_is_still_there`, `theorem EcmaEngine.ForgetTest.laws_refuse_a_lost_cell`; `Run.Test262.Test.looks_at_everything_once`; `a_state_that_is_computed_again_is_a_crash`; `suite test262`, in which no run computes a state again | proof, unit, conformance |
| FR16 | `theorem Ecma.Machine.extendedValue_eq`, `theorem Ecma.Machine.isSameByValue_is`, `theorem Ecma.Machine.compareByValue_math`, `theorem Ecma.Machine.compareByValue_lt`, `theorem Ecma.Machine.two_numbers_are_as_before`, `theorem Ecma.Machine.operands_with_a_mathematical_value`; `theorem EcmaEngine.QuantityTest.a_number_is_its_value`, `theorem EcmaEngine.QuantityTest.numbers_are_compared_by_value`, `theorem EcmaEngine.QuantityTest.types_that_ask_how_much`, `theorem EcmaEngine.QuantityTest.arithmetic_by_value`, `theorem EcmaEngine.QuantityTest.functions_of_values`, `theorem EcmaEngine.QuantityTest.infinities_and_nan`, `theorem EcmaEngine.QuantityTest.lists_are_searched_by_value`, `theorem EcmaEngine.QuantityTest.ecma262_keeps_them_apart`, `theorem EcmaEngine.QuantityTest.closures_too`, `theorem EcmaEngine.QuantityTest.not_byValue` | proof, unit |
| FR17 | in every build the command stack_grows_only_in, in Run.StackTest: it names every function that the runner reaches and that calls itself otherwise than at its end; `theorem Ecma.eq_eachOnto`, `theorem Ecma.not_isLoop`, `theorem Ecma.Val.refsLoop_eq`, `theorem EcmaParse.decodeLoop_eq`, `theorem EcmaParse.Lexer.mark_eq`, `theorem Protocol.Json.text_eq` | proof |
| FR18 | `theorem EcmaEngine.Table.found_as_in_the_list`, `theorem EcmaEngine.Table.toList_set`, `theorem EcmaEngine.Table.toList_remove`, `theorem EcmaEngine.Pairs.ext`, `theorem EcmaEngine.Pairs.set_eq`; `theorem EcmaEngine.TableTest.table_is_the_list`, `theorem EcmaEngine.TableTest.not_trusting`, `theorem EcmaEngine.TableTest.not_adding`, `theorem EcmaEngine.TableTest.not_reusing`, `theorem EcmaEngine.TableTest.array_keys_lie_evenly`; for Lists, `theorem EcmaEngine.Index.find_first`, `theorem EcmaEngine.Fits.locate_fst`, `theorem EcmaEngine.Store.locate_eq` (an index finds what is found one after the other), `theorem EcmaEngine.Texts.fst`, `theorem EcmaEngine.Store.characters_eq`, `theorem Ecma.Machine.isAOf_eq`, `theorem Ecma.Machine.Prim.indexIn_eq` (a text is gone through once), `theorem EcmaEngine.CharactersTest.a_text_is_gone_through_once`, `theorem EcmaEngine.CharactersTest.a_write_forgets_one`, `theorem EcmaEngine.CharactersTest.not_keeping_after_a_write`, `theorem EcmaEngine.CharactersTest.not_oneEach`, `theorem EcmaEngine.CharactersTest.not_pastPairs`, `theorem Ecma.Machine.lookFor_eq`, `theorem Ecma.Machine.lookForFirst_eq`, `theorem Ecma.Machine.positionOf_eq`, `theorem Ecma.Machine.containsOf_eq`, `theorem Ecma.Machine.haveDuplicates_eq` (what asks for a key asks the model), `theorem Ecma.Lower.first_is_each`, `theorem Ecma.Lower.same_steps_when_first`; `theorem EcmaEngine.IndexTest.not_trusting`, `theorem EcmaEngine.IndexTest.not_lastAdded`, `theorem EcmaEngine.IndexTest.not_fromTheStart`, `theorem EcmaEngine.IndexTest.an_index_stays_with_its_list`, `theorem EcmaEngine.IndexTest.lists_without_an_index`, `theorem EcmaEngine.IndexTest.not_keeping_other_keys`, `theorem EcmaEngine.IndexTest.loops_that_go_to_the_first` | proof, unit |
| FR19 | `theorem Ecma.Machine.Trees.parse_eq`, `theorem Ecma.Machine.runKeeping_eq`, `theorem Run.keepingPiece_is_a_piece`, `theorem EcmaParse.Parser.loop_eq`, `theorem Ecma.Machine.Walk.Of.cost_spec`; `theorem EcmaEngine.TreesTest.a_text_is_found_again`, `theorem EcmaEngine.TreesTest.a_refused_text_is_not_kept`, `theorem EcmaEngine.TreesTest.what_stays`, `theorem EcmaEngine.TreesTest.one_text_has_two_trees`, `theorem EcmaEngine.TreesTest.not_byTextAlone`; `EcmaEngine.WalkTest.deep_trees_are_counted`; `suite test262/staging/sm/RegExp`, whose patterns have 16 million digits | proof, unit, conformance |

## Decision log

### DEC-1 — A step machine over a lowered program, not a big-step evaluator

A small-step machine over lowered code makes generators, async functions and jobs ordinary configurations rather than special cases, gives the debugger and step coverage (spec 010 FR8) for free, and keeps the step function total. A big-step evaluator was rejected: it needs fuel threaded through every call and makes suspension (yield, await) a second mechanism. ecma-formal uses this shape. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Laws as the interface between the machine and models

The machine is proved against laws, not against one model, so L3's faster model (spec 032) reuses every result about the machine once it proves the same laws. Accepted by vjeux, Dec 28 2026.

### DEC-3 — An abstract host seam, first-order and kernel-reducible

`Ecma` imports nothing (spec 003 FR2), so the machine cannot name spec 014's types. The machine owns a small seam (`HostOps`) that spec 014's `Host.Host` fills; host operations are atomic and multi-step host behavior lives in the program (FR12); effects and causes live in the host state, so "the machine changes the host state only through `op`" carries most effect proofs (spec 014 FR10); configurations are first-order (FR13) for the checker; and the whole path is kernel-reducible (FR14) because certificates and the M1 theorem are checked by kernel evaluation. Proposed by the check agent; coordinator's decision, Dec 28 2026.

### DEC-4 — An error at a limit comes from the innermost algorithm that can return one

The standard has no limits, so its steps don't say where an implementation reports one, but programs see it: after `'x'.repeat(2 ** 53)` or `1n << 2n ** 70n` an engine goes on with a `RangeError` that the program can catch. The coordinator asked on Dec 28 2026 that each profile throws what its engine throws, instead of stopping.

The machine gives the error to the innermost activation of an algorithm that is declared to return a Completion Record; those above it, which are not, end without a result. No text is changed for it. Three things follow:

- **`!` lets the error through.** The text says with it that its own steps never throw, which stays an assertion for every other error. The Completion Record of an error at a limit has the limit's name as its [[Target]], and there it can be told apart (`Ecma.Machine.thrownAt`).
- **Nothing is left half done.** Where an activation in between has pushed an execution context or entered a critical section, the run stops with the limit's name, as it does for a limit without an error in the profile. This is decided from the steps of each algorithm by itself, so it doesn't see what an operation that it called has changed before. A search of the transcription found one operation that changes something, makes a String or a BigInt after that and returns no Completion Record: `SetFunctionName`, whose function is new then and known to nobody else.
- **Limits of ours stay stops.** What only this representation can't hold, such as a Data Block of more than 33,554,432 bytes, has a name of its own and is never thrown: the engine has a value there.

Changing the operations of the text to return Completion Records was rejected: 45 of the 100 algorithms that make a String or a BigInt are not declared to, and their callers would all have to be corrected.

### DEC-5 — A value that is not in memory is computed again, and the store stays equal

The four longest runs of test262 needed 13 to 17 bytes for every step, 53 GB for one of them, because the store never lost a value. The usual cure is a collector that removes what can't be reached. Its proof would have to say that no step reads anything else, for every primitive and every instruction, and each new primitive would have to add to it.

Instead, a value that goes out of memory leaves a function behind that computes the state again: the changes since the start of the request, each with the choices that it took. A run is a function of these (FR7), so the store is *equal* to the one before. That is one law (`Ops.forget`), and no theorem about steps, primitives or programs has to know of it. The search for what can be reached decides only what is worth keeping: a mistake in it costs the time of running again, is counted, and is reported as a crash of the test, but it can't make an answer wrong.

Two maps of cells are therefore the same store when they say the same at every address (a quotient), whatever is in memory. The coordinator agreed on Dec 29 2026: "A forgotten cell that recomputes itself from the run's start keeps the store equal, and a wrong reachability search costs only time … so correctness never rests on it."

### DEC-6 — Each algorithm says whether its text has Numbers and mathematical values together

Raster-images found on Dec 29 2026 that "If _w_ is zero" never held in a web text: _w_ was a Number and zero a mathematical value, and the two are never the same value. Nothing told, since a question with the answer no is no fault.

The switch is in each algorithm and not in the program, because ECMA-262 and the web's standards are linked to one program (spec 010 FR11): a switch for all would have hidden such mistakes in ECMA-262's transcription, where a mixed operator is an editorial error that has to stop the run. Lowering makes other instructions of the sentences concerned, so the code of ECMA-262's algorithms is the same to the last instruction.

An infinity in arithmetic goes on where the result is defined: §5.2.6 defines the operators for extended mathematical values, and Web Animations has "min(max(_current time_ / _end_, 0), 1)" with an end that can be infinite. Rounding is the matter of the place where an IDL value is made (Web IDL §3.2). Notation agreed on both.

### DEC-7 — A table of properties is no part of what an object is

The properties of an object were a list, and an Array of 16,384 elements needed as much time to find one of them as for everything else together. A search tree or a hash table in its place would have made every proof about properties one about trees, and two objects with the same properties could have been different values.

So there are two layers. What the pairs *are* is the list, in the order in which the keys were added, and `lookup`, `write` and `erase` say what happens to it; the laws and all theorems speak of that. How they are *kept* is a quotient: a list for up to 16 keys, and above that the same pairs with an index from the hash of a key to their numbers. Two that have the same pairs are equal, whatever they are kept in (`Pairs.ext`). A pair counts only when looking for its key finds it, so an index needs no invariant, and no proof goes along with the data.

The kernel stays with the list. Only compiled code goes over to a table, by a theorem that both are the same (`Pairs.set_eq`). So the literals of the checker (spec 050 FR10) have one form.

### DEC-8 — An index of a List is no part of a store

The entries of a Map are a List, and "For each Record { [[Key]], [[Value]] } _p_ of _M_.[[MapData]], do" goes through all of them for each question about one: 10,000 keys took 93 seconds, a class with 8,327 private names up to two minutes. The List itself is the text's, and steps append to it, replace in it and go through it. So it stays as it is, and what is known of where it has a key is kept beside it.

- **What is asked.** Three kinds of sentences look for an element by its key: "For each …, if its [[Key]] is …, return", "contains an element such that its [[Key]] is …", and "contains _x_". Which condition is of this kind can be read off it (`Test.byKey?`). The model answers for all of them (`Ops.locate`): the first position from a start on whose element has that key, which is a field of the element or the element itself. By law that is what one finds in going through the List, so it is no new power of a model.
- **What is known.** The second question about a List makes an index from the hash of a key to positions. An index only has to be complete: it may name positions that have another key by now, since each is looked at again. So an entry whose key becomes ~empty~ needs no change, and a write that could make an index incomplete throws it away.
- **Where it is.** Beside the cells of the store, in a `Squash`, with the proof that it fits them. Any two of these are equal, so two stores with the same cells are equal whatever has been asked of them (FR13), and no proof about stores speaks of indexes. The kernel's definitions never make one; those that compiled code has are proved to give the same store.
- **What a step does.** A loop that asks for a key and returns with the element goes to it in one step (`Instr.first`), so no local holds the elements that are left. A question that needs a call to get the List it compares with gets that List once (`Lower.searchOnce`).
- **The characters of a text.** A regular expression asks two things of a whole text for each of its places: whether the List has nothing but characters (§22.2.2.2, step 1.a), and which character was obtained from a code unit (§22.2.7.2). A search of 484,046 characters had not ended after 17 minutes. Both are functions of the elements (`Ecma.charactersOf`), and the model answers them (`Ops.characters`). The store remembers beside its cells the largest character of a long List and how far the last question came, and goes on from there; a write to the List forgets it.

An index in the cell of the List was the other way. It would have made every law about Lists one about indexes, too, and a List that a run suspends, copies or compares would have carried its index along.

### DEC-9 — An answer in place of the steps, for what is asked again and again

An identifier's name is a StringValue (§13.1.2), and each evaluation of the identifier asks for it: IdentifierCodePoints goes over the characters one by one, CodePointsToString again. That took 40 steps and more for a character, and half of the steps of a short loop. The early errors of a program ask for the same names many times over.

- **What there is.** An algorithm can have a function that knows its result (`Proc.shortcut`, `Ecma.Machine.Shortcut`). A call asks it first. With an answer the call is over in that step; without one the steps of the text begin. So a function need not know everything: it can leave out whatever is rare or hard to prove, such as a tree that no parser makes.
- **What has to hold.** What it answers is what the steps return, for all arguments, stores, hosts and models, and what was in the store is afterwards as the function leaves it, but for the addresses of what is new (`SaySame`). An answer may also read what every running program can, the Agent Record: %Symbol.iterator% is there. `EcmaEngine.ShortcutCorrect.answers_are_the_steps` says so of every entry in `Lower.shortcuts`, about the program without shortcuts (`Program.plain`), so that no shortcut is right only because of another one.
- **For which programs.** Lowering goes by the name of an algorithm alone, and Annex B or a later text can amend the algorithm. So `Run.ShortcutsTest.what_runs_has_the_steps` compares the steps in every program that the runner makes, as it is linked with a host and lowered, with those of ES2026 that the proof runs, and for dates with those of the texts after it, unless the program has no dates. The same holds for the comparisons that are expressions. A text that amends one of them does not build until its steps have a proof of their own.
- **Whole syntax-directed operations.** IsInTailPosition (§15.10.1) asks HasCallInTailPosition of the whole body of the function for each call that runs in strict mode code: a function with 80 calls cost 862,000 steps in ten runs, 60 percent of them for that. That operation has a rule for 127 alternatives, and a later text changes some. So the function for it has no copy of the rules: it reads the form of each one from the program (`Form`: "Return *false*", "Return this operation of |Statement|", one question after the other), and the proof is about the forms. A rule of another form has no answer, and its steps run. What such a function reads is the text itself, so a text with other rules needs no new proof (`EcmaEngine.TailCorrect`). A list of statements can also be asked whether it has a declaration with `using` (the draft after ES2026); both questions go over the same list and are asked in one go, or the time would grow with the square of its length.
- **What is counted one by one.** CalendarDateUntil (Temporal) finds the years, months, weeks and days between two dates by adding one more until it is past the other date, and asks for each a few hundred steps. The last day that there is is 200 million days after the first: 28 runs of test262 that ask for such a distance do not end within a billion steps, and two tests more take two billion steps and 41 minutes in each mode. How often one more can be added follows from the two dates, and the function works that out for dates of the ISO 8601 calendar (`IsoDate.countTo`). `EcmaEngine.UntilCorrect` goes through the 34 algorithms that the text calls for it.
- **When two answers say the same.** Which address a new Record, List or object has is no matter: the steps make other Records first, and the text never asks for an address, only whether two values are the same one (§5.2.8). So two answers say the same when a relation between addresses makes one of the other (`EcmaEngine.SaySame`): what was there is related to itself, an address to one address at most in both directions, and where related addresses are there is the same, but for the related addresses in it. What isn't related is nobody's: nothing that was there leads to it, nor does the answer (`SaySame.nobody`). With that one definition an answer can be many new things with each other in their slots, made in another order than the steps make them (`Agree.news`). The head of the module says what is to be shown for a new shortcut. A weaker relation would take two objects for one, an old object for a new one, or a new one with something else in it (`EcmaEngine.SaySameTest`).
- **Variables.** Evaluating an |IdentifierReference| (§13.1.3) looks for the Environment Record that has the name and makes a Reference Record of it, and GetValue and PutValue (§6.2.5.5, §6.2.5.6) take that apart again. In a loop that fills an array this was 38 percent of all steps. The functions for these and for GetIdentifierReference (§9.1.2.1) know what happens when each Environment Record on the way is a declarative one or that of a function, the variable has a value, and what is written to can be written to. The object of a `with` statement, the global object and what a module imports are asked by the steps, and whatever throws is thrown by the steps. `EcmaEngine.VariableCorrect` runs the ten algorithms that the text calls for it.
- **Properties.** `o.x = v` goes from PutValue to the object's [[Set]] (§10.1.9), up its prototypes and back to its [[DefineOwnProperty]] (§10.1.6.3); for `a[i] = v` the steps also write the Number as a String (§6.1.6.1.20), parse that as a Number again (§7.1.7, §7.1.4.1) and look at the length of the array (§10.4.2.1). That took about 400 steps, and every property escape of test262 does it 1,114,112 times. The functions for PutValue and for the ordinary [[Set]] know the answer when the object and those above it have the ordinary internal methods, or it is an array and only its [[DefineOwnProperty]] is another one, no setter is on the way, and what is written to can be written to. A key can be a String, a Symbol, or a Number that is an integer below 10^21 and not negative. The number that a key of an array is comes from the program's parser, as in the steps: no theorem says yet which tree the parser finds for a decimal number. The length itself, Proxies, typed arrays, `arguments`, primitives and `super` are asked by the steps, and whatever throws is thrown by the steps. `EcmaEngine.KeyCorrect` and `EcmaEngine.PropertyCorrect` run the 49 algorithms that the text calls for it.
- **Numbers.** `i < n` and `i++` ask what kind of values there are (§7.2.12, §7.1.3), and then whether a Number is *NaN*, an infinity or a zero (§6.1.6.1.12, §6.1.6.1.7), before anything is compared or added. The functions for IsLessThan, ToNumeric, ToNumber and Number::add know the answer for Numbers, and leave everything else to the steps. Each Number is there once in every model (`Laws.numView_inj`), so what the laws say of a sum says which Number it is (`EcmaEngine.NumberCorrect`).
- **The next turn of a loop.** `for (let i = 0; …; …)` has variables of its own in each turn: CreatePerIterationEnvironment (§14.7.4.4) makes an Environment Record and calls three methods for each variable. The function does to the store what these steps do to it, one change after the other, so that both leave the very same store, address for address, and nothing has to be said of what is alike. It knows up to 16 variables that have a value, in a declarative Environment Record. In the texts after ES2026 a new Environment Record has a list of resources besides (NewDeclarativeEnvironment has a line more): the function reads from the program whether it has, and the proof is for both (`EcmaEngine.TurnCorrect`).
- **The code points of a String.** A match with the flag `u` or `v` makes a List of them (§11.1.5) and counts them up to the end of the match again (§22.2.7.5), with a Record for each (§11.1.4). The functions for StringToCodePoints and GetStringIndex know the answer for every String, also where a surrogate has no other half (`EcmaEngine.PointsCorrect`). ToUint32 (§7.1.7) knows it for the text of an array index, which the steps write and parse to find out whether a key is one.
- **The number of hexadecimal digits.** `\u{…}` can have any number of digits, and MV of |HexDigits| (§12.9.3.1) calls itself for all but the last one: 16 million digits are as many activations at once. The function for the rule reads the digits, and knows the number when at most 1,024 of them are left without the zeros in front. The steps of this rule are those that the name of an identifier needs, too, and the proof is the same one (`EcmaEngine.NameCorrect`).
- **The value in a part of a JSON text.** `JSON.parse` with a reviver looks for the literal in each part of the text (ShallowestContainedJSONValue, §25.5.1.1.2), level by level, and at each node it asks Contains for seven nonterminals (§8.5.1). An element of a list is 22 nodes above its number, and the grammar nests a list as deep as it is long, so each of these questions goes over all of it: a text of 19 KB took 126 million steps. Contains of a node says whether one of those below is an instance of the nonterminal, unless one has a rule of its own. The function reads from the program whether any node of the tree has such a rule, and answers all seven questions with one look when none has, as in every JSON text. `EcmaEngine.JsonCorrect` proves what Contains returns for such a tree, and goes through the two loops with it.
- **The arguments object of a function.** A call of a function that is not strict and has simple parameters makes an object of the arguments, one more with a getter and a setter for each parameter that got one, and a function for each of these (CreateMappedArgumentsObject, §10.4.4.7), whether the function ever looks at `arguments` or not. For two parameters that took 938 steps, a fifth of the time of test262's runs. When the parameters are names alone, what is in these objects is known before: the function makes them in one step, and `EcmaEngine.ArgumentsCorrect` runs the algorithms and the rules of BoundNames (§8.2.1) that the text calls for it. Both sides make as many objects, with the same in them and in each other's slots, in another order. Parameters with patterns, initializers or a rest are left to the steps.
- **An answer that changes something.** PutValue changes a variable or a property. Then every place that was in the store is afterwards as the steps leave it, or has the related addresses in it. The steps can have made more. Neither the answer nor any such place refers to an address that wasn't known before, from the store or from an argument (`Known`). So nobody has what they made, as long as everything that is known is in the store (`SaySame.nobody`). No law of a model says that it is, and that it holds in every run isn't proved.
- **What no step can tell.** The steps make Lists on the way that nobody has afterwards; a run with an answer doesn't have them. Two Strings with the same code units are one String in every model (`Laws.strUnits_inj`), however it keeps them.
- **Where it is.** In the lowered program, by the algorithm's name, and not in the runner: the number of steps is a part of what a run is (FR5), so the kernel and compiled code have to count alike.

A second transcription of the algorithm, written to be fast, was the other way. It would have been a second text to hold against the standard; here the only text is the standard's, and the function next to it is proved.

### DEC-10 — What was parsed is kept beside the run, with its proof

test262 asks each of 870 built-in functions for its text and matches that with two patterns of 7,535 and 9,113 characters. Each pattern was parsed again for every function, and that was nearly all of the 40 minutes that the test took. Four runs parse a pattern of 16 million digits twice and needed 19 GB.

- **Where the texts are.** Beside the run, as the algorithm is that it is in, and neither in the configuration nor in a model: no step and no law speaks of them. A kept text is a Record of the goal symbol, its parameters, the kind of code, the text, the tree, and the proof that the parser gives this tree for these. So whoever finds one has the parser's answer, and no search, no limit on how many there are and no order of theirs can make an answer wrong. `runKeeping_eq` says that a run with any texts at all is the run.
- **Which ones.** The last 256 that have at most 65,536 code units together, and the last one that is longer than that. An element of a String is found by parsing its index (§7.1.21, §10.4.3.5), so a loop over a String asks for a text in each of its turns; what is asked for again goes last.
- **What computes a state again** (DEC-5) has no texts and parses each of them: it would keep them in memory otherwise as long as the run.
- **Memory.** A text that is one token is a tree as deep as it is long, and the parser makes it in three forms: as its engine holds it, as Parse Nodes, and once more when a restriction looks at the token first. Each form goes before the next one is whole. What goes along such a tree does it in a loop with a theorem that it is the definition (FR17); an operation such as Contains, which finds nothing in it, only counts its steps there (`Walk.cost`), and a piece of a run that would end in the middle of that goes on to the end of it. A digit takes about 900 bytes at the most, where it took 1,250.

A table of trees in the store was the other way. The store would have had a part that no algorithm speaks of, and every law about stores an exception for it.
