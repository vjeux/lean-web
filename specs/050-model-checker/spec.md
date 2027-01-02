**ID**: `050-model-checker` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: checker · **Builds on**: spec 001, spec 014, spec 041

# Model checker

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Explore the runs of a program in its scenario: every choice the scenario allows, within its bounds, checking every property on the way; stop at the first violation with the shortest trace, or finish and say what was covered. Over finite domains a finished search can become a theorem (FR10). The checker explores runs of the same machine that proofs talk about (spec 001 FR6); it is written in Lean and compiled.

## Terms

- **State**: a configuration of the machine (spec 011) at a point where the next step needs a choice (spec 014 FR3), or where the run is over. The search tells states apart by their canonical form (FR5).
- **Fingerprint**: a hash of a canonical state.
- **Search**: breadth-first by default (shortest traces), depth-first with iterative deepening, or random simulation (FR7).
- **Maximal run**: a run that is over, that never ends, or that stays where it is because nothing more is chosen (FR9).
- **Monitor**: what a property remembers of the past (whether the first half of a `leadsTo` has happened, which waiting work descends from an event). It is part of the state.
- **Lasso**: a run made of a prefix and a cycle that repeats for ever.

## The shape in Lean

```lean
namespace Check

/-- What the search explores; the JavaScript machine in a scenario is one (`Check.Machine.system`). -/
structure System where
  State   : Type
  Choice  : Type
  choices : State → List Choice                -- the scenario's, within its bounds (FR3)
  next    : State → Choice → Next State        -- the next state, or why the run cannot go on
  bad     : State → Bool

/-- What a canonical form has to satisfy (FR5). -/
structure System.Canonical (sys : System) (key : sys.State → K) : Prop

inductive Result (sys : System) where          -- Annex A
  | pass (counts : Counts)
  | violation (trace : List sys.Choice) (state : sys.State) (counts : Counts)
  | stuck (trace : List sys.Choice) (why : String) (counts : Counts)
  | cut (depth : Nat) (counts : Counts)

theorem sound (hkey : sys.Canonical key) (h : search key kind bounds start = .pass counts) :
    ∀ s, sys.Reachable start s →
      sys.bad s = false ∧ ∀ ch ∈ sys.choices s, ∃ t, sys.next s ch = .state t
```

## Requirements

### What a search says

- **FR1 — Same machine.** The checker MUST explore runs of `Machine.Step` (or of a layer covered by its simulation theorem, spec 001 FR7), and every state it visits MUST be a configuration reachable by those runs from the scenario's start.
- **FR2 — Soundness of a pass.** `theorem Check.sound` MUST state: if a search finishes without a violation, then every run within the reported bounds (choices from the scenario's domains, depth, events) satisfies every checked safety property. A search cut by a bound MUST NOT report a finished pass (spec 041 FR9). The search looks at a run only where it pauses, so what breaks and is whole again between two pauses is not seen: a property is checked in the middle of a task too when a break of it lasts to the next pause (`Check.Machine.Lasting`: an effect in the log, a reported error), and a report MUST say of every other property that it holds where the run pauses, and not more. A check file MAY ask for more pauses, after every task or after every job; each is a state with one way on, which takes nothing from the choice stream.
- **FR3 — Valid choices only.** The checker MUST generate, at each state, exactly the choices `Host.choose` accepts there within the scenario's bounds (spec 014 FR3), so it neither misses runs nor explores impossible ones; a theorem of each environment states it (`Web.choices_complete`). A kind of choice that cannot be listed (`now` for the wall clock, `random`, `collect`, `value`) takes the values that the scenario names, or a default domain that is printed as a bound (Annex B), so a pass is about those values. The answers that a text allows (`openPoint`), and the writes that a racing read may see (`memory`), MUST all be tried unless the scenario narrows them.
- **FR14 — Four ways to end.** A search MUST end in one of the results of Annex A, and only `pass` is a pass. A run that cannot go on (its step budget is used up, a limit, a failed assertion, something `unsupported`) is `stuck`, with its trace, unless a violation is found first; the search MUST NOT leave that run out and go on, unless the check file allows this stop by name (spec 041 FR9), and then the report counts such runs. Memory or time that runs out, and an interruption by the user, are bounds: the result is `cut`, with the depth that is covered whole. `theorem Check.search_spec` MUST say in one statement what each of the four says.
- **FR15 — Runs that wait for ever.** A run in which work is left and nothing can go on (a promise that nobody can settle while a call waits for it, `Atomics.wait` without a waker, locks taken in opposite orders) is a deadlock. The checker MUST find them on request and in every check of `linearizable`, and report what waits and what it waits for. A page that is idle, and a run that is over, are none. Node reports one kind itself, a top-level `await` that nobody can settle, with exit code 13; that is an end of the program (spec 021 FR8).
- **FR16 — Bounds.** Every bound MUST be one of Annex B, with a name, a default and a unit, MUST be printed (spec 041 FR7), and when it is reached MUST do what Annex B says: end the search as `cut` or `stuck`, narrow the scenario (which makes it a part of what a pass says), or change to fingerprints. Raising a bound MUST NOT turn a violation into a pass: every run within a bound is within any larger one (`theorem Check.larger_bounds_keep_violations`).
- **FR20 — What is not there is refused.** A mode, a reduction, a bound or a kind of property that the checker does not have MUST be refused by its name before the search starts, as something skipped (spec 041 FR9), never ignored. A reduction whose conditions do not hold for a scenario is left out, and the report says so.
- **FR4 — Shortest traces.** In breadth-first mode the trace reported for a safety violation MUST have the fewest choices among violating runs within the bounds. Where a reduction does not keep this (Annex D), the report MUST NOT call the trace the shortest.
- **FR13 — Coverage and progress.** The checker MUST print the number of states, distinct states, depth, the queue, and at the end which actions, events and responses were never taken (a sign of a scenario that cannot reach what it should). It MUST also say at the end which open points and which domains it tried with how many values, which reductions it used, the mode, the number of cores, and for a property about effects how many effects of its kind the runs had: a property that no run could have broken is reported as such. While it runs it MUST print the counts at least every ten seconds.

### Which runs, and in which order

- **FR7 — Modes.** The checker MUST support breadth-first search, depth-first search with iterative deepening, and random simulation with a seed (for spaces too large to finish, reported as such: simulation never reports a finished pass).
  - **Breadth-first** keeps every distinct state, and finds shortest traces.
  - **Depth-first with iterative deepening** keeps the states of one path, and optionally a table of finished states. A state in that table counts as finished only for the number of choices that were left when it was explored: one that is reached again with more left MUST be explored again. It is a pass only when a whole round cut no run.
  - **Random simulation** takes each choice evenly among the allowed ones, or by weights that the check file gives to kinds, with SplitMix64 started at the seed, so that a seed gives the same choices on every machine. It reports the seed, the number of runs and their lengths, and the kinds never taken. A trace that it finds is shortened by leaving out choices while the rest replays to a violation, and is not called the shortest.
- **FR17 — Following a given run.** Besides searching, the checker MUST:
  - replay a choice stream (FR8);
  - decide whether an observation is one that the program can give: a search for a run whose observation, compared as spec 001 FR3 says, equals the given one in every part that this one has (a browser's has no causes and no steps, and the report names what is missing), cutting every branch whose log is no beginning of it. It serves browsers (spec 004 FR19), models of libraries (spec 033 FR4) and recorded runs. *Yes* comes with the choices, *no* only from a finished search, and anything else is *not known*;
  - list, for a bound, every distinct observation of a program, which the engines' and browsers' outputs are compared with.
- **FR5 — Canonical states.** Before fingerprinting, the checker MUST put states in canonical form: unreachable objects removed, object and timer identities renumbered in a fixed traversal order from the roots (spec 032 FR7), so states that differ only by allocation order are one state. `theorem Check.canonical_sound` MUST show that the properties the checker handles cannot tell a state from its canonical form. Annex C lists everything that a canonical form may forget or rename, with the condition for each; whatever is not in it stays. Each part comes with its own proof of `System.Canonical`, and a part without one MUST NOT be used.
- **FR6 — Reductions with proofs.** A reduction (partial-order reduction over tasks whose footprints, read and written locations and effects, do not overlap; symmetry over values the user declares interchangeable; starting all runs from a snapshot after the page or program has loaded) MUST land with its theorem that a property violated in the full search is violated in the reduced one (spec 002 FR3). Annex D has the conditions of each and the properties it keeps. Each can be switched off by name, and `reductions_same_verdict` runs the examples with and without.
- **FR11 — Parallel search.** The checker SHOULD run on several cores with a sharded fingerprint set; results MUST be the same as the single-threaded search (the same verdict; in breadth-first mode a trace of the same length). The numbers of states and of distinct states of a finished search, and its depth, MUST be the same too. Where several violations have the shortest length, the one reported MUST be the first in the order of choices, whatever the number of cores.
- **FR12 — Fingerprint collisions.** A fingerprint collision can hide a state; the checker MUST use fingerprints of at least 128 bits and MUST report the probability bound of a missed state, as TLC does, or keep full canonical states when asked (`--exact`). The hash MUST be drawn by a seed from a family in which two different states collide under at most a proved share ε of the seeds (a polynomial whose coefficients are the words of the state and their number, over a prime field with more than 2^128 elements, taken at the seed: ε is then the most words that a state has, and one more, over the size of the field), so that the bound needs no belief about the hash. A search follows the exact one until the first collision, so for every *n* the chance that it finishes with at most *n* distinct states and has missed one is at most ε · *n*(*n* + 1) / 2: `theorem Check.collision_bound`, as a count of seeds. The seed is drawn for each run unless one is given, and is printed. A pass with fingerprints proves nothing by itself: `theorem Check.sound_of_no_collision` takes the absence of a collision as its hypothesis, and only `--exact` searches and certificates (FR10) become theorems. The default is exact states up to a number that Annex B names, and fingerprints beyond.

### Properties

- **FR18 — A way to check every shape.** Every shape of spec 051 FR8 and every property of spec 041 FR3 and FR8 MUST have the check that Annex E gives it, as a theorem from what the check tests to the shape's statement. A property is checked by a monitor over states and effects, so that all properties of a check file are checked in one search. When one of them is broken the search stops, and the report says of each other one how far it was checked; asked to go on (`--all`), the search gives every property a result of its own, each violation with its shortest trace. The functions of a check file (an `invariant`, a predicate) run on the machine on a copy of the state, whose changes are thrown away; one that logs an effect, needs a choice, throws or does not end is an error of the check file with its name, not an answer.
- **FR8 — Traces replay.** Every reported trace MUST be its choice stream (spec 014 FR7), and the checker MUST replay it on L0 (with real libraries when L4 models were used, spec 033 FR3) before reporting it (spec 005 FR7). A trace that does not break the property when it is replayed MUST be reported as an error of the checker or of the layer it ran on, with exit code 30, or as a behavior that only the model has (spec 033 FR3), and never as a violation.
- **FR9 — Liveness.** Temporal properties (`eventually`, `leadsTo`, spec 041 FR3) MUST be checked by finding fair cycles in the explored graph, with the fairness assumptions the check file names; a violation is reported as a lasso (a prefix and a cycle).
  - A violation is a maximal run that is fair and does not have what was asked. So it is a cycle, or a state in which the run may stay: one where it is over, or where no assumption asks for any of the choices that are left. The second kind is reported as "nothing happens after this", and is the usual one, since nothing says that a user ever clicks.
  - The assumptions are those of spec 014 FR13 and nothing else. Each is weak fairness (what can go on for ever is not passed over for ever) of the choices that it names; strong fairness (what can go on again and again) only where a check file asks for it for an action of a plain module.
  - Fair cycles are found among the strongly connected components of the graph of canonical states with the monitor's state, each checked against every assumption, components inside components included for strong fairness.
  - A pass needs the whole graph, so a search that is cut can only report a violation. The graph MUST be finite, which needs the clock's part of Annex C; a scenario in which it is not is `cut`.
  - `always(eventually(p))` and `eventually(always(p))` are in it. `theorem Check.lasso_is_a_run` and `theorem Check.liveness_sound` state both directions.
- **FR19 — Candidate invariants.** For spec 051 FR7 the checker MUST test whether a predicate is inductive: from every state of a given set that satisfies it, each choice leads to one that does. The set is that of the reached states, for which a failure is a violation of the candidate, or one that the harness's domains generate, whether reached or not, for which a failure is a counterexample to induction: a state, a choice and the next state. The two MUST NOT be mistaken for each other in a report.
- **FR10 — Certificates.** When every domain of a scenario is complete (unions of literals, booleans, finite enumerations) and the search finishes, the checker MUST be able to emit a certificate (the set of canonical states, or an inductive invariant) and a Lean theorem that the kernel checks from it: `theorem Check.certificate_sound` (the prototype's `certOk_sound` generalized). Large certificates use representations the kernel can check in time (sorted arrays and binary search, or a decision diagram); `native_decide` is never used (spec 005 DEC-1). Annex F has the forms. Nothing that wrote a certificate is trusted: a wrong one is a theorem that the kernel refuses. The theorem's statement MUST have the bounds of the scenario in it, so that a pass over a narrowed domain is not read as one over all values.

## Annex A — Results

| Result | What it says | Theorem | Exit code (spec 041 FR10) |
|---|---|---|---|
| `pass` | every run within the scenario and its bounds has every property, and none gets stuck | `Check.sound`, and `Check.liveness_sound` for temporal properties | 0 |
| `violation` | this run breaks this property; in breadth-first mode none with fewer choices breaks any | `Check.trace_replays`, `Check.shortest`, `Check.lasso_is_a_run` | 10; 11 for a built-in property |
| `stuck` | this run cannot go on, and why; nothing is said of the others | `Check.stuck_replays` | 12; 11 when a task used up its steps, which is a built-in property (spec 041 FR8) |
| `cut` | a bound was reached; no run of at most `depth` choices breaks a property | `Check.cut_sound` | 13 |

A simulation without a violation, and a depth-first search that cut a run in its last round, are `cut`; a simulation's depth is 0, since it covers nothing whole. An answer *not known* of FR17 is `cut` or `stuck`. A deadlock (FR15) is a violation of the property that asked for it.

## Annex B — Bounds

| Bound | Unit | Default | When it is reached |
|---|---|---|---|
| `choices` | choices in a run | 100 | `cut` |
| `states` | distinct states | 100,000 | `cut` |
| `steps` | steps of the machine between two choices | 10,000,000 | `stuck`: a possible infinite loop |
| `memory` | bytes of the checker | what is free when it starts, less an eighth | `cut` |
| `time` | seconds | none | `cut` |
| `events` | how often each user event may happen | 1 | narrows the scenario |
| `calls` | calls of one function that run at once (`linearizable`) | 2 | narrows the scenario |
| `domain` | values tried for a parameter (spec 041 FR2), a random number, a time of the wall clock, a value of an open domain | spec 041 FR2's; a random number: 0, 2^63 and 2^64 − 1; the wall clock: the time the run starts at plus what the monotonic clock shows | narrows the scenario |
| `collections` | how often the collector may take something, unasked | 0 | narrows the scenario |
| `agents` | agents that live at once | none | `cut` |
| `exact` | distinct states kept whole before fingerprints are used | 1,000,000 | fingerprints, said in the report |
| `runs`, `length` | runs of a simulation, and choices in each | 1,000 and 100 | the simulation ends |

## Annex C — What a canonical form forgets

| What | Because | Only if |
|---|---|---|
| objects, records and lists that nothing reaches from the realm, the execution contexts, the queues, the work that waits and the host's state | no step can read them | nothing watches them: what a `WeakRef` or a `FinalizationRegistry` points to stays in the form. An entry of a weak collection goes with its key |
| the numbers of objects, symbols, tasks, timers, requests and steps in parallel | they are names; choices that name them are renamed with them | nothing reads the number itself; a timer's handle is a value that a program sees, so it stays, and so does the counter that gives the next one |
| the effects log, the step counter | a program cannot read them, and the monitors have taken what the properties need | FR18's monitors are in the form |
| causes that no waiting work remembers; of the others all but which of the property's events they descend from | `causedBy` asks for nothing else | the property names its events beforehand |
| the clock, for the time left of each timer and deadline | what fires when depends on the differences | no program in the run has been given a time, and none will be: the run stops when one asks |
| tombstones of `Map` and `Set`, spare capacity, the shape of the store's trees | no operation shows them | no iterator that is still in use points into the list |
| the order between tasks of different queues | a choice names a queue, and the first task of it goes | nothing else in the state counts on that order; a priority is part of its queue (spec 020 FR26) |

The search goes on from the first real state of each canonical form, so a trace is a choice stream from the real start and replays without renaming.

## Annex D — Reductions

| Reduction | Conditions | Keeps | Shortest traces |
|---|---|---|---|
| Partial order | in a state, some of the choices may stand for all when: whatever can happen before one of them is taken writes nothing that they read or write, and reads nothing that they write, where whether a choice is allowed counts as something that it reads; no cycle leaves a choice out for ever; for a predicate over states, none of them changes what it reads; and where a property looks at the order of effects, logging counts as writing | whether an effect of a kind with a cause is ever logged, an error ever reported, a run ever stuck, each of which belongs to one step; predicates over states; liveness only with a theorem of its own | no |
| Symmetry | the check file names values that are interchangeable; the program treats them alike, which is proved from its form (it takes no order, no text and no arithmetic of them) | every property that treats them alike | yes |
| Snapshot | the runs share a prefix without a choice, or with choices that the scenario fixes; the state after it is stored with the hash of its input and versions | everything | yes, the prefix is part of the trace |
| Joining steps that cannot be told apart | agents: a step that touches nothing shared, spec 014 FR15 | safety and liveness | yes, when the joined steps count as one choice |
| Collapsing equal answers | answers of the server model that are equal as data are one choice | everything | yes |

A footprint comes from the machine's own record of what a task read and wrote, never from a guess; an operation without one conflicts with everything.

## Annex E — How each property is checked

The last column names the theorem from what the check tests to the statement of the shape. Those that are proved are in the verification plan; the others are to be.

| Property | The monitor | A violation | Theorem |
|---|---|---|---|
| `invariant` (spec 051 FR8) | none: the predicate at every pause | a run to a state where it is false | `Logic.invariant_of_pass` |
| `never(effect)`, `always(predicate)` | whether an effect of the pattern is in the log | a run to it | `Logic.never_of_pass` |
| `never(effect.causedBy(event))` | the same, for causes that descend from the event | a run to it | `Logic.noEffectCausedBy_of_pass` |
| `eventually`, `leadsTo`, and the two nestings of `always` and `eventually` | which half is owed | a lasso, or a state where the run may stay | `Logic.temporal_of_pass` |
| `equivalent(f, g)` | both functions from the same state with the same arguments; what the one needs from outside, the other gets too. Observations that depend on choices are compared as sets, both ways | arguments, and the observation that only one of them has, with its choices | `Logic.equivalent_of_pass` |
| `linearizable(service)` | the calls with their arguments, results, and what ended before what began | a history that no order of the calls, one at a time and never reversing two that did not overlap, gives when the service runs them alone. A call that has not ended counts as made or as not made. The orders tried are printed | `Logic.linearizable_of_pass` |
| no uncaught exception, no unhandled rejection | whether an error of the kinds asked for is reported | a run to it | `Logic.noError_of_pass` |
| values within their declared types | where a typed function returns or a cast is read (spec 040) | a run, the value and the type | `Logic.typed_of_pass` |
| no task over its steps | none | the run that is stuck | `Check.stuck_replays` |
| no deadlock | what waits, and for what | a run to it | `Check.deadlock_replays` |
| two runs compared (spec 051 DEC-2) | the pair of states | two choice streams | with that shape |

## Annex F — Formats

- **A trace** is a `*.choices` file (spec 014 Annex G). **A lasso** is one with `cycle` in its first line; one without a cycle after which nothing happens has the length of its choices there.
- **A counterexample to induction** (FR19) is an object with `state`, the store and the host's state as the machine's literals (spec 011 FR14), `choice` and `next`. It is no trace, and has another `format`.
- **A certificate of paths**: the search tree. For every distinct state, in the order found, the state it came from and the choice; for every other choice, the state it leads back to. The kernel runs the system from the start and compares.
- **A certificate of pieces**: for a machine whose runs are long, theorems that each follow a run for some steps from one written configuration to another, put together by `Check.Covered.of_follows`.
- **An inductive invariant**: a predicate, with the theorems that the start has it, that every choice keeps it, and that it implies the property.
- **A certificate of a set**: the canonical states as a sorted array or a decision diagram, with the theorem that the set has the start and is closed. For systems too large for paths.
- **A certificate for liveness**: for each state in which something is owed, a number and the assumption that is counted on there: the choices that the assumption is about make the number smaller, and no other choice makes it larger, or takes these away without making it smaller. Under strong fairness they may be taken away, with a certificate of the same kind that they come back.
- **The report** as JSON (`--json`) has the result of Annex A, the property, the trace's file, the bounds, the counts, what was never taken, the reductions, the mode with its seed, the collision bound, the theorem and its assumptions. Its schema is spec 041 FR10's.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `theorem Check.visits_reachable` (any system with choices), `theorem Check.Machine.machine_reachable` (the JavaScript machine as one) | proof |
| FR2 | `theorem Check.sound`, `theorem Check.cut_sound`, `theorem Check.Machine.machine_sound` (looking where runs pause misses nothing that lasts), `Check.Examples.SearchTest.cut_is_not_a_pass`, `Check.Examples.SearchTest.stuck_is_not_a_pass` | proof, unit |
| FR3 | `theorem Web.choices_complete` (a page); `TODO theorem Node.choices_complete`; `TODO open_points_are_all_tried` | proof, unit |
| FR4 | `theorem Check.shortest`; `Check.Examples.SearchTest.bfs_traces_shortest` (against brute-force enumeration on small models) | proof, unit |
| FR5 | `TODO theorem Check.canonical_sound` (with one theorem for each row of Annex C) | proof |
| FR6 | `TODO theorem Check.por_sound`, `TODO theorem Check.symmetry_sound`, `TODO theorem Check.snapshot_sound`, `TODO reductions_same_verdict` (with and without each reduction on the examples) | proof, unit |
| FR7 | `TODO theorem Check.deepening_sound`; `TODO modes_agree_on_examples`; `TODO a_seed_gives_the_same_runs`; `TODO simulation_is_never_a_pass` | proof, unit |
| FR8 | `theorem Check.trace_replays`; `TODO xtask counterexample-replay` | proof, integration |
| FR9 | `TODO theorem Check.lasso_is_a_run`, `TODO theorem Check.liveness_sound`; `TODO liveness_examples` (tla-ts's documented ones: a job that nobody finishes, a server that comes and goes under weak and under strong fairness, a light that never settles) | proof, unit |
| FR10 | `theorem Check.certificate_sound`, `theorem Check.Covered.of_follows`; `theorem Check.Examples.RaceTest.atomic_is_safe` and the other examples; `theorem Check.Tactic.ExploreTest.fewer_than_four_heads` (every run of a small program on the machine), `theorem Check.Tactic.KernelCopyTest.copy_is_equal`, `Check.Tactic.KernelCopyTest.copy_has_nothing_slow`, `Check.Tactic.KernelCopyTest.copy_leaves_what_it_is_told`; `theorem Check.Tactic.LiteralTest.stores_as_terms` (a store as a term has the same cells); `TODO theorem Check.ranking_sound` | proof, unit |
| FR11 | `TODO theorem Check.parallel_equals_sequential` | proof |
| FR12 | `TODO theorem Check.sound_of_no_collision`, `TODO theorem Check.collision_bound`; `TODO collision_bound_reported` | proof, unit |
| FR13 | `Check.Examples.SearchTest.coverage_report`, `Check.Examples.JugsTest.counts_of_a_pass`, `Check.Examples.QueueTest.queue_counts`; `TODO property_that_nothing_could_break` | unit |
| FR14 | `TODO running_out_of_memory_is_a_cut`; `TODO stops_that_are_allowed_are_counted` | unit |
| FR15 | `TODO theorem Check.deadlock_replays`; `TODO locks_in_opposite_orders` | proof, unit |
| FR16 | `TODO theorem Check.larger_bounds_keep_violations`; `TODO every_bound_is_printed` | proof, unit |
| FR17 | `TODO theorem Check.allowed_iff_reachable`; `TODO observations_of_small_programs` (against brute force) | proof, unit |
| FR18 | `TODO theorem Logic.invariant_of_pass`, `TODO theorem Logic.never_of_pass`, `TODO theorem Logic.temporal_of_pass`, `TODO theorem Logic.equivalent_of_pass`, `TODO theorem Logic.linearizable_of_pass`, `TODO theorem Logic.noError_of_pass`, `TODO theorem Logic.typed_of_pass`; `TODO every_property_has_a_check` (Annex E against spec 041 FR3 and FR8); `TODO check_functions_change_nothing` | proof, unit |
| FR19 | `TODO theorem Check.inductive_of_pass`; `TODO counterexamples_to_induction_are_no_traces` | proof, unit |
| FR20 | `TODO what_is_not_there_is_refused` | unit |

## Decision log

### DEC-1 — The checker is Lean code

Writing the checker in Lean lets its soundness be a theorem (FR2) and keeps it on the same definitions as proofs. The December 2026 prototype's breadth-first checker, compiled by Lean, reproduced tla-ts's state counts and explored 960,800 states in 2.44 s against tla-ts's 20.35 s on the same machine, on one model, which suggests speed will come from the semantics' layers rather than from the search loop. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Exhaustive, and what a pass does not say

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." The spec now has every way a search can end, every bound with its default, what a canonical form may forget and when, the conditions of each reduction, how each property of specs 041 and 051 is checked, and every format of a counterexample and of a certificate, each with its theorem. TLC's modes and tla-ts's documented properties were gone through one by one: weak and strong fairness, runs that just stop, deadlocks, following a given run, and depth-first search were missing or only named.

Three rules came out of it that a user would not expect to need:

- A property about states is checked where a run pauses, so the report says that it was not checked in the middle of a task (FR2).
- A property that no run could have broken is reported as such, and not only as a pass (FR13).
- The chance of a missed state is a number from a theorem about the hash, not a belief about it (FR12).

Written by the check agent, Dec 28 2026; its commit says who read it.
