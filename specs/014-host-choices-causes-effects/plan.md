# Plan: host interface, choices, causes and effects (spec 014)

Written by the check agent. FR9 (the test host) belongs to the parser agent. The hooks, the choices and what a run shows come with the subsystems that need them; causes, fairness and the effect kinds that only properties read wait for spec 006 M5 (FR20, spec 001 DEC-12). What is on `main` for causes stays as it is until then, and nothing is added to it.

## Files

| File | Holds | Imports from `Ecma` |
|---|---|---|
| `lean/Host/Effect.lean` | `Effect` and the types it uses | no |
| `lean/Host/Choice.lean` | `Choice`, `UserEvent`, `ResponseSpec`, `Host.choose` | no |
| `lean/Host/Cause.lean` | `Origin`, `Cause`, the table of causes, `causedBy` | no |
| `lean/Host/Ledger.lean` | what every environment keeps in its state besides its queues: causes, the current cause, the effects log, reported errors | no |
| `lean/Host/Serialize.lean` | the `*.choices` format and the observation as JSON (`Protocol.Json`) | no |
| `lean/Host/Observation.lean` | `Observation` | no |
| `lean/Host/Interface.lean` | `Op`, `Hooks` with one field per host-defined operation, `Environment`, `toOps`, `Laws`, `Host` | the seam (spec 011 FR12) |
| `lean/Host/Jobs.lean` | the promise job queue, and the two callback hooks with both causes of a job | the seam |
| `lean/Host/Machine.lean` | `Machine.host_only_through_op`, and that a step asks for a choice only where an operation does | the machine |

## Tasks, in order

1. **Data types** (FR3–FR8): the files that import nothing from `Ecma`. Shown by `Host.choose_valid`, `Host.causedBy_trans`, `Host.Causes.causedBy_iff_isCausedBy` (the bit test the checker and the kernel use says the same as the relation), `effect_has_cause`, `choices_file_roundtrip`, `observation_serializer_roundtrip`.
2. **The interface** (FR1, FR2, FR10): `Hooks` with one typed field per host-defined operation of the edition, `Laws`, `Host`, `toOps`. Shown by `hooks_cover_spec`: every algorithm the edition declares without steps is a hook, or one of nine that are listed with the reason why not.
3. **Causes of jobs, timers and listeners** (FR4, FR6): `cause_of_promise_job`, `cause_of_timer`, `cause_of_listener`, on the host of a page (spec 020).
4. **`Machine.host_only_through_op`** (FR10), as soon as `Machine.step` exists.
5. **Host laws for the web environment** (FR2): `Web.hostLaws`, for every operation of the host of a page.

Then, each in the hand-off that first needs it (FR20):

6. **The start of M3**, on the slice generated from the standards: `Web.promise_jobs_of_html` (FR2) and `Web.jobs_run_on_an_empty_stack`, about HTML's own steps.
7. **M3, the web core:** `render`, `arrival`, `answer`, `openPoint` and `value`; the user events of spec 020 FR7; `docs/web-open-points.md` with its check (FR11); `parallel_steps_are_classified` and `Web.no_order_is_lost` (FR12); the effects of spec 020 FR24 and FR25.
8. **M4, Node:** `process`, `signal`, `statement`; the rest of `IoResult`; `Node.hostLaws`.
9. **With spec 024 and the browser's other APIs:** `memory`, `lose`, `reading`, `send`, `window` and the effects on devices; `Host.quiet_steps_commute` (FR15).
10. **M5, with the checker:** the points where causes are kept and entered, with `callbacks_without_a_cause_stop` (FR17); `cause_of_coalesced_mutations` and `every_join_is_a_point` (FR16); `every_origin_has_its_parents` (FR4); `Host.ledger_is_invisible` (FR18); `forcedLayout`, `layoutShift`, `draw`, `play` and `blocked` with their patterns (FR19); the predicates of FR13 and `Host.fair_runs_exist`, with the checker's liveness (spec 050 FR9).

## What is there

| | There | To come |
|---|---|---|
| Hooks (Annex A) | all 16 of ES2026 as fields of `Hooks`; the operations of `InitializeHostDefinedRealm` are the test host's; `debugger` does nothing (§14.16.1: its steps are in the phrasebook) | the page's, which HTML's algorithms give (spec 020 FR1); Node's; what `debugger` does; the hooks of proposals |
| Choices (Annex D) | `nextTask`, `timerFires`, `goesOn`, `response`, `userEvent` (`click`, `input`, `press`, `focus`, `blur`), `now`, `random`, `collect`, `interleave`, `io` (bytes or an error); `openPoint` has a constructor, and nothing asks for it | the others |
| Effects (Annex E) | `request`, `connection`, `navigation`, `storageWrite` (four areas), `console`, `write`, `fsChange`, `processExit`, `other` | the others |
| Origins (Annex F) | `load`, `moduleEvaluation`, `userEvent`, `timer`, `response`, `message`, `promiseJob`, `microtask`, `task`, `listener`, `animationFrame`, `io` | the others |
| Formats (Annex G) | version 2 of both | `cycle` in the first line, and a line for each kind to come |

## Design

- **A cause's number is its place in the run's table**, and a cause's parents have smaller numbers, so the graph has no cycles by construction. Each entry also stores the set of its ancestors as a bit mask in a `Nat`: "caused by" is one bit test, which the kernel does with one GMP operation.
- **Every task, job, timer callback, listener call and response gets its own cause**, with the causes it follows from as parents. A user event and the initial load have no parents. A response has the request's cause as its parent, so what a program does with an answer is caused by whatever made it ask.
- **Promise jobs** (FR6). ECMA-262 already has the place for the second contributor: `HostMakeJobCallback` runs when a reaction is registered, and `HostCallJobCallback` when the job runs. A host whose hooks are Lean keeps the registering cause in the JobCallback Record's `[[HostDefined]]` field (`Host.Jobs`). In a page both are HTML's own algorithms, so the cause is kept by `KeepTheCause` and entered by `EnterTheCause` at points that `points.txt` lists (spec 020 FR1).
- **Event listeners** record two contributors as well: the dispatch and the registration (`addEventListener`). A listener that a click registered and a later message triggers is caused by both.
- **Laws are about states a run reaches.** `Laws env valid` takes a predicate on the environment's state that every operation keeps (every cause a queue remembers exists, the ledger is well formed). Two laws are ours, not ECMA-262's, and every proof about effects rests on them: the ledger only grows, and a user event is a new cause without parents.
- **Choice points name what they accept.** An environment gives `Host.choose` the test for its current configuration and what to do with an accepted choice; there is no other way to build the machine's `choose` answer in an environment.
- **`*.choices` files** are JSON Lines: a header object (format version, the input's content hash, the version set), then one array per choice, `["userEvent", "click", "#go"]`. One reader and one printer serve choices and observations, and other tools read them without a special parser.
- **JSON without floating point**: numbers in these files are integers, so the reader refuses fractions and exponents instead of rounding.

## Needed from other lanes

- Machine: `Model`, `Value`, `AlgId`, `Stop`, `HostAnswer`, `HostOps`, then `Config`, `step`, `run` (spec 011 FR12).
- Notation: the ids and names of the algorithms the edition declares without steps (spec 010 FR1, FR4).

- **A cause is kept in a field with a name that the notation cannot write** (`cause kept by the host`, with spaces), and `gen --check` refuses a transcription that names it (FR18).
- **The clock of a page** is read by a choice (`UnsafeSharedCurrentTime`, `Need.clock`): any time that isn't before the one it shows, and it shows that one from then on. Between two readings it moves from one deadline to the next. To let it stand still while a task runs is a bound that a runner names, and passes in: each reading is answered with the clock as it is (`Need.still`, `Run.Interfaces.still`).
- **What an environment leaves out has to be loud.** Three of the audit's findings (DEC-4) were gaps that nobody would have seen in a report: work that joins other work, a child process, a library's own batching. So the annexes say for every kind what it does *not* cover, and FR17 asks for a stop where a cause is missing.

## How the annexes were made

Each comes from a list that can be made again: the hooks from the operations that ES2026 declares without steps, with Annex D there and every sentence that says "host" and "must"; what the web standards leave open from every sentence with the phrases of FR11; steps in parallel from every "in parallel"; the choices, effects and origins from every requirement of the other specs that says "choice", "effect" or "cause". FR11's check, `parallel_steps_are_classified` and `hooks_cover_spec` are those lists as tests. 38 pinned web standards, all but WebAssembly's two interfaces, whose sources have another form, have 1,111 sentences with the phrases of FR11 (HTML 687, RFC 9110 52, Fetch 49, Pointer Events 44, Console 23, IndexedDB 22, Cookies 22, UI Events 21, Service Workers 15, and 176 in the other 29); 178 of them say "implementation-defined" or a word like it. A standard that is pinned later adds its own.

## Not there yet

- `Node.hostLaws` (M4). Module loading, resizable buffers through a host and shared memory have their fields and signatures; a page answers those that HTML gives no steps for with a named `unsupported` stop or with ECMA-262's default (spec 002 FR13).
- `xtask effects --audit` (spec 052).
