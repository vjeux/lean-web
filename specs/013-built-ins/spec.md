**ID**: `013-built-ins` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: ecma-builtins · **Builds on**: spec 010, spec 011, spec 012

# Built-ins

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

ECMA-262's standard library (clauses 19 to 28 and Annex B's additions), transcribed like the rest of the spec (spec 010) and run by the machine (spec 011). This spec splits the work into groups that lanes can take in parallel, says what each group is tested by, and names the few places that need more than transcription.

## Terms

- **Group**: a set of clauses one agent can own at a time (FR2).
- **Intrinsic**: an object the realm creates at setup (`%Array%`, `%Promise.prototype%`, …), with its properties and attributes (§6.1.7.4 table).

## Requirements

- **FR1 — Built-ins come from the transcription.** *(review)* Every built-in function, constructor, prototype property and accessor MUST be defined by the transcription of its clause; property attributes, `length`, `name` and the realm's intrinsics table MUST come from the transcription too. No built-in is hand-written in Lean outside an L1 shortcut with its theorem (spec 030 FR5).
- **FR2 — Groups.** The built-ins MUST be transcribed and tested in these groups, each with the test262 directories it must make green:
  1. **Fundamentals**: global object and functions (`eval`, `isNaN`, URI functions), `Object`, `Function`, `Boolean`, `Symbol`, `Error` and native errors, `AggregateError` (`test262/built-ins/{global,eval,isNaN,isFinite,decodeURI*,encodeURI*,Object,Function,Boolean,Symbol,Error,NativeErrors,AggregateError}`).
  2. **Numbers and dates**: `Number`, `BigInt`, `Math`, `Date` (`built-ins/{Number,BigInt,Math,Date}`; with spec 012).
  3. **Text**: `String`, `RegExp` including the pattern semantics and its Unicode sets mode (`built-ins/{String,RegExp,StringIteratorPrototype,RegExpStringIteratorPrototype}`).
  4. **Indexed collections**: `Array`, typed arrays, `ArrayBuffer`, `SharedArrayBuffer`, `DataView`, `Atomics` (`built-ins/{Array,ArrayIteratorPrototype,TypedArray,TypedArrayConstructors,ArrayBuffer,SharedArrayBuffer,DataView,Atomics}`).
  5. **Keyed collections and memory**: `Map`, `Set`, `WeakMap`, `WeakSet`, `WeakRef`, `FinalizationRegistry` (`built-ins/{Map,Set,WeakMap,WeakSet,WeakRef,FinalizationRegistry,MapIteratorPrototype,SetIteratorPrototype}`).
  6. **Control abstraction**: iterators and iterator helpers, generators, async generators, `Promise`, async functions, `AsyncFromSyncIteratorPrototype` (`built-ins/{Iterator,GeneratorPrototype,GeneratorFunction,AsyncGeneratorPrototype,AsyncGeneratorFunction,AsyncFunction,Promise,AsyncFromSyncIteratorPrototype,AsyncIteratorPrototype}`).
  7. **Reflection and data**: `Reflect`, `Proxy`, `JSON`, `globalThis` (`built-ins/{Reflect,Proxy,JSON,global}`).
  8. **Newer clauses**: whatever an edition adds (for example `Temporal`, explicit resource management with `DisposableStack`), each as its own group in the edition that includes it, for the `test262` profile once it is finished and the pinned test262 tests it, and for an engine profile as soon as its engine ships it turned on (spec 010 FR10).
- **FR3 — Annex B.** Annex B's built-ins (`escape`, `unescape`, `String.prototype.substr` and the HTML methods, `Date.prototype.getYear`/`setYear`/`toGMTString`, `RegExp.prototype.compile`, legacy RegExp features where in the edition, `__proto__`, `__defineGetter__` and friends) MUST be transcribed and on in the web and Node profiles (spec 012 FR9), tested by `test262/annexB`.
- **FR4 — RegExp patterns follow the spec's matcher semantics.** RegExp matching MUST be the spec's pattern semantics (§22.2.2: matchers and continuations), including backtracking, captures, lookbehind, named groups, modifiers where in the edition, and the `u` and `v` flags. Its slowness on hard patterns is tracked as timeouts (spec 004 FR4), and fixed only by a compiled matcher with a theorem (spec 030 FR5), never by a hand-written matcher in L0.
- **FR5 — Garbage collection is a choice.** What `WeakRef.prototype.deref` returns after objects become unreachable, and when `FinalizationRegistry` callbacks are queued, MUST be decided by choices (spec 014 FR3) constrained by the spec's rules (§9.9: an object kept alive by `[[KeptAlive]]` during the current job is not collected; only unreachable objects may be collected).
- **FR6 — Agents and Atomics.** Multiple agents (`$262.agent` in test262; workers in the web environment, spec 020 phase 3) MUST be modeled with an interleaving chosen step by step, and shared memory MUST follow the memory model's sequentially consistent part for `Atomics` operations; data races on non-atomic accesses MUST be detected and reported rather than given a single meaning until workers arrive in phase 3 of spec 020, when the memory model's candidate executions (§29) MUST be modeled (DEC-2).
- **FR7 — ECMA-402 comes with spec 017.** *(review)* `Intl` and the locale-sensitive overloads it defines MUST NOT be implemented before spec 017's milestone (spec 006 M15). Until then the locale-sensitive methods behave as ECMA-262 allows (spec 012 FR8).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: no hand-written built-in in lean/`; `TODO intrinsics_match_table` (every intrinsic of the §6.1.7.4 table exists with the transcribed attributes) | review, unit |
| FR2 | `suite test262/built-ins` (the directories of each group) | conformance |
| FR3 | `suite test262/annexB` | conformance |
| FR4 | `suite test262/built-ins/RegExp`; `TODO regexp_semantics_agree_with_v8` in `xtask differential node --regexp` | conformance, differential |
| FR5 | `suite test262/built-ins/WeakRef`, `suite test262/built-ins/FinalizationRegistry`; `theorem Ecma.Machine.Act.gc_choices_respect_kept_alive`, `theorem Ecma.Machine.Garbage.together_spec`, `theorem EcmaEngine.GarbageTest.search_finds`, `theorem EcmaEngine.GarbageTest.chains_take_one_search`, `theorem EcmaEngine.GarbageTest.deref_asks_for_a_choice`, `theorem EcmaEngine.GarbageTest.register_tells_the_environment`; `theorem Ecma.Machine.Garbage.collect_takes`, `theorem Ecma.Machine.Garbage.garbage_spec`, `theorem EcmaEngine.GarbageTest.collections_take`, `theorem EcmaEngine.GarbageTest.collections_take_only`, `theorem EcmaEngine.GarbageTest.takes_what_nobody_gets_to`, `theorem EcmaEngine.GarbageTest.calls_back_or_takes`; `theorem Ecma.Machine.Garbage.collect_cuts_off`, `theorem Ecma.Machine.Addresses.never_again`, `theorem EcmaEngine.CollectionCorrect.gone_for_good`, `theorem EcmaEngine.CollectionCorrect.gone_for_good_annexB`, `theorem EcmaEngine.CollectionKeeps.es2026_atomic`, `theorem EcmaEngine.CollectionKeeps.annexB_atomic`, `theorem Ecma.Machine.Addresses.start_atRest`, `theorem Ecma.Machine.Addresses.done_atRest`, `theorem Ecma.Machine.Addresses.next_atRest`, `theorem EcmaEngine.CollectionTest.gone_in_a_run`, `theorem EcmaEngine.CollectionTest.refuses_a_program_that_reads_the_token`, `theorem EcmaEngine.CollectionTest.refuses_a_collection_within_another`, `theorem EcmaEngine.CollectionTest.refuses_hosts`, `theorem EcmaEngine.CollectionTest.refuses_a_record_of_another_agent`; `theorem EcmaEngine.LivenessTest.nobody_gets_it_back`, `theorem EcmaEngine.LivenessTest.refuses_only_later_calls`; `theorem Ecma.Machine.Liveness.not_live`, `theorem Ecma.Machine.Liveness.not_live_or_asked`, `theorem Ecma.Machine.Liveness.taken_is_the_same`, `theorem EcmaEngine.LiveCorrect.taken_was_not_live`, `theorem EcmaEngine.LiveCorrect.taken_was_not_live_annexB`, `theorem EcmaEngine.LiveCorrect.taken_then_was_not_live`, `theorem EcmaEngine.LiveTest.the_readings_differ`, `theorem EcmaEngine.LiveTest.refuses_a_host_that_hoards`, `theorem EcmaEngine.LiveTest.refuses_a_program_that_reads_a_target`; *partial*: which cell goes first and whether a cleanup goes on (`TODO cleanup_choices`), and what a variable has that no code reads any more (`TODO unread_variables_are_garbage`) | conformance, proof, unit |
| FR6 | `suite test262/built-ins/Atomics`; `theorem EcmaEngine.SharedTest.reads_find_the_last_write`, `theorem EcmaEngine.SharedTest.events_are_recorded`, `theorem EcmaEngine.SharedTest.agents_that_synchronize`, `theorem EcmaEngine.SharedTest.agents_that_race`, `theorem Ecma.Machine.Memory.isBefore_readFrom`, `theorem Ecma.Machine.Memory.isBefore_past`, `theorem Ecma.Machine.Memory.finds_every_race`, `theorem Ecma.Machine.Memory.Past.good_nil`, `theorem Ecma.Machine.Memory.Past.Good.hear`, `theorem Ecma.Machine.Memory.Past.Good.does`, `theorem Ecma.Machine.Memory.Past.Good.finds_every_race` (what agents have seen goes on over every event of a run), `theorem Ecma.Machine.Memory.keep_is_short`, `theorem EcmaEngine.SharedTest.later_writes_hide_no_race`, `theorem EcmaEngine.SharedTest.no_race_is_made_up`, `theorem EcmaEngine.SharedTest.order_in_one_agent`; `theorem Host.Cluster.one_agent`, `theorem Host.Cluster.turn_reaches`, `theorem Host.Waiting.woken_goes_on`, `theorem Host.Waiting.waiterList_again`, `theorem Host.Test.TestHost.cluster_step`, `theorem Host.Test.AgentTest.interleaving_cases`, `theorem Host.Test.AgentTest.waiting_cases` | conformance, unit, proof |
| FR7 | `review` | review |

## Decision log

### DEC-1 — Groups follow test262's directories

Splitting the standard library by test262 directories gives every group its own green-or-red signal from day one and lets agents work in parallel without sharing files. Accepted by vjeux, Dec 28 2026.

### DEC-2 — The memory model with workers

Shared memory between agents is rare in application code and the full memory model (§29) is large, so races are detected and reported until workers arrive (phase 3 of spec 020); then the candidate executions are modeled and racy programs get every behavior the memory model allows. Coordinator's decision, Dec 28 2026.
