**ID**: `001-architecture` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: none

# Architecture

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

lean-web is the whole web browser, written to its specifications in Lean, and Node, written to the standards that it implements and for all else to its own source at a release (spec 021 DEC-6, DEC-12): JavaScript, the web platform, style, layout and rendering, graphics, media, networking and security, and the whole stack under them (Unicode, compression, cryptography, fonts, raster, images, shaders, codecs, network protocols), each brought to completeness and checked against the real browsers, and Node against its release (DEC-11). That is the project. On that one semantics it runs TypeScript and JavaScript programs with the libraries they use, model checks them (every order of events and every input within bounds, with a replayable trace when a rule breaks) and proves rules about them (a rule holds for every input, state and order, checked by Lean's kernel).

One example shows what the semantics is for: *for an app, after a click on a given button, no network request is made because of that click*, checked within bounds and then proved for every state the app can reach. It is a demonstration, not the goal, and it comes last: the entire browser and the stack under it are brought to completeness in Lean first, then the example for a TypeScript app without React, and React last (FR10, DEC-10). Nothing of it is built before then: not the checker, the proofs about programs, or the causes and the effect kinds that its property is stated over (DEC-12).

This spec fixes the shape every other spec fills in: the layers, the rule that there is one semantics, how nondeterminism enters, what a run observes, and what crosses the boundary between the Rust front end and the Lean side.

## Terms

- **Reference semantics (L0)**: the machine that runs ECMA-262's algorithms, stored as data (spec 010, 011), together with an environment (spec 020, 021) behind the host interface (spec 014). It defines what every program means.
- **Environment**: a host that implements the host interface: the web platform (spec 020) or Node (spec 021). A minimal host (no DOM, no I/O) exists for test262 (spec 004).
- **Layer**: a faster way to run L0. L1 compiled spec (spec 030), L2 compiled programs (spec 031), L3 engine data structures (spec 032), L4 library models (spec 033).
- **Simulation theorem**: the Lean theorem that a layer's runs are runs of the layer below (and so of L0), for every program the layer accepts.
- **Choice**: a value drawn at a point where the outcome does not follow from the program: which task runs next, which timer fires, a network response, a user event, `Date.now()`, `Math.random()`, the outcome of garbage collection for `WeakRef`, an implementation-defined behavior left open (spec 014).
- **Choice stream**: the sequence of choices one run takes. A run is a starting configuration plus a choice stream.
- **Effect**: something a run does to the world outside the program: a network request, a storage write, a navigation, console output, a file write, a process exit (spec 014).
- **Cause**: the chain of events and tasks that led to the code running at a point: the click, the task it queued, the promise job that task created, the render, the effect (spec 014).
- **Observation**: what a run shows to the outside: its effects log with causes, the values it prints, the final DOM or file system, its exit status (FR3).
- **Harness**: what the user gives besides the program: the starting state (a page, a set of files), the events to drive, the bounds, the rules (spec 041).
- **Property**: a rule about runs: an invariant over states, a rule about effects and causes, a temporal rule, an equivalence between two functions (spec 041, 051).
- **Trace**: a counterexample: a choice stream that breaks a property, shown as steps in the user's source (spec 041, 050).
- **Certificate**: data from a finished search that the kernel checks to turn a pass into a theorem (spec 050).
- **Version set**: one version of each upstream input: the ECMA-262 edition, the version of each web standard, the Node, React, TypeScript and bundler releases, the Unicode and time zone database versions. `latest`, the default, takes the latest published version of each (spec 003 FR7, FR12).

## The layers

```
   TypeScript project + harness
            │  front end, Rust (spec 040, 041): the JavaScript the project's pipeline emits,
            │  module graph, resolved types, source maps, harness
            ▼
   source text + module graph + type table + harness            (the input, FR8)
            │
            ▼  parsing is part of the semantics (spec 015)
 ┌─────────────────────────────────────────────────────────────────────────────┐
 │ L4 library models: React … (spec 033, 053)       over-approximate the real  │
 │                                                  library; counterexamples   │
 │                                                  replayed on the real one   │
 │ L2 compiled programs (spec 031)                  closures built once per    │
 │                                                  program; one proof by      │
 │                                                  induction on syntax        │
 │ L1 compiled spec (spec 030)                      one Lean function per spec │
 │                                                  algorithm, proved equal to │
 │                                                  the machine                │
 │ L3 engine data structures (spec 032)             shapes, slots, small       │
 │                                                  integers, ropes; refinement│
 │                                                  proofs                     │
 │ L0 reference: ECMA-262 as data (010), machine and model (011), numbers and  │
 │    strings (012), built-ins (013), host interface (014), parsing (015),     │
 │    web platform (020) or Node (021)                                         │
 └─────────────────────────────────────────────────────────────────────────────┘
        ▲ explored by                                   ▲ quantified over by
   model checker (spec 050)                    program logic, effect analysis,
                                               React facts (spec 051, 052, 053)
```

## Requirements

- **FR1 — One semantics.** Every execution, check and proof MUST be defined by L0. A faster layer MAY run a program only if its simulation theorem covers that program; there MUST NOT be a per-program, per-algorithm or per-feature fallback between a proved layer and an unproved one. L0 is never deleted: it stays the reference that test suites also run on (spec 004 FR8).
- **FR2 — Nondeterminism only through choices.** Every source of nondeterminism MUST go through a choice (spec 014 FR3). Given a starting configuration and a choice stream, a run MUST be determined: `theorem Run.deterministic` in Lean, and byte-identical replays in the runner.
- **FR3 — Observations.** The observation of a run MUST be: the effects log (each entry with its cause chain and the step it happened at), console and standard output, the final DOM (serialized per spec 020) or file system (spec 021), uncaught errors and unhandled rejections, and the exit status. An environment that renders, plays or talks to the network MUST also observe, when a harness or a browser check asks for them, its frames (spec 023 FR15), audio samples (spec 027 FR17), accessibility tree (spec 022 FR20) and the bytes of each connection (spec 069 FR8). Two runs behave the same exactly when their observations are equal; every equivalence theorem and every differential test compares observations.
- **FR4 — Effects carry causes.** Every effect MUST be logged with the cause chain of the code that performed it (spec 014 FR5), so a property can say "no request caused by this click".
- **FR5 — Total and executable.** Every definition a theorem mentions MUST be total: no `partial`, no `unsafe`, divergence represented as runs that do not finish within their step budget. The same definitions MUST compile to native code for the runner and the checker.
- **FR6 — Checking and proving share definitions.** The model checker MUST explore runs of the same machine that proofs quantify over (spec 050 FR1). A counterexample MUST be a choice stream that replays on L0 (spec 050 FR8).
- **FR7 — The layers and their theorems.** Each layer MUST state its simulation theorem in Lean before it runs anything: L1 `Compiled.agree` (spec 030 FR3), L2 `Closure.sound` (spec 031 FR4), L3 `Fast.refines` (spec 032 FR2), L4 `Model.overApproximates` or an explicit hypothesis (spec 033 FR2). Their composition `Engine.sound` MUST state that a run of the fastest enabled stack is a run of L0 with the same observation.
- **FR8 — The input.** The Lean side MUST take as input: for each module, its JavaScript as the project's own pipeline emits it (spec 040 FR3), its specifier and resolved dependencies (the module graph), the TypeScript type table (spec 040 FR5), source maps (spec 040 FR8), the harness (spec 041), and the version set (FR12). Parsing MUST happen on the Lean side by the semantics (spec 015); a parse tree from the front end MAY be passed only as a hint that Lean checks (spec 015 FR6).
- **FR9 — Nothing per program is trusted.** *(review)* No per-program artifact (a parse tree, a translation, a compiled closure, a model) MAY be trusted: it MUST be checked by Lean or covered by a theorem. The trusted base is fixed and listed in spec 005.
- **FR10 — Scope order.** *(review)* Work MUST follow this order of scope unless vjeux changes it. Each subsystem MUST be brought to completeness before the apps' examples and React: its whole scope, and every conformance suite and comparison of its spec with no `unsupported` left but what a decision in that spec excludes by name, no `fail`, no `crash`, no timeout and no stop at a limit of the semantics: every run reaches its result within the release check's budget of at most 1 billion steps, 30 minutes and 16 GB a run, since a run that times out or stops at a limit checks nothing (DEC-10). A run that needs more steps or time than that on the plain semantics MAY have its own limit, and only by name: `tests/long-runs.toml` lists the test, its measured steps, time and memory, and its limit of about 1.5 times the measurement, at most 15 billion steps and 4 hours; memory stays at 16 GB for every run, listed or not, so a listed run is complete only once it finishes within it. A run joins the list only with its own measurement and with why it takes so long, which `cargo xtask conformance <suite> --budget release --update --why <text>` writes (spec 004 FR10); a release prints each listed run's steps and time beside its measurement, and the speed layers (item 5) take the listed runs as their first targets (DEC-14). Items 1 to 4 are worked on side by side, one agent for each subsystem, each brought to completeness before its agent takes another (spec 006 DEC-10), and horizontally within each, every pinned text of its Scope in bulk (DEC-13, spec 006 DEC-9; spec 002 FR18); spec 006's milestones are checkpoints within them that end in any order:
  1. ECMA-262's latest published edition (specs 010–015), WebAssembly (spec 016) and ECMA-402 (spec 017).
  2. The web platform whole (spec 020, every phase), with workers, storage, networking and devices (spec 024) and the security policies (spec 029); and Node whole (spec 021, every phase).
  3. The rest of the browser: style, layout and rendering (spec 022), canvas, SVG and frames (spec 023), GPU (spec 026), media and audio (spec 027) (vjeux, Dec 28 2026: "Okay please put the whole browser in the plan").
  4. The whole stack under it, as sub-projects (spec 060 and the specs of its folders), and with it the languages that the stack is written in, C, C++ and Rust (DEC-16); and browsers checked against all of it (spec 004 FR19) (DEC-8). And as the last of these four, once every other subsystem of them is complete: WebDriver, browser extensions and the developer tools (DEC-15).
  5. Then, once the entire browser is in Lean (items 1 to 4): the front end for TypeScript projects (spec 040), the property surface (spec 041) with spec 014's causes and the effect kinds that properties are stated over, model checking (spec 050), proofs (specs 051, 052) and the speed layers (specs 030–032), with the Intent's example for a TypeScript app without React (vjeux, Dec 28 2026, 21:51 Paris: "Same for the click handler of a typescript app. Let's do it last after we have the entire browser in lean").
  6. React, last: its semantics, tests and facts (spec 053) and its library model (spec 033), and with them the example of the Intent for a React app.
- **FR11 — Composition is a theorem, not a convention.** The statement users rely on ("this property holds of my program") MUST be a Lean theorem about L0 runs of the program's input, whatever layers produced the evidence.
- **FR12 — Versions are parameters (DEC-7).** The semantics MUST be parameterized by the version set: the machine takes the edition's program data, the environments take their standards' versions and their release records, the library models name the releases they cover. Every run, check and proof MUST name its version set; a theorem is stated for that version set, or for every version set when its proof does not depend on the version. Swapping a version MUST NOT change code outside that version's own data and records (spec 003 FR13).
- **FR13 — Browsers are checked against the semantics (DEC-8).** The semantics MUST serve as a reference that real browsers are checked against (spec 004 FR19). Where a standard leaves a result open, the semantics MUST give exactly the set of results it allows: choices constrained by the standard's rules and tolerances. Each engine or browser profile MUST narrow that set to what its engine does wherever the engine is deterministic and its behavior known (spec 012 FR8). A browser passes a case when its result is in its profile's set.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: every layer's entry point checks its theorem's coverage condition`; `TODO xtask layers --check` (each enabled layer names its theorem, and the theorem exists) | review, proof |
| FR2 | `theorem Ecma.Machine.Run.deterministic`; `TODO xtask replay-determinism` (every conformance run replayed twice, observations byte-identical) | proof, integration |
| FR3 | `TODO Observation` type and its serializer tests; `review: differential and equivalence code compares Observation only` | unit, review |
| FR4 | `TODO effect_has_cause` tests in spec 014 | unit |
| FR5 | `xtask axioms` (no `partial`/`unsafe` reachable from any theorem, spec 005 FR6) | proof |
| FR6 | `TODO xtask counterexample-replay` (every trace the checker prints replays on L0) | integration |
| FR7 | `TODO theorem Engine.sound` | proof |
| FR8 | `TODO front_end_input_roundtrip` (spec 040) | integration |
| FR9 | `review: spec 005 trusted-base list matches the code` | review |
| FR10 | `review: milestone order in spec 006`; `long_runs_have_measurements`, `long_runs_are_measured`, `long_runs_are_in_the_expectations`, `the_committed_long_runs_are_read`, `a_release_holds_long_runs_to_their_own_limits`, `runs_of_a_release_have_their_words`; `TODO xtask full-check --release` (it runs the listed runs) | review, unit, integration |
| FR11 | `TODO theorem shapes in spec 051 state properties of L0 runs` | proof |
| FR12 | `xtask versions --check` (every listed version set builds and runs its suites, spec 003 FR13) | integration |
| FR13 | `TODO xtask check-browser chromium` (spec 004 FR19); `TODO reference_results_are_in_their_sets` | differential, unit |

## Decision log

### DEC-1 — The project, its name and license

vjeux, Dec 28 2026: "Okay, I want this. Can you create a project called slean-typescript with MIT license on vjeux public and write down a detailed plan of how the whole project should look like with detailed specs at each level of these abstractions. That should also include the browser/node environment. Don't implement anything just yet, lay out all the pieces with testing plan so that I can have an army of agents build it later." And on scope, the same day: "yeah js and DOM is something I want to build." Renamed the same day, at 12:12 Paris, when the plan had grown to the whole stack under the browser (DEC-8): "can we rename to lean-web since it's now more encompassing?" The repository is github.com/vjeux/lean-web; the old address redirects there.

### DEC-2 — The example that drives the design

vjeux, Dec 28 2026: "if I want to ensure that nothing makes a network request after a react click handler, would that be possible to check?" and "if I have the entire js modeled as lean, and then run react + my code through it, wouldn't that be enough?" The answer that shaped this spec: running the program on a JavaScript semantics is not enough by itself, because requests also come from the DOM (`img.src`, `<link rel=prefetch>`, form submission, navigation), from the event loop and from host APIs that ECMA-262 does not define. Hence environments behind a host interface (spec 014, 020, 021), effects with causes (FR4), and choices for everything outside the program (FR2).

### DEC-3 — Lean for the semantics and proofs, Rust for tools

The semantics, the layers, the checker and the proofs are Lean: one language in which the definitions run and are proved about. Tools that are not part of the semantics (the TypeScript front end, the transcription tools, the conformance runners, `cargo xtask`) are Rust, as in slean. No shell or Python scripts (spec 002 FR2). Accepted by vjeux, Dec 28 2026.

### DEC-4 — One semantics, with model checking and proofs on top

A prototype in December 2026 compared tla-ts (TypeScript checked through TLA+) with a Lean version. tla-ts uses two meanings of a program: its model checker runs JavaScript doubles, while its prover reads `number` as unbounded integers. A prover that reads `number` as integers accepts claims that are false in JavaScript: `x + 1 > x` after adding `2 ** 53`, and `balance >= 0` after `deposit(NaN)` gets past `if (amount <= 0) return`. In Lean the definitions that run are the definitions that are proved about, so the two cannot disagree. The prototype reproduced tla-ts's traces and state counts on its own examples, turned counterexamples and finished searches over finite types into kernel-checked theorems, and proved an interpreter equal to a direct translation for every state. Model checking stays: it finds wrong rules and wrong code quickly with a trace, tests candidate invariants before proofs, shows that properties are not vacuous, and exercises the semantics. Proofs give "never". Accepted by vjeux, Dec 28 2026.

### DEC-5 — ECMA-262 as data, checked against the spec text

The JavaScript semantics is ECMA-262 transcribed as data, checked to print back to the specification's own text, and compiled to a machine (spec 010, 011). This follows the design of ecma-formal (a public Lean formalization of ECMA-262), which reaches about 99% of the test262 tests it runs with no wrong answers recorded. A hand-written interpreter (the approach of tla-ts's `JS.tla`) was rejected: it drifts from the spec, and nothing ties a line of it to a line of the standard. Accepted by vjeux, Dec 28 2026.

### DEC-6 — Written from the standards; ecma-formal's code is not reused

vjeux, Dec 28 2026: "ecma-formal, let's not reuse their code so no need to contact them." The semantics is written from ECMA-262, the WHATWG standards and Node's documentation and behavior (since Dec 30 2026 from Node's source, spec 021 DEC-6). No code from ecma-formal is copied, ported or adapted; its design and public results may be cited ([docs/prior-art.md](../../docs/prior-art.md)). Its author was contacted once, at vjeux's word ("Can you create an issue asking for a license as well", Dec 28 2026), to ask for a license ([drcarney66/ecma-formal#3](https://github.com/drcarney66/ecma-formal/issues/3)); a license would not change this decision by itself. tla-ts's code is not reused either: its license asks for written permission for some uses.

### DEC-7 — The latest published versions, swappable

vjeux, Dec 28 2026: "pins: let's use the latest published version for each. Can we make it modular so that different versions can be swapped easily?" Every upstream input defaults to its latest published version, Lean included (spec 003 FR3, FR7), and versions are parameters of the semantics (FR12, spec 003 FR12–FR13): another ECMA-262 edition, version of a web standard, or Node, React, TypeScript or bundler release is added beside the others as data and chosen by a version set.

### DEC-8 — The entire stack, to check browsers

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Then "Same for glsl", "Same for image loading..." and, at 11:48, "You may want to split into sub projects". Everything the plan had left as a choice because it is computed below the web's APIs (pixels and the rasterizers of fonts and shapes, image decoding, shader output, decoded media, audio samples, the bytes of network protocols) is now formalized, and so are WebAssembly and Intl. Where the standards leave a result open, the semantics is the set of results they allow, narrowed by each engine's profile, so a browser can be checked by asking whether its result is in its set (FR13). The parts that need no JavaScript are standalone sub-projects (spec 060). Coordinator's decision on the split and the order, Dec 28 2026.

### DEC-9 — The review of the stack: what was missing, and two questions for vjeux

vjeux, Dec 28 2026, 18:22 Paris: "Are we missing any subsystem from the web ecosystem stack?" The coordinator checked every subsystem a browser or Node exposes against the specs, and ran the pinned Chromium for those the specs had filed as unshipped. Added where a spec already owns the kind: Chromium's built-in AI APIs and `navigator.cpuPerformance` (spec 024 FR19, FR13), the Public Suffix List (spec 020 FR10), HTTP authentication (spec 020 FR25), navigations from the browser's own interface (spec 020 FR23), and ECMA-426's source maps (spec 040 FR8). Two questions went to vjeux, who answered the same day at 18:29 Paris, "1 yes 2 no": a PDF viewer becomes a new sub-project (spec 060 DEC-6, spec 070), since Chromium and Firefox render PDFs on navigation and HTML's `navigator.pdfViewerEnabled` refers to it; and other JavaScript runtimes (Deno, Bun, and WinterTC's common API) stay out. Deliberately out: browser extensions, DevTools and WebDriver protocols (these three since Dec 30 2026 at the end of the plan, DEC-15), commercial DRM (closed systems; Clear Key is modeled), and browser interface beyond the choices it feeds in. Coordinator's decision for what was added to existing specs, and vjeux's for the two questions, Dec 28 2026.

### DEC-10 — Every subsystem complete before React

vjeux, Dec 28 2026, 21:47 Paris: "Can you update the overall plan to focus on completeness of subsystems before going to react work", and at 21:51: "Same for the click handler of a typescript app. Let's do it last after we have the entire browser in lean". FR10 now brings each subsystem to completeness (ECMA-262 with WebAssembly and Intl, the web platform whole with workers, storage, devices and security policies, Node whole, the rest of the browser, and the whole stack under it, then browsers checked against it); only then come the front end, the checker, the proofs and the speed layers with the Intent's example for a TypeScript app, and React last: running it, its tests and facts, its library model, and the example for a React app. M1 keeps the example in miniature, on a page of plain JavaScript, because it is how the walking skeleton shows that the layers fit. Decided by vjeux, Dec 28 2026; the milestones' order is spec 006 DEC-6.

vjeux, Dec 28 2026, 22:09 Paris, on test262's property escapes, which time out on L0: "But that defeats the purpose if it times out on normal lean no?" A run that times out checks nothing, so complete (FR10) now also means no timeout and no stop at a limit of the semantics: every run reaches its result within the release check's budget, capped at 1 billion steps, 30 minutes and 16 GB a run so that it is not raised until everything passes (the tooling lane measured that every other run that ends does so within it, and a property escape takes 2.3 to 3.2 billion steps), and M2 takes the fast paths that those runs need, each proved equal to the text's algorithm (spec 006 M2). Decided by vjeux, Dec 28 2026.

### DEC-11 — The whole browser is the project

vjeux, Dec 28 2026, 22:48 Paris, asked whether he wanted the entire browser and the stack under it complete in Lean before the first TypeScript app: "Yes. The react/typescript is just an excuse, building the whole browser to spec in lean is the real project". With Node, which DEC-1 put in from the start ("That should also include the browser/node environment") and FR10 orders, the Intent now says so: lean-web is the whole browser written to its specifications and Node written to what its release does (spec 021 DEC-1; since Dec 30 2026 to its source, DEC-6 there), each subsystem complete and checked, the browser's against the real browsers and Node against its release. The click example of DEC-2, for a TypeScript app and then a React app (FR10), is a demonstration of what that semantics allows and comes last; it shaped effects, causes and choices, which stay, but it is not the goal. Decided by vjeux, Dec 28 2026.

### DEC-12 — No walking skeleton; causes, effects and the checker at the very end

vjeux, Dec 28 2026, 23:11 Paris: "Please stop the "walking skeleton" and the effect work. This should happen at the very end". M1 no longer builds the checker, the proofs and the click example in miniature (spec 006 DEC-7): it is the foundations alone, which hold on `main`. The causes, fairness and the effect kinds that properties are stated over (spec 014 FR4, FR6, FR13, FR16 to FR19) are built with the checker in spec 006 M5, and effect analysis (spec 052) with the proofs about programs in M7, after every subsystem; proofs that the project's own speed-ups are right (spec 002 FR3) are due with each speed-up as before. What a run outputs (printed text, test results, what tests compare) stays with the subsystems as their observation (spec 014 FR8). This replaces the line of DEC-10 that kept the example in miniature in M1. Choices are built with the subsystems, which need them (M3's event loop, timers, answers and user input are choices); the causes and the effect kinds that only properties read stay in the design and are built at the end. Decided by vjeux, Dec 28 2026.

### DEC-13 — Every subsystem at once, horizontally (its "at once" superseded by spec 006 DEC-9)

vjeux, Dec 29 2026, 02:09 Paris: "Please do this horizontally in bulk instead of whatsver is needed for one example. We want EVERYTHiNG so we need to schedule the work that way. Your way would take forever. Please encode it in the spec and whatever you need not to regress", and at 02:11: "We should have all of CSS done now and not in M11 for example. Please revisit all the milestones". FR10's items 1 to 4 are no longer in sequence: every subsystem is worked on now, every text of its Scope pinned and transcribed in bulk, by construct (spec 002 FR18, DEC-4); spec 006's milestones are checkpoints that end in any order (spec 006 DEC-8), and spec 004 FR25 counts what is done for every subsystem and refuses a landing that lowers it. Items 5 and 6 still come after all four (DEC-10, DEC-12). Decided by vjeux, Dec 29 2026. Since spec 006 DEC-9 (vjeux, Dec 29 2026, 12:56 Paris: "I want completion over a bunch of half done"), a few subsystems are worked on at a time, one agent each, each brought to completeness before its agent takes another; within a subsystem the work stays horizontal. Since spec 006 DEC-10 (Dec 30 2026) it is one agent for each subsystem, all of them side by side.

### DEC-14 — Long runs get their own limits, by name

The tooling lane measured on Dec 29 2026 that four tests of test262, eight runs since each runs in both modes, need more than the default budget on the plain semantics: `staging/sm/expressions/nullish-coalescing.js` (3.2 billion steps, 46 minutes), `staging/sm/Array/toSpliced-dense.js` (4.3 billion, about 60 minutes), and `built-ins/decodeURI/S15.1.3.1_A2.5_T1.js` and `built-ins/decodeURIComponent/S15.1.3.2_A2.5_T1.js` (12.5 billion and about 2.5 hours each, by the rate, until they are run whole), and that they keep about 15 bytes a step because the store never drops a cell. Compiling them (spec 030) before the end would reorder vjeux's plan of Dec 28 (DEC-10), so the decisions inbox ruled, Dec 29 2026, 04:03 Paris, without a question to him: the default budget stays for every run; a run that needs more gets its own limit by name in `tests/long-runs.toml`, about 1.5 times its measurement and at most 15 billion steps and 4 hours; memory stays at 16 GB for all, so the listed runs count as complete only once the store drops what nothing reaches (spec 011); the release check prints each listed run beside its measurement; and the speed layers take them as their first targets. If the listed runs cannot fit in the release check's 24 hours, the question goes back to the inbox. Decided within vjeux's order, Dec 29 2026.

On Dec 31 2026 the tooling lane let some of the 884 runs of test262's property escapes go on, now that the store drops what nothing reaches: of 54 none ended within a billion steps, and the four that had more ended after 1.13 to 1.45 billion, in 14 to 18 minutes and with 1.8 to 3.1 GB. So most of these 442 tests get a line of their own, which nobody writes by hand: `--budget release --update` measures each with the most that any run may have, and writes its line and its limit. With 1.5 billion steps for every run they would pass without a name; the billion stays, since a budget that grows until everything passes holds nothing.

### DEC-15 — WebDriver, browser extensions and the developer tools, at the end

vjeux, Dec 30 2026, 01:29 Paris, after the inventory of what browsers ship (spec 020 DEC-10) had named three parts that DEC-9 left out, and whether they should come in: "The 3 of them look useful. Can you add them at the end". They are subsystems of their own on spec 006's map, taken when every other subsystem of FR10's items 1 to 4 is complete, each with a spec that its agent writes first:

- **WebDriver** (number 042): WebDriver and WebDriver BiDi of the W3C, both pinned, with AT Driver, and WPT's `webdriver/`.
- **Browser extensions** (number 043): the Web Extensions community group's draft, and each browser's own declarations of its extension APIs (Chromium's and Firefox's schemas, which are data) where the draft says nothing.
- **The developer tools** (number 044): the Chrome DevTools Protocol, whose domains, commands and types are published as data, and WebKit's and Firefox's protocols; the tools' own windows are programs that run on it.

What stays out, each found by the inventory: Widevine and other closed DRM; services of a browser's maker (sync, Safe Browsing's lists, Cast), whose answers are choices (spec 014); a browser's own windows, beyond the choices that they feed in; and what no pinned browser gives to a page, checked by running it (WebNN, WebMCP, Direct Sockets and the other APIs of Isolated Web Apps, Apple Pay and AirPlay outside of Apple's systems). Decided by vjeux, Dec 30 2026.

### DEC-16 — C, C++ and Rust, the languages that the stack is written in

vjeux, Jan 1 2027, 13:02 Paris: "Can you create a new lane (with additional agent) for the C/C++ specification. It seems that most of the code is written in this language so we should have support for it too", and at 13:24: "Yeah do rust too with another lane". Until now a program in these languages was of interest only where no standard describes what it does, and its meaning came from a compiler's tree (spec 021 FR25). Now the languages have a semantics of their own, from their own texts (spec 060 DEC-8, DEC-9), to which that can be moved. They belong to FR10's item 4, are brought to completeness beside the browser, and come with two agents more (spec 006 DEC-25), so nothing of the browser waits for them. Decided by vjeux, Jan 1 2027.
