**ID**: `014-host-choices-causes-effects` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: host · **Builds on**: spec 001, spec 011

# Host interface, choices, causes and effects

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The seam between JavaScript and the world. ECMA-262 leaves some operations to its host (`HostEnqueuePromiseJob`, `HostLoadImportedModule`, …); the web platform and Node are hosts. This spec defines that interface once for every environment, plus the three things every environment shares: **choices** (everything the program does not decide), **effects** (everything the program does to the world) and **causes** (why a piece of code is running). A property like "no request because of this click" (spec 041, 051) is stated in these terms.

## Terms

- **Environment**: a host with its state: the web platform, Node, or the minimal one that test262 needs.
- **Hook**: an operation that ECMA-262, or a standard that extends it, leaves to its host (Annex A).
- **Open point**: a place where a text leaves the answer to the implementation. ECMA-262's are spec 012 FR8's, the web standards' are FR11's.
- **Steps in parallel**: steps that a standard runs beside its event loop (HTML §2.1.1), until they queue a task or end.
- **Outside**: the user, the network, devices, the operating system, other programs, the clock, randomness, and what an implementation decides for itself.
- **Coalesced work**: a task or a microtask that a second request joins instead of queuing another one.

## The shape in Lean

```lean
namespace Host

/-- Why code is running: the event or task at the root, and the chain of tasks, jobs and
    callbacks that led from it to the current one. -/
structure Cause where
  id     : CauseId
  origin : Origin                 -- Annex F
  parents : List CauseId          -- every contributor (FR6)

/-- Something the run does to the world. Annex E says when each is logged. -/
inductive Effect where
  | request (kind : RequestKind) (method : String) (url : String)  -- a request of Fetch with its
                                                                   -- destination and initiator type,
                                                                   -- WebSocket, Node's sockets
  | connection (origin : String)                                   -- preconnect, dns-prefetch: it
                                                                   -- reaches the network without a
                                                                   -- request (spec 020 FR8)
  | navigation (url : String)
  | window (action : String) (name : String)                       -- opened, closed, moved, fullscreen
  | send (channel : Nat) (bytes : ByteArray)                       -- WebSocket, WebTransport, data
                                                                   -- channels (spec 024 FR5, FR6)
  | storageWrite (area : StorageArea) (key : String)
  | console (level : Level) (text : String)
  | write (stream : Stream) (bytes : ByteArray)                    -- stdout, stderr, files
  | fsChange (op : FsOp) (path : String)
  | process (command : String) (arguments : List String) (isModeled : Bool)  -- spec 021 FR16
  | signal (process : Nat) (name : String)                         -- spec 021 FR8, FR16
  | statement (database : Nat) (sql : String)                      -- spec 021 FR17
  | processExit (code : Int)
  | prompt (kind : PromptKind) (text : String)                     -- a question to the user: alert,
                                                                   -- permission, picker, credentials
  | print
  | clipboardWrite (types : List String)
  | download (url : String) (filename : String)
  | notification (title : String) (tag : String)
  | device (api : String) (action : String)                        -- spec 024 FR13
  | draw (target : Nat) (op : String)                              -- canvas, WebGL, WebGPU, frames
                                                                   -- (spec 023, spec 026 FR14)
  | play (target : Nat) (op : String)                              -- sound and video start, stop
                                                                   -- (spec 027)
  | forcedLayout (api : String)                                    -- a read that brought style and
                                                                   -- layout up to date (spec 020 FR15)
  | layoutShift (score : Rat)                                      -- as Layout Instability scores it
                                                                   -- (spec 022 FR17)
  | blocked (policy : String) (what : String)                      -- a policy stopped something
                                                                   -- (spec 029 FR3)
  | other (name : String) (detail : String)

structure EffectEntry where
  effect : Effect
  cause  : CauseId
  step   : Nat

/-- Everything a run takes from outside. Annex D says when each is allowed. -/
inductive Choice where
  | nextTask    (queueIndex : Nat)            -- which runnable task goes next, within the rules
  | timerFires  (timerId : Nat)
  | goesOn      (id : Nat)                    -- steps that run in parallel go on, and queue their task
  | render      (navigables : List Nat)       -- which navigables have a rendering opportunity
  | response    (requestId : Nat) (r : ResponseSpec)  -- status, headers, body, or a network error
  | arrival     (channel : Nat) (a : Arrival) -- bytes, a message, the end, a close or an error on
                                              -- something open: a body, a socket, a stream
  | userEvent   (ev : UserEvent)              -- click, input, key, focus …, from the harness's set
  | answer      (question : Nat) (a : Answer) -- what the user answers to a prompt
  | reading     (device : Nat) (v : DeviceValue)      -- what a sensor or a device says
  | now         (ns : Nat)                    -- a clock, in whole nanoseconds: the one of timers,
                                              -- performance.now and process.hrtime, or Date's (FR14)
  | random      (bits : UInt64)               -- Math.random, crypto.getRandomValues
  | collect     (objs : List ObjId)           -- garbage collection, for WeakRef and FinalizationRegistry
  | lose        (what : Lost)                 -- the implementation takes something away: a graphics
                                              -- context, a worker, cached or stored data
  | openPoint   (point : OpenPointId) (answer : Nat)  -- one of the answers a text allows (FR11,
                                              -- spec 012 FR8)
  | value       (point : OpenPointId) (v : Data)      -- an answer that no text computes, from the
                                              -- harness's domain
  | interleave  (agent : Nat)                 -- multiple agents
  | memory      (reads : List (Nat × List UInt8))     -- what racing reads of shared memory saw
  | io          (op : Nat) (result : IoResult) -- file, process and socket results in Node

/-- What an environment (web, Node, test262) fills in: its state and what the machine may ask it. -/
structure Environment (M : Model) where
  State  : Type
  hooks  : Hooks M State                     -- FR1: one typed field per host-defined operation,
                                             -- defaults as the standard states them
  own    : AlgId → List (Value M) → Option (Op M State)  -- the environment's own operations
  ledger : State → Ledger                    -- effects and causes (FR5, FR6)
  jobs   : State → List (Value M)            -- the pending jobs
  final  : M.Store → State → String          -- the final state's observation

def Environment.toOps (e : Environment M) : Ecma.HostOps M   -- FR10: what the machine sees (spec 011 FR12)

structure Host (M : Model) extends Environment M where
  valid : State → Prop                       -- true of every state a run reaches
  laws  : Laws toEnvironment valid           -- FR2: every operation keeps `valid`, and more
```

## Requirements

### The hooks

- **FR1 — The hooks.** `Host.Hooks` MUST provide every host-defined operation of the pinned ECMA-262, with the signature the spec gives it: `HostEnsureCanAddPrivateElement`, `HostMakeJobCallback`, `HostCallJobCallback`, `HostEnqueueGenericJob`, `HostEnqueuePromiseJob`, `HostEnqueueTimeoutJob`, `HostEnqueueFinalizationRegistryCleanupJob`, `HostGetImportMetaProperties`, `HostFinalizeImportMeta`, `HostLoadImportedModule`, `HostGetSupportedImportAttributes`, `HostEnsureCanCompileStrings`, `HostHasSourceTextAvailable`, `HostResizeArrayBuffer`, `HostGrowSharedArrayBuffer` and `HostPromiseRejectionTracker`. A hook without an answer in an environment MUST be the standard's default implementation where it states one, and a stop as `unsupported` with its name otherwise. Every other layering point of ECMA-262's Annex D, the hooks that proposals and other standards add, and the host's part of `InitializeHostDefinedRealm`, of agents and of agent clusters MUST have the place that Annex A gives it. An edition that adds or changes a hook MUST fail the check that compares the two.
- **FR2 — Host laws.** The requirements ECMA-262 places on hosts (for example: jobs enqueued by `HostEnqueuePromiseJob` run in FIFO order relative to each other; a job runs only when the execution context stack is empty; `HostLoadImportedModule` calls `FinishLoadingImportedModule` with the same result for the same referrer and request) MUST be stated as `Host.Laws`, each quoting its sentence, and every environment MUST prove them (`theorem Web.hostLaws`, `theorem Node.hostLaws`, `theorem TestHost.hostLaws`). Annex A lists every one of them, with what §4.2 asks of every hook: "It must return either a normal completion or a throw completion." A law about several steps (a job runs on an empty stack, to its end, one at a time) is a theorem about the environment's algorithms and not about one operation; where a standard gives a hook its steps, as HTML does, the law MUST be proved about those steps. A law that those steps do not keep MUST have its page in `docs/spec-issues/`, and is then proved as far as they keep it.

### Choices

- **FR3 — Choices.** Every point where a run's next step does not follow from the configuration MUST draw a `Choice` from the run's choice stream, through one function (`Host.choose`) that checks the choice is allowed in the current configuration (a timer can fire only if it is pending and its delay has passed on the chosen clock; a response must answer an open request; a user event must be in the harness's set; steps go on only while they wait). Annex D gives, for each kind, what it stands for, its fields and the exact condition under which it is allowed; an environment MUST accept a choice exactly when that condition holds. A narrower condition needs what FR12 asks: a theorem, or a comparison, that nothing is lost by it. A `goesOn` choice names steps that a standard runs in parallel, by a number that the environment gave them when they started. Every "in parallel" of a transcribed standard goes on by the choice that Annex C gives for what it waits for (`timerFires` for time, `response` for an answer, and so on), and by `goesOn` when that is nothing a run can see (FR12). A run in which steps never go on is a run that a checker may explore; a property that something happens (spec 041) MUST NOT count it as fair (FR13). An invalid choice ends the run with `invalidChoice`; the checker only generates valid ones (spec 050 FR3).
- **FR11 — The open points of the web standards.** Every place where a transcribed web standard leaves something to the implementation MUST be in its standard's section of `docs/open-points.md` (spec 004 FR26): where it says "implementation-defined", "implementation-specific", "implementation-dependent" or "optionally"; where it says that user agents or implementations "may", "might", "can" or "should"; where a step depends on what the user agent believes, considers or deems; and where it names no order ("sorted arbitrarily"). Each entry MUST have the section, the sentence, what each browser profile does, checked by running the browser where that can be seen, and how a run treats it, one of:
  - **profile**: each browser profile has its browser's answer, and the standards profile the suite's or the text's recommendation (DIFFERENCES.md's rule);
  - **choice**: the run takes it, by the kind that Annex B names;
  - **not observable**: no program, effect or property can tell the answers apart, with the reason;
  - **unsupported**: a run that reaches it stops with its section.

  `cargo xtask open-points --check` (spec 003 Annex A) MUST find these phrases in each pinned text, in small letters or capitals: a sentence of a section that is transcribed and has no entry is an error, and the others are counted, so that the count of what is still open is always known and a new version of a standard cannot add to a transcribed section unseen. The lane that transcribes a section writes its entries. 38 pinned web standards, all but WebAssembly's two interfaces, have 1,111 such sentences, HTML 687 of them; Annex B has the treatment of those that say "implementation-defined".

  Where a standard leaves steps to "other applicable specifications" (DOM's insertion, removing, moving, cloning, adopting, children changed and attribute change steps, HTML's page visibility change steps), they are those of every standard in the Scope of specs 020 to 029 that defines some. One whose steps are not transcribed yet has its entry too, and a run that reaches it stops with its name.
- **FR12 — Steps in parallel.** Every "in parallel" of a transcribed standard MUST be classified in its transcription by what the steps wait for, as Annex C does: a timer, an answer or an arrival, the user, a rendering opportunity, another agent, or nothing a run can see. An environment that lets such steps run only between tasks MUST show that this loses no order of tasks that the standard allows, and nothing else that a program can see: a theorem, or, until there is one, an exhaustive comparison with a model of the text whose size the verification table gives. What the environment does not model (steps that queue tasks on two sources, that queue none, that start others, that await a stable state or that run script) MUST stop the run with its name.
- **FR13 — Fairness.** A run is a finite or infinite stream of choices, and the standards promise little about what has to happen. A liveness property (spec 041 FR3, spec 050 FR9) MUST name the assumptions it needs, each one of these, defined here once as a predicate on runs:
  - `tasksRun`: a task that stays runnable runs. No text promises it (HTML §8.1.7.3 lets the implementation choose the queue every time).
  - `timersFire`: a timer whose time has come fires, and the clock goes on. HTML §8.7 allows any further wait.
  - `stepsGoOn`: steps in parallel that wait for nothing a run can see go on.
  - `answersArrive`: a request gets a response or a network error, and a body its end.
  - `renderingGoesOn`: a visible navigable has another rendering opportunity.
  - `agentsProgress`: an unblocked agent with a thread of its own takes another step, and so does one of the agents that share a thread. ECMA-262 §9.8 promises both ("every unblocked agent with a dedicated executing thread eventually makes forward progress"), so it is the only one that a property has without naming it.

  An assumption MUST NOT speak of the user, of garbage collection ("This specification does not make any guarantees that any object or symbol will be garbage collected", §9.9.1), or of what an implementation takes away: a property that needs one of those is a property of the scenario. The one exception is a plain module's actions (spec 041 FR1), which nobody but the check calls: its check file MAY say that an action is fair (it is called when it can always be called from some point on) or strongly fair (when it can be called again and again).
- **FR14 — Time.** Every time in a run MUST come from a `now` choice. The monotonic clock (`performance.now`, `process.hrtime`, event time stamps, timers) is one for all agents, a whole number of nanoseconds that never decreases. The wall clock (`Date`, HTML's current wall time) is read by a `now` choice of its own, which MAY be any time that `Date` can hold, before the last one too, since High Resolution Time §2.1 lets the wall clock be adjusted; a scenario MAY tie the two together, as the test host does, and then it says so among its bounds. Each profile's coarsening is a function of the clock's value, and of a random value that is drawn once where a browser adds jitter (spec 020 FR26). An environment MAY keep the clock still while a task runs, and move it only from one deadline to the next, as long as no program in that run is given a time; otherwise each read MUST draw a choice.
- **FR15 — Agents and shared memory.** With several agents, every step of the run MUST belong to one agent, named by an `interleave` choice, and agents share only what the standard shares: the blocks of their cluster, waiter lists, and messages. An agent that cannot block (§9.6.2) never waits. What a racing read sees is a `memory` choice, checked against the memory model once the candidate execution is complete (spec 024 FR3, spec 013 DEC-2). An environment MAY let one agent run several steps before another one is named only where no other agent can see the difference, with a theorem that says so.

### Causes

- **FR4 — Causes.** Every task, job, timer, callback and event listener invocation MUST carry a `Cause`: a new one when the harness injects an event, a load or a response; otherwise the cause of the code that created it (a promise job takes the cause of the code that resolved the promise and the cause of the code that registered the reaction, both recorded; FR6). The current cause is part of the host state (FR10). Annex F lists every origin with its parents.
- **FR6 — Cause chains for joins.** Where code runs because of two things (a promise reaction: who resolved it, who registered the reaction; a React effect: the render and the state update), the cause MUST record every contributor, and "caused by X" MUST mean "X is an ancestor through any contributor". `Host.causedBy (t : Causes) : CauseId → CauseId → Prop`, over the run's table of causes, is defined once, here, and the bit test the checker and the kernel run (`Causes.isCausedBy`) is proved to decide it.
- **FR16 — Coalesced work has every cause.** Where a standard lets a request join work that is already queued, the cause of that work MUST have the causes of all requests that joined before it ran, not only of the first, nor only of the last where each one replaces the work of the one before. At least these are such places: DOM's mutation observer microtask ("If the surrounding agent's mutation observer microtask queued is true, then return", §4.3) with its slot change signals, HTML's backup element queue of custom element reactions, its `toggle` tasks of `details`, `dialog` and popovers, its rendering task with animation frames, a media element's pending play promises, the task flags of Performance Timeline and Intersection Observer, resize observations, CSSOM View's pending scroll events, the Selection API's scheduled `selectionchange`, the Cookie Store's observable changes, the equivalent jobs of Service Workers, the Streams standard's [[pullAgain]], and in Node the flags with which its streams schedule one `nextTick` for several requests. Each such point MUST be in the standard's `points.txt` (spec 020 FR1). Otherwise a click whose mutation joins a queued microtask would seem to cause nothing, and a theorem of that kind would be false.
- **FR17 — Causes are complete, and never guessed.** Over-approximation is the safe side: a cause MAY have a parent that did not matter, and MUST NOT lack one that did. Every value that carries work from one piece of code to a later one (a registered callback, a stored promise, a queued record, a message, a stream chunk, a wait on shared memory, a lock) MUST keep the cause of who put it there. Where code runs that keeps no cause, the run MUST stop and say so instead of giving it none. What a standard runs because something changed (an observer's callback, the end of a transition, the reaction of a custom element) has the change among its causes. Data that flows through memory, storage or the DOM into code that reads it is not a cause: code that reads a variable is not caused by the code that wrote it. So a program that batches work behind a flag of its own, or that a click leaves a note for, hides that click from its causes. Every report that uses causes MUST say so (spec 041 FR5); the property that sees data is the comparison of two runs (spec 051 DEC-2). A library that batches (React's updates, FR6 and spec 053) MUST have points of its own, listed like a standard's, where its records keep their causes, or a check of causes through it MUST NOT report a pass.
- **FR18 — Causes and effects change nothing.** The ledger is about a run and no part of it that a program can see: a machine step MUST give the same value and the same allowed choices for any two ledgers that have the causes which the state remembers, and a store that differs at most in the fields where an environment keeps causes, which no algorithm of a program may name: `gen --check` MUST refuse a transcription that does. `theorem Host.ledger_is_invisible` MUST state it for every environment, so that a hook that keeps causes (`HostMakeJobCallback`, whose default leaves [[HostDefined]] ~empty~) still answers as the standard asks.

### Effects

- **FR5 — Effects.** Every operation of an environment that acts on the world outside the program MUST append an `EffectEntry` with the current cause and step, and MUST do so in the environment's algorithm at the point its standard says the effect happens (for `fetch`, when the request is started per the Fetch standard; for `img.src`, when the image's update-the-image-data steps start a fetch). An environment MUST NOT have a way to reach the outside that does not log an effect (spec 052 relies on it). Annex E lists every kind with its fields, the moment it is logged and which properties count it.
- **FR19 — Kinds of effects are complete.** `Effect.other` is for what no API of the Scope of specs 020 to 029 does; an API of theirs MUST have its kind in Annex E. `Effect.isRequest` MUST hold of exactly the kinds that Annex E says reach the network, a new kind MUST say so there, and spec 041 FR3 has a pattern for each kind. An effect that an environment cannot decide MUST be logged as if it happened, never left out, or the run MUST stop as `unsupported`, and what runs outside the semantics MUST count as reaching the network, since nothing says that it does not (a child process, native code).

### Replay and observation

- **FR7 — Replay.** A run MUST be replayable from its starting configuration and its choice stream alone (spec 001 FR2), and the runner MUST be able to print and read choice streams (`*.choices` files), which are the traces of spec 050. The format is Annex G's. A reader MUST refuse what it does not know, with the line's number, and never skip it.
- **FR8 — The observation type.** `Host.Observation` (spec 001 FR3) MUST be defined here: the effects log in order (console and standard output are effects), uncaught errors and unhandled rejections reported through `HostPromiseRejectionTracker`, the causes those mention with their ancestors, the final environment state through the environment's serializer, and how the run ended: `completed`, `exited code`, `outOfSteps`, `invalidChoice`, `unsupported what` (spec 004 FR17) or `stopped why`. Only `completed` and `exited` are ends of a program. What an environment also observes when it is asked to (frames, audio, the accessibility tree, bytes of connections: spec 001 FR3) is a field of its own, absent when nobody asked. An error's report MUST say what the program threw without running any of its code, and "not known" where that would need it.

### Environments

- **FR9 — The minimal test host.** `TestHost` MUST implement the hooks for test262: a global object with `print`, the `$262` API (`createRealm`, `evalScript`, `detachArrayBuffer`, `gc`, `global`, `IsHTMLDDA`, `AbstractModuleSource` where the edition has it, `agent` with `start`, `broadcast`, `getReport`, `sleep`, `monotonicNow`, and inside an agent `receiveBroadcast`, `report`, `leaving`, `sleep`, `monotonicNow`), FIFO job queue, and module loading from the test's directory.
- **FR10 — The host fills the machine's seam (spec 011 DEC-3).** Every `Host.Host M` MUST provide `toOps : Ecma.HostOps M` built from its hooks. The effects log, the causes, the current cause, and the task, job and timer queues MUST live in the host state, and `theorem Machine.host_only_through_op` MUST state that a machine step changes the host state only through `HostOps.op`.
- **FR20 — Order of work.** *(review)* Causes (FR4, FR6, FR16, FR17, FR18, Annex F), fairness (FR13), and the effect kinds that only properties read (`forcedLayout`, `layoutShift`, `draw`, `play` and `blocked`, FR19, Annex E) belong to spec 006 M5, with the checker, and not before (spec 001 DEC-12). Where a requirement of any spec says that an effect is logged "with its cause" or a cause chain, the cause comes in M5, and no earlier milestone counts it; until then the effects of FR5 are logged without their causes, as the observation of a run (FR8), and the cause code already on `main` stays as it is. The hooks, the choices and the observation come with the subsystems that need them: each kind of choice (Annex D), and each kind of effect that a test or a browser shows (requests, output, storage, navigation and the like), comes with the first requirement that needs it, in the same hand-off, with its reader and its printer (Annex G) and its case in the round-trip tests; patterns and forms (spec 041 FR3, FR6) come in M5. Until such a choice or effect is there, an API that needs it MUST stop as `unsupported` with its name. Nothing stops for a cause or for an effect kind that only properties read: before M5 it is just not logged. The plan says which are there.

## Annex A — The hooks

Clauses are ES2026's. *Page*: what HTML §8.1.6 gives as steps, or the default. *Laws*: what the text requires of a host, each one of `Host.Laws` or a theorem about the environment's algorithms (FR2).

| Hook | Parameters | Page | Node | Laws |
|---|---|---|---|---|
| `HostEnsureCanAddPrivateElement` §7.3.29 | _O_ | §8.1.6.1: *TypeError* for a `WindowProxy` and a `Location` | never called: "only invoked by ECMAScript hosts that are web browsers" | returns ~unused~, with no other step, for an object that is not a host-defined exotic object; two calls with the same _O_ return the same kind of completion |
| `HostMakeJobCallback` §9.5.2 | _callback_ | §8.1.6.6.6: keeps the incumbent settings and the active script | the default, which hosts "that are not web browsers must use" | a JobCallback Record whose [[Callback]] is _callback_ |
| `HostCallJobCallback` §9.5.3 | _jobCallback_, _V_, _argumentsList_ | §8.1.6.6.1 | the default, as above | "must perform and return the result of Call(_jobCallback_.[[Callback]], _V_, _argumentsList_)" |
| `HostEnqueueGenericJob` §9.5.4 | _job_, _realm_ | §8.1.6.6.3: a task of the JavaScript engine task source | a task of its own (spec 021 FR5) | the job laws below |
| `HostEnqueuePromiseJob` §9.5.5 | _job_, _realm_ | §8.1.6.6.4: a microtask | the microtask queue, after `process.nextTick`'s | the job laws; "Jobs must run in the same order as the HostEnqueuePromiseJob invocations that scheduled them"; when the job runs, code can be evaluated in _realm_ (unless it is *null*), and the active script or module is the one of the call. HTML's steps do not keep the last law: they set a script only while the callback runs, and the one of when the callback was made (§8.1.6.6.6). It needs its page (FR2). Node, and the shells of SpiderMonkey and JavaScriptCore, have no active script in a job (`docs/disagreements.md`) |
| `HostEnqueueTimeoutJob` §9.5.6 | _timeoutJob_, _realm_, _milliseconds_ | §8.1.6.6.5: run steps after a timeout | a timer | the job laws; "after at least _milliseconds_ milliseconds" |
| `HostEnqueueFinalizationRegistryCleanupJob` §9.9.4.1 | _finalizationRegistry_ | §8.1.6.6.2: a task of the JavaScript engine task source | a task of its own, after the microtasks (spec 021 FR5) | the job laws; "if possible": it may never run |
| `HostGetImportMetaProperties` §13.3.12.1.1 | _moduleRecord_ | §8.1.6.7.1: `url`, `resolve` | `url`, `filename`, `dirname`, `resolve`, `main` (spec 021 FR3) | a List of Records with a property key in [[Key]] and a value in [[Value]] |
| `HostFinalizeImportMeta` §13.3.12.1.2 | _importMeta_, _moduleRecord_ | the default | the default | returns ~unused~ |
| `HostLoadImportedModule` §16.2.1.10 | _referrer_, _moduleRequest_, _hostDefined_, _payload_ | §8.1.6.7.3: fetch a module script, or a *TypeError* for `import()` in a worklet or a service worker | spec 021 FR2 and FR3's resolvers | `FinishLoadingImportedModule` is performed with the same _payload_, now or later; the same _result_ "each time" for the same referrer and an equal request that succeeded; a JSON request gives what `ParseJSONModule` gives, or a throw completion |
| `HostGetSupportedImportAttributes` §16.2.1.12.1 | none | §8.1.6.7.2: « *"type"* » | « *"type"* »; the release refuses other attributes itself, with a *TypeError* (`ERR_IMPORT_ATTRIBUTE_UNSUPPORTED`) for an `import` declaration too, where the text has a *SyntaxError*: a difference to list | a List of Strings, the same one in the same order every time |
| `HostEnsureCanCompileStrings` §19.2.1.2 | _calleeRealm_, _parameterStrings_, _bodyString_, _direct_ | §8.1.6.2: the Content Security Policy's check (spec 029) | the default, or a throw completion with `--disallow-code-generation-from-strings` | none beyond its result's type |
| `HostHasSourceTextAvailable` §20.2.5 | _func_ | the default, *true* | the default | "must be deterministic with respect to its parameters" |
| `HostResizeArrayBuffer` §25.1.3.8 | _buffer_, _newByteLength_ | the WebAssembly JavaScript Interface §5.3's: it grows the memory whose buffer it is, by whole pages, and answers ~unhandled~ for every other buffer | the same | does not detach _buffer_; after ~handled~ its length is _newByteLength_ |
| `HostGrowSharedArrayBuffer` §25.2.2.4 | _buffer_, _newByteLength_ | the default; the threads proposal's §4.3 with shared memories (spec 016 FR7) | the same | a *RangeError* for a length below the current one or above the maximum, unless ~unhandled~; after ~handled~ a ~seq-cst~ write of the length is in the candidate execution |
| `HostPromiseRejectionTracker` §27.2.1.9 | _promise_, _operation_ | §8.1.6.4: the lists of rejected promises, `unhandledrejection` and `rejectionhandled` | `unhandledRejection` and `rejectionHandled` (spec 021 FR8) | after *"handle"* it "should not hold a reference to _promise_ in a way that would interfere with garbage collection" |

**The job laws** (§9.5), for the four hooks that enqueue: a job runs "when there is no running context in the agent for which the job is scheduled and that agent's execution context stack is empty"; "Only one Job may be actively undergoing evaluation at any point in time in an agent"; "Once evaluation of a Job starts, it must run to completion before evaluation of any other Job starts"; the job "must return a normal completion"; it runs in the agent that owns _realm_.

**The other layering points** (Annex D of ECMA-262, §9, §29):

| Point | Where it is |
|---|---|
| `InitializeHostDefinedRealm` §9.3.1: the global object, the *this* value, the properties of the global object | algorithms of the environment's program: the realm of a window, a worker or a worklet (HTML §8.1.3), Node's global, the test host's |
| The global object §19: its [[Prototype]] and further properties | the same |
| Agents §9.6: [[LittleEndian]], [[CanBlock]], [[Signifier]], [[IsLockFree1]], [[IsLockFree2]], [[IsLockFree8]] | the environment's Agent Record: little-endian in every profile; [[CanBlock]] *false* for windows, service workers and worklets, *true* for dedicated and shared workers (HTML §8.1.2.2) and for Node; the lock-free sizes are the profile's. These, [[LittleEndian]] and [[Signifier]] never change; in a cluster the first two agree and the signifiers differ (§9.7) |
| Agent clusters §9.7: which agents share, and what stopping one does | HTML §8.1.2.2, spec 024 FR1; "it must not leave some agents in the cluster active while other agents in the cluster are deactivated indefinitely", and when something outside the cluster terminates one of its agents, it terminates them all or lets a remaining one find out which it was |
| Forward progress §9.8 | FR13 |
| When `ClearKeptObjects` is called §9.10 | HTML §8.1.7.3's checkpoint; Node after the microtasks of a callback; the test host after each job |
| [[HostDefined]] of Realm, Script, Module and JobCallback Records | HTML's settings object, script, module script and callback state; what the environment's algorithms put there |
| [[HostSynchronizesWith]] §29.6.4, `HostEventSet` §29.5.3 | messages between agents: a message's sending comes before its arrival; "There is no cycle in the union of host-synchronizes-with and is-agent-order-before" |
| [[IsHTMLDDA]] §B.3.6 | `document.all`, and the test host's object |
| Preparation and cleanup around jobs §9.5 | HTML's "prepare to run script" and its counterpart; causes (FR4) |
| Internal methods of exotic objects not in ECMA-262 §6.1.7.3 | `WindowProxy` and `Location` (HTML §7.2.3, §7.2.4), Web IDL's legacy platform objects and observable arrays, the Exported GC Objects of WebAssembly. Each keeps the invariants, as a theorem, but for the two methods of `WindowProxy` that HTML calls "a willful violation" of them ([[GetOwnProperty]] and [[DefineOwnProperty]], §7.2.3), which are transcribed as they are |
| Extensions §17, §17.1 | an environment adds objects, properties and functions, and no syntax; it changes no early error, and none of the forbidden extensions of §17.1 is in it |
| Reporting an error of a cleanup callback §9.9.4.1 | HTML's "report an exception"; Node's `uncaughtException` |
| `debugger` §14.16.1 | no debugger is there, so it does nothing |

**Hooks from proposals and other standards:**

| Hook | Text | Where it is |
|---|---|---|
| `HostGetCodeForEval` (_argument_), and `HostEnsureCanCompileStrings` with _codeString_, _compilationType_, _parameterArgs_, _bodyArg_ | Dynamic Code Brand Checks; HTML §8.1.6.2 and §8.1.6.3 | with Trusted Types (spec 029), under the version set that has the proposal; until then a `TrustedScript` given to `eval` is unsupported |
| `HostSystemUTCEpochNanoseconds` (_global_) | Temporal; HTML §8.1.6.5 | FR14's wall clock: the steps that Temporal gives for it by default, or HTML's, ask `#currentTimeInNanoseconds` (spec 010 FR10) |
| `HostEnsureCanCompileWasmBytes` | Content Security Policy §4.5 | spec 016, spec 029 |
| `#currentTime`, `#currentTimeInNanoseconds`, `#random`, `#hostReferences`, `#garbageToTake`, `#registersForCleanup` | ours: what ES2026 calls "implementation-defined" without an operation's name (§21.4.2.1, §21.3.2.28, §9.9.3) | operations of every environment; FR14, spec 012 FR8, spec 013 FR5 |

## Annex B — What the web standards leave to the implementation

The 146 sentences of the WHATWG standards that say "implementation-defined" or "implementation-specific" (HTML 91, Fetch 18, Console 14, File System 7, Infra 5, Web IDL 4, Storage 3, Notifications 2, Streams 1, Test Utils 1; none in DOM, URL, Encoding, XMLHttpRequest, WebSockets, Fullscreen, MIME Sniffing, Compression, Compatibility, Quirks Mode or URL Pattern), by how a run treats them. They are those of the pinned versions of HTML, DOM, Fetch, URL, Encoding, Web IDL, Console, Storage, Streams, MIME Sniffing and XMLHttpRequest, of the version of Infra of July 2026, and of those of Dec 28 2026 for the others, which nothing pins yet. Of the other pinned texts these have some too: UI Events, Pointer Events, High Resolution Time, Navigation Timing, Long Animation Frames, Service Workers, the File API, Cookies (the layered draft), Fetch Metadata and the WebAssembly JavaScript Interface. FR11's page has each sentence, and the "may" and "optionally" ones besides.

| What | Where | Treatment |
|---|---|---|
| Which task queue goes next | HTML §8.1.7.3 | choice, `nextTask` |
| A further wait of a timer, before a scroll to a fragment, before speculation rules, before an `EventSource` reconnects | HTML §8.7, §7.4.6.2, §7.6.3, §9.2.2, §9.2.3 | choice: `timerFires` or `goesOn`, at any time after it is allowed |
| When a rendering opportunity comes, the refresh rate, the render-blocking timeout | HTML §8.1.7.3, §3.1.6 | choice, `render` |
| When garbage is collected | HTML §8.1.6.6.2, Test Utils §4 | choice, `collect` |
| The user's requests: a close request, a key that goes down, stays down or goes up, a text that an input method composes or accepts, a download preferred to a navigation, a picker, starting a media element, interest in a link | HTML §6.10.1, §4.6.6, §4.10.5, §4.8.11.5, §7.6.1.3; UI Events §3.5, §3.6 | choice, `userEvent` or `answer` |
| Address lookup, which connection wins, proxies, how many attempts | Fetch §2.5, §2.6, §4.1 | choice, `response` at Fetch's level; the resolver's and the network's below it (spec 069 FR3) |
| How the bytes of a body are split into chunks | Fetch §4.4 | choice, `arrival` |
| A response of the user agent's own instead of the network's | Fetch §4.2 | profile: none |
| Which worklet global scope runs, how many there are, how long a worklet may run | HTML §11.1.2, §11.2.2, §11.3.1.2 | choice, `openPoint`; `lose` when one is stopped |
| How long a shared worker outlives its documents | HTML §10.2.3 | choice, `lose` |
| How a download is named and saved | HTML §4.6.6 | profile for the name, which the `download` effect has; the rest is not observable |
| Which image source of a set, when lazy loading starts, which speculative loads run | HTML §4.8.4.3.7, §2.5.7, §7.6, §13.2.8 | profile where the browser's rule is known, else choice, `openPoint`; the request is an effect either way |
| Which documents share a browsing context group, whether isolation is "logical" or "concrete" (also of a shared worker), whether a navigation is blocked for flooding, history's length, target names' search order | HTML §7.1.3.2, §10.2.4, §7.3.1, §7.2.5, §7.3.1.7 | profile |
| The order of `Storage` keys, of `BroadcastChannel` destinations, of serialized attributes | HTML §12.2.1, §9.5, §13.3 | profile; choice, `openPoint`, where the browser's order is not fixed |
| A new timer's number | HTML §8.7 | profile: in all three browsers 1, 2, 3 and so on, and a cleared number is not used again |
| Messages of exceptions, `stack` strings, an `error` event's message, file name and position | Web IDL §3.14.3, §4.4, HTML §2.7.3, §8.1.4.6 | profile; a run that reads one before its profile has it stops |
| Focus rings (`:focus-visible`), `preload` defaults, whether a page can set the volume, which controls have a picker, which of several events stands for a close request, which script an error is muted by, the realm of the error that aborts a body, default labels, file types by name, `imageOrientation` and color defaults, quality defaults, blur limits, line breaks of `wrap=hard`, the default encoding | HTML §6.6.6, §4.8.11.5, §4.8.11.13, §4.10.5, §6.10.1, §8.1.4.6, §15.5, §8.11.2, §4.12.5, §4.10.11, §13.2.3.2, Fetch §4.7, File System §2.3.1, Infra §2.3 | profile |
| Whether PDF is shown inline | HTML §8.10.1.6, §2.1.6 | profile |
| `User-Agent`, request priority, network partition keys, a worker's top-level origin, the origin in the URL of a blob whose origin is opaque | Fetch §2.2.2, §2.2.5, §2.7, §4, §5.4, HTML §8.1.3.1, §10.2.6.2, Service Workers Appendix A, File API §8.2 | profile |
| Which schemes count as secure for cookies, cookies for a public suffix, how `SameSite` is applied | Cookies §5.5.1, §5.5.2 | profile (spec 069 FR5) |
| How fine clocks are, and their jitter | High Resolution Time §4 | profile (FR14) |
| How long style and layout took in a script, how sure a navigation's times are | Long Animation Frames §2.2, Navigation Timing §3.3 | `value` |
| The *NaN* that a WebAssembly function gets, its limits, and the exceptions for a full stack and for no memory | WebAssembly JavaScript Interface §5.6, §7, §8 | profile (spec 016) |
| What the requests of an extension say | Fetch Metadata §4.4 | not modeled until extensions come, at the end (spec 001 DEC-15) |
| What a page's history entry keeps of the user's state (form values, scroll positions of regions) | HTML §7.4.1.1 | profile |
| What the console shows: groups, traces, formats of objects and times, how much is buffered | Console §1.1.8, §1.3, §1.4, §2 | the `console` effect has the level and the arguments as text in the profile's format |
| Storage's usage and quota, limits on inputs, sizes and numbers, which bytes of media are asked for, when a load counts as stalled, the times of frames that a file gives none | Storage §6, Infra §3.2, Notifications §2, HTML §4.8.11.5, §4.8.11.6 | profile for limits and rules; `value` for usage and quota |
| Activating a notification: a window or an event | Notifications §2.7 | profile |
| Checks for malware, file locations, how data is stored, root names | File System §2.1, §2.5, §3, Storage §4.6 | not observable, but for a check that refuses: choice, `openPoint` |
| Theme colors, controls of images and media, text for missing `alt`, suggestions of a list, pickers' looks | HTML §4.2.5.1, §4.8.3, §4.8.14.2, §4.10.5.1.4, §4.10.5.3.9 | not observable to a page; a frame shows the profile's (spec 023 FR15) |
| How many rejected promises are remembered for `rejectionhandled` | HTML §8.1.3.3 | profile |
| Processes for clusters, an assertion of a byte stream | HTML §7.1.2, Streams §4.9.5 | not observable |
| A key's `keyCode`, a wheel's deltas, how long wheel events go to one element | UI Events §7.3.1, Pointer Events §12 | profile; the deltas are part of the `userEvent` |
| The word where it is defined or named, the host hooks' introductions, a realm's global object, worklets' lifetimes in other specifications | Infra §2.3, HTML §2.1.9, §8.1.6, §8.1.3, §11.1.1 | not an open point: the text that follows, or the other specification, defines them |

## Annex C — Steps in parallel

Every "in parallel" that is a step (and no note, example or definition) of the pinned web standards and of the Notifications, WebSockets, Fullscreen, File System and Test Utils standards, by what it waits for, in the versions of Annex B. Among the pinned ones HTML, Fetch, Storage, XMLHttpRequest, IndexedDB, Service Workers, the File API, `requestIdleCallback` and the WebAssembly JavaScript Interface have such steps, and no other. The Streams standard has one, piping (§4.9.1), which it says is "In parallel but not really": it reads and writes from promise reactions, so it takes no `goesOn`, and how far it reads ahead is a point of FR11.

| What waits | For | Goes on by |
|---|---|---|
| Run steps after a timeout (HTML §8.7); `fetchLater` (Fetch §4.12); a timeout of XMLHttpRequest (§3.5.6), of `requestIdleCallback` (§4.1) | time | `timerFires`; the clock moves by `now` |
| Main fetch (Fetch §4.1) with its connections (§2.6), a revalidation (§4.6), downloads and their requests (HTML §4.6.6), `ping` (§4.6.7), the favicon (§4.6.8.9), images (§4.8.4.3), media data and text tracks (§4.8.11.5, §4.8.11.11.3), event sources (§9.2.3), navigation and history (§7.4.2.2, §7.4.5, §7.4.6.1), workers' scripts (§10.2.4, §10.2.6), worklet modules (§11.3.2), WebSocket handshakes (WebSockets §3.1), `Cache.addAll` (Service Workers §5.4.4), and what a service worker's page or browser asks for beside or before its `fetch` event (Appendix A, Handle Fetch and Soft Update) | an answer | `response`, then `arrival` for the rest of a body |
| Reading and sending bodies (Fetch §4.7, §5.2; Service Workers §4.6.7) | bytes | `arrival`; `goesOn` when the page sends |
| Spin the event loop (HTML §8.1.7.3), a module map entry that is being fetched (§8.1.4.2), an image whose document is not fully active (§4.8.4.3.5); a transaction of IndexedDB until the ones whose scope overlaps are over (§2.7.2, which lets an implementation wait longer), its requests one after the other (§5.6), its commit until they are done (§5.4); a service worker's installation and activation until its events are over (Service Workers Appendix A), `ready` (§3.4.2) | a condition that other steps make true | `goesOn`, once it holds |
| Serializing a canvas (§4.12.5, §4.12.5.3), decoding an image (§4.8.3) or a blob (§8.11.2), seeking (§4.8.11.9), destroying documents (§7.5.10), unloading in another event loop (§7.5.9), `persisted` and `estimate` (Storage §8), notifications of a service worker (Notifications §4), entering and leaving fullscreen (Fullscreen §3), a collection asked for (Test Utils §4), scrolling to a fragment (HTML §7.4.6.2), speculation rules (§7.6.3); opening, deleting and listing databases (IndexedDB §4.3); reading a blob (File API §3, §6.2); compiling and instantiating WebAssembly (its JavaScript Interface §5); a service worker's messages, registrations, navigation preload, clients and caches (Service Workers §3.1.5, §3.4, §3.6, §4.1.4, §4.2.6, §4.3, §5.4, §5.5), and starting it for an event (Appendix A) | nothing a run can see | `goesOn` |
| Permission for storage and notifications (Storage §8, Notifications §3), file pickers (HTML §4.10.5.4), protocol handlers (§8.10.1.4), files' permissions (File System §2.1) | the user | `answer` |
| Rendering of a window event loop (§8.1.7.3) | the display | `render` |
| The speculative HTML parser (§13.2.8) | bytes, beside the parser | with the parser's `arrival`; its requests are effects |
| Terminating a worker (§10.2.4) or a service worker (Service Workers Appendix A) | nothing | `lose`, or the page's `terminate()` |
| Another agent's event loop | itself | `interleave` |
| A parallel queue: the history traversal queue (HTML §7.4.1.3), the shared worker manager (§10.2.6.4), the file system queue (File System §2.1), a fetch's own (Fetch §2), the job queues of service workers (Service Workers Appendix A), the connection queues of IndexedDB (§2.8.2) | the steps before it in the queue | as its first steps do; the queue keeps their order |

Steps that "await a stable state" (media elements, §4.8.11) queue a microtask from outside a task, and stop the run until FR12 is shown for them.

## Annex D — The kinds of choices

*Allowed* is the whole condition: `Host.choose` accepts the choice exactly then (FR3).

| Choice | Fields | Stands for | Allowed | Needed by |
|---|---|---|---|---|
| `nextTask` | the queue's place in the environment's list | the task queue that goes next; in Node, the phase's callback | that queue has a runnable task; with `scheduler.postTask`, no runnable task of a higher priority waits | spec 020 FR5, FR26, spec 021 FR5 |
| `timerFires` | the timer's number | a timer's wait is over | it is set, its time has come on the clock, and what HTML §8.7 step 4.2 puts before it has gone | spec 020 FR6 |
| `goesOn` | the steps' number | steps in parallel go on | they wait, and what they wait for has happened (Annex C) | FR12, spec 020 FR5, spec 021 FR5, spec 022 FR12, spec 024 FR2, spec 026 FR10 |
| `render` | the navigables that can present now | a rendering opportunity | each is fully active and visible, and none is named twice | spec 020 FR5, spec 022 FR16 |
| `response` | the request's number; status, status message, headers and body as bytes, or a network error | the answer to a request | the request is open, and the server model has this answer for its method and URL | spec 020 FR9, spec 069 FR3 |
| `arrival` | the channel's number; bytes, a message (text or bytes), the end, a close with code and reason, or an error | what comes in on something open: the rest of a body, a WebSocket, an event stream, WebTransport, a data channel, a pushed message | the channel is open, and the model has it next | spec 024 FR5, FR6, spec 066 FR8, spec 027 FR1 |
| `userEvent` | the event and its fields, listed below | what the user does, unasked | it is in the harness's set, with a count left, and the user is not in the middle of another | spec 020 FR7, FR22, FR23 |
| `answer` | the question's number; accept, dismiss, a text, or the chosen files, devices, credentials or contacts | what the user answers | the question is open, and the answer is one of its kind's that the harness allows | spec 020 FR24, spec 024 FR11 to FR13, spec 029, spec 069 FR5 |
| `reading` | the device's number; its value | a position, a rate, a key, a button, a pose, a level | the device is active and permitted, and the value is in the harness's domain | spec 024 FR13, spec 027 FR9 |
| `now` | nanoseconds | a clock moves on, or is read | for the monotonic clock, a time that is not before the one it shows; for the wall clock, any time that `Date` can hold (§21.4.1.1) | FR14 |
| `random` | 64 bits | a random value; longer ones take several | always, where one is asked for | spec 012 FR8, spec 024 FR10, spec 063 FR14 |
| `collect` | the addresses of objects and symbols | the collector takes them | none of them is live (§9.9.2: a `WeakRef` that would see one is no way to it), and none is in [[KeptAlive]] | spec 013 FR5 |
| `lose` | a graphics context, a worker, a worklet scope, an entry of a cache, a storage bucket, buffered media, a connection, the sound output for a time, a fullscreen element, a pointer or wake lock, a page kept for going back | the implementation takes something away | it is there, and its standard lets it go | spec 020 FR27, spec 024 FR2, FR7, spec 026 FR6, spec 027 FR5, FR13, spec 069 FR6 |
| `openPoint` | the point's number; the answer's place among the allowed ones | one of finitely many answers that a text allows | the profile leaves the point open, and the place is one of its answers | FR11, spec 012 FR8 |
| `value` | the point's number; numbers, strings, bytes or lists of them | an answer that no text computes: sizes before spec 022, how far a smooth scroll has come, spelling, what the clipboard has, what a model or a recognizer says, a blocklist's verdict, statistics, latencies, rows of a database, an encoder's bytes where the encoder is not known | the value is in the harness's domain for the point and has the type of its standard; where a spec gives the allowed answers as a relation (an encoder's valid streams, spec 062 FR3, spec 066 FR14, spec 068 FR15), it is one of them | spec 020 FR12, FR17, spec 021 FR8, FR17, spec 022 FR11, FR14, spec 024 FR11, FR19, spec 027 FR12, FR17, spec 029 FR15 |
| `interleave` | the agent's number | which agent, invocation or timeline takes the next step | the agent can take a step | FR15, spec 026, spec 067 FR2 |
| `memory` | the read events with the bytes that each saw | racing reads | the candidate execution with these values is valid (§29.7.5) | spec 024 FR3 |
| `io` | the operation's number; its result: bytes, a number, an end, a new connection, an exit with its code or signal, or an error's code | the result of a file, process, socket or terminal operation in Node, a signal, an incoming connection | the operation is open, or the model has the event next | spec 021 FR5 to FR8, FR16 |

**User events**, each with its target as a selector that is resolved when it happens, or the page itself: `click`, `dblclick`, `auxclick`, `contextmenu`, `activate` (an element, by assistive technology and so without a pointer or a key), `pointer` (moves, hover), `press` (a key, with its modifiers), `input` (text typed into a control or an editing host), `composition` (an input method), `edit` (another of Input Events' input types: undo, redo, a replacement, a format), `autofill` (fields with their values), `select` (text), `copy`, `cut`, `paste` (with what the clipboard has), `wheel`, `scroll`, `touch` (points of fingers or a pen that start, move, end or are cancelled), `drag` (from, to, with files from outside), `focus`, `blur`, `resize`, `move` (the window), `zoom`, `visibility` (the page is hidden or shown, HTML §6.2), `find` (find-in-page), `close` (a close request), `back`, `forward`, `reload`, `navigate` (an address from the browser's own interface), `print`, `media` (play, pause, seek and volume by a media element's controls or a media key, spec 027 FR1 and FR11), `notification` (a click on one or on its action, or its closing, spec 024 FR2), `permission` (a change in the browser's settings, spec 024 FR12), `install` (the page as an app, spec 024 FR11), `leave` (the window is closed), and what the user or the device changes around the page (spec 020 FR7): `online`, `offline`, `preference` (a user preference media feature with its value, or the languages), `orientation`. Spec 041 FR6 MUST have a form for each. The parts of one event are steps in parallel one after the other (`goesOn`), as spec 020 FR7 orders them.

## Annex E — The kinds of effects

*Network*: whether `Effect.isRequest` holds. *Logged*: the moment, in the standard's own steps.

| Effect | Fields | Logged | Network |
|---|---|---|---|
| `request` | the kind: `fetch` with Fetch's destination and initiator type, `webSocket`, `socket`; the method; the URL | when Fetch's fetch algorithm starts (§4), a WebSocket's handshake begins, Node's socket connects or sends a datagram | yes |
| `connection` | the origin | when a connection is made or a name looked up without a request, a peer connection's checks included, and when the browser fetches something of its own because of the page (an on-device model, spec 024 FR19) | yes |
| `navigation` | the URL | when the navigate algorithm goes to another document, or hands the URL to other software (HTML §7.4.2.3.4); not for a fragment of the same document | yes |
| `window` | what is done; the window's name | when a window or tab is opened, closed, moved, resized or brought to the front, and when fullscreen or picture-in-picture is entered or left | no: what an opened one loads is an effect of its own |
| `send` | the channel; the bytes | when bytes are given to something open: a WebSocket, WebTransport, a data channel, a body that the page streams | yes |
| `storageWrite` | the area: one of Web Storage's two, cookies, IndexedDB, a cache, the origin private file system, or another area that a spec of 020 to 029 has; the key | when the write is stored; a deletion counts | no |
| `console` | the level; the arguments as text | at the Console standard's Printer | no |
| `write` | the stream: stdout, stderr, or a file, one that the user picked for a page included; the bytes | when the write is made | no |
| `fsChange` | the change: create, remove, rename, make a directory, link, set attributes; the path | when the file system changes | no |
| `process` | the command; its arguments; whether the child runs on the semantics (spec 021 FR16) | when a child process starts | yes, since it can do anything; no when it runs on the semantics, for its effects are then in the log themselves |
| `signal` | the process; the signal's name | when it is sent | no |
| `statement` | the database; the SQL | when it runs | no |
| `processExit` | the code | when the process ends | no |
| `prompt` | the kind: `alert`, `confirm`, `prompt`, `beforeunload`, a permission by its name, a picker, credentials, a payment, a share, a protocol handler, an installation; the text that the page chose | when the question is put to the user | no |
| `print` | none | at HTML's printing steps (§8.9.2) | no |
| `clipboardWrite` | the types | when the clipboard changes, by the API or by `copy` and `cut` | no |
| `download` | the URL; the suggested file name | when a response is handled as a download | no: its request is an effect of its own |
| `notification` | the title; the tag | when it is shown | no |
| `device` | the API's name; what is done | when a device is opened, written, moved or watched: sensors, USB, Bluetooth, HID, serial, NFC, MIDI, XR, cameras and microphones, vibration, wake and pointer locks, orientation; and what the browser shows of the page outside it: badges, the content index | no |
| `draw` | the target; the operation | for each drawing operation, dispatch or submission, and for each frame that is presented | no |
| `play` | the target; the operation | when sound or video starts, stops or changes where it goes | no |
| `forcedLayout` | the API's name | when a read finds style or layout out of date | no |
| `layoutShift` | the score | after the frame that moved something | no |
| `blocked` | the policy; what it stopped | before the standard's next step | no |
| `other` | a name; a detail | what no API of specs 020 to 029 does | no |

What stays inside is no effect: messages between agents of the page, writes to the DOM, to shared memory and to the module map, and work that is queued. Nor is how long something takes: a long task is found from the steps and the clock at its start and end (spec 022 FR17), and `Clear-Site-Data` logs a `storageWrite` for each thing it clears (spec 029 FR17).

## Annex F — The origins of causes

| Origin | Runs | Parents |
|---|---|---|
| `load` | the page or the program | none |
| `moduleEvaluation` | a module's body | the evaluation of the module that is evaluated because of it, or the `import()`, and what fetched it |
| `userEvent` | the parts of an event and their listeners | none |
| `reading` | the events of a sensor or a device | what activated it |
| `answer` | the steps after a prompt | what asked |
| `timer` | a timer's callback | what set it |
| `response`, `arrival` | the steps after an answer, a chunk or a message | what made the request or opened the channel; for a body that the page sends itself, who wrote it |
| `io` | a callback of Node | what started the operation; for an incoming connection, what listens |
| `message` | the listeners of a message | what sent it, and what registered the listener |
| `task`, `microtask` | work that an algorithm queued, `queueMicrotask`, `nextTick`, `setImmediate` | what queued it, all of them when it was joined (FR16) |
| `promiseJob` | a reaction | what settled the promise, and what registered the reaction |
| `listener` | an event listener or a callback of an API | the dispatch or the call, and what registered it |
| `animationFrame`, `rendering`, `idle` | callbacks of a frame, the steps of a rendering opportunity, idle callbacks | what asked for the callback; for rendering, every change of the document since the last one |
| `observer` | callbacks of mutation, resize, intersection, performance and reporting observers | every change that was observed, and what registered the observer |
| `reaction` | custom element reactions, and callbacks of a definition | what changed the element, and what defined it |
| `cleanup` | a callback of a `FinalizationRegistry` | what registered the object, and what made the registry |
| `loss` | the events after something was taken away | what created it |
| `agent` | a worker's or a worklet's first script | what created the worker |

## Annex G — The formats

**A `*.choices` file** is JSON Lines in UTF-8. The first line is `{"format": "lean-web choices", "version": <n>, "input": "sha256:…", "versions": "<version set>"}`, where `input` is the content hash of the input (spec 040 FR9); for a lasso (spec 050 FR9) it also has `"cycle": <n>`, the number of choices before the part that repeats. Each other line is a choice: an array of its constructor's name and its arguments, in the order of Annex D, where an event, a result or an answer gives its own name and arguments. Blank lines are allowed.

```
["userEvent","input","#name","Ada"]
["response",5,{"status":200,"statusText":"OK","headers":[["content-type","text/plain"]],"body":"hi"}]
["response",6,"networkError"]
["io",7,"ok",[255,0]]
```

**An observation** is one JSON object: `format` (*"lean-web observation"*), `version`, `exit`, `effects` and `errors` in order, `causes` (those mentioned, with all their ancestors, the oldest first) and `final`. An effect's entry has `step`, `cause` and `effect`; an error's has `step`, `cause`, `kind` (*"exception"* or *"rejection"*), `name` and `message`; a cause has `id`, `origin` and `parents`. Effects, origins and exits are arrays as choices are.

For both: numbers are integers, never with a point or an exponent; a fraction (the score of a layout shift) is an array of its numerator and its denominator; a byte sequence is a string when it is UTF-8 and a list of numbers otherwise; a byte sequence whose text is a string reads back as the same bytes. Adding a constructor does not change the version, and changing one does. An older version is refused, not converted.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `theorem Host.TypesTest.hooks_cover_spec` (every operation that ES2026 leaves open is a hook with the standard's number of parameters, or is listed with the reason why not), `theorem Host.TypesTest.hooks_run_every_name`, `theorem Host.TypesTest.defaults_leave_the_hooks_to_the_host`, `theorem Run.LaterTest.defaults_leave_the_hooks_to_the_host`; `TODO hooks_have_htmls_definitions` (Annex A against HTML §8.1.6) | unit |
| FR2 | `theorem Web.hostLaws`, `TODO theorem Node.hostLaws`, `theorem Host.Test.TestHost.hostLaws`, `theorem Host.Test.schedules`; the job laws for the test host: `theorem Host.Test.job_starts`, `theorem Host.Test.job_ends`, `theorem Host.Test.no_job_on_a_context`, `theorem Host.Test.jobs_have_no_parameters`, `theorem Host.Test.only_RunJob_invokes_jobs`, `theorem Host.Test.wrong_jobs_are_found`, `theorem Host.Test.not_without_a_context_for_the_script`, `theorem Host.Test.the_main_loop`; `TODO theorem Web.promise_jobs_of_html` (in a page HostEnqueuePromiseJob, HostMakeJobCallback and HostCallJobCallback are HTML's algorithms, about which `Web.hostLaws` says nothing), `TODO theorem Web.jobs_run_on_an_empty_stack`, `TODO theorem Web.same_module_each_time` | proof |
| FR3 | `theorem Host.choose_valid`, `theorem Ecma.Machine.invalid_choice_ends_run`, `theorem Host.Test.AgentTest.every_step_names_its_agent`, `theorem Web.need_exact`; `Web.OrdersTest.orders_are_the_texts`, `Web.OrdersTest.orders_of_several_are_the_texts`, `Web.OrdersTest.orders_with_timers_are_the_texts`, `Web.OrdersTest.orders_with_a_user_are_the_texts` | proof, unit |
| FR4 | `Web.OpsTest.cause_of_promise_job`, `Web.OpsTest.cause_of_timer`, `Web.OpsTest.cause_of_response`, `Web.OpsTest.cause_of_listener`, `Web.OpsTest.cause_of_event`, `Web.OpsTest.cause_of_the_rest_of_an_event`, `Web.OpsTest.cause_of_task`, `Web.OpsTest.cause_of_rejections`; `TODO every_origin_has_its_parents` (Annex F) | unit |
| FR5 | `theorem Host.Ledger.effect_has_cause`; `TODO xtask effects --audit` (every environment function that reaches outside logs an effect; spec 052 FR2) | unit, integration |
| FR6 | `theorem Host.causedBy_trans`, `theorem Host.Causes.causedBy_iff_isCausedBy`; `TODO cause_of_react_effect` (spec 053) | proof, unit |
| FR7 | `Host.TypesTest.choices_file_roundtrip`, `Host.TypesTest.choices_file_refuses`; `TODO lasso_file_roundtrip`; `TODO xtask replay-determinism` | unit, integration |
| FR8 | `Host.TypesTest.observation_serializer_roundtrip`, `Web.OpsTest.reports_say_what_was_thrown`, `Web.OpsTest.a_dom_exception_is_reported_by_its_slots` | unit |
| FR9 | `suite test262`; `theorem Host.Test.resolve_cases`, `theorem Host.Test.choices_of_the_test_host`, `theorem Host.Test.need_exact` | conformance, unit, proof |
| FR10 | `theorem Ecma.Machine.host_only_through_op` | proof |
| FR11 | `TODO xtask open-points --check` (each sentence of the pinned texts has an entry); `TODO web_open_points_agree_with_browsers` | integration, differential |
| FR12 | `TODO theorem Web.no_order_is_lost`; `TODO parallel_steps_are_classified` (Annex C against the texts) | proof, unit |
| FR13 | `TODO theorem Host.fair_runs_exist` (every fairness assumption holds of some run of every page), `TODO fairness_is_needed` (a property that holds with each and fails without) | proof, unit |
| FR14 | `theorem Web.reading_the_clock`, `theorem Web.still_is_allowed`; `Web.OpsTest.time_passes_between_two_readings`, `Web.OpsTest.a_reading_can_make_a_timer_due`; `TODO theorem Web.clock_never_goes_back` (of whole runs); `TODO wall_clock_is_adjusted` | proof, unit |
| FR15 | `theorem Host.Test.AgentTest.every_step_names_its_agent`; `TODO theorem Host.quiet_steps_commute`; `theorem Host.Cluster.step_is_its_own`, `theorem Host.Cluster.Endless.isFair_iff`, `theorem Host.Cluster.Endless.active_again`, `theorem Host.Cluster.unblocked_of_step`, `theorem Host.Cluster.step_of_unblocked` (which agents go on), `theorem Host.Waiting.suspended_is_blocked`, `theorem Host.Waiting.suspended_until_goes_on` (which are blocked) | unit, proof |
| FR16 | `TODO cause_of_coalesced_mutations`, `TODO every_join_is_a_point` (the texts' "already queued" against `points.txt`) | unit, integration |
| FR17 | `TODO callbacks_without_a_cause_stop`; `TODO xtask effects --audit` | unit, integration |
| FR18 | `TODO theorem Host.ledger_is_invisible` | proof |
| FR19 | `TODO every_effect_has_a_pattern` (spec 041 FR3); `TODO is_request_agrees_with_annex_e` | unit |
| FR20 | `review: which kinds are there, and what stops for the others` | review |

## Decision log

### DEC-1 — Causes are part of the semantics

Engines do not track causes; the semantics does, because the properties users care about ("because of this click") are about causes, and recording them in the model costs nothing at runtime in a real engine. The alternative, comparing a run with the click and a run without it (a property over two runs), is harder to state, check and prove, and is kept for later as an extra property shape (spec 051 DEC-2). Accepted by vjeux, Dec 28 2026.

### DEC-2 — One choice type for every environment

A single `Choice` type keeps the checker, replay and trace printing environment-independent. Accepted by vjeux, Dec 28 2026.

### DEC-3 — Several parents, a clock in nanoseconds

A cause records every contributor as a list of parents (FR6 needs joins). The clock choice is a whole number of nanoseconds: a clock is never `NaN` or infinite, the host then needs no number model, and nanoseconds cover `process.hrtime` as well as `Date.now` and `performance.now`, which derive their values from it. Proposed by the check agent (microseconds); coordinator's decision with nanoseconds, Dec 28 2026.

### DEC-4 — Exhaustive, from the texts

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." The hooks are now compared with ECMA-262's own list of layering points (Annex D there, Annex A here), each with what HTML and Node do and with every law that the text puts on it. The kinds of choices, effects and origins come from what the requirements of specs 020 to 029 ask for, one by one. What the web standards leave open and what they run in parallel is counted in their texts (Annexes B and C).

Three things that the audit found were wrong or unsaid before, all on the side of "no request because of this click" being claimed too easily:

- Work that joins work already queued (a mutation whose microtask is there) had only the first cause (FR16).
- A child process of Node reached the network without counting (FR19, Annex E).
- Nothing said that causes do not follow data, so that a library's own batching hides them (FR17).

HTML's steps for promise jobs do not keep ES2026's law about the active script (Annex A), which no spec said either.

Written by the check agent, Dec 28 2026; its commit says who read it.
