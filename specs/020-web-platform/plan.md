# Plan: the web platform (spec 020)

The web environment, in two parts: the algorithms of the standards, which the agent of each text transcribes, and the host that they run on, by the check agent. The texts come one by one, each to its last sentence before the next (spec 006 DEC-9): the Infra Standard first, which all others are written with, then Web IDL, Encoding, URL, DOM and Fetch.

## Files

| File | Holds | Agent |
|---|---|---|
| `spec-data/<text>/<version>/` | the algorithms of a text, with the phrases that read its sentences, the marks of what it says elsewhere, the dictionary that prints it back, who has read what, and what is missing (FR1; `docs/notation.md`) | the text's |
| `lean/Web/Gen/` | what is generated from them | the text's |
| `crates/notation/src/web.rs`, `web/`, `whatwg.rs`, `read.rs` and what they use | the reader of the web's texts | check |
| `lean/Web/InfraRun.lean`, `lean/Web/InfraTest.lean`, `lean/Web/InfraListsTest.lean` | the Infra Standard's algorithms, run on examples in the kernel | check |
| `lean/Web/Terms.lean` | what the sentences of the Infra Standard say of Lean's own values: a list, a string, a struct are what the machine has for them | check |
| `lean/Web/State.lean` | the state of the host: the task queues, the microtask queue, steps in parallel, the clock, what the scenario still allows, the ledger (spec 014 FR10); `State.offers`, what may happen next | check |
| `lean/Web/Ops.lean` | the operations that the algorithms call by name, one step of the machine each | check |
| `lean/Web/Domains.lean`, `lean/Web/DomainsTest.lean` | ToASCII and ToUnicode of the sub-project `unicode` (spec 061 FR11) for the Strings of the URL Standard, and tests | check |
| `lean/Web/Idl/` | the grammar and the requirements of Web IDL (`Fragment`, `Rules`, …), what the texts declare put together (`Constructs`), the Records of it that Web IDL's steps read (`Records`) and what the text leaves to the host (`Bindings`), with tests | check |
| `lean/Run/Interfaces.lean`, `lean/Run/InterfacesMain.lean`, `crates/idl-tests/`, `tests/idl/` | a realm with the interfaces of all texts and nothing else of a page, the program `lean-web-idl`, and the suite `idl`, which compares it with three browsers | check |
| `lean/Run/Page.lean`, `lean/Run/PageMain.lean`, `crates/operations-tests/src/pages.rs`, `tests/pages/` | a page that is opened from files, the program `lean-web-page`, and the suite `pages`, which compares whole pages with three browsers | parser |
| `lean/Run/Harness.lean`, `lean/Run/HarnessMain.lean`, `crates/wpt-tests/`, `tests/wpt/` | a page with the harness of web-platform-tests, whose run goes back where a step that nobody has written ends it, the program `lean-web-wpt`, and the suite `wpt`, a verdict for each subtest (spec 004 FR2) | parser |
| `crates/idl-tests/src/trees.rs`, `tests/trees/` | the suite `trees`, which asks the same program for the trees that HTML's parser makes of the texts of WPT's tree construction tests | parser |
| `crates/notation/src/indexes.rs`, `lean/Web/Indexes.lean`, `lean/Web/IndexesTest.lean`, `lean/Web/TextDecoderTest.lean` | the names, labels and indexes of the Encoding Standard, made from its page and from the files beside it, the operations that look them up, and their tests in the kernel, with the one of `TextDecoder.decode` on the bytes of a buffer. `Web.environment` gets them with the first text that a program runs | check |
| `lean/Web/Laws.lean` | the environment as a `Host.Host`, with `Web.hostLaws` (spec 014 FR2) | check |
| `lean/Web/Choices.lean` | which choices are accepted (`Web.need_exact`, `Web.choices_complete`, spec 050 FR3), and what the offered ones are and do (`Web.State.timer_is_due`, `Web.fired_timer_runs`, …) | check |
| `lean/Web/OrdersTest.lean` | the orders of tasks by the text and by the operations, compared on small programs | check |
| `lean/Web/OpsTest.lean` | unit tests of the state and of each operation, computed by the kernel | check |

## The operations of the host

What the algorithms call and no standard gives steps for. A name with `#` is called by every program (`Ecma.Lower.Prose`).

| Operation | For |
|---|---|
| `NextWork ( )` | the choice point: what happens next |
| `IsAnyTaskRunnable ( )`, `TheChosenTaskQueue ( )`, `TakeTheFirstRunnableTask ( queue )`, `AppendToTaskQueue ( source, task )` | the task queues (HTML §8.1.7) |
| `TheJustQueuedTask ( )`, `RemoveFromItsTaskQueue ( task )` | tasks that are taken back, such as the one for `toggle` of a `details` element (HTML §4.11.1) |
| `AddToThePortMessageQueue ( port, task, enabled, shipped )`, `ThePortMessageQueueIsEnabled ( port )`, `ThePortHasBeenShipped ( port )`, `MoveTheTasksOfAPort ( from, to )` | the port message queues (HTML §9.4.4): a queue is known by its port, and the ports that were never sent share one |
| `EnqueueAMicrotask ( task )`, `HasAMicrotask ( )`, `DequeueAMicrotask ( )` | the microtask queue |
| `StartATimer ( orderingIdentifier, milliseconds, steps )`, `InParallel ( source, steps )`, `RunInParallel ( steps )`, `WaitForAnAnswer ( method, url, steps )`, `TheUserGoesOn ( steps )` | steps in parallel |
| `LogARequest ( destination, initiatorType, method, url )`, `LogAnError ( kind, thrown, string )` | what the outside sees |
| `KeepTheCause ( x )`, `EnterTheCause ( x )`, `LeaveTheCause ( )`, `EnterTheCauses ( list )` | causes, which nothing calls before spec 006 M5 (spec 014 FR20) |
| `UnsafeSharedCurrentTime ( )`, `UnicodeToASCII ( … )` | values |
| `WaitUntilItHasBeenActiveFor ( global, milliseconds )`, `WaitForTheEarlierOnes ( global, orderingIdentifier, milliseconds )`, `WaitAWhile ( )` | the waits of a timer, which are over when it fires |
| `TheBidirectionalCharacterType ( codePoint )` | the property Bidi_Class, by which HTML finds the direction of a text (`lean/Web/Domains.lean`) |
| `PublicSuffixByTheList ( host )`, `RegistrableDomainByTheList ( host )` | the algorithm of the Public Suffix List, with its rules as they are pinned (`lean/Web/Suffixes.lean`) |
| `WaitUntilSomebodyMakesItTrue ( condition )` | a wait for a condition that other steps make true: it stops the run until steps can run beside each other (spec 014 FR12) |
| `TheAlgorithmsOfAllTexts ( purpose )` | what other texts define for DOM's algorithms, “insertion steps for all or some nodes” and the like: the algorithms that are called `insertion steps of <text>`, those of HTML first (`lean/Web/Idl/Bindings.lean`) |
| `TheNameOfAnEnum ( value )` | the letters of an enum, which the grammar of a property gives for a keyword, or null for any other value (`lean/Web/Idl/Bindings.lean`) |
| `WasCreatedBefore ( a, b )` | an order of objects that stays the same, for `compareDocumentPosition` of nodes in different trees |
| `StartRecordingTaskTime ( settingsObject )` | the steps that record how long a task took, where an event is fired (DOM §2.10, step 1): null, since only the editor's draft of Long Animation Frames has them |
| `ThePageToOpen ( )` | the page: a Record with its [[URL]] and its [[children]], the tree that its HTML has. An element has [[name]], [[attributes]] and [[children]], text has [[text]], and a doctype has [[doctype]] (its name), [[public ID]], [[system ID]] and [[force-quirks flag]] |
| `KeepTheDocument ( document )` | the document of the page, once it is there |
| `CollectGarbageBetweenTasks ( )` | goes through `#collectGarbage`, for whose call the notation has no words |
| `#currentTime ( )`, `#currentTimeInNanoseconds ( )`, `#random ( )`, `#hostReferences ( isRequested )`, `#garbageToTake ( garbage )`, `#registersForCleanup ( )` | ECMA-262's |

## Tasks, in order

1. **The host** (FR5 to FR9): the state, the operations, their laws, the choices, the orders of tasks.
2. **Its algorithms** in `spec-data/page/host.notation`, which no standard gives: the loop that asks `NextWork` and takes a turn of the event loop, and what the user's hand does (press, release, click).
3. **Pages that run** (spec 004 FR18): a program for one page, `lean-web-page <file>.html`, with the files of its folder for what the page asks the network for, and pages with what three browsers show of them (`tests/pages/`). Then WPT's pages, by the tooling lane.
4. **The profiles** where the browsers differ from the texts (DIFFERENCES.md).

## Design

- **A step of a standard is never here.** Lean code in `lean/Web/` outside `Gen/` holds the state and one-step operations on it (spec 011 FR12). Where a standard gives steps, they are an algorithm of the program; that includes twelve of ECMA-262's sixteen host hooks, which HTML defines (§8.1.6), so `Web.hooks` answers none of these.
- **Steps in parallel.** By the text they can queue their task at any moment, in the middle of another task too. Here they run only when the event loop looks for work, and the task that they queue is taken at once. One rule makes the orders the same: that task goes before everything that joined its queue after the steps had started, and the steps wait while something older is in that queue. Steps that queue several tasks queue the later ones at any time after that, in order. `Web.OrdersTest` compares this with a small model of the text: 384 programs of tasks in two queues, 384 with timers, 548 with steps that queue several tasks, 12 with a user. Not modeled, so a run stops: steps in parallel that queue tasks on two sources, that queue none, or that start others.
- **The user** acts at any time, so a user event goes before whatever waits in its queue. The parts of one event are steps in parallel one after the other, and no other event begins before the last.
- **The clock** moves from one timer's time to the next, and may move on while a due timer has not fired: the standard lets an implementation wait longer. While a task runs it moves only when somebody reads it, to a time that is a choice (spec 014 FR14). No order of tasks is lost by that, since a timer may always be late. The runs of the suites answer each reading with the clock as it is, so a page sees fewer values there than in a browser: that is one of their bounds.
- **Task sources.** A page has the queues of `State.sources`, and a task of another source stops the run.
- **A request** whose method and URL no route of the server model names stays open: the report has to say so (spec 041 FR9).
- **Errors that nothing caught** are reported with the class and the message that their data properties say, or, for a `DOMException`, its slots. Where reading them would run code of the page, or they are no Strings, the report says that they are not known.
- **CSS that may load something** stops a run until CSS is modeled (FR8), and so does the `background` attribute: no run hides a request.
- **Garbage** (spec 013 FR5) may be taken when a page asks a WeakRef for its target, and between two tasks once something is registered with a FinalizationRegistry. One order is still lost: a collection in the middle of a task, whose cleanup task goes before a task that the same task queues on the JavaScript engine task source later (HostEnqueueGenericJob, for `Atomics.notify` and `waitAsync`). It needs a collection in front of that hook, and belongs to `Web.no_order_is_lost` (spec 014 FR12).

## Not there yet

The rest of the spec. An operation that is not modeled stops the run with a named `unsupported`, which a report never counts as a pass (spec 002 FR13).
