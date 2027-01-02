import Ecma.Machine.Eval
import Intl.Matching
import Web.Assembly.Ops
import Web.Characters
import Raster.Color.Icc.Transform
import Web.Domains
import Web.State
import Web.Suffixes

/-!
# The operations of the host of a page

What the generated algorithms of the web standards call by name and no standard gives steps for (spec 020 FR1): what happens
next, the queues, what runs in parallel, the effects, and the causes. Each takes one step of the machine (spec 011 FR12). A
comment quotes the step of the standard that an operation carries out.
-/

namespace Web

open Ecma Host

variable {M : Model}

/-- An operation that changes the state and returns a value. -/
def act (v : Value M) (f : State M → State M) : Op M (State M) := fun _ σ s => .value v σ (f s)

/-- A call that has no meaning: an error in what calls the operation, or here. -/
def wrong (op why : Name) : Op M (State M) := fun _ _ _ => .stop (.stuck op 0 why)

/-! ## Byte sequences

A byte sequence (Infra §4.5) is a source text whose code points are its bytes (`Web.Values`). -/

/-- The bytes that some values are: a byte, or a byte sequence. -/
def bytesOfParts : List (Value M) → Option (List Nat)
  | [] => some []
  | v :: vs => match v, bytesOfParts vs with
    | .math (.int (.ofNat b)), some bs => match Nat.blt b 256 with
      | true => some (b :: bs)
      | false => none
    | v, some bs => (bytesOf v).map (· ++ bs)
    | _, none => none

/-- `BytesOf ( sequence )`: “For each byte _byte_ of _sequence_” goes through this List. -/
def listOfBytes (sequence : Value M) : Op M (State M) := fun _ σ s => match bytesOf sequence with
  | some bs => match newList (bs.map fun b => .math (.int (.ofNat b))) σ with
    | (v, σ) => .value v σ s
  | none => .stop (.stuck n%"BytesOf" 0 n%"not a byte sequence")

/-- `ByteSequenceOf ( parts )`: the byte sequence with the bytes in a List, and those of the byte sequences in it, one after the other. -/
def byteSequenceOf (parts : Value M) : Op M (State M) := fun _ σ s => match parts with
  | .list r => match bytesOfParts (M.elems σ r) with
    | some bs => .value (.text (M.strOfUnits bs)) σ s
    | none => .stop (.stuck n%"ByteSequenceOf" 0 n%"not bytes")
  | _ => .stop (.stuck n%"ByteSequenceOf" 0 n%"not a List")

/-! ## What waits -/

/-- The first task of a source, and the others. -/
def takeTask (source : Name) : List (Task M) → Option (Task M × List (Task M))
  | [] => none
  | t :: ts => match Nat.beq t.source source with
    | true => some (t, ts)
    | false => match takeTask source ts with
      | some (u, ts) => some (u, t :: ts)
      | none => none

/-- The steps in parallel with a number, and the others. -/
def takeParallel (id : Nat) : List (Parallel M) → Option (Parallel M × List (Parallel M))
  | [] => none
  | p :: ps => match Nat.beq p.id id with
    | true => some (p, ps)
    | false => match takeParallel id ps with
      | some (q, ps) => some (q, p :: ps)
      | none => none

/-- The letter at a place, and the others. -/
def takeLetter : (place : Nat) → List (Letter M) → Option (Letter M × List (Letter M))
  | _, [] => none
  | 0, l :: ls => some (l, ls)
  | n + 1, l :: ls => match takeLetter n ls with
    | some (k, ls) => some (k, l :: ls)
    | none => none

/-- One occurrence of an event fewer. -/
def spend (ev : UserEvent) : List (UserEvent × Nat) → List (UserEvent × Nat)
  | [] => []
  | (e, n) :: es => match decide (e = ev) with
    | true => (e, n - 1) :: es
    | false => (e, n) :: spend ev es

namespace State

/-- A task joins the end of its queue. -/
def queue (s : State M) (source : Name) (item : Value M) : State M :=
  { s with tasks := s.tasks ++ [⟨⟨item, s.ledger.current⟩, source, s.made⟩], made := s.made + 1 }

/-- A task goes before everything that waits in its queue. All queues are in one list, so its front is the front of the queue. -/
def first (s : State M) (source : Name) (item : Value M) (turn : Turn) : State M :=
  { s with tasks := ⟨⟨item, s.ledger.current⟩, source, s.made⟩ :: s.tasks, made := s.made + 1, turn }

/-- Steps that run in parallel queue one more task on the same source: at any time from now on, but after the one before it, and after everything there that is older than `since`. That is 0 for steps that could go on
only when nothing older waited there. -/
def later (s : State M) (source : Name) (since : Nat) (last : Option Nat) (item : Value M) : State M :=
  { s with
    parallel := s.parallel ++ [{ item, cause := s.ledger.current, id := s.made, since, source, waiting := .task last }]
    made := s.made + 1
    turn := .more source (some s.made) }

/-- Steps go on in parallel, and queue a task on this source when what they wait for is there. -/
def start (s : State M) (source : Name) (waiting : Waiting) (steps : Value M) : State M :=
  { s with
    parallel := s.parallel ++ [{ item := steps, cause := s.ledger.current, id := s.made, source, waiting, since := match waiting with
      | .user => 0
      | _ => s.made }]
    made := s.made + 1 }

end State

/-! ## What happens next -/

/-- The headers of a response: a List of Lists, each with a name and a value. -/
def newHeaders : List (ByteArray × ByteArray) → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | (name, value) :: rest, σ => match newList [bytes name, bytes value] σ with
    | (pair, σ) => match newHeaders rest σ with
      | (pairs, σ) => (pair :: pairs, σ)

/-- What the network answers: ~network error~, or a Record with what an HTTP response has, in byte sequences. -/
def answer (r : ResponseSpec) (σ : M.Store) : Value M × M.Store :=
  match r with
  | .networkError => (.enum n%"network error", σ)
  | .response r => match newHeaders r.headers σ with
    | (pairs, σ) => match newList pairs σ with
      | (headers, σ) => match M.alloc σ n%"Record" [(n%"status", .math (.int (.ofNat r.status))),
          (n%"status message", bytes r.statusText), (n%"headers", headers), (n%"body", bytes r.body)] with
        | (r, σ) => (.record r, σ)

/-- A closure with one more argument given. -/
def give (v : Value M) : Value M → Value M
  | .closure alg captured => .closure alg (captured ++ [v])
  | f => f

/-- What the user does, as an algorithm that queues a task for it (`spec-data/page/host.notation`). -/
def userEvent : UserEvent → Value M
  | .click target => .closure n%"TheUserClicks" [str target]
  | .input target value => .closure n%"TheUserTypes" [str target, str value]
  | .press key => .closure n%"TheUserPresses" [str key]
  | .keyDown key => .closure n%"TheUserDoes" [.str (M.strLit u%"down"), str key]
  | .keyHeld key => .closure n%"TheUserDoes" [.str (M.strLit u%"repeat"), str key]
  | .keyUp key => .closure n%"TheUserDoes" [.str (M.strLit u%"up"), str key]
  | .compose text => .closure n%"TheUserDoes" [.str (M.strLit u%"compose"), str text]
  | .commit text => .closure n%"TheUserDoes" [.str (M.strLit u%"commit"), str text]
  | .focus target => .closure n%"TheUserFocuses" [str target]
  | .blur => .closure n%"TheUserLeavesTheFocus" []

/-- What a choice does, and what is left to run: the steps that queue a task, ~empty~ when a task that waits goes next, and
~unused~ when only the clock has moved. Whatever comes from outside is a new cause (spec 014 FR4). A timer and an answer follow
from the code that set the timer or made the request, and other steps are still the work that began them. -/
def happen (σ : M.Store) (s : State M) : Choice → Value M × M.Store × State M
  | .nextTask i => match State.sources[i]? with
    | some source => (.enum n%"empty", σ, { s with turn := .task source })
    | none => match takeLetter (i - State.sources.length) s.mail with
      | some (l, mail) => (.enum n%"empty", σ, { s with mail, ledger := s.ledger.enter l.cause }.first n%"port message queue" l.item (.task n%"port message queue"))
      | none => (Host.unused, σ, s)
  | .timerFires id => match takeParallel id s.parallel with
    | some (p, parallel) => (p.item, σ, { s with
        parallel, turn := .steps p.source, ledger := s.ledger.begin (.timer id) [p.cause] })
    | none => (Host.unused, σ, s)
  | .response id r => match takeParallel id s.parallel with
    | some (p, parallel) => match answer r σ with
      | (v, σ) => (give v p.item, σ, { s with
          parallel, turn := .steps p.source, ledger := s.ledger.begin (.response id) [p.cause] })
    | none => (Host.unused, σ, s)
  | .goesOn id => match takeParallel id s.parallel with
    | some (p, parallel) =>
      let s := { s with parallel, ledger := s.ledger.enter p.cause }
      match p.waiting with
      | .task _ => (.enum n%"empty", σ, s.first p.source p.item (.task p.source))
      | _ => (p.item, σ, { s with turn := match Nat.beq p.source anySource with
          | true => .anywhere p.since
          | false => .steps p.source })
    | none => (Host.unused, σ, s)
  | .userEvent ev => (userEvent ev, σ, { s with
      turn := .steps n%"user interaction task source", events := spend ev s.events
      ledger := s.ledger.begin (.userEvent ev) [] })
  | .now t => (Host.unused, σ, { s with clock := t })
  | _ => (Host.unused, σ, s)

/-- `NextWork ( )`: what the page does next (spec 020 FR5). It is the one choice point of a page (spec 014 FR3), and the choice
has to be one that `State.offers` lists. -/
def nextWork : Op M (State M) := fun _ σ s => match s.turn with
  | .nothing => .choose (choose (fun ch => decide (ch ∈ s.offers)) (happen σ s))
  | _ => .stop (.unsupported n%"steps in parallel that queue no task")

/-! ## The task queues (HTML §8.1.7) -/

/-- `IsWebGPUSupported ( )`: “the user agent supports the WebGPU feature in its current configuration” (HTML §4.12.5), as Chromium 159 and Firefox 162 do. -/
def isWebGPUSupported : Op M (State M) := fun _ σ s => .value (.bool true) σ s

/-- `IsAnyTaskRunnable ( )`: “If the event loop has a task queue with at least one runnable task” (event loop processing model,
step 2) -/
def isAnyTaskRunnable : Op M (State M) := fun _ σ s => .value (.bool (!s.tasks.isEmpty || s.mail.any (·.box.enabled))) σ s

/-- `TheChosenTaskQueue ( )`: “one such task queue, chosen in an implementation-defined manner” (event loop processing model,
step 2.1). A queue is named by the task source it is for. -/
def theChosenTaskQueue : Op M (State M) := fun _ σ s => match s.turn with
  | .task source | .more source _ => .value (.enum source) σ s
  | _ => .stop (.stuck n%"TheChosenTaskQueue" 0 n%"no task goes next")

/-- Whether the next task comes from the queue of this source. -/
def isChosen (source : Name) : Turn → Bool
  | .task chosen | .more chosen _ => Nat.beq chosen source
  | _ => false

/-- `TakeTheFirstRunnableTask ( queue )`: “Set oldestTask to the first runnable task in taskQueue, and remove it from taskQueue.”
(event loop processing model, step 2.3) The task runs because of what queued it. -/
def takeTheFirstRunnableTask (source : Name) : Op M (State M) := fun _ σ s =>
  match isChosen source s.turn, takeTask source s.tasks with
  | true, some (t, tasks) =>
    .value t.item σ { s with tasks, turn := .nothing, ledger := s.ledger.begin .task [t.cause] }
  | _, _ => .stop (.stuck n%"TakeTheFirstRunnableTask" 0 n%"no task of this queue goes next")

/-- Whether a task is of no document or of one of the page's, which stay active: “A task is runnable if its document is either
null or fully active.” (HTML §8.1.7.1) -/
def isOfThePage (σ : M.Store) (s : State M) : Value M → Bool
  | .record task => match M.field σ task n%"document" with
    | .null => true
    | .obj d => s.documents.any (Nat.beq d)
    | _ => false
  | _ => false

/-- `AppendToTaskQueue ( source, task )`: “Let queue be the task queue to which source is associated on eventLoop. Append task to
queue.” (queue a task, steps 8 and 9) Steps that ran in parallel queue their tasks on the source that they were started for, or else all on that of the first one. Tasks in
two queues could run in either order, whatever the order in which the steps queue them, and that is not modeled.

Steps whose source nobody knew may have gone on while something older waits in this queue. Their task comes behind that, so it is kept until nothing older is left, and the queue's first task goes next: that could happen anyway. -/
def appendToTaskQueue (source : Name) (task : Value M) : Op M (State M) := fun _ σ s =>
  match State.isSource source, isOfThePage σ s task, s.turn with
  | false, _, _ => .stop (.unsupported source)
  | true, false, _ => .stop (.unsupported n%"a task of a document that is not the page's")
  | true, true, .nothing => .value Host.unused σ (s.queue source task)
  | true, true, .steps expected => match Nat.beq source expected with
    | true => .value Host.unused σ (s.first source task (.more source none))
    | false => .stop (.unsupported n%"steps in parallel that queue a task on another source")
  | true, true, .more expected last => match Nat.beq source expected with
    | true => .value Host.unused σ (s.later source 0 last task)
    | false => .stop (.unsupported n%"steps in parallel that queue a task on another source")
  | true, true, .anywhere since => match State.mayQueue source since s.tasks with
    | true => .value Host.unused σ (s.first source task (.more source none))
    | false => .value Host.unused σ (s.later source since none task)
  | true, true, .task _ => .stop (.stuck n%"AppendToTaskQueue" 0 n%"another task is about to run")

/-- Whether a task is the one that a Record stands for. -/
def isTheTask (r : Ref) (t : Task M) : Bool := match t.item with
  | .record a => Nat.beq a r
  | _ => false

/-- `TheJustQueuedTask ( )`: “the just-queued task” (HTML §4.11.1, queue a details toggle event task, step 3): the one that was queued last of those that wait. -/
def theJustQueuedTask : Op M (State M) := fun _ σ s =>
  match s.tasks.foldl (fun (last : Option (Task M)) t => match last with
      | some one => if one.made < t.made then some t else last
      | none => some t) none with
  | some t => .value t.item σ s
  | none => .stop (.stuck n%"TheJustQueuedTask" 0 n%"no task waits")

/-- `RemoveFromItsTaskQueue ( task )`: “Remove …'s task from its task queue” (HTML §4.11.1, queue a details toggle event task, step 1.2). One that has run is in none. -/
def removeFromItsTaskQueue (r : Ref) : Op M (State M) := act Host.unused fun s => { s with tasks := s.tasks.filter (!isTheTask r ·) }

/-! ## The port message queues (HTML §9.4.4)

Whether the queue of a port is enabled and whether the port has been shipped are fields of the port. The host is told of both with each task, and when they change. -/

/-- `AddToThePortMessageQueue ( port, task, enabled, shipped )`: “Add a task … to the port message queue of targetPort” (message port post message steps, step 7) -/
def addToThePortMessageQueue (box : Mailbox) (task : Value M) : Op M (State M) := fun _ σ s => match isOfThePage σ s task with
  | true => .value Host.unused σ { s with mail := s.mail ++ [{ item := task, cause := s.ledger.current, box, made := s.made }], made := s.made + 1 }
  | false => .stop (.unsupported n%"a task of a document that is not the page's")

/-- The tasks of a port are in another queue, or something has happened to their queue. -/
def rebox (port : Ref) (change : Mailbox → Mailbox) (mail : List (Letter M)) : List (Letter M) :=
  mail.map fun l => { l with box := if Nat.beq l.box.port port then change l.box else l.box }

/-- `ThePortMessageQueueIsEnabled ( port )` -/
def thePortMessageQueueIsEnabled (port : Ref) : Op M (State M) := act Host.unused fun s => { s with mail := rebox port ({ · with enabled := true }) s.mail }

/-- `ThePortHasBeenShipped ( port )`: from here on its queue is a task source of its own. -/
def thePortHasBeenShipped (port : Ref) : Op M (State M) := act Host.unused fun s => { s with mail := rebox port ({ · with shipped := true }) s.mail }

/-- `MoveTheTasksOfAPort ( from, to )`: “Move all the tasks that are to fire `message` events in … to the port message queue of value, if any, leaving value's port message queue in its initial disabled state” (transfer-receiving steps,
step 2), where both have been shipped. The value is a List of these tasks. -/
def moveTheTasksOfAPort (source target : Ref) : Op M (State M) := fun step σ s =>
  Op.list ((s.mail.filter fun l => Nat.beq l.box.port source).map (·.item)) step σ
    { s with mail := rebox source (fun _ => { port := target, enabled := false, shipped := true }) s.mail }

/-! ## Microtasks (HTML §8.1.7.3)

A microtask runs because of what queued it. When the queue is empty, the code after the checkpoint goes on, and its cause with it:
`HasAMicrotask` is asked by the loop of the checkpoint and by nothing else. -/

/-- `EnqueueAMicrotask ( microtask )`: “Enqueue microtask on eventLoop's microtask queue.” (queue a microtask, step 9) That is not
“called while in parallel” (step 1). -/
def enqueueAMicrotask (task : Value M) : Op M (State M) := fun _ σ s => match s.turn with
  | .nothing => .value Host.unused σ { s with microtasks := s.microtasks ++ [⟨task, s.ledger.current⟩] }
  | _ => .stop (.stuck n%"EnqueueAMicrotask" 0 n%"steps in parallel queue a microtask")

/-- `HasAMicrotask ( )`: “While the event loop's microtask queue is not empty” (perform a microtask checkpoint, step 3) -/
def hasAMicrotask : Op M (State M) := fun _ σ s => match s.microtasks, s.resume with
  | _ :: _, _ => .value (.bool true) σ s
  | [], none => .value (.bool false) σ s
  | [], some c => .value (.bool false) σ { s with resume := none, ledger := s.ledger.enter c }

/-- `DequeueAMicrotask ( )`: “the result of dequeuing from the event loop's microtask queue” (perform a microtask checkpoint,
step 3.1) -/
def dequeueAMicrotask : Op M (State M) := fun _ σ s => match s.microtasks with
  | [] => .stop (.stuck n%"DequeueAMicrotask" 0 n%"the microtask queue is empty")
  | t :: microtasks => .value t.item σ { s with
      microtasks, resume := s.resume <|> some s.ledger.current, ledger := s.ledger.begin .microtask [t.cause] }

/-! ## Steps in parallel

Only a task starts steps in parallel here. Steps that are in parallel themselves could have started them at any time since then, so a
run stops where a standard does that. -/

/-- Start steps in parallel, unless steps that were in parallel run now. -/
def startSteps (source : Name) (waiting : State M → Waiting) (steps : Value M) : Op M (State M) :=
  fun _ σ s => match State.isSource source, s.turn with
  | false, _ => .stop (.unsupported source)
  | true, .nothing => .value Host.unused σ (s.start source (waiting s) steps)
  | true, _ => .stop (.unsupported n%"steps in parallel that start others")

/-- The task source that the steps after a timeout queue their task on, by their *orderingIdentifier*. Each algorithm that runs
steps after a timeout has its own: `setTimeout` and `setInterval` (HTML §8.7), `AbortSignal.timeout()` (DOM §3.2) and
HostEnqueueTimeoutJob (HTML §8.1.6.6.5). -/
def timeoutSource (ordering : Utf16) : Option Name :=
  [(u%"setTimeout/setInterval", n%"timer task source"), (u%"AbortSignal-timeout", n%"timer task source"),
   (u%"JavaScript", n%"JavaScript engine task source")].lookup ordering

/-- `StartATimer ( orderingIdentifier, milliseconds, steps )`: “Run the following steps in parallel” (HTML §8.7, run steps after a timeout, step 4). The waits of 4.1 to 4.3 are over when the timer fires, and `steps` are all of them. The
key by which the text knows a timer stays with the text: the work has a number of its own here, which no program and no step is shown. -/
def startATimer (ordering : M.Str) (milliseconds : Nat) (steps : Value M) : Op M (State M) := fun step σ s =>
  match timeoutSource (packed ordering) with
  | some source => startSteps source (fun s => .timer (packed ordering) s.clock milliseconds) steps step σ s
  | none => .stop (.unsupported n%"a timeout of another standard")

/-- `WaitUntilItHasBeenActiveFor ( global, milliseconds )`, `WaitForTheEarlierOnes ( global, orderingIdentifier, milliseconds )` and `WaitAWhile ( )`: the three waits with which the steps after a timeout begin (HTML §8.7,
run steps after a timeout, steps 4.1 to 4.3). `State.offers` lets a timer fire only when they are over (`State.timer_is_due`), so nothing is left to wait for in its steps. Anywhere else there is nothing that could wait. -/
def waited (op : Name) : Op M (State M) := fun _ σ s => match s.turn with
  | .steps _ => .value Host.unused σ s
  | _ => .stop (.stuck op 0 n%"no timer has fired")

/-- `InParallel ( source, steps )`: steps that wait for nothing a run could see, and queue a task on this source: “In parallel:
Wait until the condition goal is met.” (HTML §8.1.7.3, spin the event loop, step 6), when it is met already. -/
def inParallel (source : Name) (steps : Value M) : Op M (State M) :=
  startSteps source (fun _ => .time) steps

/-- `RunInParallel ( steps )`: the same where the steps say on which source they queue their task, as almost every text has it: “Run the following steps in parallel: … Queue a task on _taskSource_, if provided” (WebAssembly JavaScript
Interface, asynchronously compile a WebAssembly module, step 2). -/
def runInParallel (steps : Value M) : Op M (State M) := fun _ σ s => match s.turn with
  | .nothing => .value Host.unused σ (s.start anySource .time steps)
  | _ => .stop (.unsupported n%"steps in parallel that start others")

/-- `TheUserGoesOn ( steps )`: the user does the next thing of an event at any time, even before the page has dealt with the one
before, and does nothing else before that. -/
def theUserGoesOn (steps : Value M) : Op M (State M) :=
  startSteps n%"user interaction task source" (fun _ => .user) steps

/-- `WaitForAnAnswer ( method, url, steps )`: the network has the request. `steps` take the answer. -/
def waitForAnAnswer (method : Value M) (url : M.Str) (steps : Value M) : Op M (State M) := fun step σ s =>
  match bytesOf method with
  | none => .stop (.stuck n%"WaitForAnAnswer" 0 n%"the method is no byte sequence")
  | some method => startSteps n%"networking task source"
      (fun _ => .request (.ofUnits method) (packed url)) steps step σ s

/-- Is this choice a time that isn't before `t`? -/
def isTimeFrom (t : Nat) : Choice → Bool
  | .now ns => Nat.ble t ns
  | _ => false

/-- The time that a choice is, in nanoseconds, and 0 for any other. -/
def timeOf : Choice → Nat
  | .now ns => ns
  | _ => 0

/-- A time as a moment of a clock: how many milliseconds it has counted, exactly. -/
def milliseconds (ns : Nat) : Value M := .math (Machine.Prim.ratio ns 1000000)

/-- `UnsafeSharedCurrentTime ( )`: “the unsafe current time of the monotonic clock” (High Resolution Time §4), in milliseconds since the page was opened. How much time has passed since the clock was read before is the
implementation's, so each reading is a choice, and the clock goes there: it “never decreases” (§2.1). Timers need nothing for that, since one that is due may always be late. To let the clock stand still while a task
runs is to answer each reading with the clock as it is (`Need.still`). -/
def unsafeSharedCurrentTime : Op M (State M) := fun _ σ s =>
  .choose (choose (isTimeFrom s.clock) fun ch => (milliseconds (timeOf ch), σ, { s with clock := timeOf ch }))

/-! ## Requests -/

/-- `LogARequest ( destination, initiatorType, method, url )`: a request leaves the page (spec 020 FR8, spec 014 FR5). The method is a
byte sequence, the others are Strings. -/
def logARequest (destination initiator : M.Str) (method : Value M) (url : M.Str) : Op M (State M) := fun step σ s =>
  match bytesOf method with
  | none => .stop (.stuck n%"LogARequest" 0 n%"the method is no byte sequence")
  | some method =>
    let kind := RequestKind.fetch (text destination) (text initiator)
    .value Host.unused σ { s with ledger := s.ledger.log step (.request kind (.ofList (method.map Char.ofNat)) (text url)) }

/-! ## Causes

Code that is called back runs because of what calls it and of what registered it (spec 014 FR4, FR6). The standards have no steps
for that, so the points where they are transcribed call these operations (`points.txt`). What they note is in a field that no step
of a standard may name. -/

/-- The field that keeps a cause. -/
def kept : Name := n%"cause kept by the host"

/-- `KeepTheCause ( x )`: notes on a Record or an object why it is there, and returns it. -/
def keepTheCause (x : Value M) : Op M (State M) := fun _ σ s => match x with
  | .record r | .obj r => .value x (M.setField σ r kept (Jobs.causeValue s.ledger.current)) s
  | _ => .stop (.stuck n%"KeepTheCause" 0 n%"neither a Record nor an object")

/-- The cause that a value keeps, when the ledger has it. -/
def keptBy (σ : M.Store) (s : State M) (x : Value M) : Option { c : CauseId // c < s.ledger.causes.next } :=
  match x with
  | .record r | .obj r => match Jobs.cause? (M.field σ r kept) with
    | some c => if h : c < s.ledger.causes.next then some ⟨c, h⟩ else none
    | none => none
  | _ => none

/-- `EnterTheCause ( x )`: from here on, until `LeaveTheCause`, code runs because of the running cause and of the one that `x`
keeps. -/
def enterTheCause (x : Value M) : Op M (State M) := fun _ σ s => match keptBy σ s x with
  | none => .stop (.stuck n%"EnterTheCause" 0 n%"it keeps no cause")
  | some ⟨registered, _⟩ => .value Host.unused σ { s with
      returning := s.ledger.current :: s.returning
      ledger := match s.ledger.causes.isCausedBy s.ledger.current registered with
        | true => s.ledger
        | false => s.ledger.begin (origin σ x) [s.ledger.current, registered] }
where
  /-- A JobCallback Record is what a promise job calls. -/
  origin (σ : M.Store) : Value M → Origin
    | .record r => match M.kind σ r with
      | some k => match Nat.beq k n%"JobCallback Record" with
        | true => .promiseJob
        | false => .listener
      | none => .listener
    | _ => .listener

/-- `LeaveTheCause ( )`: back to the cause from before `EnterTheCause` or `EnterTheCauses`. -/
def leaveTheCause : Op M (State M) := fun _ σ s => match s.returning with
  | [] => .stop (.stuck n%"LeaveTheCause" 0 n%"no cause was entered")
  | c :: returning => .value Host.unused σ { s with returning, ledger := s.ledger.enter c }

/-- The causes that the elements of a List keep; `none` when one keeps none. -/
def keptByAll (σ : M.Store) (s : State M) : List (Value M) → Option (List { c : CauseId // c < s.ledger.causes.next })
  | [] => some []
  | x :: xs => match keptBy σ s x, keptByAll σ s xs with
    | some c, some cs => some (c :: cs)
    | _, _ => none

/-- `EnterTheCauses ( list )`: from here on, until `LeaveTheCause`, code runs because of what the elements keep: the event for
rejected promises is because of what rejected them. -/
def enterTheCauses (list : Ref) : Op M (State M) := fun _ σ s => match keptByAll σ s (M.elems σ list) with
  | none => .stop (.stuck n%"EnterTheCauses" 0 n%"an element keeps no cause")
  | some [] => .value Host.unused σ { s with returning := s.ledger.current :: s.returning }
  | some causes => .value Host.unused σ { s with
      returning := s.ledger.current :: s.returning
      ledger := s.ledger.begin .microtask (causes.map (·.val)) }

/-! ## Errors that nothing caught -/

/-- What a property of an object is, as far as it can be read without running code. -/
inductive Read (M : Model) where
  | absent
  | string (s : M.Str)
  /-- a getter or a Proxy would run code, or the value is no String -/
  | unknown

/-- Reads a property along the prototype chain, which is followed for at most `fuel` objects. -/
def read (σ : M.Store) (key : Utf16) : (fuel : Nat) → Ref → Read M
  | 0, _ => .unknown
  | fuel + 1, o => match M.prop σ o (.str (M.strLit key)), M.field σ o n%"ProxyTarget", M.field σ o n%"Prototype" with
    | some (.data ⟨.str s, _⟩ _ _ _), .absent, _ => .string s
    | none, .absent, .obj p => read σ key fuel p
    | none, .absent, .null => .absent
    | _, _, _ => .unknown

/-- An object that was thrown, for a report: its error class and its message, with what they are when an error has none
(ECMA-262 §20.5.3.2, §20.5.3.3). A DOMException has both in its slots (Web IDL §4.4), and getters give them. Nothing of the page runs,
so a report says where it does not know one. -/
def describeThrown (σ : M.Store) (o : Ref) : String × String :=
  let known (default : String) : Read M → String
    | .absent => default
    | .string s => text s
    | .unknown => "(not known: no String in a data property)"
  match M.field σ o n%"ErrorData", M.field σ o n%"name", M.field σ o n%"message" with
  | .absent, _, _ => ("", "an object")
  | _, .str name, .str message => (text name, text message)
  | _, _, _ => (known "Error" (read σ u%"name" 1000 o), known "" (read σ u%"message" 1000 o))

/-- The ledger with an error that nothing caught; `string` is the String of a thrown value that is no object. -/
def reported (σ : M.Store) (l : Ledger) (step : Nat) (kind : ErrorKind) (string : M.Str) : Value M → Ledger
  | .obj o => match describeThrown σ o with
    | (name, message) => l.report step kind name message
  | _ => l.report step kind "" (text string)

/-- `LogAnError ( kind, thrown, string )`: something that nothing caught, an ~exception~ or a ~rejection~, is reported (spec 014 FR8).
“The user agent may report exception to a developer console.” (HTML §8.1.4.6, report an exception, step 7.3, and §8.1.4.7, notify
about rejected promises, step 4.1.3) `string` is the String of a thrown value that is no object. -/
def logAnError (kind : Name) (thrown : Value M) (string : M.Str) : Op M (State M) := fun step σ s =>
  match Nat.beq kind n%"exception", Nat.beq kind n%"rejection" with
  | true, _ => .value Host.unused σ { s with ledger := reported σ s.ledger step .exception string thrown }
  | false, true => .value Host.unused σ { s with ledger := reported σ s.ledger step .rejection string thrown }
  | false, false => .stop (.stuck n%"LogAnError" 0 n%"neither an exception nor a rejection")

/-! ## Garbage

“At any time, if a set of objects and/or symbols S is not live, an ECMAScript implementation may perform the following steps
atomically” (ECMA-262 §9.9.3), so a page may lose what only WeakRefs refer to whenever it is asked for. -/

/-- Every value that the host of the page refers to: the work that waits, the documents, and what WebAssembly calls. -/
def State.values (s : State M) : List (Value M) :=
  s.tasks.map (·.item) ++ s.microtasks.map (·.item) ++ s.parallel.map (·.item) ++ s.mail.flatMap (fun l => [l.item, .obj l.box.port]) ++ s.documents.map Val.obj ++ s.assembly.values

/-- `#registersForCleanup ( )`: the page registers an object with a FinalizationRegistry, so from now on a collection may run a
callback of the page. -/
def registersForCleanup : Op M (State M) := act Host.unused fun s => { s with registered := true }

/-- `#hostReferences ( _isRequested_ )`. A page is asked where one can see whether an object is still there: when it asks a WeakRef for
its target, and by the event loop between two tasks (`_isRequested_`), where it only matters once something is registered with a
FinalizationRegistry. A collection may happen there every time. -/
def hostReferences (isRequested : Value M) : Op M (State M) := fun step σ s => match isRequested with
  | .bool asked => match asked && !s.registered with
    | true => .value (.enum n%"empty") σ s
    | false => Op.list s.values step σ s
  | _ => .stop (.stuck n%"#hostReferences" 0 n%"argument types")

/-- `CollectGarbageBetweenTasks ( )`: the page goes through the steps of `#collectGarbage`, as for a collection that is asked for. The
notation has no words for that call, so the host makes it. -/
def collectGarbageBetweenTasks : Op M (State M) := fun _ σ s => .call n%"#collectGarbage" [.bool true] σ s

/-! ## Domains -/

/-- What comes of a domain: a String, or ~failure~. -/
def domainOrFailure (domain : Option (List Nat)) : Value M := match domain with
  | some units => .str (M.strOfUnits units)
  | none => .enum n%"failure"

/-- `UnicodeToASCII ( domain_name, CheckHyphens, CheckBidi, CheckJoiners, UseSTD3ASCIIRules, Transitional_Processing, VerifyDnsLength, IgnoreInvalidPunycode )` (UTS #46 §4.2). -/
def unicodeToASCII (domain : M.Str) (flags : Unicode.Idna.Flags) : Op M (State M) := fun _ σ s => .value (domainOrFailure (Domains.toAscii flags (M.strUnits domain))) σ s

/-- `UnicodeToUnicode ( domain_name, CheckHyphens, CheckBidi, CheckJoiners, UseSTD3ASCIIRules, Transitional_Processing, IgnoreInvalidPunycode )` (UTS #46 §4.3): ~failure~ when an error was recorded,
which is all that its caller asks. -/
def unicodeToUnicode (domain : M.Str) (flags : Unicode.Idna.Flags) : Op M (State M) := fun _ σ s => .value (domainOrFailure (Domains.toUnicode flags (M.strUnits domain))) σ s

/-- `MatchesByExtendedFiltering ( tag, range )`: whether extended filtering (RFC 4647 §3.3.2) finds a language tag by a language range (Selectors 4 §7.2). -/
def matchesByExtendedFiltering (tag range : M.Str) : Op M (State M) := fun _ σ s =>
  .value (.bool (Intl.Matching.matchesExtended (Intl.Matching.subtags (M.strUnits range)) (Intl.Matching.subtags (M.strUnits tag)))) σ s

/-- `TheBidirectionalCharacterType ( codePoint )`: “bidirectional character type” (HTML §3.2.6.4), the property Bidi_Class of the Unicode Character Database, by its short name. -/
def theBidirectionalCharacterType (codePoint : Nat) : Op M (State M) := fun _ σ s => .value (.enum (Domains.typeOf codePoint)) σ s

/-- `IsIdentifierStart ( codePoint )` and `IsIdentifierPart ( codePoint )`: whether a code point is “contained in the IdentifierStart set of code points” and in that of IdentifierPart (URL Pattern §2.1, is a valid name code point). -/
def isIdentifierStart (codePoint : Nat) : Op M (State M) := fun _ σ s => .value (.bool (Domains.startsAName codePoint)) σ s
def isIdentifierPart (codePoint : Nat) : Op M (State M) := fun _ σ s => .value (.bool (Domains.goesOnInAName codePoint)) σ s

/-- `TheGraphemeClusterBoundaryBefore ( text, offset )` and `TheGraphemeClusterBoundaryAfter ( text, offset )`: where the character that somebody sees on one side of an offset begins or ends, in code units (UAX #29, §3.1.1). -/
def theGraphemeClusterBoundaryBefore (string : M.Str) (offset : Nat) : Op M (State M) := fun _ σ s =>
  .value (.math (.int (.ofNat (Domains.clusterBefore (M.strUnits string) offset)))) σ s
def theGraphemeClusterBoundaryAfter (string : M.Str) (offset : Nat) : Op M (State M) := fun _ σ s =>
  .value (.math (.int (.ofNat (Domains.clusterAfter (M.strUnits string) offset)))) σ s

/-- What the Unicode Character Database has for a character, which CSS Text 4 rests on (Appendix E, `Web.Characters`). -/
def ofACharacter (name : Name) (what : Nat → Value M) : Value M → Op M (State M)
  | .math (.int (.ofNat c)) => fun _ σ s => .value (what c) σ s
  | _ => wrong name n%"not a code point"

/-- `TheCaseMappingOf ( codePoints, index, form, language )`: what the code point at a place of a text becomes in another case (CSS Text 4, §2.1.1). -/
def theCaseMappingOf (codePoints : Ref) (index : Nat) (form : Name) (language : M.Str) : Op M (State M) := fun step σ s =>
  let to : Unicode.LetterCase := if Nat.beq form n%"upper" then .upper else if Nat.beq form n%"lower" then .lower else .title
  let text := (M.elems σ codePoints).map fun | .math (.int (.ofNat c)) => c | _ => 0
  Op.list ((Characters.mapped text index to (M.strUnits language)).map fun c => .math (.int (.ofNat c))) step σ s

/-- `PublicSuffixByTheList ( host )`: “the public suffix determined by running the Public Suffix List algorithm with _host_ as domain” (URL §3.2, `Web.Suffixes`). -/
def publicSuffixByTheList (host : M.Str) : Op M (State M) := fun _ σ s => .value (.str (M.strOfUnits (Suffixes.publicSuffix (M.strUnits host)))) σ s

/-- `RegistrableDomainByTheList ( host )`: “the registrable domain determined by running the Public Suffix List algorithm with _host_ as domain” (URL §3.2). The steps ask for it only of a host that has a
label in front of its public suffix; for one that has none it is null, which they never see. -/
def registrableDomainByTheList (host : M.Str) : Op M (State M) := fun _ σ s =>
  .value ((Suffixes.registrableDomain (M.strUnits host)).elim .null fun d => .str (M.strOfUnits d)) σ s

/-! ## The profiles of images -/

/-- `IsAProfileValid ( profile )`: “if the color profile … is valid” (CSS Color 4 §3.1), for the bytes of an ICC profile: they can be read, and the profile has a way from the numbers of its device to the space that all profiles are connected by. -/
def isAProfileValid (profile : Value M) : Op M (State M) := fun _ σ s => match bytesOf profile with
  | some bs => .value (.bool ((Raster.Icc.Profile.read? (.mk (bs.map UInt8.ofNat).toArray)).any fun own => (own.way? .forward .relative).isSome)) σ s
  | none => .stop (.stuck n%"IsAProfileValid" 0 n%"not a byte sequence")

/-! ## The page -/

mutual
/-- The Record of a node of the page: [[name]], [[attributes]] and [[children]] for an element, [[text]] for text, and [[doctype]],
[[public ID]], [[system ID]] and [[force-quirks flag]] for a doctype. -/
def nodeRecord : PageNode → M.Store → Value M × M.Store
  | .doctype name publicId systemId forceQuirks, σ =>
    match M.alloc σ n%"Record" [(n%"doctype", .str (M.strLit name)), (n%"public ID", .str (M.strLit publicId)),
        (n%"system ID", .str (M.strLit systemId)), (n%"force-quirks flag", .bool forceQuirks)] with
    | (r, σ) => (.record r, σ)
  | .text t, σ => match M.alloc σ n%"Record" [(n%"text", .str (M.strLit t))] with
    | (r, σ) => (.record r, σ)
  | .element name attributes children, σ => match attributeRecords attributes σ with
    | (as, σ) => match nodeRecords children σ with
      | (cs, σ) => match newList as σ with
        | (a, σ) => match newList cs σ with
          | (c, σ) => match M.alloc σ n%"Record" [(n%"name", .str (M.strLit name)), (n%"attributes", a), (n%"children", c)] with
            | (r, σ) => (.record r, σ)
/-- `nodeRecord` for each node of a list. -/
def nodeRecords : List PageNode → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | n :: ns, σ => match nodeRecord n σ with
    | (v, σ) => match nodeRecords ns σ with
      | (vs, σ) => (v :: vs, σ)
/-- A Record with [[name]] and [[value]] for each attribute. -/
def attributeRecords : List (Utf16 × Utf16) → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | (name, value) :: as, σ =>
    match M.alloc σ n%"Record" [(n%"name", .str (M.strLit name)), (n%"value", .str (M.strLit value))] with
    | (r, σ) => match attributeRecords as σ with
      | (vs, σ) => (.record r :: vs, σ)
end

/-- `ThePageToOpen ( )`: the URL of the page, and the tree that its HTML has. -/
def thePageToOpen : Op M (State M) := fun _ σ s => match nodeRecords s.page.nodes σ with
  | (ns, σ) => match newList ns σ with
    | (children, σ) => match M.alloc σ n%"Record" [(n%"URL", .str (M.strLit s.page.url)), (n%"children", children)] with
      | (r, σ) => .value (.record r) σ s

/-- `KeepTheDocument ( document )`: this is a document of the page, and fully active. -/
def keepTheDocument (document : Ref) : Op M (State M) := act Host.unused fun s => { s with documents := s.documents ++ [document] }

/-! ## WebAssembly -/

/-- An operation on what the page's agent has of WebAssembly, as one of the page (`Web.Assembly.own`). -/
def onAssembly (f : AssemblyOp M) : Op M (State M) := fun _ σ s => match f σ s.assembly with
  | .ok (v, σ, assembly) => .value v σ { s with assembly }
  | .error why => .stop why

/-! ## By name -/

/-- The operation with a name. -/
def named (alg : AlgId) : List (Name × Op M (State M)) → Option (Op M (State M))
  | [] => none
  | (n, f) :: fs => match Nat.beq alg n with
    | true => some f
    | false => named alg fs

/-- The operations without arguments. -/
def noArgs : List (Name × Op M (State M)) :=
  [(n%"NextWork", nextWork), (n%"IsAnyTaskRunnable", isAnyTaskRunnable), (n%"IsWebGPUSupported", isWebGPUSupported), (n%"TheChosenTaskQueue", theChosenTaskQueue),
   (n%"HasAMicrotask", hasAMicrotask), (n%"DequeueAMicrotask", dequeueAMicrotask), (n%"LeaveTheCause", leaveTheCause),
   (n%"UnsafeSharedCurrentTime", unsafeSharedCurrentTime), (n%"TheJustQueuedTask", theJustQueuedTask),
   (n%"ThePageToOpen", thePageToOpen), (n%"#registersForCleanup", registersForCleanup), (n%"#currentTime", currentTime),
   (n%"#currentTimeInNanoseconds", currentTimeInNanoseconds), (n%"#random", random), (n%"CollectGarbageBetweenTasks", collectGarbageBetweenTasks),
   (n%"WaitAWhile", waited n%"WaitAWhile")]

/-- `WaitUntilSomebodyMakesItTrue ( condition )`: “wait until” a condition that steps in parallel make true, when it does not hold yet (Encoding §3, read: “wait until its size is at least 1”; Fetch §2.2.6). That
needs steps that run beside the ones that wait, which a page here does not have yet (spec 014 FR12): the run stops and says so. -/
def waitUntilSomebodyMakesItTrue : Op M (State M) := Op.unsupported n%"steps that wait for others that run beside them"

/-- `StopAtWhatIsNotWritten ( what )`: a place where the steps of a text go no further yet. The run stops and gives the name, so that no answer comes of what was passed over (spec 002 FR13). The name is the number that `Name.ofString` gives for it. -/
def stopAtWhatIsNotWritten (what : M.Str) : Op M (State M) := Op.unsupported ((M.strUnits what).foldl (fun n unit => n * 256 + unit % 256) 0)

/-- The operations with one argument. -/
def oneArg (a : Value M) : List (Name × Op M (State M)) :=
  [(n%"#hostReferences", hostReferences a), (n%"#garbageToTake", garbageToTake a),
   (n%"EnqueueAMicrotask", enqueueAMicrotask a), (n%"KeepTheCause", keepTheCause a), (n%"EnterTheCause", enterTheCause a),
   (n%"EnterTheCauses", match a with | .list r => enterTheCauses r | _ => wrong n%"EnterTheCauses" n%"not a List"),
   (n%"RunInParallel", runInParallel a), (n%"TheUserGoesOn", theUserGoesOn a), (n%"BytesOf", listOfBytes a), (n%"ByteSequenceOf", byteSequenceOf a),
   (n%"KeepTheDocument", match a with | .obj o => keepTheDocument o | _ => wrong n%"KeepTheDocument" n%"not an object"),
   (n%"ThePortMessageQueueIsEnabled", match a with | .obj o => thePortMessageQueueIsEnabled o | _ => wrong n%"ThePortMessageQueueIsEnabled" n%"not an object"),
   (n%"ThePortHasBeenShipped", match a with | .obj o => thePortHasBeenShipped o | _ => wrong n%"ThePortHasBeenShipped" n%"not an object"),
   (n%"RemoveFromItsTaskQueue", match a with | .record task => removeFromItsTaskQueue task | _ => wrong n%"RemoveFromItsTaskQueue" n%"not a task"),
   (n%"TakeTheFirstRunnableTask", match a with
      | .enum source => takeTheFirstRunnableTask source
      | _ => wrong n%"TakeTheFirstRunnableTask" n%"not a task queue"),
   (n%"StopAtWhatIsNotWritten", match a with | .str what => stopAtWhatIsNotWritten what | _ => wrong n%"StopAtWhatIsNotWritten" n%"not a String"),
   (n%"WaitUntilSomebodyMakesItTrue", waitUntilSomebodyMakesItTrue), (n%"IsAProfileValid", isAProfileValid a),
   (n%"PublicSuffixByTheList", match a with | .str host => publicSuffixByTheList host | _ => wrong n%"PublicSuffixByTheList" n%"not a String"),
   (n%"RegistrableDomainByTheList", match a with | .str host => registrableDomainByTheList host | _ => wrong n%"RegistrableDomainByTheList" n%"not a String"),
   (n%"TheBidirectionalCharacterType", match a with
      | .math (.int (.ofNat c)) => theBidirectionalCharacterType c
      | _ => wrong n%"TheBidirectionalCharacterType" n%"not a code point"),
   (n%"TheGeneralCategoryOfACharacter", ofACharacter n%"TheGeneralCategoryOfACharacter" (.enum ∘ Characters.categoryOf) a),
   (n%"TheScriptOfACharacter", ofACharacter n%"TheScriptOfACharacter" (.enum ∘ Characters.scriptOf) a),
   (n%"TheEastAsianWidthOfACharacter", ofACharacter n%"TheEastAsianWidthOfACharacter" (.enum ∘ Characters.widthOf) a),
   (n%"IsADefaultIgnorableCharacter", ofACharacter n%"IsADefaultIgnorableCharacter" (.bool ∘ Characters.isIgnorable) a),
   (n%"TheFullWidthFormOf", ofACharacter n%"TheFullWidthFormOf" (fun c => .math (.int (.ofNat (Characters.fullWidth c)))) a),
   (n%"IsIdentifierStart", match a with | .math (.int (.ofNat c)) => isIdentifierStart c | _ => wrong n%"IsIdentifierStart" n%"not a code point"),
   (n%"IsIdentifierPart", match a with | .math (.int (.ofNat c)) => isIdentifierPart c | _ => wrong n%"IsIdentifierPart" n%"not a code point")]

/-- The operations of a page, by their names and arguments. -/
def own (alg : AlgId) (args : List (Value M)) : Option (Op M (State M)) :=
  match args with
  | [] => named alg noArgs
  | [a] => named alg (oneArg a)
  | [.str tag, .str range] => named alg [(n%"MatchesByExtendedFiltering", matchesByExtendedFiltering tag range)]
  | [.str string, .math (.int (.ofNat offset))] =>
    named alg [(n%"TheGraphemeClusterBoundaryBefore", theGraphemeClusterBoundaryBefore string offset),
      (n%"TheGraphemeClusterBoundaryAfter", theGraphemeClusterBoundaryAfter string offset)]
  | [.enum source, a] => named alg [(n%"AppendToTaskQueue", appendToTaskQueue source a), (n%"InParallel", inParallel source a)]
  | [.str destination, .str initiator, method, .str url] =>
    named alg [(n%"LogARequest", logARequest destination initiator method url)]
  | [.list codePoints, .math (.int (.ofNat index)), .enum form, .str language] => named alg [(n%"TheCaseMappingOf", theCaseMappingOf codePoints index form language)]
  | [.obj _, .math _] => named alg [(n%"WaitUntilItHasBeenActiveFor", waited n%"WaitUntilItHasBeenActiveFor")]
  | [.obj source, .obj target] => named alg [(n%"MoveTheTasksOfAPort", moveTheTasksOfAPort source target)]
  | [.obj port, .record task, .bool enabled, .bool shipped] => named alg [(n%"AddToThePortMessageQueue", addToThePortMessageQueue { port, enabled, shipped } (.record task))]
  | [.obj _, .str _, .math _] => named alg [(n%"WaitForTheEarlierOnes", waited n%"WaitForTheEarlierOnes")]
  | [.enum kind, thrown, .str string] => named alg [(n%"LogAnError", logAnError kind thrown string)]
  | [method, .str url, steps] => named alg [(n%"WaitForAnAnswer", waitForAnAnswer method url steps)]
  | [.str ordering, .math (.int (.ofNat n)), steps] => named alg [(n%"StartATimer", startATimer ordering n steps)]
  | [.str domain, .bool checkHyphens, .bool checkBidi, .bool checkJoiners, .bool useStd3AsciiRules, .bool transitionalProcessing, .bool verifyDnsLength, .bool ignoreInvalidPunycode] =>
    named alg [(n%"UnicodeToASCII", unicodeToASCII domain { checkHyphens, checkBidi, checkJoiners, useStd3AsciiRules, transitionalProcessing, verifyDnsLength, ignoreInvalidPunycode })]
  | [.str domain, .bool checkHyphens, .bool checkBidi, .bool checkJoiners, .bool useStd3AsciiRules, .bool transitionalProcessing, .bool ignoreInvalidPunycode] =>
    named alg [(n%"UnicodeToUnicode", unicodeToUnicode domain { checkHyphens, checkBidi, checkJoiners, useStd3AsciiRules, transitionalProcessing, ignoreInvalidPunycode })]
  | _ => none

/-! ## Choices -/

/-- What a run needs where it waits for a choice. -/
inductive Need where
  /-- what happens next: one of `State.offers` -/
  | work
  /-- the time of the wall clock, for `Date` -/
  | time
  /-- the time of the monotonic clock, for `performance.now()` and for what steps measure -/
  | clock
  | random
  /-- which of these objects and symbols, which nothing refers to, are taken -/
  | garbage (objs : List Ref)
deriving DecidableEq

/-- Whether a choice is what the run needs. -/
def Need.allows (s : State M) : Need → Choice → Bool
  | .work, ch => decide (ch ∈ s.offers)
  | .time, ch => isTime ch
  | .clock, ch => isTimeFrom s.clock ch
  | .random, ch => isRandom ch
  | .garbage objs, ch => isCollection objs ch

/-- The answer to a reading of the monotonic clock that lets it stand still: the time that it shows. A run in which every reading gets this one has a clock that only moves from one timer's time to the next, and whoever
explores no others says so among the bounds (spec 014 FR14). -/
def Need.still (s : State M) : Need → Option Choice
  | .clock => some (.now s.clock)
  | _ => none

/-- What a run needs that calls this operation, if the operation asks for a choice (`need_exact`). -/
def need (alg : AlgId) (args : List (Value M)) (σ : M.Store) : Need :=
  match args with
  | [] => match Nat.beq alg n%"#currentTime" || Nat.beq alg n%"#currentTimeInNanoseconds", Nat.beq alg n%"#random", Nat.beq alg n%"UnsafeSharedCurrentTime" with
    | true, _, _ => .time
    | false, true, _ => .random
    | false, false, true => .clock
    | false, false, false => .work
  | a :: _ => match Nat.beq alg n%"#garbageToTake" with
    | true => .garbage (addressesIn σ a)
    | false => .work

/-! ## The hooks of ECMA-262 -/

/-- HTML gives steps for these hooks (§8.1.6), so they are algorithms of a page's program, and nothing here answers for them: a
run whose program lacks one stops with its name. For the others ECMA-262 has a default that HTML leaves as it is. -/
def hooks : Hooks M (State M) where
  ensureCanAddPrivateElement _ := .unsupported n%"HostEnsureCanAddPrivateElement"
  ensureCanCompileStrings _ _ _ _ := .unsupported n%"HostEnsureCanCompileStrings"
  ensureCanCompile _ _ _ _ _ _ _ := .unsupported n%"HostEnsureCanCompileStrings"
  getCodeForEval _ := .unsupported n%"HostGetCodeForEval"
  promiseRejectionTracker _ _ := .unsupported n%"HostPromiseRejectionTracker"
  makeJobCallback _ := .unsupported n%"HostMakeJobCallback"
  callJobCallback _ _ _ := .unsupported n%"HostCallJobCallback"
  getImportMetaProperties _ := .unsupported n%"HostGetImportMetaProperties"
  getSupportedImportAttributes := .unsupported n%"HostGetSupportedImportAttributes"

/-- An operation that has nothing to do with the state of the page: all it sees and changes is the store. What the bindings read of
the interfaces' declarations is one. -/
abbrev StoreOp (M : Model) := M.Store → HostAnswer M Unit Empty

/-- An operation on the store, as one of the page. -/
def onStore (f : StoreOp M) : Op M (State M) := fun _ σ s => match f σ with
  | .value v σ () => .value v σ s
  | .call alg args σ () => .call alg args σ s
  | .choose _ => .stop .invalidChoice
  | .stop why => .stop why

/-- The operations on the store that a page's program calls besides those of `own`, by their names and arguments. -/
abbrev StoreOps (M : Model) := AlgId → List (Value M) → Option (StoreOp M)

/-- The operations on what an agent has of WebAssembly, by their names and arguments: `Assembly.own`, for a page that has WebAssembly. The kernel does not compute with these, and it does with a page without them. -/
abbrev AssemblyOps (M : Model) := AlgId → List (Value M) → Option (AssemblyOp M)

/-- The host of a page (spec 020). The DOM at the end of a run is text by HTML's own algorithm, which is one of the program's, so
it is not here. -/
def environment (M : Model) (more : StoreOps M := fun _ _ => none) (assembly : AssemblyOps M := fun _ _ => none) : Environment M where
  State := State M
  hooks := hooks
  own alg args := match own alg args with
    | some f => some f
    | none => match assembly alg args with
      | some f => some (onAssembly f)
      | none => (more alg args).map onStore
  ledger := State.ledger
  jobs := State.jobs
  final _ _ := ""

end Web
