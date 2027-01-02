import Host.Jobs
import Web.Assembly.State

/-!
# The state of a page

What the host keeps of a page besides the store (spec 014 FR10, spec 020 FR5–FR9): the task queues, the microtask queue, what
runs in parallel, the clock, what the scenario still allows, and why each piece of work is there. The algorithms are the
standards' own, generated from their text; they call the operations of `Web.Ops` by name.

## Steps in parallel

The standards let steps run in parallel that end by queuing a task: the wait of a timer, a request. By the text the task can be
queued at any moment, in the middle of another task too. Here such steps run when the event loop looks for work, and the task
that they queue is taken at once. One rule makes the orders of tasks the same: the task goes before everything that joined its
queue after the steps had started, and the steps have to wait while something older is in that queue. `Web.OrdersTest` compares this
with the text, on every small program.

The state is first-order data (spec 011 FR13), and everything here reduces in the kernel (spec 011 FR14).
-/

namespace Web

open Ecma Host

/-- Work that waits for its turn: what to run when it comes, and the cause of the code that set it up. -/
structure Work (M : Model) where
  /-- the Record of a task, or an Abstract Closure -/
  item  : Value M
  cause : CauseId

/-- A task in the queue of its source (HTML §8.1.7.1). -/
structure Task (M : Model) extends Work M where
  source : Name
  /-- how many pieces of work there were before it -/
  made   : Nat

/-- The port message queue that a task is in (HTML §9.4.4), known by its port. Whether the queue is enabled and whether its port has been shipped stand here with each task, so that a port without one leaves nothing in the state. -/
structure Mailbox where
  port    : Ref
  enabled : Bool
  shipped : Bool
deriving DecidableEq

/-- A task in the port message queue of a `MessagePort`. -/
structure Letter (M : Model) extends Work M where
  box  : Mailbox
  /-- how many pieces of work there were before it -/
  made : Nat

/-- What steps that run in parallel wait for. -/
inductive Waiting where
  /-- “run steps after a timeout” (HTML §8.7): its *orderingIdentifier*, when it started in nanoseconds of the clock, and its
  *milliseconds* -/
  | timer (ordering : Utf16) (start milliseconds : Nat)
  /-- the answer to a request -/
  | request (method url : Utf16)
  /-- nothing that a run could see: they go on at any time -/
  | time
  /-- the user, who does the next thing at any time -/
  | user
  /-- nothing: the steps have run, and `item` is a task that they queue after their first one, at any time. The task that they
  queue before it has the number `after`; there is none when that is their first one, which has gone already. -/
  | task (after : Option Nat)
deriving DecidableEq

/-- Steps that run in parallel, until they queue a task. -/
structure Parallel (M : Model) extends Work M where
  /-- its number, which no other has -/
  id      : Nat
  /-- how many pieces of work there were when the steps started; 0 for the user, who acts at any time, whatever the page does -/
  since   : Nat
  /-- the task source that they queue their task on, or `anySource` where only the steps know it -/
  source  : Name
  waiting : Waiting

/-- The source of steps that say only when they queue their task on which source it goes. No task has it. -/
def anySource : Name := n%"any task source"

/-- What the event loop is about to do. -/
inductive Turn where
  | nothing
  /-- steps that were in parallel run now, and have not queued their task on this source yet -/
  | steps (source : Name)
  /-- the same, where nobody knows the source yet: they started when there were `since` pieces of work -/
  | anywhere (since : Nat)
  /-- the first task of this source goes next -/
  | task (source : Name)
  /-- the same, and the steps that queued it still run: they may queue more. `last` is the number of the last such task. -/
  | more (source : Name) (last : Option Nat)
deriving DecidableEq

/-- What the scenario's server answers to a request (spec 041 FR6): the check tries each response. -/
structure Route where
  method    : Utf16
  url       : Utf16
  responses : List ResponseSpec
deriving DecidableEq

/-- A node of a page's HTML, with its strings packed. -/
inductive PageNode where
  /-- the doctype, by which the parser finds the page's mode (HTML §13.2.6.4.1): a page without one is in quirks mode, and so is one
  whose doctype was not written right, such as `<!DOCTYPE html SYSTEM>`, which its force-quirks flag says -/
  | doctype (name publicId systemId : Utf16) (forceQuirks : Bool := false)
  | text (data : Utf16)
  | element (name : Utf16) (attributes : List (Utf16 × Utf16)) (children : List PageNode)

/-- The page that is opened: the tree its HTML has. -/
structure PageSource where
  url   : Utf16 := u%"about:blank"
  nodes : List PageNode := []

/-- The state of a page. -/
structure State (M : Model) where
  ledger     : Ledger := .start
  /-- the tasks of all queues, each queue in its order; a queue is the tasks of one source -/
  tasks      : List (Task M) := []
  /-- the tasks of the port message queues, in the order in which they were added -/
  mail       : List (Letter M) := []
  microtasks : List (Work M) := []
  /-- in the order they were started -/
  parallel   : List (Parallel M) := []
  /-- the clock, in nanoseconds -/
  clock      : Nat := 0
  /-- how many pieces of work and tasks were made: the number of the next one. Numbers are only compared, and none of them gets into the store. -/
  made       : Nat := 0
  turn       : Turn := .nothing
  /-- the causes to go back to when the running callbacks return, the innermost first -/
  returning  : List CauseId := []
  /-- the cause to go back to after the microtask checkpoint that is running -/
  resume     : Option CauseId := none
  page       : PageSource := {}
  /-- the documents of the page that are fully active, once they are open -/
  documents  : List Ref := []
  /-- the user events the scenario still allows, each with how many times -/
  events     : List (UserEvent × Nat) := []
  server     : List Route := []
  /-- whether the page has registered something with a FinalizationRegistry -/
  registered : Bool := false
  /-- what the page's agent has of WebAssembly -/
  assembly   : Assembly M := {}

namespace State

variable {M : Model}

/-- The task sources that a page queues tasks on, each with its own queue (HTML §8.1.7.1: “every task source must be associated
with a specific task queue”, and which queue goes next is the implementation's choice). A choice names a queue by its place here,
and a task of another source stops the run. The queue of the JavaScript engine holds only the cleanup jobs of FinalizationRegistries
today, since what `Atomics.waitAsync` needs of a page stops the run too. -/
def sources : List Name :=
  [n%"DOM manipulation task source", n%"user interaction task source", n%"networking task source", n%"timer task source",
   n%"JavaScript engine task source", n%"posted message task source", n%"bitmap task source", n%"rendering task source", n%"WebGPU task source",
   n%"automatic expiry task source"]

def isSource (source : Name) : Bool := sources.any (Nat.beq source)

/-- Whether a source has a task. -/
def hasTask (source : Name) : List (Task M) → Bool
  | [] => false
  | t :: ts => match Nat.beq t.source source with
    | true => true
    | false => hasTask source ts

/-- The queues with a task, by their places in `sources`. Each of these tasks is runnable, since `AppendToTaskQueue` takes no task
of a document that is not the page's. -/
def runnable (tasks : List (Task M)) : List Name → (index : Nat) → List Choice
  | [], _ => []
  | source :: rest, i => match hasTask source tasks with
    | true => .nextTask i :: runnable tasks rest (i + 1)
    | false => runnable tasks rest (i + 1)

/-- Whether a task that was added before another one to a port message queue goes first: one of the same port does, and among the ports that have not been shipped every one whose queue is enabled, since the unshipped port message queue
“must act as if it contained the tasks of each port message queue of each `MessagePort` whose has been shipped flag is false, whose port message queue is enabled, …, in the order in which they were added” (HTML §9.4.4). -/
def goesBefore (a b : Mailbox) : Bool := Nat.beq a.port b.port || (a.enabled && !a.shipped && !b.shipped)

/-- The tasks of ports that may come now, by their places behind the queues of `sources`: the first one of the unshipped port message queue, and the first one of each port that has been shipped, where its queue is enabled. -/
def delivered : (older : List Mailbox) → List (Letter M) → (index : Nat) → List Choice
  | _, [], _ => []
  | older, l :: ls, i => match l.box.enabled && !older.any (goesBefore · l.box) with
    | true => .nextTask i :: delivered (l.box :: older) ls (i + 1)
    | false => delivered (l.box :: older) ls (i + 1)

/-- Whether steps that started when there were `since` pieces of work may queue their task now: nothing that waits in its queue
was there before them. -/
def mayQueue (source : Name) (since : Nat) : List (Task M) → Bool
  | [] => true
  | t :: ts => match Nat.beq t.source source && Nat.blt t.made since with
    | true => false
    | false => mayQueue source since ts

/-- When a timer's time comes, in nanoseconds. The numeral comes first, because the kernel multiplies by recursion on the second
factor when the other one is not a numeral. -/
def due (start milliseconds : Nat) : Nat := start + 1000000 * milliseconds

/-- Whether an older timer goes first: “Wait until any invocations of this algorithm that had the same global and
orderingIdentifier, that started before this one, and whose milliseconds is less than or equal to this one's, have completed.”
(HTML §8.7, run steps after a timeout, step 4.2) -/
def waitsFor (ordering : Utf16) (milliseconds : Nat) : (older : List (Parallel M)) → Bool
  | [] => false
  | o :: older => match o.waiting with
    | .timer ordering' _ milliseconds' => match decide (ordering' = ordering) && Nat.ble milliseconds' milliseconds with
      | true => true
      | false => waitsFor ordering milliseconds older
    | _ => waitsFor ordering milliseconds older

/-- The responses the scenario's server has for a request; none when no route is for it. -/
def answers (method url : Utf16) : List Route → List ResponseSpec
  | [] => []
  | r :: rs => match decide (r.method = method) && decide (r.url = url) with
    | true => r.responses
    | false => answers method url rs

/-- Whether steps with this number run in parallel. -/
def isInUse (id : Nat) : List (Parallel M) → Bool
  | [] => false
  | p :: ps => Nat.beq p.id id || isInUse id ps

/-- How steps in parallel may go on now, when their task may be queued. -/
def goingOn (s : State M) (older : List (Parallel M)) (p : Parallel M) : List Choice :=
  match p.waiting with
  | .timer ordering start milliseconds =>
    match Nat.ble (due start milliseconds) s.clock && !waitsFor ordering milliseconds older with
    | true => [.timerFires p.id]
    | false => []
  | .request method url => (answers method url s.server).map (.response p.id)
  | .time | .user | .task none => [.goesOn p.id]
  | .task (some id) => match isInUse id s.parallel with
    | true => []
    | false => [.goesOn p.id]

/-- What the steps in parallel may do now. `older` are the ones that started before those that are left. -/
def arriving (s : State M) : (older : List (Parallel M)) → List (Parallel M) → List Choice
  | _, [] => []
  | older, p :: ps => match mayQueue p.source p.since s.tasks with
    | true => goingOn s older p ++ arriving s (p :: older) ps
    | false => arriving s (p :: older) ps

/-- Whether something that the user began is not over: the button of the mouse is down. -/
def isUserBusy : List (Parallel M) → Bool
  | [] => false
  | p :: ps => match p.waiting with
    | .user => true
    | _ => isUserBusy ps

/-- The user events that may happen now. The user does one thing after the other. -/
def happening : List (UserEvent × Nat) → List Choice
  | [] => []
  | (ev, n) :: evs => match n with
    | 0 => happening evs
    | _ + 1 => .userEvent ev :: happening evs

/-- The first time after the clock at which a timer comes due. -/
def nextDue (clock : Nat) : List (Parallel M) → Option Nat
  | [] => none
  | p :: ps => match p.waiting with
    | .timer _ start milliseconds => match Nat.ble (due start milliseconds) clock, nextDue clock ps with
      | true, next => next
      | false, none => some (due start milliseconds)
      | false, some n => some (match Nat.ble (due start milliseconds) n with | true => due start milliseconds | false => n)
    | _ => nextDue clock ps

/-- The times the clock may move to: it goes from one timer's time to the next. It may move on while a timer that is due has not
fired: “Optionally, wait a further implementation-defined length of time.” (HTML §8.7, run steps after a timeout, step 4.3) -/
def ticking (s : State M) : List Choice :=
  match nextDue s.clock s.parallel with
  | none => []
  | some n => [.now n]

/-- What may happen when the event loop looks for work (spec 020 FR5, spec 014 FR3): a queue with a task goes next, steps in
parallel go on, the user does something, or the clock moves. The user may have acted at any time, so the task of a user event
goes before whatever waits in its queue. When nothing may happen, the page is idle and the run is over. -/
def offers (s : State M) : List Choice :=
  runnable s.tasks sources 0 ++ delivered [] s.mail sources.length ++ arriving s [] s.parallel ++
    (match isUserBusy s.parallel with
      | true => []
      | false => happening s.events) ++ ticking s

/-- The causes that waiting work remembers, and those that go on later. -/
def waiting (s : State M) : List CauseId :=
  s.tasks.map (·.cause) ++ s.mail.map (·.cause) ++ s.microtasks.map (·.cause) ++ s.parallel.map (·.cause) ++ s.returning ++ s.resume.toList

/-- What is true of the state of a page at any time: every cause that it remembers is in the ledger, and no two pieces of work in
parallel have the same number. -/
structure Valid (s : State M) : Prop where
  ledger   : s.ledger.WF
  waiting  : ∀ c ∈ s.waiting, c < s.ledger.causes.next
  /-- a number names one piece of work at most -/
  distinct : (s.parallel.map (·.id)).Nodup
  made     : ∀ p ∈ s.parallel, p.id < s.made

/-- The work in the microtask queue, the next one first. ECMA-262's jobs are in it: HTML schedules them as microtasks. -/
def jobs (s : State M) : List (Value M) := s.microtasks.map (·.item)

end State
end Web
