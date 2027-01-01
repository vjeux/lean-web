import EcmaEngine.Model
import Web.Ops

/-!
# The orders in which tasks run

By the text, steps in parallel queue their task at any moment. `Web.State` lets them run only when the event loop looks for work,
with a rule for where their task goes. Here is the text's reading as a small model of its own, and the comparison: for every
program with a few tasks, the operations of the host run them in the orders of the text, and in no other (spec 020 FR5–FR7).
-/

namespace Web.OrdersTest

open Ecma Host

abbrev M : Model := EcmaEngine.model .v8

/-- How a task gets into its queue. -/
inductive Way where
  /-- the running code queues it -/
  | queue (source : Name)
  /-- the running code starts steps in parallel that do, and that queue the tasks `more` after it on the same queue -/
  | parallel (source : Name) (more : List Nat := [])
  /-- the same, where only the steps know the queue -/
  | anywhere (source : Name) (more : List Nat := [])
  /-- the running code sets a timer of so many milliseconds -/
  | timer (milliseconds : Nat)

/-- The queue that the task goes to. -/
def Way.source : Way → Name
  | .queue source | .parallel source _ | .anywhere source _ => source
  | .timer _ => n%"timer task source"

/-- What a task does: it makes another one. A task is a number. -/
structure Act where
  way  : Way
  task : Nat

/-- What each task does. The task 0 starts. Each element of `user` is something that the user does: the tasks of its parts, one
after the other, as the button is pressed and then released. The user does all of them, in any order. -/
structure Program where
  acts : Array (List Act)
  user : List (List Nat) := []

def Program.of (p : Program) (task : Nat) : List Act := p.acts[task]!

/-- Every program with `n` tasks more than `p`, made in these ways. A task is made by one with a smaller number. -/
def programs (p : Program) (ways : List Way) : (n : Nat) → List Program
  | 0 => [p]
  | n + 1 => (programs p ways n).flatMap fun p => (List.range p.acts.size).flatMap fun by_ => ways.map fun way =>
      { p with acts := (p.acts.modify by_ (· ++ [⟨way, p.acts.size⟩])).push [] }

/-! ## By the text -/

/-- The first of a queue, and the others. -/
def first (source : Name) : List Act → Option (Act × List Act)
  | [] => none
  | a :: queue => if a.way.source == source then some (a, queue) else (first source queue).map fun (b, rest) => (b, a :: rest)

/-- “Wait until any invocations of this algorithm that had the same global and orderingIdentifier, that started before this one,
and whose milliseconds is less than or equal to this one's, have completed.” (HTML §8.7, run steps after a timeout, step 4.2)
Nothing else holds a timer back: any time may pass between two tasks, and a timer may be late. -/
def isHeld (older : List (List Act)) : Act → Bool
  | ⟨.timer n, _⟩ => older.any fun
    | ⟨.timer m, _⟩ :: _ => m ≤ n
    | _ => false
  | _ => false

/-- The orders of the text, the last task first. `now` is what is left of the running task, and `queues` the tasks that wait. Each
element of `parallel` is steps in parallel with the tasks that they queue, one after the other: any of them may queue its next one
before anything else happens. -/
def byTheText (p : Program) : (fuel : Nat) → (now queues : List Act) → (parallel : List (List Act)) → (done : List Nat) →
    List (List Nat)
  | 0, _, _, _, _ => []
  | fuel + 1, now, queues, parallel, done =>
    let next := match now with
      | a :: now => match a.way with
        | .queue _ => byTheText p fuel now (queues ++ [a]) parallel done
        | .parallel _ more | .anywhere _ more => byTheText p fuel now queues (parallel ++ [a :: more.map fun task => ⟨.queue a.way.source, task⟩]) done
        | .timer _ => byTheText p fuel now queues (parallel ++ [[a]]) done
      | [] => match queues, parallel with
        | [], [] => [done]
        | _, _ => State.sources.flatMap fun source => match first source queues with
          | some (a, queues) => byTheText p fuel (p.of a.task) queues parallel (a.task :: done)
          | none => []
    next ++ (List.range parallel.length).flatMap fun i => match parallel[i]? with
      | some (a :: rest) =>
        if isHeld (parallel.take i) a then []
        else byTheText p fuel now (queues ++ [a]) (if rest.isEmpty then parallel.eraseIdx i else parallel.set i rest) done
      | _ => []

/-- The orders of a list. -/
def permutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as => (permutations as).flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ a :: p.drop i

/-- The user may do everything before the page does anything. -/
def text (p : Program) : List (List Nat) :=
  let start (user : List Nat) := user.map fun task => (⟨.parallel n%"user interaction task source", task⟩ : Act)
  ((permutations p.user).flatMap fun user =>
    byTheText p 200 (p.of 0) [] (if user.isEmpty then [] else [start user.flatten]) []).eraseDups

/-! ## With the operations of the host -/

/-- What an operation leads to, when it does not stop. -/
def after (op : Op M (State M)) (σ : M.Store) (s : State M) : Option (Value M × M.Store × State M) :=
  match op 0 σ s with
  | .value v σ s => some (v, σ, s)
  | _ => none

/-- The number of a task. -/
def number (σ : M.Store) : Value M → Nat
  | .record r => match M.field σ r n%"number" with
    | .math (.int (.ofNat n)) => n
    | _ => 0
  | _ => 0

def newTask (number : Nat) (σ : M.Store) : Value M × M.Store :=
  let (r, σ) := M.alloc σ n%"task" [(n%"document", .null), (n%"number", .math (.int number))]
  (.record r, σ)

/-- Steps that queue tasks with these numbers, one after the other: a List of the tasks. -/
def newSteps (tasks : List Nat) (σ : M.Store) : Value M × M.Store :=
  match tasks.foldl (init := ([], σ)) fun (vs, σ) task => match newTask task σ with | (t, σ) => (vs ++ [t], σ) with
  | (vs, σ) => newList vs σ

/-- What a task does, one thing after the other. The steps of steps in parallel are the task that they queue. -/
def perform : List Act → M.Store → State M → Option (M.Store × State M)
  | [], σ, s => some (σ, s)
  | a :: acts, σ, s => do
    let (task, σ) := newTask a.task σ
    let (_, σ, s) ← match a.way with
      | .queue source => after (appendToTaskQueue source task) σ s
      | .parallel source more =>
        let (steps, σ) := newSteps (a.task :: more) σ
        after (inParallel source steps) σ s
      | .anywhere source more =>
        -- The steps are a List that begins with the queue.
        let (tasks, σ) := newSteps (a.task :: more) σ
        let (steps, σ) := newList [.enum source, tasks] σ
        after (runInParallel steps) σ s
      | .timer n => after (startATimer (M.strLit u%"setTimeout/setInterval") n task) σ s
    perform acts σ s

/-- The next part of what the user does, when this task is one of its parts. -/
def goOn (task : Nat) : (parts : List Nat) → M.Store → State M → Option (M.Store × State M)
  | t :: next :: parts, σ, s => match Nat.beq t task with
    | true =>
      let (steps, σ) := newTask next σ
      (after (theUserGoesOn steps) σ s).map (·.2)
    | false => goOn task (next :: parts) σ s
  | _, σ, s => some (σ, s)

/-- What the user does, as an event of the scenario. -/
def event (parts : List Nat) : UserEvent := .click s!"#{parts}"

/-- Steps that ran in parallel queue their tasks. -/
def queueAll (steps : Value M) (σ : M.Store) (s : State M) : Option (M.Store × State M) :=
  match s.turn, steps with
  | .steps source, .list r => (M.elems σ r).foldlM (init := (σ, s)) fun (σ, s) task =>
      (after (appendToTaskQueue source task) σ s).map (·.2)
  | .steps source, task => (after (appendToTaskQueue source task) σ s).map (·.2)
  | .anywhere _, .list r => match M.elems σ r with
    | [.enum source, .list tasks] => (M.elems σ tasks).foldlM (init := (σ, s)) fun (σ, s) task => (after (appendToTaskQueue source task) σ s).map (·.2)
    | _ => none
  | _, _ => none

/-- The event loop after a choice: the steps in parallel queue their task, if there are any, and the first task is taken. When
only the clock has moved, there is none. -/
def turn (p : Program) (ch : Choice) (σ : M.Store) (s : State M) : Option (List Nat × M.Store × State M) := do
  let .choose answer := nextWork 0 σ s | none
  let (work, σ, s) ← answer ch
  if let .now _ := ch then return ([], σ, s)
  let (work, σ) := match ch with
    | .userEvent ev => newTask (((p.user.find? fun parts => event parts = ev).getD []).headD 999) σ
    | _ => (work, σ)
  let (σ, s) ← match s.turn with
    | .steps .. | .anywhere _ => queueAll work σ s
    | _ => some (σ, s)
  let (.enum source, σ, s) ← after theChosenTaskQueue σ s | none
  let (task, σ, s) ← after (takeTheFirstRunnableTask source) σ s
  let task := number σ task
  let (σ, s) ← goOn task ((p.user.find? (·.contains task)).getD []) σ s
  let (σ, s) ← perform (p.of task) σ s
  return ([task], σ, s)

/-- The orders with the operations, the last task first. An operation that stops gives an order that ends with the task 999. -/
def runs (p : Program) : (fuel : Nat) → M.Store → State M → (done : List Nat) → List (List Nat)
  | 0, _, _, _ => []
  | fuel + 1, σ, s, done => match s.offers with
    | [] => [done]
    | choices => (choices.flatMap fun ch => match turn p ch σ s with
      | some (task, σ, s) => runs p fuel σ s (task ++ done)
      | none => [999 :: done]).eraseDups

def withTheHost (p : Program) : List (List Nat) :=
  match perform (p.of 0) M.empty { events := p.user.map fun parts => (event parts, 1) } with
  | some (σ, s) => runs p 200 σ s []
  | none => []

/-- The programs whose orders are not the text's. -/
def differences (ps : List Program) : List Program :=
  ps.filter fun p =>
    let text := text p
    let host := withTheHost p
    !(text.all host.contains && host.all text.contains)

/-! ## The comparison -/

/-- Three tasks beside the first one, in two queues, queued by the running code or by steps in parallel. -/
def withTwoQueues : List Program := programs { acts := #[[]] }
  [.queue n%"DOM manipulation task source", .queue n%"networking task source", .parallel n%"DOM manipulation task source",
    .parallel n%"networking task source"] 3

/-- spec 020 FR5, spec 014 FR3: tasks run in the orders of the text: 384 programs. -/
def orders_are_the_texts : Bool := withTwoQueues.length = 384 && (differences withTwoQueues).isEmpty
#guard orders_are_the_texts

/-- Steps in parallel that queue two or three tasks, beside two tasks that the page makes before or after they start. -/
def withSeveral : List Program :=
  let ways := [.queue n%"DOM manipulation task source", .queue n%"networking task source", .parallel n%"networking task source",
    .timer 0]
  [2, 3].flatMap fun n =>
    let steps : Act := ⟨.parallel n%"networking task source" ((List.range (n - 1)).map (· + 2)), 1⟩
    programs { acts := #[[steps]] ++ Array.replicate n [] } ways 2 ++
      programs { acts := #[[⟨.queue n%"networking task source", n + 1⟩]] ++ Array.replicate n [] ++ #[[steps]] } ways 1

/-- spec 020 FR5, spec 014 FR3: tasks that the same steps queue run in the orders of the text: 548 programs. -/
def orders_of_several_are_the_texts : Bool := withSeveral.length = 548 && (differences withSeveral).isEmpty
#guard orders_of_several_are_the_texts

/-- The same where only the steps know the queue, one or several of them, beside tasks that the page makes before or after they start, and steps of the other kind. -/
def withUnknownQueues : List Program :=
  let net := n%"networking task source"
  let dom := n%"DOM manipulation task source"
  programs { acts := #[[]] } [.queue net, .queue dom, .anywhere net, .parallel net] 3 ++
    programs { acts := #[[⟨.anywhere net [2], 1⟩], [], []] } [.queue net, .anywhere dom, .timer 0] 2 ++
      programs { acts := #[[⟨.queue net, 3⟩], [], [], [⟨.anywhere net [2], 1⟩]] } [.queue net, .anywhere net] 1

/-- spec 020 FR5, spec 014 FR3: steps in parallel whose source nobody knows before they queue their task run in the orders of the text, too: 500 programs. -/
def orders_of_unknown_queues_are_the_texts : Bool := withUnknownQueues.length = 500 && (differences withUnknownQueues).isEmpty
#guard orders_of_unknown_queues_are_the_texts

/-- Three timers or tasks of another queue. -/
def withTimers : List Program :=
  programs { acts := #[[]] } [.queue n%"DOM manipulation task source", .timer 0, .timer 1, .timer 2] 3

/-- spec 020 FR6, spec 014 FR3: so do timers, among each other and among other tasks: 384 programs. -/
def orders_with_timers_are_the_texts : Bool := withTimers.length = 384 && (differences withTimers).isEmpty
#guard orders_with_timers_are_the_texts

/-- Something that the user does in two parts, and something with one, beside a task that the page makes. -/
def withAUser : List Program := programs { acts := #[[], [], [], []], user := [[1, 2], [3]] }
  [.queue n%"user interaction task source", .parallel n%"user interaction task source", .queue n%"networking task source"] 1

/-- spec 020 FR7, spec 014 FR3: and so does what the user does, at any time and one thing after the other: 12 programs. -/
def orders_with_a_user_are_the_texts : Bool := withAUser.length = 12 && (differences withAUser).isEmpty
#guard orders_with_a_user_are_the_texts

end Web.OrdersTest
