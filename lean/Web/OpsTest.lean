import Ecma.Meta.Reducible
import EcmaEngine.Model
import Raster.Color.IccTest
import Web.Ops

/-!
# Cases for the host of a page

What may happen in a state (spec 020 FR5–FR9), what each choice does to it, and what runs because of what (spec 014 FR4–FR6), on
states small enough to read. The kernel computes every one of them.
-/

namespace Web.OpsTest

open Ecma Host State

abbrev M : Model := EcmaEngine.model .v8

def task (source : Name) (cause : CauseId := 0) (made : Nat := 0) : Task M := ⟨⟨.undefined, cause⟩, source, made⟩

/-- Steps in parallel whose work does not matter here. -/
def parallel (id : Nat) (waiting : Waiting) (source : Name := n%"timer task source") (cause : CauseId := 0) (since : Nat := 0) :
    Parallel M :=
  ⟨⟨.undefined, cause⟩, id, since, source, waiting⟩

def timer (id milliseconds : Nat) (start : Nat := 0) (cause : CauseId := 0) : Parallel M :=
  parallel id (.timer u%"setTimeout/setInterval" start milliseconds) (cause := cause)

def ms (n : Nat) : Nat := n * 1000000

/-- What a state offers, without the work itself. -/
def offered (s : State M) : List Choice := s.offers

/-! ## In the kernel

Proofs about pages compute with the host in the kernel (spec 011 FR14). -/

kernel_reducible Web.environment, Web.State.offers, Web.need

/-! ## Names -/

/-- Every operation, with arguments of its types. Programs call them by these names (`docs/notation.md`). -/
def operations : List (Name × List (Value M)) :=
  let s : Value M := .str (M.strLit u%"")
  let n : Value M := .math 0
  let b : Value M := .bool true
  let source : Value M := .enum n%"timer task source"
  [(n%"NextWork", []), (n%"IsAnyTaskRunnable", []), (n%"IsWebGPUSupported", []), (n%"TheChosenTaskQueue", []), (n%"TakeTheFirstRunnableTask", [source]),
   (n%"AppendToTaskQueue", [source, .record 0]), (n%"TheJustQueuedTask", []), (n%"RemoveFromItsTaskQueue", [.record 0]),
   (n%"AddToThePortMessageQueue", [.obj 0, .record 0, b, b]), (n%"ThePortMessageQueueIsEnabled", [.obj 0]),
   (n%"ThePortHasBeenShipped", [.obj 0]), (n%"MoveTheTasksOfAPort", [.obj 0, .obj 0]), (n%"EnqueueAMicrotask", [.record 0]), (n%"HasAMicrotask", []),
   (n%"DequeueAMicrotask", []), (n%"StartATimer", [s, n, .undefined]), (n%"InParallel", [source, .undefined]), (n%"RunInParallel", [.undefined]),
   (n%"TheUserGoesOn", [.undefined]), (n%"WaitForAnAnswer", [.list 0, s, .undefined]),
   (n%"UnsafeSharedCurrentTime", []), (n%"LogARequest", [s, s, .list 0, s]),
   (n%"KeepTheCause", [.record 0]), (n%"EnterTheCause", [.record 0]), (n%"LeaveTheCause", []), (n%"EnterTheCauses", [.list 0]),
   (n%"LogAnError", [.enum n%"exception", .undefined, s]), (n%"ThePageToOpen", []), (n%"KeepTheDocument", [.obj 0]),
   (n%"UnicodeToASCII", [s, b, b, b, b, b, b, b]), (n%"UnicodeToUnicode", [s, b, b, b, b, b, b]), (n%"#currentTime", []), (n%"#currentTimeInNanoseconds", []),
   (n%"#random", []), (n%"#registersForCleanup", []), (n%"CollectGarbageBetweenTasks", []), (n%"BytesOf", [.text (M.strOfUnits [0x61])]),
   (n%"ByteSequenceOf", [.list 0]), (n%"StopAtWhatIsNotWritten", [s]), (n%"WaitUntilSomebodyMakesItTrue", [.undefined]), (n%"PublicSuffixByTheList", [s]), (n%"RegistrableDomainByTheList", [s]), (n%"MatchesByExtendedFiltering", [s, s]), (n%"TheBidirectionalCharacterType", [n]),
   (n%"IsIdentifierStart", [n]), (n%"IsIdentifierPart", [n]), (n%"TheGraphemeClusterBoundaryBefore", [s, n]), (n%"TheGraphemeClusterBoundaryAfter", [s, n]),
   (n%"#hostReferences", [b]), (n%"#garbageToTake", [.list 0]), (n%"WaitUntilItHasBeenActiveFor", [.obj 0, n]), (n%"WaitForTheEarlierOnes", [.obj 0, s, n]), (n%"WaitAWhile", []), (n%"IsAProfileValid", [.text (M.strOfUnits [0x61])]),
   (n%"TheGeneralCategoryOfACharacter", [n]), (n%"TheScriptOfACharacter", [n]), (n%"TheEastAsianWidthOfACharacter", [n]), (n%"IsADefaultIgnorableCharacter", [n]), (n%"TheFullWidthFormOf", [n]),
   (n%"TheCaseMappingOf", [.list 0, n, .enum n%"upper", s])]

/-- Each is there by its name, and with another number of arguments it is not. -/
theorem operations_by_name :
    operations.all (fun (name, args) => (own (M := M) name args).isSome) = true ∧
      operations.all (fun (name, args) => (own (M := M) name (args ++ [.null, .null])).isNone) = true ∧
      (operations.map (·.1)).Nodup := by decide +kernel

/-! ## Tasks -/

/-- spec 020 FR5: every queue with a task may go next, and a queue without one may not. -/
theorem next_task_within_rules :
    offered { tasks := [task n%"timer task source", task n%"DOM manipulation task source"] } = [.nextTask 0, .nextTask 3] := by
  decide +kernel

/-- spec 020 FR5: a queue gives its first task, whatever the other queues hold. -/
theorem queue_gives_its_first_task :
    ((takeTask n%"timer task source" [task n%"networking task source" 1, task n%"timer task source" 2,
      task n%"timer task source" 3]).map fun p => (p.1.cause, p.2.map (·.cause))) = some (2, [1, 3]) := by decide +kernel

/-- spec 020 FR5: a task is taken from the queue that was chosen, and from no other. -/
theorem only_the_chosen_queue_gives_a_task :
    let s : State M := {
      tasks := [task n%"timer task source", task n%"networking task source"]
      turn := .task n%"networking task source" }
    let stops (source : Name) (s : State M) := match takeTheFirstRunnableTask source 0 M.empty s with
      | .stop _ => true
      | _ => false
    (stops n%"networking task source" s, stops n%"timer task source" s, stops n%"timer task source" { s with turn := .nothing }) =
      (false, true, true) := by decide +kernel

/-- spec 020 FR5: every task source that a page queues tasks on has a queue of its own. -/
theorem sources_are_distinct : sources.Nodup := by decide +kernel

/-- A message to a port, as the host keeps it. -/
def letter (port : Ref) (cause : CauseId) (enabled : Bool := true) (shipped : Bool := false) : Letter M :=
  { item := .undefined, cause, box := { port, enabled, shipped }, made := cause }

/-- The causes of the letters that may come next, each with what is left behind it. -/
def next (mail : List (Letter M)) : List (Nat × List Nat) :=
  (offered { mail }).filterMap fun
    | .nextTask i => (takeLetter (i - sources.length) mail).map fun (l, ls) => (l.cause, ls.map (·.cause))
    | _ => none

/-- spec 020 FR5 (HTML §9.4.4): “each `MessagePort` object has a task source called the port message queue”, and the event loop uses the unshipped port message queue for all ports that have not been shipped: of those that are enabled the
oldest message goes next, and a port that isn't enabled holds nobody up. A port that has been shipped has a queue of its own, which may go at any time. -/
theorem ports_give_their_messages_in_order :
    next [letter 7 1, letter 8 2, letter 7 3] = [(1, [2, 3])] ∧ next [letter 7 1 (enabled := false), letter 8 2, letter 7 3 (enabled := false)] = [(2, [1, 3])] ∧
      next [letter 7 1 (enabled := false)] = [] ∧ next [letter 7 1, letter 8 2 (shipped := true), letter 8 3 (shipped := true), letter 9 4 (shipped := true)] = [(1, [2, 3, 4]), (2, [1, 3, 4]), (4, [1, 2, 3])] := by
  decide +kernel

/-- spec 020 FR5 (HTML §4.11.1, queue a details toggle event task): the just-queued task is the one that was queued last, whatever its source and the order of the queues, and one that is removed
from its queue is gone while the others stay in their order. -/
theorem a_task_can_be_taken_back :
    let task (r : Ref) (source : Name) (made : Nat) : Task M := { item := .record r, cause := r, source, made }
    let s : State M := { tasks := [task 3 n%"DOM manipulation task source" 5, task 4 n%"timer task source" 9, task 5 n%"DOM manipulation task source" 7] }
    let last := fun (s : State M) => match theJustQueuedTask 0 M.empty s with
      | .value (.record r) _ _ => some r
      | _ => none
    let without := fun (r : Ref) => match removeFromItsTaskQueue r 0 M.empty s with
      | .value _ _ s => s.tasks.map (·.cause)
      | _ => []
    (last s, last {}, [3, 4, 5, 6].map without) = (some 4, none, [[4, 5], [3, 5], [3, 4], [3, 4, 5]]) := by decide +kernel

/-- spec 020 FR5 (HTML §9.4.4, the transfer-receiving steps, step 2): a port that is sent takes its messages along, in their order, and they wait at the new one until that is enabled. -/
theorem messages_go_along_with_their_port :
    let moved := match moveTheTasksOfAPort 7 9 0 M.empty { mail := [letter 7 1, letter 8 2, letter 7 3] } with
      | .value _ _ s => s.mail
      | _ => []
    (next moved, next (rebox 9 ({ · with enabled := true }) moved)) = ([(2, [1, 3])], [(1, [2, 3]), (2, [1, 3])]) := by decide +kernel

/-- The Record of a task of this document, as HTML's “queue a task” makes it. -/
def taskRecord (document : Value M) : Value M × M.Store :=
  let (r, σ) := M.alloc M.empty n%"task" [(n%"document", document)]
  (.record r, σ)

/-- Why an operation stopped, or `none` when it did not. -/
def stopOf (op : Op M (State M)) (σ : M.Store) (s : State M) : Option Stop :=
  match op 0 σ s with
  | .stop why => some why
  | _ => none

/-- spec 004 FR17, spec 020 FR5: a task of a source or of a document that is not modeled stops the run and says so. A task without
a document is runnable, and so is one of each document of the page. -/
theorem unknown_tasks_stop :
    let page : State M := { documents := [6, 7] }
    let queue (source : Name) (document : Value M) :=
      let (t, σ) := taskRecord document
      stopOf (appendToTaskQueue source t) σ page
    queue n%"a task source that nobody has" .null = some (.unsupported n%"a task source that nobody has") ∧
      queue n%"timer task source" (.obj 8) = some (.unsupported n%"a task of a document that is not the page's") ∧
      queue n%"timer task source" (.obj 7) = none ∧ queue n%"timer task source" .null = none := by decide +kernel

/-! ## Steps in parallel -/

/-- spec 020 FR5: steps in parallel wait while something is in their queue that was there before them, and nothing else holds them
back. -/
theorem steps_wait_for_older_tasks :
    let s : State M := { made := 2, tasks := [task n%"networking task source" (made := 1)] }
    offered { s with parallel := [parallel 5 .time n%"networking task source" (since := 2)] } = [.nextTask 2] ∧
      offered { s with parallel := [parallel 5 .time n%"networking task source" (since := 1)] } = [.nextTask 2, .goesOn 5] ∧
      offered { s with parallel := [parallel 5 .time n%"DOM manipulation task source" (since := 2)] } =
        [.nextTask 2, .goesOn 5] := by
  decide +kernel

/-- spec 020 FR5: the first task that steps in parallel queue goes next. They queue a second one after it, at any time, and each on
the source that they were started for. -/
theorem steps_queue_tasks_in_order :
    let (t, σ) := taskRecord .null
    let queue (source : Name) (s : State M) := match appendToTaskQueue source t 0 σ s with
      | .value _ _ s => some s
      | _ => none
    let net := n%"networking task source"
    let one := queue net { turn := .steps net }
    let two := one.bind (queue net)
    let three := two.bind (queue net)
    let offered (s : Option (State M)) := (s.map fun s => offered { s with turn := .nothing }).getD []
    (one.map (·.turn), offered one, offered two, offered three) =
        (some (.more net none), [.nextTask 2], [.nextTask 2, .goesOn 1], [.nextTask 2, .goesOn 1]) ∧
      (one.bind (queue n%"timer task source")).isNone = true ∧
      (queue n%"timer task source" { turn := .steps net }).isNone = true ∧
      (stopOf nextWork σ { turn := .steps net }).isSome = true := by decide +kernel

/-! ## Timers -/

/-- spec 020 FR6: a timer fires only when its time has come on the clock; until then the clock may move to that time. -/
theorem timer_fires_only_when_due :
    offered { parallel := [timer 0 10] } = [.now (ms 10)] ∧
      offered { parallel := [timer 0 10], clock := ms 10 } = [.timerFires 0] := by decide +kernel

/-- spec 020 FR6: “Wait until any invocations of this algorithm that had the same global and orderingIdentifier, that started
before this one, and whose milliseconds is less than or equal to this one's, have completed.” The second timer waits for the
first, which is as long. -/
theorem equal_timers_fire_in_order :
    offered { parallel := [timer 0 10, timer 1 10], clock := ms 10 } = [.timerFires 0] := by decide +kernel

/-- spec 020 FR6: a shorter timer set later does not wait for a longer one, and neither does a timer of another
*orderingIdentifier*. -/
theorem shorter_timer_does_not_wait :
    offered { parallel := [timer 0 10, timer 1 5 (ms 1)], clock := ms 10 } = [.timerFires 0, .timerFires 1] ∧
      offered { parallel := [timer 0 10, parallel 1 (.timer u%"AbortSignal-timeout" 0 10)], clock := ms 10 } =
        [.timerFires 0, .timerFires 1] := by decide +kernel

/-- spec 020 FR6: a timer that is due may be late, so the clock may move on to the next one. -/
theorem due_timer_may_be_late :
    offered { parallel := [timer 0 10, timer 1 5 (ms 6)], clock := ms 10 } = [.timerFires 0, .now (ms 11)] := by decide +kernel

/-- What a reading of the monotonic clock gives for a choice, in milliseconds, and the page after it, or nothing where the choice is refused. -/
def readClock (ch : Choice) (s : State M) : Option (Value M × State M) := match unsafeSharedCurrentTime 0 M.empty s with
  | .choose answer => (answer ch).map fun (v, _, s) => (v, s)
  | _ => none

/-- spec 014 FR14 (High Resolution Time §2.1): each reading of the clock is a choice. Two can differ, and the clock has moved with the second one; two can be the same, where it stands still; and none goes back. Milliseconds are
counted exactly, with what is behind the point. -/
theorem time_passes_between_two_readings :
    let twice (a b : Nat) : Option (Value M × Value M × Nat) := (readClock (.now a) { clock := ms 5 }).bind fun (first, s) => (readClock (.now b) s).map fun (second, s) => (first, second, s.clock)
    twice (ms 7) (ms 7 + 250000) = some (.math 7, .math (.ofRat (mkRat 29 4)), ms 7 + 250000) ∧ twice (ms 5) (ms 5) = some (.math 5, .math 5, ms 5) ∧
      twice (ms 7) (ms 6) = none ∧ (readClock (.now (ms 4)) { clock := ms 5 }).isNone = true ∧ (readClock (.random 0) { clock := ms 5 }).isNone = true := by decide +kernel

/-- spec 014 FR14, spec 020 FR6: a run whose readings all let the clock stand still moves it from one timer's time to the next. One that reads a later time makes a timer due that was not. -/
theorem a_reading_can_make_a_timer_due :
    let after (ch : Choice) : Option (List Choice) := (readClock ch { parallel := [timer 0 10] }).map fun (_, s) => offered s
    Need.still { parallel := [timer 0 10] } .clock = some (.now 0) ∧ after (.now 0) = some [.now (ms 10)] ∧ after (.now (ms 10)) = some [.timerFires 0] := by decide +kernel

/-- A timer of `setTimeout`, set by the running code. -/
def aTimerIsSet : Op M (State M) := startATimer (M.strLit u%"setTimeout/setInterval") 0 .undefined

/-- spec 020 FR6: the text has an orderingIdentifier for each algorithm that runs steps after a timeout (HTML §8.7), and one that no text has stops the run. Each timer gets a number of its own, and the key by which the text knows it
isn't the host's. -/
theorem timers_have_numbers_of_their_own :
    ([u%"setTimeout/setInterval", u%"AbortSignal-timeout", u%"JavaScript", u%"another"].map fun ordering => (stopOf (startATimer (M.strLit ordering) 0 .undefined) M.empty ({} : State M)).isNone) = [true, true, true, false] ∧
      (match aTimerIsSet 0 M.empty { made := 3, parallel := [timer 1 10] } with
        | .value _ _ s => (s.parallel.map (·.id), s.made)
        | _ => ([], 0)) = ([1, 3], 4) := by decide +kernel

/-- spec 020 FR6, spec 014 FR12: the three waits of a timer (HTML §8.7, run steps after a timeout, steps 4.1 to 4.3) are over in the steps that run when it has fired, and nothing waits anywhere else: a run that asks for one there
stops. -/
theorem waits_are_over_when_a_timer_has_fired :
    let over (turn : Turn) := [n%"WaitUntilItHasBeenActiveFor", n%"WaitForTheEarlierOnes", n%"WaitAWhile"].map fun op => (stopOf (waited op) M.empty ({ turn } : State M)).isNone
    (over (.steps n%"timer task source"), over .nothing, over (.task n%"timer task source")) = ([true, true, true], [false, false, false], [false, false, false]) := by decide +kernel

/-! ## Requests -/

def save : Parallel M := parallel 0 (.request u%"GET" u%"https://a.example/save") n%"networking task source" (cause := 1)

def ok : ResponseSpec := .response { status := 200, statusText := "OK".toUTF8 }

/-- spec 020 FR9: a request may be answered with each response of its route, and with nothing else. -/
theorem response_answers_open_request :
    offered { parallel := [save], server := [⟨u%"GET", u%"https://a.example/save", [ok, .networkError]⟩,
        ⟨u%"GET", u%"https://a.example/other", [ok]⟩] } = [.response 0 ok, .response 0 .networkError] := by decide +kernel

/-- spec 020 FR9: a request that the server model has no route for stays open. -/
theorem no_route_no_response :
    offered { parallel := [save], server := [⟨u%"POST", u%"https://a.example/save", [ok]⟩] } = [] := by decide +kernel

/-- The bytes that a value of the algorithms holds. -/
def bytesIn (v : Value M) : List Nat := (bytesOf v).getD [999]

/-- spec 020 FR9: a response is handed over in byte sequences: its status message, the names and values of its headers, and a body
of any bytes. -/
theorem response_is_bytes :
    let r : Response := {
      status := 404, statusText := "Not Found".toUTF8, headers := [("X".toUTF8, ⟨#[0xE9]⟩)], body := ⟨#[0, 255, 0xC3]⟩ }
    (match answer (M := M) (.response r) M.empty with
      | (.record r, σ) =>
        let headers := match M.field σ r n%"headers" with
          | .list l => (M.elems σ l).map fun
            | .list pair => (M.elems σ pair).map bytesIn
            | _ => []
          | _ => []
        (bytesIn (M.field σ r n%"status message"), headers, bytesIn (M.field σ r n%"body"))
      | _ => ([], [], [])) =
      ([0x4E, 0x6F, 0x74, 0x20, 0x46, 0x6F, 0x75, 0x6E, 0x64], [[[0x58], [0xE9]]], [0, 255, 0xC3]) := by decide +kernel

/-- spec 020 FR9: the host reads out of a byte sequence the bytes that it was made of, whichever they are. -/
theorem bytes_are_kept (bs : ByteArray) : bytesOf (bytes bs : Value M) = some (bs.data.toList.map (·.toNat)) := by
  have small : ∀ u ∈ bs.data.toList.map (·.toNat), u < 256 := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun b _ => b.toNat_lt
  have units := M.laws.strUnits_of _ fun u h => Nat.lt_trans (small u h) (by decide : 256 < 65536)
  have all : (bs.data.toList.map (·.toNat)).all (Nat.blt · 256) = true := List.all_eq_true.2 fun u h => by simpa using small u h
  simp only [bytesOf, bytes, units, all]

/-- spec 020 FR2: a byte sequence is compared by its bytes (Infra §4.5), and it is not the String with the same units. What it is made
of is a List of bytes and of byte sequences, and any other value in it stops a run. -/
theorem byte_sequences_are_values :
    Machine.isSame (bytes "GET".toUTF8 : Value M) (bytes "GET".toUTF8) = true ∧ Machine.isSame (bytes "GET".toUTF8 : Value M) (bytes "PUT".toUTF8) = false ∧
    Machine.isSame (bytes "GET".toUTF8 : Value M) (.str (M.strLit u%"GET")) = false ∧ bytesOf (.str (M.strLit u%"GET") : Value M) = none ∧
    bytesOf (.text (M.strOfUnits [0x100]) : Value M) = none ∧
    bytesOfParts ([bytes "a=".toUTF8, .math (.int 0x62)] : List (Value M)) = some [0x61, 0x3D, 0x62] ∧
    bytesOfParts ([.math (.int 256)] : List (Value M)) = none ∧ bytesOfParts ([.str (M.strLit u%"a")] : List (Value M)) = none := by
  decide +kernel

/-! ## User events -/

/-- spec 020 FR7: an event happens as often as the scenario allows, and then no more. -/
theorem events_run_out :
    let s : State M := { events := [(.click "#go", 1)] }
    offered s = [.userEvent (.click "#go")] ∧ offered (happen M.empty s (.userEvent (.click "#go"))).2.2 = [] := by
  decide +kernel

/-- spec 020 FR7: the user does one thing after the other: while the button is down, no other event begins, but the page goes on. -/
theorem user_does_one_thing_at_a_time :
    offered {
      events := [(.click "#go", 2)]
      tasks := [task n%"timer task source"]
      parallel := [parallel 4 .user n%"user interaction task source"] } = [.nextTask 3, .goesOn 4] := by decide +kernel

/-- A page where nothing is left to happen is idle: no choice is allowed. -/
theorem idle_page : offered {} = [] := by decide +kernel

/-! ## Causes -/

/-- A ledger where the code of a click runs, which is cause 1. Cause 0 is the load. -/
def ledger : Ledger := Ledger.start.begin (.userEvent (.click "#go")) []

/-- The same, and then a timer of nobody runs, which is cause 2. -/
def later : Ledger := ledger.begin (.timer 0) []

/-- Which of the first causes are ancestors of the running one. -/
def because (s : State M) (n : Nat := 3) : List CauseId :=
  (List.range n).filter fun c => s.ledger.causes.isCausedBy s.ledger.current c

/-- spec 014 FR4: what a timer runs, runs because of the code that set it. -/
theorem cause_of_timer :
    let s : State M := { ledger := later, parallel := [timer 0 10 0 1], clock := ms 10 }
    because (happen M.empty s (.timerFires 0)).2.2 = [1] := by decide +kernel

/-- spec 014 FR4: what a response runs, runs because of the code that made the request. -/
theorem cause_of_response :
    because (happen M.empty { ledger := later, parallel := [save] } (.response 0 .networkError)).2.2 = [1] := by decide +kernel

/-- spec 014 FR4: what a user event runs has no earlier cause. -/
theorem cause_of_event :
    because (happen M.empty { ledger := later, events := [(.click "#go", 1)] } (.userEvent (.click "#go"))).2.2 = [] := by
  decide +kernel

/-- spec 014 FR4: when the user goes on with a click, it is the same click. -/
theorem cause_of_the_rest_of_an_event :
    because (happen M.empty { ledger := later, parallel := [parallel 0 .user n%"user interaction task source" (cause := 1)] }
      (.goesOn 0)).2.2 = [1] := by decide +kernel

/-- spec 014 FR4: a task runs because of the code that queued it, whatever ran in between. -/
theorem cause_of_task :
    (match takeTheFirstRunnableTask n%"timer task source" 0 M.empty
        { ledger := later, tasks := [task n%"timer task source" 1], turn := .task n%"timer task source" } with
      | .value _ _ s => because s
      | _ => [999]) = [1] := by decide +kernel

/-- What a chain of operations does, one after the other. The last value and state; `none` when one stops. -/
def after (op : Op M (State M)) : Option (Value M × M.Store × State M) → Option (Value M × M.Store × State M)
  | some (_, σ, s) => match op 0 σ s with
    | .value v σ s => some (v, σ, s)
    | _ => none
  | none => none

/-- The same state, with other code running. -/
def running (l : Ledger → Ledger) : Option (Value M × M.Store × State M) → Option (Value M × M.Store × State M)
  | some (v, σ, s) => some (v, σ, { s with ledger := l s.ledger })
  | none => none

/-- A Record in a new store, in the state where the code of the click runs. -/
def registered : Value M × Option (Value M × M.Store × State M) :=
  let (r, σ) := M.alloc M.empty n%"callback" []
  (.record r, some (.undefined, σ, { ledger }))

/-- What the running code is because of, after some operations. -/
def becauseOf (r : Option (Value M × M.Store × State M)) : List CauseId :=
  match r with
  | some (_, _, s) => because s
  | none => [999]

/-- spec 014 FR4, FR6: a callback runs because of the code that calls it and of the code that registered it, and the code after it
runs because of its own cause again. The click registers it, the timer calls it. -/
theorem cause_of_listener :
    let (callback, start) := registered
    let called := after (enterTheCause callback) (running (fun _ => later) (after (keepTheCause callback) start))
    becauseOf called = [1, 2] ∧ becauseOf (after leaveTheCause called) = [2] := by decide +kernel

/-- A callback that keeps no cause was not registered through `KeepTheCause`: an error in the transcription, which stops the run. -/
theorem unkept_callback_stops : (after (enterTheCause registered.1) registered.2).isNone = true := by decide +kernel

/-- spec 014 FR4, FR6: a promise job runs because of the code that settled the promise and of the code that registered the
reaction, whatever runs when the queue is emptied, and the code after the checkpoint runs because of its own cause again. The
click registers the reaction, the timer settles the promise, and the load empties the queue. -/
theorem cause_of_promise_job :
    let (callback, start) := registered
    let settled := after (enqueueAMicrotask .undefined) (running (fun _ => later) (after (keepTheCause callback) start))
    let job := after dequeueAMicrotask (running (·.enter 0) settled)
    let called := after (enterTheCause callback) job
    becauseOf job = [2] ∧ becauseOf called = [1, 2] ∧
      becauseOf (after hasAMicrotask (after leaveTheCause called)) = [0] := by decide +kernel

/-- spec 014 FR4, FR6: the event for rejected promises is because of the code that rejected each of them. -/
theorem cause_of_rejections :
    let (promise, start) := registered
    let list := match after (keepTheCause promise) start with
      | some (_, σ, s) => match newList [promise] σ with
        | (.list l, σ) => some (l, some (.undefined, σ, { s with ledger := later }))
        | _ => none
      | none => none
    (match list with
      | some (l, r) => (becauseOf (after (enterTheCauses l) r), becauseOf (after leaveTheCause (after (enterTheCauses l) r)))
      | none => ([999], [999])) = ([1], [2]) := by decide +kernel

/-! ## Effects -/

/-- spec 020 FR8: a request is in the effects log when it leaves the page, with its cause and its step. -/
theorem request_logs_effect :
    (match logARequest (M.strLit u%"") (M.strLit u%"fetch") (bytes "GET".toUTF8) (M.strLit u%"https://a.example/save") 7 M.empty { ledger } with
      | .value _ _ s => s.ledger.effects.map fun e => (e.effect, e.cause, e.step)
      | _ => []) = [(.request (.fetch "" "fetch") "GET" "https://a.example/save", 1, 7)] := by decide +kernel

/-- A *TypeError* object with the message "bad", in a new store. Its class is a property of its prototype, which is given. -/
def typeError (name : Property M.toSorts) : Value M × M.Store :=
  let (proto, σ) := M.alloc M.empty n%"ordinary object" [(n%"Prototype", .null)]
  let σ := M.setProp σ proto (.str (M.strLit u%"name")) name
  let (error, σ) := M.alloc σ n%"ordinary object" [(n%"Prototype", .obj proto), (n%"ErrorData", .undefined)]
  (.obj error, M.setProp σ error (.str (M.strLit u%"message")) (.data (.str (M.strLit u%"bad")) true false true))

/-- A *DOMException*: its name and its message are in slots, and getters of its prototype give them. -/
def networkError : Value M × M.Store :=
  let getter : Property M.toSorts := .accessor .undefined .undefined true true
  let (proto, σ) := M.alloc M.empty n%"ordinary object" [(n%"Prototype", .null)]
  let σ := M.setProp (M.setProp σ proto (.str (M.strLit u%"name")) getter) proto (.str (M.strLit u%"message")) getter
  let (error, σ) := M.alloc σ n%"ordinary object" [(n%"Prototype", .obj proto), (n%"ErrorData", .undefined),
    (n%"name", .str (M.strLit u%"NetworkError")), (n%"message", .str (M.strLit u%"no answer"))]
  (.obj error, σ)

/-- What the log has of an error, with its cause. -/
def loggedErrors (kind : Name) (thrown : Value M × M.Store) (string : Utf16) : List (ErrorKind × String × String × CauseId) :=
  match logAnError kind thrown.1 (M.strLit string) 7 thrown.2 { ledger } with
  | .value _ _ s => s.ledger.errors.map fun e => (e.kind, e.name, e.message, e.cause)
  | _ => []

/-- spec 014 FR8: an error that nothing caught is reported with its class and its message, and a thrown value that is no object as
its String. -/
theorem reports_say_what_was_thrown :
    let named (s : Utf16) : Property M.toSorts := .data (.str (M.strLit s)) true false true
    loggedErrors n%"exception" (typeError (named u%"TypeError")) u%"" = [(.exception, "TypeError", "bad", 1)] ∧
      loggedErrors n%"exception" (typeError (.accessor .undefined .undefined false true)) u%"" =
        [(.exception, "(not known: no String in a data property)", "bad", 1)] ∧
      loggedErrors n%"rejection" (.str (M.strLit u%"no"), M.empty) u%"no" = [(.rejection, "", "no", 1)] ∧
      loggedErrors n%"other" (.null, M.empty) u%"null" = [] := by decide +kernel

/-- spec 014 FR8: a *DOMException* is reported by the name and the message in its slots, though its properties are getters, which a
report does not run. -/
theorem a_dom_exception_is_reported_by_its_slots :
    loggedErrors n%"rejection" networkError u%"" = [(.rejection, "NetworkError", "no answer", 1)] := by decide +kernel

/-! ## Garbage -/

/-- spec 013 FR5: the page refers to the work that waits and to its document, so nothing that it still uses is garbage. -/
theorem page_refers_to_its_work :
    let object (r : Ref) : Work M := ⟨.obj r, 0⟩
    (({ tasks := [⟨object 1, n%"timer task source", 0⟩], microtasks := [object 2], documents := [4]
        parallel := [{ object 3 with id := 0, since := 0, source := n%"timer task source", waiting := .time }] } :
      State M).values.flatMap (·.refs)) = [1, 2, 3, 4] := by decide +kernel

/-- spec 013 FR5: a page is asked for its garbage when it asks a WeakRef for its target. Between two tasks it is asked only once it
has registered something, since a collection can be seen there only through the callbacks of FinalizationRegistries. -/
theorem garbage_between_tasks :
    let isAsked (requested : Bool) (s : State M) := match hostReferences (.bool requested) 0 M.empty s with
      | .value (.enum _) _ _ => false
      | .value _ _ _ => true
      | _ => false
    let page : State M := {}
    let registered := match registersForCleanup 0 M.empty page with
      | .value _ _ s => s
      | _ => page
    (isAsked false page, isAsked true page, isAsked false registered, isAsked true registered) = (true, false, true, true) := by
  decide +kernel

/-- spec 013 FR5: between two tasks the page goes through the steps of a collection that is asked for, and nothing of it changes before
those steps run. -/
theorem garbage_is_asked_for_between_tasks (σ : M.Store) (s : State M) :
    own (M := M) n%"CollectGarbageBetweenTasks" [] = some collectGarbageBetweenTasks ∧
      collectGarbageBetweenTasks 0 σ s = .call n%"#collectGarbage" [.bool true] σ s := ⟨rfl, rfl⟩

/-! ## The page -/

/-- The Records of a page's nodes as text: what a transcription reads of them. `fuel` bounds the depth. -/
def shown (σ : M.Store) : (fuel : Nat) → Value M → String
  | 0, _ => "…"
  | fuel + 1, .record r =>
    let field (name : Name) : String := match M.field σ r name with
      | .str s => text s
      | _ => ""
    let items (name : Name) : List (Value M) := match M.field σ r name with
      | .list l => M.elems σ l
      | _ => []
    match M.field σ r n%"text", M.field σ r n%"doctype" with
    | .str _, _ => field n%"text"
    | _, .str _ =>
      let flag := match M.field σ r n%"force-quirks flag" with | .bool true => " quirks" | .bool false => "" | _ => " ?"
      s!"<!{field n%"doctype"} {field n%"public ID"} {field n%"system ID"}{flag}>"
    | _, _ =>
      let attributes := (items n%"attributes").map fun
        | .record a => match M.field σ a n%"name", M.field σ a n%"value" with
          | .str name, .str value => s!" {text name}={text value}"
          | _, _ => "?"
        | _ => "?"
      s!"<{field n%"name"}{String.join attributes}>{String.join ((items n%"children").map (shown σ fuel))}"
  | _, _ => "?"

/-- spec 020 FR4: the algorithms get the page's URL and its tree with everything that it says, the doctype included, in its order. -/
theorem page_is_given_as_its_tree :
    let nodes : List PageNode := [.doctype u%"html" u%"p" u%"s", .doctype u%"" u%"" u%"" true,
      .element u%"html" [(u%"lang", u%"en"), (u%"id", u%"a")] [.element u%"body" [] [.text u%"b", .element u%"p" [] []]]]
    (match thePageToOpen 0 M.empty { page := { url := u%"https://a.test/", nodes } } with
      | .value (.record r) σ _ => match M.field σ r n%"URL", M.field σ r n%"children" with
        | .str url, .list l => text url :: (M.elems σ l).map (shown σ 9)
        | _, _ => []
      | _ => []) = ["https://a.test/", "<!html p s>", "<!   quirks>", "<html lang=en id=a><body>b<p>"] := by decide +kernel

/-! ## The profiles of images -/

/-- spec 023 FR15 (CSS Color 4 §3.1): a profile is valid when its bytes can be read and it says how to go from the numbers of its device to the space between profiles. One that is cut short, one without its curves and no bytes at all
aren't, and what is no byte sequence stops the run. -/
def valid_profiles : Bool :=
  let answer (v : Value M) : Option Bool := match isAProfileValid v 0 M.empty {} with | .value (.bool b) _ _ => some b | _ => none
  let bytes (data : ByteArray) : Value M := .text (M.strOfUnits (data.data.toList.map (·.toNat)))
  let whole := Raster.IccTest.made {} Raster.IccTest.display
  let gray := Raster.IccTest.made { space := "GRAY" } (Raster.IccTest.common ++ [("kTRC", Raster.IccTest.gamma 2)])
  let withoutCurves := Raster.IccTest.made {} (Raster.IccTest.common ++ Raster.IccTest.columns)
  [whole, gray].all (fun data => answer (bytes data) == some true) &&
    [withoutCurves, whole.extract 0 (whole.size - 1), Raster.IccTest.changed whole 36 "acsq".toUTF8, .empty].all (fun data => answer (bytes data) == some false) &&
    answer (.text (M.strOfUnits [256])) == none

#guard valid_profiles

/-! ## Text -/

/-- Infra §4.7: a surrogate pair is one character, and a lone surrogate is U+FFFD. -/
theorem characters_of_surrogates :
    characters [0x61, 0xD83D, 0xDE00, 0xD83D, 0x62, 0xDE00] = ['a', '😀', '\uFFFD', 'b', '\uFFFD'] := by decide +kernel

end Web.OpsTest
