import Host.Cluster
import Host.Waiting
import NodeHost.System

/-!
# The machine and C++ together

An environment of the machine (`Host.Environment`) whose state is the memory of C++ and what the system keeps of the process.

JavaScript calls C++ with the algorithm `cpp::call` of the notation. A part of C++ begins with the memory and the store that there are, and runs until it gives a value or asks for something. What it asks
the machine does in steps of its own, and then the part begins anew, with one more answer (`cpp::go`). Between a question and its answer other threads can run. So the last answer comes with the state of
the moment at which the part goes on, and the answers before it with those that they had. That way each time gives the same up to the last answer, and goes on with what is there now.

A thread of the process is an agent of a cluster (`Host.Cluster`). What a part does between two questions is one step for all others.
-/

namespace NodeHost

open Ecma Ecma.Machine Host
open Node.Cpp (M Ptr Byte Stop State Answer load store alloc)

/-- A part of C++ that runs. -/
structure Part where
  /-- How it's called, and with what. -/
  kind : Name
  args : List Val
  /-- The state at its beginning, once it has begun. -/
  start : Option State := none
  replies : List Reply := []
  /-- What it asks, as the how-manieth call, and the answer to that when it's there. -/
  question : Option (Nat × Call) := none
  answer : Option Val := none
  /-- The execution contexts that it has entered when it asks, the first one first. -/
  entered : List Ref := []
  result : Option Val := none

/-- What belongs to one thread. -/
structure Own where
  errno : Ptr := .null
  errors : List Openssl.Fault := []
  isolates : List Ptr := []
  /-- The parts of C++ that it is in, the innermost first. -/
  parts : List Part := []
deriving Inhabited

/-- What all threads have. -/
structure Kept where
  /-- The memory of C++. -/
  objects : Node.Cpp.Store
  /-- What is around it. The fields that are of one thread, and the machine's store, are put in when a part goes on. -/
  inner : Inner
  /-- What each thread has for itself, by their numbers. -/
  own : List Own := []
  ledger : Ledger := .start
  /-- How often the run has asked for something of the outside. -/
  asked : Nat := 0
  /-- What `Atomics.wait` needs. -/
  waiting : Waiting := {}

/-- The state of the environment: which thread runs, and the rest. -/
structure HostState where
  running : Nat := 0
  kept : Kept

/-- An operation for the thread `k`, on what is kept. Which thread runs is not for it to change. -/
abbrev Act := (k : Nat) → Op Js Kept

/-- What an operation answers, with the number of the thread that runs around it. -/
def around (k : Nat) : HostAnswer Js Kept Choice → HostAnswer Js HostState Choice
  | .value v σ s => .value v σ ⟨k, s⟩
  | .call alg args σ s => .call alg args σ ⟨k, s⟩
  | .choose answer => .choose fun ch => (answer ch).map fun (v, σ, s) => (v, σ, ⟨k, s⟩)
  | .stop why => .stop why

def Act.op (a : Act) : Op Js HostState := fun step σ s => around s.running (a s.running step σ s.kept)

/-- An operation that the environment does in one step, and what it needs if it asks for a choice. -/
structure Atom where
  act : Act
  need : Js.Store → Kept → Need := fun _ _ => .others

/-- The operation with a name. -/
def named (alg : AlgId) : List (Name × Atom) → Option Atom
  | [] => none
  | (n, a) :: as => match Nat.beq alg n with
    | true => some a
    | false => named alg as

/-! ## What a thread has for itself -/

def Kept.ownOf (s : Kept) (k : Nat) : Own := s.own.getD k {}

def Kept.withOwn (s : Kept) (k : Nat) (o : Own) : Kept :=
  { s with own := (s.own ++ List.replicate (k + 1 - s.own.length) default).set k o }

/-- The state that a function of C++ has when the thread `k` runs it now. -/
def Kept.stateOf (s : Kept) (k : Nat) (σ : Js.Store) (agent : Ref) (contexts : List Ref) : State :=
  let o := s.ownOf k
  ⟨s.objects, { inner := { s.inner with store := σ, agent, contexts, thread := k, errno := o.errno, errors := o.errors, isolates := o.isolates } }⟩

/-- What is kept after a function of C++ has run. Its effects get the number of the step. -/
def Kept.after (s : Kept) (k step : Nat) (σ : State) : Kept :=
  let w := σ.world.inner
  let s := s.withOwn k { s.ownOf k with errno := w.errno, errors := w.errors, isolates := w.isolates }
  { s with objects := σ.store, inner := { w with store := Js.empty, kernel := { w.kernel with effects := [] } }, ledger := w.kernel.effects.foldr (fun e l => l.log step e) s.ledger }

/-- The name with these words. `Name.ofString` gives the same, but goes through the text by an iterator of Lean's library, which has an opaque definition under it: nothing under a theorem may (spec 005 FR2). -/
def nameOf (words : String) : Name := words.toList.foldl (fun n c => n * 256 + c.toNat % 256) 0

#guard nameOf "std::filesystem::__symlink_status" == n%"std::filesystem::__symlink_status"
#guard nameOf "" == Name.ofString "" && nameOf "é€" == Name.ofString "é€"

/-- Why a run stops when C++ can't go on. -/
def stopOf : Node.Cpp.Stop → Ecma.Stop
  | .check place => .unsupported (nameOf ("abort: " ++ place))
  | .undefined what => .unsupported (nameOf ("undefined in C++: " ++ what))
  | .missing what => .unsupported (nameOf what)
  | .unsupported what => .unsupported (nameOf what)
  | .broken what => .unsupported (nameOf ("a mistake of ours: " ++ what))
  | .limit what => .unsupported (nameOf ("no room here for " ++ what))
  | .asks => .unsupported n%"a question without an answer"
  | .forever => .unsupported n%"a function of C++ that never ends"

/-- The references in a List of Records. -/
def refsIn (σ : Js.Store) : Val → List Ref
  | .list r => (Js.elems σ r).filterMap fun | .record c => some c | _ => none
  | _ => []

/-- The innermost part of a thread. -/
def changePart (s : Kept) (k : Nat) (f : Part → Part) : Kept :=
  let o := s.ownOf k
  s.withOwn k { o with parts := o.parts.modify 0 f }

def partOf (s : Kept) (k : Nat) : Option Part := (s.ownOf k).parts.head?

/-! ## Parts of C++ -/

/-- Takes the time from a choice: no time is before one that the process knows. -/
def atTime (use : Kept → Val × Kept) : Act := fun _ _ σ s =>
  .choose (choose (fun | .now ns => Nat.ble s.inner.kernel.now ns | _ => false) fun ch =>
    let now := match ch with | .now ns => ns | _ => 0
    let (v, s) := use { s with inner := { s.inner with kernel := { s.inner.kernel with now } } }
    (v, σ, s))

/-- `cpp::begin ( _kind_, _arguments_ )`: a new part. -/
def begin_ (kind arguments : Val) : Act := fun k step σ s => match kind, arguments with
  | .enum kind, .list r =>
    let part : Part := { kind, args := Js.elems σ r }
    atTime (fun s => let o := s.ownOf k; (unused, s.withOwn k { o with parts := part :: o.parts })) k step σ s
  | _, _ => .stop (.stuck n%"cpp::begin" 0 n%"argument types")

/-- A part that goes on now, with its answer among the others when one has come, and the state from which it begins anew. While its question was answered, the contexts that it had entered were those of the
machine; they have been left since, and the part is in them again. -/
def Part.prepared (part : Part) (now : State) : Part × State :=
  let part := match part.start, part.question, part.answer with
    | some _, some (number, _), some value =>
      let inner := { now.world.inner with contexts := part.entered.reverse ++ now.world.inner.contexts }
      { part with replies := part.replies ++ [(⟨number, value, now.store, inner⟩ : Reply)], question := none, answer := none }
    | none, _, _ => { part with start := some now }
    | _, _, _ => part
  let start := part.start.getD now
  (part, { start with world := { start.world with replies := part.replies } })

/-- `cpp::go ( _contexts_, _agent_ )`: the part begins, or begins anew with one more answer. Whether it is done then. -/
def go (call : Name → List Val → M Val) (contexts agent : Val) : Act := fun k step σ s =>
  match partOf s k, agent with
  | some part, .record a =>
    let (part, start) := part.prepared (s.stateOf k σ a (refsIn σ contexts))
    match call part.kind part.args start with
    | .ok v σ' =>
      if σ'.world.inner.contexts.length != (refsIn σ contexts).length then .stop (.unsupported n%"a part of C++ that doesn't leave the context that it has entered")
      else .value (.bool true) σ'.world.inner.store (changePart (s.after k step σ') k fun _ => { part with result := some v })
    | .error .asks σ' =>
      let all := σ'.world.inner.contexts
      let entered := (all.take (all.length - (refsIn σ contexts).length)).reverse
      match σ'.world.question with
      | some q => .value (.bool false) σ'.world.inner.store (changePart (s.after k step σ') k fun _ => { part with question := some (σ'.world.calls, q), entered })
      | none => .stop (stopOf .asks)
    | .error why _ => .stop (stopOf why)
  | _, _ => .stop (.stuck n%"cpp::go" 0 n%"no part")

/-- `cpp::entered ( )`: the contexts that the part has entered, for the steps that follow. -/
def entered : Act := fun k _ σ s => match partOf s k with
  | some part =>
    let (r, σ) := Js.alloc σ n%"List" []
    .value (.list r) (Js.setElems σ r (part.entered.map .record)) s
  | none => .stop (.stuck n%"cpp::entered" 0 n%"no part")

/-- `cpp::ask ( )`: the steps that the part asks for. -/
def askNow : Act := fun k _ σ s => match (partOf s k).bind (·.question) with
  | some (_, q) => .call q.alg q.args σ s
  | none => .stop (.stuck n%"cpp::ask" 0 n%"no question")

/-- `cpp::reply ( _value_ )` -/
def reply (value : Val) : Act := fun k step σ s => atTime (fun s => (unused, changePart s k fun p => { p with answer := some value })) k step σ s

/-- `cpp::result ( )`: what the part gave. It is over. -/
def result : Act := fun k _ σ s => match partOf s k with
  | some { result := some v, .. } =>
    let o := s.ownOf k
    .value v σ (s.withOwn k { o with parts := o.parts.tail })
  | _ => .stop (.stuck n%"cpp::result" 0 n%"no result")

/-! ## What the system does when it can't be done at once -/

/-- `cpp::system`'s host operation: tries something of the system by its name. -/
def system (tries : Name → List Val → M Try) (what arguments agent : Val) : Act := fun k step σ s =>
  match what, arguments, agent with
  | .enum name, .list r, .record a =>
    let args := Js.elems σ r
    let state := s.stateOf k σ a []
    let after (v : Val) (σ : State) : Val × Js.Store × Kept := (v, σ.world.inner.store, s.after k step σ)
    match tries name args state with
    | .ok (.done v) σ' => let (v, σ, s) := after v σ'; .value v σ s
    | .ok (.waits none) _ => .choose fun _ => none
    | .ok (.waits (some t)) _ => .choose fun
      | .now ns => if max t s.inner.kernel.now ≤ ns then
          let w := state.world.inner
          match tries name args { state with world := { state.world with inner := { w with kernel := { w.kernel with now := ns } } } } with
          | .ok (.done v) σ' => some (after v σ')
          | _ => none
        else none
      | _ => none
    | .ok (.asks _ use) σ' => .choose fun
      | .io n r => if Nat.beq n s.asked then match use r σ' with
          | .ok v σ' => let (v, σ, s) := after v σ'; some (v, σ, { s with asked := s.asked + 1 })
          | .error .. => none
        else none
      | _ => none
    | .ok .random σ' => .choose fun
      | .random bits =>
        let w := σ'.world.inner
        some (after unused { σ' with world := { σ'.world with inner := { w with kernel := { w.kernel with random := w.kernel.random ++ [bits] } } } })
      | _ => none
    | .error why _ => .stop (stopOf why)
  | _, _, _ => .stop (.stuck n%"host::system" 0 n%"argument types")

def needOfSystem (tries : Name → List Val → M Try) (what arguments agent : Val) (σ : Js.Store) (s : Kept) : Need :=
  match what, arguments, agent with
  | .enum name, .list r, .record a => match tries name (Js.elems σ r) (s.stateOf 0 σ a []) with
    | .ok (.waits (some t)) _ => .time (max t s.inner.kernel.now)
    | .ok (.asks what _) _ => what s.asked
    | .ok .random _ => .random
    | _ => .others
  | _, _, _ => .others

/-! ## The rest -/

/-- `host::exit ( _code_ )`: the process ends. -/
def exit (code : Val) : Act := fun _ step σ s =>
  match code with
  | .math (.int n) => .value unused σ { s with ledger := s.ledger.log step (.processExit n), inner := { s.inner with kernel := { s.inner.kernel with exited := some n } } }
  | _ => .stop (.stuck n%"host::exit" 0 n%"argument types")

/-- `host::never ( )`: nothing goes on from here. -/
def never : Act := fun _ _ _ _ => .choose fun _ => none

/-- `host::atExit ( )`: the last function that is called at the end, and it's taken from the list. -/
def atExit : Act := fun _ _ σ s => match s.inner.kernel.atExit with
  | f :: rest => .value (ofPtr f) σ { s with inner := { s.inner with kernel := { s.inner.kernel with atExit := rest } } }
  | [] => .value empty σ s

/-- `host::endThread ( )`: who waits for the end of this thread goes on. -/
def endThread : Act := fun k _ σ s =>
  .value unused σ { s with inner := { s.inner with kernel := { s.inner.kernel with threads := s.inner.kernel.threads.modify (k - 1) fun t => { t with isOver := true } } } }

/-- The whole numbers in a text, in decimal digits with a space between two; nothing when it has something else in it. It goes by the bytes, for the same reason as `nameOf`. -/
def numbersIn (bytes : ByteArray) : Option (List Nat) := go none bytes.toList
where
  /-- `now` is the number whose digits are being read, when there was one. -/
  go (now : Option Nat) : List UInt8 → Option (List Nat)
    | [] => now.map ([·])
    | b :: rest =>
      if b == 32 then match now, go none rest with
        | some n, some all => some (n :: all)
        | _, _ => none
      else if 48 ≤ b && b ≤ 57 then go (some (now.getD 0 * 10 + (b.toNat - 48))) rest
      else none

#guard ["0", "12 0 345", "", " 1", "1 ", "1  2", "1a", "-1"].map (numbersIn ·.toUTF8) == [some [0], some [12, 0, 345], none, none, none, none, none, none]
#guard ["0", "12 0 345", "", " 1", "1 ", "1  2", "1a", "-1"].all fun text => numbersIn text.toUTF8 == (text.splitOn " ").mapM (·.toNat?)

/-- `host::measured ( _what_, _count_ )`: a List of _count_ whole numbers that only the outside knows (spec 021 FR8): how much memory a space of V8's
heap has. Every such List is an answer. -/
def measured (what count : Val) : Act := fun _ _ σ s =>
  match what, count with
  | .str _, .math (.int n) =>
    let is : Choice → Bool
      | .io k (.ok bytes) => Nat.beq k s.asked && ((numbersIn bytes).map (·.length)) == some n.toNat
      | _ => false
    .choose (choose is fun ch =>
      let numbers := match ch with
        | .io _ (.ok bytes) => (numbersIn bytes).getD []
        | _ => []
      let (r, σ) := Js.alloc σ n%"List" []
      (.list r, Js.setElems σ r (numbers.map fun (n : Nat) => .math (.int n)), { s with asked := s.asked + 1 }))
  | _, _ => .stop (.stuck n%"host::measured" 0 n%"argument types")

def needOfMeasure (what count : Val) (s : Kept) : Need :=
  match what, count with
  | .str t, .math (.int n) => .measure s.asked (.ofList ((Js.strUnits t).map Char.ofNat)) n.toNat
  | _, _ => .others

/-- The code units of a text, two bytes for each. -/
def pairs : List UInt8 → List Nat
  | a :: b :: rest => (a.toNat + 256 * b.toNat) :: pairs rest
  | _ => []

/-- `host::source ( _file_ )`: the text of a file of Node's own JavaScript, by its number. The runner gives its units, two bytes for each. -/
def source (_file : Val) : Act := fun _ _ σ s =>
  .choose fun
    | .io n (.ok bytes) => if Nat.beq n s.asked then some (strOf (pairs bytes.toList), σ, { s with asked := s.asked + 1 }) else none
    | _ => none

def needOfSource (file : Val) (s : Kept) : Need := match file with
  | .math (.int n) => .source s.asked n.toNat
  | _ => .others

/-- An operation on C++'s memory in an algorithm that runs in steps. -/
def onMemory (act : M Val) : Act := fun k step σ s => match act (s.stateOf k σ 0 []) with
  | .ok v σ' => .value v σ'.world.inner.store (s.after k step σ')
  | .error why _ => .stop (stopOf why)

/-! ## What ECMA-262 asks of every environment -/

/-- An operation on the `Waiting` that is kept. -/
def ofWaiting (f : Waiting.In Kept → Op Js Kept) : Act := fun k =>
  f { get := fun s => { s.waiting with now := s.inner.kernel.now }
      set := fun s w => { s with waiting := w, inner := { s.inner with kernel := { s.inner.kernel with now := w.now } } }
      running := fun _ => k }

/-- What an agent needs that waits for a time in milliseconds. -/
def needOfMilliseconds : Val → Need
  | .math t => match Waiting.nanoseconds t with
    | some ns => .time ns
    | none => .others
  | _ => .others

/-- How C++ is called, and what the system does when it has to wait. -/
structure Sides where
  call : Name → List Val → M Val
  tries : Name → List Val → M Try

/-- The operations by their names. -/
def atoms (S : Sides) : (args : List Val) → List (Name × Atom)
  | [] => [
    (n%"host::never", { act := never, need := fun _ _ => .nothing }),
    (n%"host::endThread", { act := endThread }),
    (n%"host::atExit", { act := atExit }),
    (n%"cpp::entered", { act := entered }),
    (n%"cpp::ask", { act := askNow }),
    (n%"cpp::result", { act := result }),
    (n%"#currentTime", { act := ofWaiting (Waiting.currentTime ·), need := fun _ s => .time s.inner.kernel.now }),
    (n%"#currentTimeInNanoseconds", { act := ofWaiting (Waiting.currentTimeInNanoseconds ·), need := fun _ s => .time s.inner.kernel.now }),
    (n%"#registersForCleanup", { act := fun _ => registersForCleanup }),
    (n%"#isInCriticalSection", { act := ofWaiting (Waiting.isInCriticalSection · none) }),
    (n%"#additionalTimeout", { act := fun _ => Waiting.additionalTimeout }),
    (n%"#random", { act := fun _ => Host.random, need := fun _ _ => .random })]
  | [a] => [
    (n%"cpp::reply", { act := reply a, need := fun _ s => .time s.inner.kernel.now }),
    (n%"host::exit", { act := exit a }),
    (n%"host::source", { act := source a, need := fun _ s => needOfSource a s }),
    (n%"#enterCriticalSection", { act := ofWaiting (Waiting.enterCriticalSection · a) }),
    (n%"#leaveCriticalSection", { act := ofWaiting (Waiting.leaveCriticalSection · a) }),
    (n%"#isInCriticalSection", { act := ofWaiting (Waiting.isInCriticalSection · (some a)) }),
    (n%"#suspendAgent", { act := ofWaiting (Waiting.suspendAgent · a), need := fun _ _ => needOfMilliseconds a }),
    (n%"#wakeAgent", { act := ofWaiting (Waiting.wakeAgent · a) }),
    (n%"#hostReferences", { act := fun _ => hostReferences (fun s => s.inner.handles.toList) a }),
    (n%"#garbageToTake", { act := fun _ => garbageToTake a, need := fun σ _ => .garbage (addressesIn σ a) })]
  | [a, b] => [
    (n%"cpp::begin", { act := begin_ a b, need := fun _ s => .time s.inner.kernel.now }),
    (n%"cpp::go", { act := go S.call a b }),
    (n%"#waiterList", { act := ofWaiting (Waiting.waiterList · a b) }),
    (n%"host::measured", { act := measured a b, need := fun _ s => needOfMeasure a b s })]
  | [a, b, c] => [
    (n%"host::system", { act := system S.tries a b c, need := needOfSystem S.tries a b c })]
  | _ => []

/-- The operation of the environment with a name and these arguments: one of those, or one on C++'s memory. -/
def atom? (S : Sides) (alg : AlgId) (args : List Val) : Option Atom := match named alg (atoms S args) with
  | some a => some a
  | none => (memory alg args).map fun act => { act := onMemory act }

/-- What a thread needs that calls an operation of the host, if it asks for a choice. -/
def need (S : Sides) (alg : AlgId) (args : List Val) (σ : Js.Store) (s : HostState) : Need :=
  match atom? S alg args with
  | some a => a.need σ s.kept
  | none => .others

/-- Node's environment on Linux. -/
def environment (S : Sides) : Environment Js where
  State := HostState
  hooks := {}
  own alg args := (atom? S alg args).map fun a => a.act.op
  ledger s := s.kept.ledger
  jobs _ := []
  final _ _ := ""

/-! ## The threads as agents of a cluster -/

theorem around_running {k : Nat} {a : HostAnswer Js Kept Choice} {s' : HostState} (h : Leads s' (around k a)) : s'.running = k := by
  cases a with
  | value => simp only [around, Leads] at h; rw [h]
  | call => simp only [around, Leads] at h; rw [h]
  | choose answer =>
    simp only [around, Leads] at h
    obtain ⟨ch, v, σ, h⟩ := h
    cases ha : answer ch with
    | none => rw [ha] at h; cases h
    | some r => rw [ha] at h; cases h; rfl
  | stop => exact h.elim

theorem running_op {S : Sides} {alg : AlgId} {args : List Val} {step : Nat} {σ : Js.Store} {s s' : HostState}
    (h : Leads s' ((environment S).op alg args step σ s)) : s'.running = s.running := by
  unfold Environment.op at h
  cases hf : (environment S).hooks.run alg args with
  | some f =>
    rw [hf] at h
    refine Hooks.run_induction (motive := fun f : Op Js HostState => ∀ step σ (s s' : HostState), Leads s' (f step σ s) → s'.running = s.running)
      (environment S).hooks ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf step σ s s' h
    all_goals intros
    all_goals rename_i h
    all_goals first
      | exact False.elim h
      | exact congrArg HostState.running (show _ = _ from h)
      | (simp only [environment] at h; split at h
         · exact congrArg HostState.running (show _ = _ from h)
         · exact False.elim h)
  | none =>
    rw [hf] at h
    cases ha : atom? S alg args with
    | none =>
      simp only [environment, ha, Option.map] at h
      unfold Op.ofImplementation at h
      split at h
      · exact congrArg HostState.running (show _ = _ from h)
      · exact congrArg HostState.running (show _ = _ from h)
      · exact False.elim h
      · exact False.elim h
    | some a =>
      simp only [environment, ha, Option.map] at h
      exact around_running h

/-- What the cluster of a run needs to know of this host. -/
def agents (S : Sides) : Agents (environment S).toOps where
  named? | .interleave k => some k
         | _ => none
  running s := s.running
  enter k s := { s with running := k }
  started s := s.kept.inner.kernel.threads.map fun t => (n%"cpp::thread", [ofPtr t.function, ofPtr t.data])
  running_enter _ _ := rfl
  enter_running _ := rfl
  running_op h := running_op h

end NodeHost
