import IsoC.Library.Control

/-!
# <threads.h> and <stdatomic.h>

C23 7.28 and what is a function in 7.17. A thread that waits has on its stack what it waits for, and can go on when that is there. What synchronizes with what is said to `Atomics` (C23 5.2.2.5p11). The numbers of mutexes, conditions, keys and threads stand in the
objects of the program, which hold an identifier (C23 7.28.1p4), so that one can copy these.
-/

namespace IsoC.Library

/-- The constants of the header (C23 7.28.1p5). -/
def thrdSuccess : Int := 0
def thrdBusy : Int := 1
def thrdError : Int := 2
def thrdNomem : Int := 3
def thrdTimedout : Int := 4

/-- The number of this thread. -/
def currentThread : Lib Nat := return (← get).current

/-! ## Time -/

/-- What time it is, for somebody who waits (C23 7.28.3.5p2/1). -/
def nowOf (data : Data) : Int := (data.clock data.asked).getD 0 + data.passed

/-- The time in a `struct timespec`, in nanoseconds. -/
def timeAt (pointer : Pointer) : Lib Int := do
  let .integer seconds ← loadMember pointer "timespec" "tv_sec" | unsupported "7.29.1" 5
  let .integer rest ← loadMember pointer "timespec" "tv_nsec" | unsupported "7.29.1" 5
  return seconds * 1000000000 + rest

/-- The time up to which something waits (C23 7.28.4.5p2). -/
def deadlineOf : Task → Option Int
  | .locking _ deadline | .awaiting _ _ deadline _ => deadline
  | .sleeping deadline _ => some deadline
  | _ => none

/-! ## Who can go on -/

/-- Whether a thread that waits can go on: a mutex is free, somebody has called for it, a thread has ended, or the time is over (C23 7.28). -/
def canGoOn (state : State OfLibrary) (number : Nat) (task : Task) : Bool :=
  let data := state.data
  let isFree (mutex : Nat) : Bool := (data.mutexes[mutex]?).any fun own => own.owner.isNone || (own.owner = some number && own.kind % 2 = 1)
  let isOver := (deadlineOf task).any (· ≤ nowOf data)
  match task with
  | .locking mutex _ => isFree mutex || isOver
  | .awaiting condition mutex _ isOdd => isFree mutex && (isOdd || isOver || !((data.conditions[condition]?).any (·.waiting.contains number)))
  | .joining thread _ => (data.past[thread]?).any (·.result.isSome)
  | .sleeping .. => isOver
  | .other flag => match data.onces[flag]? with
    | some (.running _) => false
    | _ => true
  | _ => true

/-- While threads take turns, time goes by. -/
def spend (state : State OfLibrary) : State OfLibrary := if state.threads.size = 1 then state else { state with data := { state.data with passed := state.data.passed + 10000 } }

/-- Nobody can go on but by the time: it is later now. -/
def skip (state : State OfLibrary) : Option (State OfLibrary) :=
  let times := state.threads.toList.filterMap fun thread => match thread.stack with
    | .library task :: _ => deadlineOf task
    | _ => none
  match times with
  | [] => none
  | first :: rest => some { state with data := { state.data with passed := state.data.passed + max 1 (rest.foldl min first - nowOf state.data) } }

/-! ## Mutexes -/

/-- The mutex that an object identifies (C23 7.28.1p4). -/
def mutexAt (mtx : Pointer) (clause : String) (paragraph : Nat) : Lib (Nat × Mutex) := do
  let .integer number ← loadMember mtx "__iso_mutex" "__iso_number" | unsupported clause paragraph
  match (← data).mutexes[number.toNat]? with
  | some own => if own.isThere then return (number.toNat, own) else critical clause paragraph
  | none => critical clause paragraph

/-- A mutex becomes something else. -/
def setMutex (number : Nat) (own : Mutex) : Lib Unit := modifyData fun data => { data with mutexes := data.mutexes.insert number own }

/-- A number that nothing else has. -/
def identify : Lib Nat := do
  let number := (← data).identified + 1
  modifyData fun data => { data with identified := number }
  return number

/-- C23 7.28.4.3, 7.28.4.3p2/1 to 7.28.4.3p2/5, 7.28.4.3p3, 7.28.4.3p4 -/
def mtx_init (mtx : Pointer) (type : Int) : Lib Int := do
  -- C23 7.28.4.3p2
  if type < 0 || 3 < type then critical "7.28.4.3" 2
  let number ← identify
  setMutex number { kind := type }
  storeMember mtx "__iso_mutex" "__iso_number" (.integer number)
  return thrdSuccess

/-- C23 7.28.4.2, 7.28.4.2p2/1, 7.28.4.2p2/2, 7.28.4.2p3 -/
def mtx_destroy (mtx : Pointer) : Lib Unit := do
  let (number, own) ← mutexAt mtx "7.28.4.2" 2
  let isWanted := (← get).threads.any fun thread => match thread.stack with
    | .library (.locking other _) :: _ | .library (.awaiting _ other _ _) :: _ => other = number
    | _ => false
  if isWanted then undefined "7.28.4.2" 2
  setMutex number { own with isThere := false }

/-- This thread has a mutex from now on (C23 7.28.4.5p2/3, 7.28.4.6p2/3). -/
def lock (number : Nat) : Lib Unit := do
  let some own := (← data).mutexes[number]? | unsupported "7.28.4.4" 2
  inMemory (Memory.take own.message)
  setMutex number { own with owner := some (← currentThread), depth := own.depth + 1 }

/-- Locks it at once where that is possible; `wait` is what happens where it isn't. -/
def lockOr (number : Nat) (own : Mutex) (isOnlyOnce : Bool) (wait : Lib (Outcome OfLibrary)) : Lib (Outcome OfLibrary) := do
  match own.owner with
  | none => lock number; return .returned (.integer thrdSuccess)
  | some owner =>
    if owner ≠ (← currentThread) then wait
    else if own.kind % 2 = 1 then
      setMutex number { own with depth := own.depth + 1 }
      return .returned (.integer thrdSuccess)
    -- C23 7.28.4.4p2/2
    else if isOnlyOnce then undefined "7.28.4.4" 2
    else wait

/-- C23 7.28.4.4, 7.28.4.4p2/1, 7.28.4.4p3 -/
def mtx_lock (mtx : Pointer) : Lib (Outcome OfLibrary) := do
  let (number, own) ← mutexAt mtx "7.28.4.4" 2
  lockOr number own true (return .waits (.locking number none))

/-- C23 7.28.4.5, 7.28.4.5p2/1 -/
def mtx_timedlock (mtx ts : Pointer) : Lib (Outcome OfLibrary) := do
  let (number, own) ← mutexAt mtx "7.28.4.5" 2
  -- C23 7.28.4.5p2/2
  if own.kind < 2 then undefined "7.28.4.5" 2
  let deadline ← timeAt ts
  lockOr number own false (return .waits (.locking number (some deadline)))

/-- C23 7.28.4.6. It can fail for no reason (C23 7.28.4.6p3, 7.28.4.6p2/1, 7.28.4.6p2/2). -/
def mtx_trylock (mtx : Pointer) : Lib (Outcome OfLibrary) := do
  let (number, own) ← mutexAt mtx "7.28.4.6" 2
  if own.owner.isNone then
    if (← ask "7.28.4.6" 3 2) = 1 then return .returned (.integer thrdBusy)
  lockOr number own false (return .returned (.integer thrdBusy))

/-- This thread doesn't have a mutex any more. What it has done happens before whatever the next one does that locks it (C23 7.28.4.7p2). -/
def unlock (number : Nat) (own : Mutex) : Lib Unit := do
  if 1 < own.depth then setMutex number { own with depth := own.depth - 1 }
  else
    let message ← inMemory Memory.give
    setMutex number { own with owner := none, depth := 0, message := own.message.join message }

/-- C23 7.28.4.7, 7.28.4.7p2/2, 7.28.4.7p3 -/
def mtx_unlock (mtx : Pointer) : Lib Int := do
  let (number, own) ← mutexAt mtx "7.28.4.7" 2
  if own.owner ≠ some (← currentThread) then undefined "7.28.4.7" 2
  unlock number own
  return thrdSuccess

/-! ## Conditions -/

/-- The condition variable that an object identifies (C23 7.28.1p4). -/
def conditionAt (cond : Pointer) (clause : String) (paragraph : Nat) : Lib (Nat × Condition) := do
  let .integer number ← loadMember cond "__iso_condition" "__iso_number" | unsupported clause paragraph
  match (← data).conditions[number.toNat]? with
  | some own => if own.isThere then return (number.toNat, own) else critical clause paragraph
  | none => critical clause paragraph

/-- A condition variable becomes something else. -/
def setCondition (number : Nat) (own : Condition) : Lib Unit := modifyData fun data => { data with conditions := data.conditions.insert number own }

/-- C23 7.28.3.3, 7.28.3.3p2/1, 7.28.3.3p2/2, 7.28.3.3p3 -/
def cnd_init (cond : Pointer) : Lib Int := do
  let number ← identify
  setCondition number {}
  storeMember cond "__iso_condition" "__iso_number" (.integer number)
  return thrdSuccess

/-- C23 7.28.3.2, 7.28.3.2p2/1, 7.28.3.2p2/2, 7.28.3.2p3 -/
def cnd_destroy (cond : Pointer) : Lib Unit := do
  let (number, own) ← conditionAt cond "7.28.3.2" 2
  if !own.waiting.isEmpty then undefined "7.28.3.2" 2
  setCondition number { own with isThere := false }

/-- C23 7.28.3.1, 7.28.3.1p2/1, 7.28.3.1p2/2, 7.28.3.1p3 -/
def cnd_broadcast (cond : Pointer) : Lib Int := do
  let (number, own) ← conditionAt cond "7.28.3.1" 2
  setCondition number { own with waiting := [] }
  return thrdSuccess

/-- C23 7.28.3.4. Which of the threads goes on, nobody knows (C23 7.28.3.4p2/1, 7.28.3.4p2/2, 7.28.3.4p3). -/
def cnd_signal (cond : Pointer) : Lib Int := do
  let (number, own) ← conditionAt cond "7.28.3.4" 2
  let chosen ← ask "7.28.3.4" 2 own.waiting.length
  setCondition number { own with waiting := own.waiting.eraseIdx chosen }
  return thrdSuccess

/-- A thread waits for a condition (C23 7.28.3.5p2/2, 7.28.3.5p2/3, 7.28.3.6p2/1 to 7.28.3.6p2/3). It can go on for no reason at all (C23 7.28.3.3p2/3). -/
def awaitOn (cond mtx : Pointer) (deadline : Option Int) (clause : String) : Lib (Outcome OfLibrary) := do
  let (condition, own) ← conditionAt cond clause 2
  let (mutex, held) ← mutexAt mtx clause 2
  let current ← currentThread
  if held.owner ≠ some current then undefined clause 2
  -- A recursive mutex that it has locked more than once stays its own (C23 7.28.4.7p2/1).
  unlock mutex held
  setCondition condition { own with waiting := own.waiting ++ [current] }
  return .waits (.awaiting condition mutex deadline ((← ask clause 2 2) = 1))

/-- C23 7.28.3.6, and with a time 7.28.3.5 -/
def cnd_wait (cond mtx : Pointer) : Lib (Outcome OfLibrary) := awaitOn cond mtx none "7.28.3.6"
def cnd_timedwait (cond mtx ts : Pointer) : Lib (Outcome OfLibrary) := do awaitOn cond mtx (some (← timeAt ts)) "7.28.3.5"

/-! ## Threads -/

/-- The type of a function that a thread begins with (C23 7.28.1p4/13). -/
def startType : Ty := .function .int (.cons (.pointer .void) .nil) false

/-- C23 7.28.5.1. What an object identifies a thread by is one more than its number (C23 7.28.5.1p2/2). -/
def thrd_create (thr : Pointer) (func arg : Value) : Lib (Outcome OfLibrary) := do
  let number := (← get).threads.size
  if (← profile).library.mostThreads ≤ ((← get).threads.filter (!·.stack.isEmpty)).size then return .returned (.integer thrdNomem)
  store thr (.integer .unsignedLong) (.integer (number + 1))
  modifyData fun data => { data with past := data.past.insert number {} }
  return .starts (.beginning func arg) (.integer thrdSuccess)

/-- C23 7.28.5.2, 7.28.5.2p2, 7.28.5.2p3 -/
def thrd_current : Lib Nat := return (← currentThread) + 1

/-- C23 7.28.5.4, 7.28.5.4p2, 7.28.5.4p3/1, 7.28.5.4p3/2 -/
def thrd_equal (thr0 thr1 : Nat) : Lib Int := do if thr0 = thr1 then notZero "7.28.5.4" 3 else return 0

/-- C23 7.28.5.8, 7.28.5.8p2, 7.28.5.8p3 -/
def thrd_yield : Lib Unit := return

/-- A thread is over, with all of its objects (C23 6.2.4p4/2, 7.28.5.5p4). When it was the last one, the program ends as by `exit` (C23 7.28.5.5p5/1, 7.28.5.5p5/2). -/
def endThread (result : Int) : Lib (Outcome OfLibrary) := do
  let current ← currentThread
  let thread ← onThread Machine.thread
  for frame in thread.stack do
    if let .program own := frame then
      for storage in own.objects.toList.filterMap id ++ own.more.map (·.1) ++ ((own.evaluation.map (·.temporaries)).getD []) do inMemory (Memory.release storage)
  for (_, storage) in thread.objects.toList do inMemory (Memory.release storage)
  let message ← inMemory Memory.give
  onThread (Machine.modifyThread fun thread => { thread with stack := [], objects := {} })
  modify fun state => { state with memory := { state.memory with over := current :: state.memory.over } }
  modifyData fun data => { data with past := data.past.insert current { (data.past[current]?).getD {} with result := some result, message } }
  if (← get).threads.all (·.stack.isEmpty) then exitWith 0 else return .jumped

/-- The next destructor of a thread that ends, or its end (C23 7.28.5.5p2 to 7.28.5.5p4). In which order they are called nobody knows (C23 7.28.6.1p4, 7.28.5.5p2/1, 7.28.5.5p2/2). -/
def goOnEnding (result : Int) (fuel rounds : Nat) (keys : List Nat) (count : Nat) : Lib (Outcome OfLibrary) := do
  let (current, none_) := (← currentThread, nullPointer (← profile))
  let isNull (value : Value) : Bool := value = none_ || value = .nullptr
  -- Whether a key is still one for this thread that was deleted after it had begun nobody knows (C23 7.28.6.2p3).
  for (key, dtor, threads) in (← data).deleted do
    if threads.contains current then
      let isLeft := (← ask "7.28.6.2" 3 2) = 0
      modifyData fun data => { data with deleted := (data.deleted.filter (·.1 ≠ key)) ++ [(key, dtor, threads.filter (· ≠ current))], left := if isLeft then (current, key, dtor) :: data.left else data.left }
  let data ← data
  let destructor (key : Nat) : Option Value := (((data.left.find? fun (thread, other, _) => thread = current && other = key).map (·.2.2)) <|> (data.keys[key]?).bind id).filter (!isNull ·)
  let wanted (key : Nat) : Bool := (destructor key).isSome && ((data.specific[(current, key)]?).any fun value => !isNull value)
  let some first := (keys.filter wanted).head? |
    match fuel, rounds with
    | fuel + 1, rounds + 1 => if (List.range count).any wanted then return ← goOnEnding result fuel rounds (List.range count) count else return ← endThread result
    | _, _ => return ← endThread result
  let own := keys.filter wanted
  let key := own.getD (← ask "7.28.5.5" 2 own.length) first
  let value := (data.specific[(current, key)]?).getD none_
  modifyData fun data => { data with specific := data.specific.insert (current, key) none_ }
  return .calls ((destructor key).getD none_) (.function .void (.cons (.pointer .void) .nil) false) [value] (.ending result rounds (own.filter (· ≠ key)) count)

/-- C23 7.28.5.5, 7.28.5.5p6 -/
def thrd_exit (res : Int) : Lib (Outcome OfLibrary) := do
  let count := (← data).keys.size
  -- One round, and so many more as TSS_DTOR_ITERATIONS says (C23 7.28.5.5p3).
  let rounds := (← profile).library.destructorRounds
  goOnEnding res (2 * rounds) rounds (List.range count) count

/-- The number of a thread by what identifies it. -/
def threadOf (thr : Nat) (clause : String) : Lib Nat := do
  if thr = 0 || (← get).threads.size < thr then critical clause 2
  -- C23 7.28.5.3p2/2, 7.28.5.6p2/4
  if ((← data).past[thr - 1]?).any (·.isGone) then undefined clause 2
  return thr - 1

/-- A thread can't be joined or detached any more. -/
def leaveAlone (number : Nat) : Lib Unit := modifyData fun data => { data with past := data.past.insert number { (data.past[number]?).getD {} with isGone := true } }

/-- C23 7.28.5.3, 7.28.5.3p2/1, 7.28.5.3p3 -/
def thrd_detach (thr : Nat) : Lib Int := do
  leaveAlone (← threadOf thr "7.28.5.3")
  return thrdSuccess

/-- C23 7.28.5.6. Nobody can wait for their own end (C23 7.28.5.6p2/1, 7.28.5.6p3). -/
def thrd_join (thr : Nat) (res : Pointer) : Lib (Outcome OfLibrary) := do
  let number ← threadOf thr "7.28.5.6"
  if number = (← currentThread) then return .returned (.integer thrdError)
  leaveAlone number
  return .waits (.joining number res)

/-- C23 7.28.5.7, 7.28.5.7p2/3, 7.28.5.7p3/2 -/
def thrd_sleep (duration remaining : Pointer) : Lib (Outcome OfLibrary) := do
  let .integer rest ← loadMember duration "timespec" "tv_nsec" | unsupported "7.28.5.7" 2
  let length ← timeAt duration
  if length < 0 || rest < 0 || 999999999 < rest then return .returned (.integer (← negative "7.28.5.7" 4))
  return .waits (.sleeping (nowOf (← data) + length) remaining)

/-! ## Flags for functions that are called once -/

/-- C23 7.24.1p5/2, 7.28.2.1, 7.28.2.1p2/1, 7.28.2.1p3 -/
def call_once (flag : Pointer) (func : Value) : Lib (Outcome OfLibrary) := do
  let own ← inMemory (Memory.locate flag 1)
  match (← data).onces[own]? with
  | some (.over message) => inMemory (Memory.take message); return .returned .nothing
  | some (.running _) => return .waits (.other own)
  | none =>
    let .integer 0 ← loadMember flag "__iso_once" "__iso_state" | undefined "7.28.2.1" 2
    let current ← currentThread
    modifyData fun data => { data with onces := data.onces.insert own (.running current) }
    return .calls func plainFunction [] (.once own)

/-! ## Specific storage -/

/-- Whether this thread is at its end and calls destructors (C23 7.28.5.5). -/
def isEnding : Lib Bool := return (← onThread Machine.thread).stack.any fun frame => match frame with | .library (.ending ..) => true | _ => false

/-- C23 7.28.6.1, 7.28.6.1p2 -/
def tss_create (key : Pointer) (dtor : Value) : Lib Int := do
  -- C23 7.28.6.1p5
  if ← isEnding then undefined "7.28.6.1" 5
  let number := (← data).keys.size
  if (← profile).library.mostKeys ≤ ((← data).keys.filter (·.isSome)).size then
    writeArray key (List.replicate ((← types).size (.integer .unsignedInt)) .indeterminate)
    return thrdError
  modifyData fun data => { data with keys := data.keys.push (some dtor) }
  store key (.integer .unsignedInt) (.integer number)
  return thrdSuccess

/-- A key that is there, and was before this thread began to call destructors (C23 7.28.6.2p2/2, 7.28.6.3p2/2, 7.28.6.4p2/2). -/
def checkKey (key : Nat) (place : Place) : Lib Unit := do
  if !(((← data).keys[key]?).bind id).isSome then throw (Stop.undefined place true)
  for frame in (← onThread Machine.thread).stack do
    if let .library (.ending _ _ _ count) := frame then
      if count ≤ key then throw (Stop.undefined place true)

/-- C23 7.28.6.2, 7.28.6.2p2/1, 7.28.6.2p4, 7.28.6.2p5 -/
def tss_delete (key : Nat) : Lib Unit := do
  checkKey key ⟨"7.28.6.2", 2⟩
  let isEndingNow (thread : Thread OfLibrary) : Bool := thread.stack.any fun frame => match frame with | .library (.ending ..) => true | _ => false
  let current ← currentThread
  let others := ((← get).threads.toList.zipIdx.filter fun (thread, number) => number ≠ current && isEndingNow thread).map (·.2)
  let dtor := (((← data).keys[key]?).bind id).getD (nullPointer (← profile))
  modifyData fun data => { data with keys := data.keys.setIfInBounds key none, deleted := if others.isEmpty then data.deleted else (key, dtor, others) :: data.deleted }

/-- C23 7.28.6.3, 7.28.6.1p3/1, 7.28.6.1p3/2, 7.28.6.3p2/1, 7.28.6.3p3 -/
def tss_get (key : Nat) : Lib Value := do
  checkKey key ⟨"7.28.6.3", 2⟩
  return ((← data).specific[(← currentThread, key)]?).getD (nullPointer (← profile))

/-- C23 7.28.6.4, 7.28.6.4p2/1, 7.28.6.4p3, 7.28.6.4p4 -/
def tss_set (key : Nat) (val : Value) : Lib Int := do
  checkKey key ⟨"7.28.6.4", 2⟩
  let current ← currentThread
  modifyData fun data => { data with specific := data.specific.insert (current, key) val }
  return thrdSuccess

/-! ## What goes on -/

/-- A thread has waited, and what it waited for is there; or a function has returned that the library has called (C23 7.28.3.5p3, 7.28.3.6p3, 7.28.4.5p3, 7.28.5.6p2/2, 7.28.5.6p2/3). -/
def goOnWaiting (task : Task) (value : Value) : Lib (Outcome OfLibrary) := do
  match task, value with
  | .beginning function argument, _ => return .calls function startType [argument] .returned
  | .returned, .integer result => thrd_exit result
  -- C23 7.28.5.1p3
  | .returned, _ => thrd_exit (← ask "7.28.5.1" 3 256)
  | .ending result rounds keys count, _ => goOnEnding result (2 * rounds) rounds keys count
  | .locking mutex _, _ =>
    if ((← data).mutexes[mutex]?).any (·.owner.isNone) then
      lock mutex
      return .returned (.integer thrdSuccess)
    return .returned (.integer thrdTimedout)
  | .awaiting condition mutex deadline isOdd, _ =>
    let (current, data) := (← currentThread, ← data)
    let own := (data.conditions[condition]?).getD {}
    let isSignaled := !own.waiting.contains current
    setCondition condition { own with waiting := own.waiting.filter (· ≠ current) }
    lock mutex
    return .returned (.integer (if isSignaled || isOdd || deadline.isNone then thrdSuccess else thrdTimedout))
  | .joining number result, _ =>
    let own := ((← data).past[number]?).getD {}
    inMemory (Memory.take own.message)
    if !(← isNull result) then store result .int (.integer (own.result.getD 0))
    return .returned (.integer thrdSuccess)
  | .sleeping .., _ => return .returned (.integer 0)
  | .awakened left remaining, _ =>
    -- C23 7.28.5.7p2/2, 7.28.5.7p4
    if !(← isNull remaining) then
      let left := max 0 left
      storeMember remaining "timespec" "tv_sec" (.integer (left / 1000000000))
      storeMember remaining "timespec" "tv_nsec" (.integer (left % 1000000000))
    return .returned (.integer (-1))
  | .other flag, _ =>
    if let some (.over message) := (← data).onces[flag]? then inMemory (Memory.take message)
    return .returned .nothing
  | .once flag, _ =>
    let message ← inMemory Memory.give
    modifyData fun data => { data with onces := data.onces.insert flag (.over message) }
    return .returned .nothing
  | _, _ => unsupported "7.28.1" 1

/-! ## <stdatomic.h> -/

/-- C23 7.17.4.2, 7.17.4.2p2/1 to 7.17.4.2p2/6, 7.17.4.2p3 -/
def atomic_thread_fence (order : Int) : Lib Unit := do
  let order ← onThread (Machine.orderOf order)
  let memory := (← get).memory
  if let some shared := memory.shared then
    match shared.atomics.fence memory.current order with
    | some atomics => modify fun state => { state with memory := { state.memory with shared := some { shared with atomics } } }
    | none => impossible "7.17.3.1" 6

/-- C23 7.17.4.3: a handler for a signal runs between two things that its thread does, so that there is nothing to order (C23 7.17.4.3p2, 7.17.4.3p5). -/
def atomic_signal_fence (order : Int) : Lib Unit := do
  let _ ← onThread (Machine.orderOf order)

/-- The flag in an `atomic_flag`, which is set or clear (C23 7.17.8.1p1/2, 7.17.8.1p2). -/
def flagAt (object : Pointer) : Lib (Pointer × Ty) := member object "__iso_flag" "__iso_set"

/-- C23 7.17.8.2, 7.17.8.2p2/1 to 7.17.8.2p2/3, 7.17.8.2p3/1, 7.17.8.2p3/2 -/
def atomic_flag_test_and_set_explicit (object : Pointer) (order : Int) : Lib Bool := do
  let (own, type) ← flagAt object
  let order ← onThread (Machine.orderOf order)
  let types ← types
  let begun ← inMemory (Memory.begin_ types own type true (stores := fun _ => true))
  let old ← inMemory (Memory.valueOf types type false begun.bytes)
  inMemory (Memory.finish types begun type order true ((bytesOf types.profile types.tags type (truthValue true))))
  return isTrue types.profile old

/-- C23 7.17.8.3, 7.17.8.3p2/2, 7.17.8.3p2/3, 7.17.8.3p3 -/
def atomic_flag_clear_explicit (object : Pointer) (order : Int) : Lib Unit := do
  let (own, type) ← flagAt object
  let order ← onThread (Machine.orderOf order)
  -- C23 7.17.8.3p2/1
  if order = .acquire || order = .acqRel then critical "7.17.8.3" 2
  inMemory (Memory.storeAtomic (← types) own type order (truthValue false))

/-- The functions of <threads.h> by their names (C23 7.28). -/
def threadEntries : List Entry :=
  [entry "mtx_init" mtx_init, entry "mtx_destroy" mtx_destroy, entry "mtx_lock" mtx_lock, entry "mtx_timedlock" mtx_timedlock, entry "mtx_trylock" mtx_trylock, entry "mtx_unlock" mtx_unlock, entry "cnd_init" cnd_init,
    entry "cnd_destroy" cnd_destroy, entry "cnd_broadcast" cnd_broadcast, entry "cnd_signal" cnd_signal, entry "cnd_wait" cnd_wait, entry "cnd_timedwait" cnd_timedwait, entry "thrd_create" thrd_create,
    entry "thrd_current" thrd_current, entry "thrd_equal" thrd_equal, entry "thrd_yield" thrd_yield, entry "thrd_exit" thrd_exit, entry "thrd_detach" thrd_detach, entry "thrd_join" thrd_join, entry "thrd_sleep" thrd_sleep,
    entry "call_once" call_once, entry "tss_create" tss_create, entry "tss_delete" tss_delete, entry "tss_get" tss_get, entry "tss_set" tss_set, entry "atomic_thread_fence" atomic_thread_fence,
    entry "atomic_signal_fence" atomic_signal_fence, entry "atomic_flag_test_and_set" (atomic_flag_test_and_set_explicit · 5), entry "atomic_flag_test_and_set_explicit" atomic_flag_test_and_set_explicit,
    entry "atomic_flag_clear" (atomic_flag_clear_explicit · 5), entry "atomic_flag_clear_explicit" atomic_flag_clear_explicit]

end IsoC.Library
