import IsoC.Library.Streams
import IsoC.Library.Strings
import IsoC.Library.Arguments

/-!
# How a program ends, and how it goes somewhere else

C23 7.24.5 for the end of a program, 7.13 for `setjmp`, 7.14 for signals and 7.2 for `assert`. Functions of the program that these call are on the stack of the thread, with what is left to do behind them.
-/

namespace IsoC.Library

/-! ## The end -/

/-- The program is over, with this status (C23 7.24.5.4p5). -/
def finish (status : Int) : Lib (Outcome OfLibrary) := do
  modify fun state => { state with ended := some status }
  onThread (Machine.modifyThread fun thread => { thread with stack := [] })
  return .jumped

/-- All streams are given on and closed (C23 7.24.5.4p4). -/
def closeAll : Lib Unit := do
  for (own, number) in (← data).streams.zipIdx do
    if own.isOpen then closeStream number

/-- The type of a function that takes nothing and returns nothing. -/
def plainFunction : Ty := .function .void .nil false

/-- The next function of `atexit`, or the end (C23 7.24.5.4p3 to 7.24.5.4p5). One that is registered meanwhile is the next one. -/
def exitOn (status : Int) : Lib (Outcome OfLibrary) := do
  match (← data).atExit with
  | function :: rest =>
    modifyData fun data => { data with atExit := rest }
    return .calls function plainFunction [] (.exiting status)
  | [] =>
    closeAll
    finish ((← profile).library.status status)

/-- C23 7.24.5.4 -/
def exitWith (status : Int) : Lib (Outcome OfLibrary) := do
  -- C23 7.24.5.4p2/3
  if (← data).isExiting then undefined "7.24.5.4" 2
  modifyData fun data => { data with isExiting := true }
  exitOn status

/-- C23 7.24.5.5. Nothing is given on here, as on every Unix (C23 7.24.5.5p2/4). -/
def exitAtOnce (status : Int) : Lib (Outcome OfLibrary) := do finish ((← profile).library.status status)

/-- The same for `quick_exit` (C23 7.24.5.7p3, 7.24.5.7p4). -/
def quickExitOn (status : Int) : Lib (Outcome OfLibrary) := do
  match (← data).atQuickExit with
  | function :: rest =>
    modifyData fun data => { data with atQuickExit := rest }
    return .calls function plainFunction [] (.quickExiting status)
  | [] => exitAtOnce status

/-- C23 7.24.5.7 -/
def quick_exit (status : Int) : Lib (Outcome OfLibrary) := do
  if (← data).isExiting then undefined "7.24.5.7" 2
  modifyData fun data => { data with isExiting := true }
  quickExitOn status

/-- C23 7.24.5.2. After the program has begun to end, nobody knows whether it works (C23 7.24.5.2p2/2). -/
def atexit (func : Value) : Lib Int := do
  if (← data).isExiting && (← ask "7.24.5.2" 2 2) = 1 then return 1
  modifyData fun data => { data with atExit := func :: data.atExit }
  return 0

/-- C23 7.24.5.3 -/
def at_quick_exit (func : Value) : Lib Int := do
  if (← data).isExiting && (← ask "7.24.5.3" 2 2) = 1 then return 1
  modifyData fun data => { data with atQuickExit := func :: data.atQuickExit }
  return 0

/-! ## Signals -/

/-- The type of a handler. -/
def handlerType : Ty := .function .void (.cons .int .nil) false

/-- C23 7.14.2.1 -/
def signal (sig : Int) (func : Value) : Lib Value := do
  let library := (← profile).library
  -- C23 7.14.2.1p7/1
  if 1 < (← get).threads.size then undefined "7.14.2.1" 7
  let fails : Lib Unit := do
    fail "EINVAL"
    -- C23 7.14.2.1p5/8
    if !(← get).memory.interrupted.isEmpty then
      if let some own := ← errnoAt then
        if let .storage number := own.origin then inMemory (Memory.setBytes number 0 (.replicate ((← types).size .int) .indeterminate))
  let old ← match (← data).handlers[sig.toNat]? with
    | some (some handler) => pure handler
    | some none => pure (.pointer { address := 1 })
    | none => pure (nullPointer (← profile))
  if sig < 0 || !(library.signals.any fun (_, number) => (number : Int) = sig) || library.fixed.contains sig.toNat then
    fails
    return .pointer { address := 2 ^ 64 - 1 }
  let .pointer own := func | unsupported "7.14.2.1" 2
  let number := sig.toNat
  let isNumber := own.origin = .none
  modifyData fun data =>
    let handlers :=
      if isNumber && own.address = 0 then data.handlers.erase number
      else if isNumber && own.address = 1 then data.handlers.insert number none
      else data.handlers.insert number (some func)
    { data with handlers }
  return old

/-- A signal comes: its handler is called, nothing happens, or the program ends (C23 7.14.2.1p2, 7.14.2.1p3). -/
def handle (number : Nat) (isAbort : Bool) : Lib (Outcome OfLibrary) := do
  let library := (← profile).library
  match (← data).handlers[number]? with
  | some (some handler) =>
    if library.resetsHandler then modifyData fun data => { data with handlers := data.handlers.erase number }
    modifyData fun data => { data with handling := number :: data.handling }
    return .calls handler handlerType [.integer number] (.signal number isAbort)
  | some none => if isAbort then finish (library.ofSignal number) else return .returned (.integer 0)
  | none =>
    if library.quiet.contains number && !isAbort then return .returned (.integer 0)
    finish (library.ofSignal number)

/-- C23 7.14.3.1 -/
def raise_ (sig : Int) : Lib (Outcome OfLibrary) := do
  let library := (← profile).library
  -- C23 7.14.2.1p4
  if !(← data).handling.isEmpty then undefined "7.14.2.1" 4
  if sig = 0 then return .returned (.integer 0)
  if sig < 0 || !(library.signals.any fun (_, number) => (number : Int) = sig) then
    fail "EINVAL"
    return .returned (.integer (-1))
  handle sig.toNat false

/-- The number of the signal of `abort` (C23 7.14.1p3/4). -/
def abortSignal : Lib Nat := do
  return (((← profile).library.signals.lookup "SIGABRT").getD 6)

/-- C23 7.24.5.1 -/
def abort : Lib (Outcome OfLibrary) := do handle (← abortSignal) true

/-- A handler has returned (C23 7.14.2.1p3/3, 7.24.5.1p2/1). -/
def handled (number : Nat) (isAbort : Bool) : Lib (Outcome OfLibrary) := do
  modifyData fun data => { data with handling := data.handling.drop 1 }
  let library := (← profile).library
  if isAbort then finish (library.ofSignal number)
  else if library.computational.contains number then undefined "7.14.2.1" 3
  else return .returned (.integer 0)

/-! ### Signals from outside

A signal can come between any two steps of a run (C23 7.14.1p4). Its handler finds the program in the middle of something, so that it can use little of it (C23 5.2.2.4p5, 7.14.2.1p5): `Memory.checkInterrupted` looks at the objects, and here are the functions. -/

/-- An environment that nobody knows (C23 5.2.2.4p5). -/
def anyEnvironment (own : Environment) : Lib Environment := do
  if (← ask "5.2.2.4" 5 2) = 0 then return own
  let directions := #[Floating.Direction.toNearest, .downward, .upward, .towardZero]
  let direction := directions.getD (← ask "5.2.2.4" 5 4) .toNearest
  let flags ← ask "5.2.2.4" 5 32
  let has (bit : Nat) : Bool := flags / 2 ^ bit % 2 = 1
  return { own with rounding := direction, flags := { invalid := has 0, divideByZero := has 1, overflow := has 2, underflow := has 3, inexact := has 4 } }

/-- A signal comes from outside. -/
def signalled (number : Nat) : Lib (Outcome OfLibrary) := do
  let library := (← profile).library
  let now := (← data).clock (← data).asked + (← data).passed
  -- C23 7.28.5.7p2/1: one that isn't ignored ends a sleep.
  let wake : Lib Unit := do
    let change (task : Task) : Task := match task with | .sleeping deadline remaining => .awakened (deadline - now) remaining | task => task
    modify fun state => { state with threads := state.threads.map fun thread => { thread with stack := match thread.stack with | .library task :: rest => .library (change task) :: rest | stack => stack } }
  match (← data).handlers[number]? with
  | some none => return .jumped
  | none =>
    if library.quiet.contains number then return .jumped
    finish (library.ofSignal number)
  | some (some handler) =>
    -- C23 7.14.2.1p7/1
    if 1 < (← get).threads.size then undefined "7.14.2.1" 7
    wake
    if library.resetsHandler then modifyData fun data => { data with handlers := data.handlers.erase number }
    modifyData fun data => { data with handling := number :: data.handling }
    let before ← environment
    let unknown ← anyEnvironment before
    onThread (Machine.modifyThread fun thread => { thread with environment := unknown })
    inMemory Memory.interrupt
    return .calls handler handlerType [.integer number] (.interrupted number before)

/-- Its handler has returned (C23 7.14.2.1p3/3). What it has changed and wasn't made for that has no value any more (C23 5.2.2.4p5/2). -/
def interruptedBy (number : Nat) (before : Environment) : Lib (Outcome OfLibrary) := do
  modifyData fun data => { data with handling := data.handling.drop 1 }
  inMemory Memory.endInterrupt
  if (← profile).library.computational.contains number then undefined "7.14.2.1" 3
  let now ← environment
  let after ← if now = before then pure before else anyEnvironment now
  onThread (Machine.modifyThread fun thread => { thread with environment := after })
  return .jumped

/-- The functions that a handler for a signal from outside can call (C23 7.14.2.1p5/2 to 7.14.2.1p5/7). -/
def checkHandler (name : String) (arguments : List (Value × Ty)) : Lib Unit := do
  if (← get).memory.interrupted.isEmpty then return
  let handling := (← data).handling.head?
  let isAllowed := match name, arguments with
    | "signal", (.integer sig, _) :: _ => handling.any fun number => (number : Int) = sig
    | _, _ => ["abort", "_Exit", "quick_exit"].contains name || name.startsWith "atomic_"
  if !isAllowed then undefined "7.14.2.1" 5

/-! ## Jumps -/

/-- How often the objects of an execution of a function have been written. -/
def versionsOf (own : Activation) : Lib (List (Nat × Nat)) := do
  let storages := (← get).memory.storages
  return own.objects.toList.filterMap fun object => object.bind fun number => (storages[number]?).map fun own => (number, own.version)

/-- C23 7.13.2.1. That it stands where it may stand has been seen to in the translation (C23 7.13.2.1p4). -/
def setjmp (env : Pointer) : Lib Int := do
  let own ← caller
  let number := (← data).jumps.size
  let jump : Jump := { thread := (← get).current, activation := own.id, evaluation := own.evaluation, next := own.next, versions := ← versionsOf own }
  modifyData fun data => { data with jumps := data.jumps.push jump }
  storeMember env "__iso_jump" "__iso_number" (.integer (number + 1))
  return 0

/-- The frames of a thread down to an execution of a function, and those above it. -/
def unwindTo (id : Nat) : List (Frame Task) → List (Frame Task) → Option (List (Frame Task) × List (Frame Task))
  | [], _ => none
  | .program own :: rest, above => if own.id = id then some (above.reverse, .program own :: rest) else unwindTo id rest (.program own :: above)
  | frame :: rest, above => unwindTo id rest (frame :: above)

/-- C23 7.13.3.1 -/
def longjmp (env : Pointer) (val : Int) : Lib (Outcome OfLibrary) := do
  let .integer number ← loadMember env "__iso_jump" "__iso_number" | unsupported "7.13.3.1" 2
  -- C23 7.13.3.1p2/2
  let jumps := (← data).jumps
  let some jump := (if number ≤ 0 then none else jumps[number.toNat - 1]?) | undefined "7.13.3.1" 2
  if jump.thread ≠ (← get).current then undefined "7.13.3.1" 2
  let thread ← onThread Machine.thread
  let some (above, rest) := unwindTo jump.activation thread.stack [] | undefined "7.13.3.1" 2
  for frame in above do
    match frame with
    | .library (.exiting _) => undefined "7.24.5.4" 3
    | .library (.quickExiting _) => undefined "7.24.5.7" 3
    | .library (.signal ..) => modifyData fun data => { data with handling := data.handling.drop 1 }
    | _ => pure ()
  let types ← types
  let program ← program
  let setup : Setup OfLibrary := { types, program, library := { call := fun _ _ _ _ => none, resume := fun _ _ _ _ => unsupported "7.13.3.1" 2, exit := fun _ _ _ => unsupported "7.13.3.1" 2, initial := default } }
  -- The functions in between are over, with their objects.
  for frame in above do
    if let .program own := frame then
      let _ ← inMemory (Memory.endCall own.id own.function)
      for storage in own.objects.toList.filterMap id ++ own.more.map (·.1) do inMemory (Memory.release storage)
      if let some evaluation := own.evaluation then
        for storage in evaluation.temporaries do inMemory (Memory.release storage)
  onThread (Machine.modifyThread fun thread => { thread with stack := rest })
  let own ← caller
  let some function := program.functions[own.function]? | unsupported "7.13.3.1" 2
  -- C23 7.13.3.1p2/2: the scope of something with a variable length must not have been left.
  let blocks (next : List Next) : List Nat := (Machine.blocksOf next).map (·.1)
  for (number, objects) in Machine.blocksOf jump.next do
    if !(blocks own.next).contains number && objects.any (fun object => (function.objects[object]?).any (·.type.isVariableLength)) then undefined "7.13.3.1" 2
  -- C23 7.13.3.1p3: nobody knows what an object has that was changed since, unless it is volatile.
  for (storage, version) in jump.versions do
    if let some now := (← get).memory.storages[storage]? then
      if now.version ≠ version && !((now.declared.map (·.qualifiers.isVolatile)).getD false) then
        modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify storage fun own => { own with bytes := Array.replicate own.bytes.size Byte.indeterminate } } }
  onThread (Machine.jump setup jump.next)
  onThread (Machine.modifyActivation fun own => { own with evaluation := jump.evaluation })
  -- C23 7.13.3.1p4
  onThread (Machine.modifyEvaluation fun own => { own with expression := own.expression.resume (.value (.integer (if val = 0 then 1 else val))) [] })
  return .jumped

/-! ## <assert.h> -/

/-- C23 7.2.2.1p2: what the macro calls for an expression that is false. The form of the message is glibc's. -/
def assertFailed (expression file : Pointer) (line : Int) (function : Pointer) : Lib (Outcome OfLibrary) := do
  let text (own : Pointer) : Lib String := return textOf (← stringAt own)
  let message := s!"{(← data).program}: {← text file}:{line}: {← text function}: Assertion `{← text expression}' failed.\n"
  orient 2 .byte
  put 2 (bytesOfText message)
  abort

def controlEntries : List Entry :=
  [entry "exit" exitWith, entry "_Exit" exitAtOnce, entry "quick_exit" quick_exit, entry "atexit" atexit, entry "at_quick_exit" at_quick_exit, entry "abort" abort, entry "signal" signal, entry "raise" raise_,
    entry "__iso_setjmp" setjmp, entry "longjmp" longjmp, entry "__iso_assert" assertFailed]

end IsoC.Library
