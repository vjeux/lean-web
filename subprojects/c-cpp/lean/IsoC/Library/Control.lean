import IsoC.Library.Streams
import IsoC.Library.Strings
import IsoC.Library.Arguments

/-!
# How a program ends, and how it goes somewhere else

C23 7.24.5 for the end of a program, 7.13 for `setjmp`, 7.14 for signals and 7.2 for `assert`. Functions of the program that these call are on the stack of the thread, with what is left to do behind them.
-/

namespace IsoC.Library

/-! ## The end -/

/-- The program is over, with this status (C23 7.24.5.4p5/1, 5.2.2.1p1/5). -/
def finish (status : Int) : Lib (Outcome OfLibrary) := do
  modify fun state => { state with ended := some status }
  onThread (Machine.modifyThread fun thread => { thread with stack := [] })
  return .jumped

/-- All streams are given on and closed (C23 7.24.5.4p4), so that every file has what was written into it (C23 5.2.2.4p6/3). -/
def closeAll : Lib Unit := do
  for (own, number) in (← data).streams.zipIdx do
    if own.isOpen then let _ ← closeStream number

/-- The type of a function that takes nothing and returns nothing (C23 7.24.5.2p1). -/
def plainFunction : Ty := .function .void .nil false

/-- The next function of `atexit`, or the end (C23 7.24.5.4p3 to 7.24.5.4p5). One that is registered meanwhile is the next one (C23 7.23.3p5/2, 7.24.5.4p3/1). -/
def exitOn (status : Int) : Lib (Outcome OfLibrary) := do
  match (← data).atExit with
  | function :: rest =>
    modifyData fun data => { data with atExit := rest }
    return .calls function plainFunction [] (.exiting status)
  | [] =>
    closeAll
    finish ((← profile).library.status status)

/-- C23 7.24.5.4, 7.24.5.4p2/1, 7.24.5.4p2/2, 7.24.5.4p6 -/
def exitWith (status : Int) : Lib (Outcome OfLibrary) := do
  -- C23 7.24.5.4p2/3
  if (← data).isExiting then undefined "7.24.5.4" 2
  modifyData fun data => { data with isExiting := true }
  exitOn status

/-- C23 7.24.5.5. Whether streams are closed is up to the implementation (C23 7.24.5.5p2/4, 7.24.5.5p2/1 to 7.24.5.5p2/3, 7.24.5.5p3). -/
def exitAtOnce (status : Int) : Lib (Outcome OfLibrary) := do
  if (← profile).library.closesAtOnce then closeAll
  finish ((← profile).library.status status)

/-- The same for `quick_exit` (C23 7.24.5.7p3/1, 7.24.5.7p4). -/
def quickExitOn (status : Int) : Lib (Outcome OfLibrary) := do
  match (← data).atQuickExit with
  | function :: rest =>
    modifyData fun data => { data with atQuickExit := rest }
    return .calls function plainFunction [] (.quickExiting status)
  | [] => exitAtOnce status

/-- C23 7.24.5.7, 7.24.5.7p2/1, 7.24.5.7p2/2, 7.24.5.7p5 -/
def quick_exit (status : Int) : Lib (Outcome OfLibrary) := do
  if (← data).isExiting then undefined "7.24.5.7" 2
  modifyData fun data => { data with isExiting := true }
  quickExitOn status

/-- C23 7.24.5.2. After the program has begun to end, nobody knows whether it works (C23 7.24.5.2p2/2, 7.24.5.2p2/1, 7.24.5.2p4). -/
def atexit (func : Value) : Lib Int := do
  if (← data).isExiting then
    if (← ask "7.24.5.2" 2 2) = 1 then return ← notZero "7.24.5.2" 4
  modifyData fun data => { data with atExit := func :: data.atExit }
  return 0

/-- C23 7.24.5.3, 7.24.5.3p2/1, 7.24.5.3p2/2, 7.24.5.3p4 -/
def at_quick_exit (func : Value) : Lib Int := do
  if (← data).isExiting then
    if (← ask "7.24.5.3" 2 2) = 1 then return ← notZero "7.24.5.3" 4
  modifyData fun data => { data with atQuickExit := func :: data.atQuickExit }
  return 0

/-! ## Signals -/

/-- The program ends abnormally, by a signal (C23 7.24.5.1p2/2, 7.24.5.1p2/3, 7.23.3p5/3). -/
def endBy (number : Nat) (isAbort : Bool) : Lib (Outcome OfLibrary) := do
  let library := (← profile).library
  if isAbort && library.closesOnAbort then closeAll
  finish (library.ofSignal number)

/-- The type of a handler (C23 7.14.2.1p1). -/
def handlerType : Ty := .function .void (.cons .int .nil) false

/-- How a signal is treated: as the program has said, or as it is when a program starts (C23 7.14.2.1p6/1 to 7.14.2.1p6/5). -/
def handlingOf (number : Nat) : Lib Handling :=
  return ((← data).handlers[number]?).getD (if (← profile).library.ignored.contains number then .ignored else .default)

/-- C23 7.14.2.1, 7.14.2.1p2/1 to 7.14.2.1p2/3, 7.14.2.1p8/1 -/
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
  let old ← match ← handlingOf sig.toNat with
    | .calls handler => pure handler
    | .ignored => pure (.pointer { address := 1 })
    | .default => pure (nullPointer (← profile))
  if sig < 0 || !(library.signals.any fun (_, number) => (number : Int) = sig) || library.fixed.contains sig.toNat then
    fails
    return .pointer { address := 2 ^ 64 - 1 }
  let .pointer own := func | unsupported "7.14.2.1" 2
  let number := sig.toNat
  let isNumber := own.origin = .none
  -- C23 7.14.2.1p2/4
  let isFunction := match own.origin with | .function _ => true | _ => false
  if !isFunction && !(isNumber && own.address ≤ 1) then critical "7.14.2.1" 2
  let handling : Handling := if isNumber then (if own.address = 0 then .default else .ignored) else .calls func
  modifyData fun data => { data with handlers := data.handlers.insert number handling }
  return old

/-- What comes before the call of a handler (C23 7.14.2.1p3/1). -/
def beforeHandler (number : Nat) : Lib Unit := do
  match (← profile).library.onSignal number with
  | .resets => modifyData fun data => { data with handlers := data.handlers.insert number .default }
  | .holds signals => modifyData fun data => { data with held := (number, number :: signals) :: data.held }
  | .nothing => return

/-- Whether a signal has to wait for the end of a handler (C23 7.14.2.1p3/1). -/
def isHeldBack (number : Nat) : Lib Bool := return (← data).held.any (·.2.contains number)

/-- A signal comes: its handler is called, nothing happens, or the program ends (C23 7.14.2.1p2, 7.14.2.1p3/2, 7.24.5.1p3). -/
def handle (number : Nat) (isAbort : Bool) : Lib (Outcome OfLibrary) := do
  let library := (← profile).library
  match ← handlingOf number with
  | .calls handler =>
    beforeHandler number
    modifyData fun data => { data with handling := number :: data.handling }
    return .calls handler handlerType [.integer number] (.signal number isAbort)
  | .ignored => if isAbort then endBy number isAbort else return .returned (.integer 0)
  | .default =>
    if library.quiet.contains number && !isAbort then return .returned (.integer 0)
    endBy number isAbort

/-- C23 7.14.3.1, 7.14.3.1p2/1, 7.14.3.1p2/2, 7.14.3.1p3, 7.24.5.7p2/4 -/
def raise_ (sig : Int) : Lib (Outcome OfLibrary) := do
  let library := (← profile).library
  -- C23 7.14.2.1p4
  if !(← data).handling.isEmpty then undefined "7.14.2.1" 4
  -- C23 7.24.5.7p2/4
  let isQuitting (thread : Thread OfLibrary) : Bool := thread.stack.any fun own => match own with | .library (.quickExiting _) => true | _ => false
  if (← get).threads.any isQuitting then undefined "7.24.5.7" 2
  if sig = 0 then return .returned (.integer 0)
  if sig < 0 || !(library.signals.any fun (_, number) => (number : Int) = sig) then
    fail "EINVAL"
    return .returned (.integer (← notZero "7.14.3.1" 3))
  handle sig.toNat false

/-- The number of the signal of `abort` (C23 7.14.1p3/4). -/
def abortSignal : Lib Nat := do
  return (((← profile).library.signals.lookup "SIGABRT").getD 6)

/-- C23 7.24.5.1 -/
def abort : Lib (Outcome OfLibrary) := do handle (← abortSignal) true

/-- The last handler is over, and what it has held back can come. -/
def endHandling : Lib Unit :=
  modifyData fun data => { data with handling := data.handling.drop 1, held := match data.held with | (number, _) :: rest => if data.handling.head? = some number then rest else data.held | [] => [] }

/-! ### Signals from outside

A signal can come between any two steps of a run (C23 7.14.1p4). Its handler finds the program in the middle of something, so that it can use little of it (C23 5.2.2.4p5, 7.14.2.1p5): `Memory.checkInterrupted` looks at the objects, and here are the functions. -/

/-- An environment that nobody knows (C23 5.2.2.4p5). -/
def anyEnvironment (own : Environment) : Lib Environment := do
  if (← ask "5.2.2.4" 5 2) = 0 then return own
  let directions := #[Floating.Direction.toNearest, .downward, .upward, .towardZero]
  let direction := directions.getD (← ask "5.2.2.4" 5 4) .toNearest
  return { own with rounding := direction, flags := .ofBits (← ask "5.2.2.4" 5 32) }

/-- A signal comes from outside. One that is held back comes as soon as the handler has returned (C23 7.14.1p4/1). -/
def signalled (number : Nat) : Lib (Outcome OfLibrary) := do
  let library := (← profile).library
  if ← isHeldBack number then
    modifyData fun data => { data with delayed := if data.delayed.contains number then data.delayed else data.delayed ++ [number] }
    return .jumped
  let now := ((← data).clock (← data).asked).getD 0 + (← data).passed
  -- C23 7.28.5.7p2/1: one that isn't ignored ends a sleep.
  let wake : Lib Unit := do
    let change (task : Task) : Task := match task with | .sleeping deadline remaining => .awakened (deadline - now) remaining | task => task
    modify fun state => { state with threads := state.threads.map fun thread => { thread with stack := match thread.stack with | .library task :: rest => .library (change task) :: rest | stack => stack } }
  match ← handlingOf number with
  | .ignored => return .jumped
  | .default =>
    if library.quiet.contains number then return .jumped
    finish (library.ofSignal number)
  | .calls handler =>
    -- C23 7.14.2.1p7/1
    if 1 < (← get).threads.size then undefined "7.14.2.1" 7
    wake
    beforeHandler number
    modifyData fun data => { data with handling := number :: data.handling }
    let before ← environment
    let unknown ← anyEnvironment before
    onThread (Machine.modifyThread fun thread => { thread with environment := { unknown with isFound := true } })
    inMemory Memory.interrupt
    return .calls handler handlerType [.integer number] (.interrupted number before)

/-- A signal that a handler has held back comes now, when there is one. What the program goes on with is on the stack (C23 5.2.2.4p5). -/
def release : Lib (Outcome OfLibrary) := do
  let delayed := (← data).delayed
  for number in delayed do
    if !(← isHeldBack number) then
      modifyData fun data => { data with delayed := data.delayed.erase number }
      return ← signalled number
  return .jumped

/-- The handler of a signal that the program has raised has returned (C23 7.14.2.1p3/3, 7.24.5.1p2/1). -/
def handled (number : Nat) (isAbort : Bool) : Lib (Outcome OfLibrary) := do
  endHandling
  let library := (← profile).library
  if isAbort then endBy number isAbort
  else if library.computational.contains number then undefined "7.14.2.1" 3
  else if (← data).delayed.isEmpty then return .returned (.integer 0)
  else
    onThread (Machine.modifyThread fun thread => { thread with stack := .library (.returning (.integer 0)) :: thread.stack })
    release

/-- Its handler has returned (C23 7.14.2.1p3/3). What it has changed and wasn't made for that has no value any more (C23 5.2.2.4p5/2). -/
def interruptedBy (number : Nat) (before : Environment) : Lib (Outcome OfLibrary) := do
  endHandling
  inMemory Memory.endInterrupt
  if (← profile).library.computational.contains number then undefined "7.14.2.1" 3
  -- What the handler has left alone is as it was, whatever it has found there.
  let now ← environment
  let after ← if now.isFound then pure before else anyEnvironment now
  onThread (Machine.modifyThread fun thread => { thread with environment := after })
  release

/-- The functions that a handler for a signal from outside can call (C23 7.14.2.1p5/2 to 7.14.2.1p5/7, 7.14.2.1p5/1). -/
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

/-- C23 7.13.2.1. That it stands where it may stand has been seen to in the translation (C23 7.13.2.1p4, 7.13.2.1p3/1). -/
def setjmp (env : Pointer) : Lib Int := do
  let number := (← data).jumps.size
  storeMember env "__iso_jump" "__iso_number" (.integer (number + 1))
  -- What the object for the environment gets here isn't a change between this call and that of `longjmp` (C23 7.13.3.1p3/1).
  let own ← caller
  let jump : Jump := { object := ← inMemory (Memory.locate env 1), thread := (← get).current, activation := own.id, evaluation := own.evaluation, next := own.next, versions := ← versionsOf own }
  modifyData fun data => { data with jumps := data.jumps.push jump }
  return 0

/-- The frames of a thread down to an execution of a function, and those above it (C23 7.13.3.1p2). -/
def unwindTo (id : Nat) : List (Frame Task) → List (Frame Task) → Option (List (Frame Task) × List (Frame Task))
  | [], _ => none
  | .program own :: rest, above => if own.id = id then some (above.reverse, .program own :: rest) else unwindTo id rest (.program own :: above)
  | frame :: rest, above => unwindTo id rest (frame :: above)

/-- C23 7.13.3.1, 7.13.2.1p3/2, 7.13.3.1p2/1, 7.13.3.1p4/1, 7.13.3.1p4/2, 7.24.5.4p3/2, 7.24.5.7p3/2, L.2p2/11 -/
def longjmp (env : Pointer) (val : Int) : Lib (Outcome OfLibrary) := do
  let .integer number ← loadMember env "__iso_jump" "__iso_number" | unsupported "7.13.3.1" 2
  -- C23 7.13.3.1p2/2
  let jumps := (← data).jumps
  let some jump := (if number ≤ 0 then none else jumps[number.toNat - 1]?) | critical "7.13.3.1" 2
  -- A copy of the object was no argument of `setjmp`.
  if jump.object ≠ (← inMemory (Memory.locate env 1)) || jump.thread ≠ (← get).current then critical "7.13.3.1" 2
  let thread ← onThread Machine.thread
  let some (above, rest) := unwindTo jump.activation thread.stack [] | critical "7.13.3.1" 2
  for frame in above do
    match frame with
    | .library (.exiting _) => undefined "7.24.5.4" 3
    | .library (.quickExiting _) => undefined "7.24.5.7" 3
    | .library (.signal ..) => endHandling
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
    if !(blocks own.next).contains number && objects.any (fun object => (function.objects[object]?).any (·.type.isVariableLength)) then critical "7.13.3.1" 2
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

/-- C23 7.2.2.1p2/1, 7.2.2.1p2/3, 7.2.2.1p2/4: what the macro calls for an expression that is false. The form of the message is glibc's. -/
def assertFailed (expression file : Pointer) (line : Int) (function : Pointer) : Lib (Outcome OfLibrary) := do
  let text (own : Pointer) : Lib String := return textOf (← stringAt own)
  let message := s!"{(← data).program}: {← text file}:{line}: {← text function}: Assertion `{← text expression}' failed.\n"
  orient 2 .byte
  let _ ← put 2 (bytesOfText message)
  abort

/-- The functions of <setjmp.h> and <signal.h>, and those that end a program, by their names (C23 7.13, 7.14, 7.24.5). -/
def controlEntries : List Entry :=
  [entry "exit" exitWith, entry "_Exit" exitAtOnce, entry "quick_exit" quick_exit, entry "atexit" atexit, entry "at_quick_exit" at_quick_exit, entry "abort" abort, entry "signal" signal, entry "raise" raise_,
    entry "__iso_setjmp" setjmp, entry "longjmp" longjmp, entry "__iso_assert" assertFailed]

end IsoC.Library
