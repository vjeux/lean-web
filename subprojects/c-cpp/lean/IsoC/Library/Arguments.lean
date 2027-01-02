import IsoC.Library.Basic

/-!
# <stdarg.h>

C23 7.16. The arguments behind the named ones are objects of the function that was called with them (C23 6.5.3.3p4/2). A `va_list` has the number of that call, how many of its arguments are taken, and which call took the last one: after another function has
done that and returned, nobody can count on the object any more (C23 7.16.1p4/5).
-/

namespace IsoC.Library

/-- The type of an object that holds the state (C23 7.16.1p4). -/
def listTag : String := "__iso_va_list"

/-- The executions of functions in this thread, the last one first (C23 7.16.1p3). -/
def activations : Lib (List Activation) := do
  return (← onThread Machine.thread).stack.filterMap fun own => match own with
    | .program own => some own
    | .library _ => none

/-- The function that calls one of the library. -/
def caller : Lib Activation := do
  match (← onThread Machine.thread).stack with
  | .program own :: _ => return own
  | _ => unsupported "7.16.1" 4

/-- A `va_list` goes on with the argument `next`. -/
def setList (ap : Pointer) (call next last : Nat) : Lib Unit := do
  storeMember ap listTag "__iso_call" (.integer call)
  storeMember ap listTag "__iso_next" (.integer next)
  storeMember ap listTag "__iso_rest" (.integer last)

/-- The call that took the last argument with the list as its parameter, or that has made the list ready. -/
def lastOf (ap : Pointer) : Lib Nat := do
  let .integer n ← loadMember ap listTag "__iso_rest" | unsupported "7.16.1" 4
  return n.toNat

/-- What a `va_list` says that is ready: the call, and how many of its arguments are taken. -/
def listOf (ap : Pointer) : Lib (Activation × Nat) := do
  let number (name : String) : Lib Nat := do
    let .integer n ← loadMember ap listTag name | unsupported "7.16.2.2" 2
    return n.toNat
  let (call, next, last) := (← number "__iso_call", ← number "__iso_next", ← number "__iso_rest")
  let all ← activations
  -- C23 7.16.2.2p2/2
  if call = 0 then undefined "7.16.2.2" 2
  let some own := all.find? (·.id + 1 = call) | undefined "7.16.2.2" 2
  -- C23 7.16.1p4/5
  if !(all.any (·.id + 1 = last)) then undefined "7.16.1" 4
  return (own, next)

/-- C23 7.16.2.5. What stands behind the first argument is never looked at (C23 7.16.2.5p4, 7.16.1p4/4, 7.16.2.5p2, 7.16.2.5p3/1, 7.16.2.5p6, 6.9.2p9). -/
def vaStart (ap : Pointer) : Lib Unit := do
  let own ← caller
  let some function := (← program).functions[own.function]? | unsupported "7.16.2.5" 3
  let .function _ _ true _ := function.type | undefined "6.9.2" 9
  -- C23 7.16.2.5p3/2
  if own.lists.contains ap.address then undefined "7.16.2.5" 3
  setList ap (own.id + 1) 0 (own.id + 1)
  onThread (Machine.modifyActivation fun own => { own with lists := ap.address :: own.lists })

/-- C23 7.16.2.3, 7.16.2.3p2/1, 7.16.2.3p3 -/
def vaCopy (dest src : Pointer) : Lib Unit := do
  let (call, next) ← listOf src
  let own ← caller
  -- C23 7.16.2.3p2/2
  if own.lists.contains dest.address then undefined "7.16.2.3" 2
  setList dest (call.id + 1) next (own.id + 1)
  onThread (Machine.modifyActivation fun own => { own with lists := dest.address :: own.lists })

/-- C23 7.16.2.4: in the function that has made it ready (C23 7.16.2.1p1/4, 7.16.2.4p2/1, 7.16.2.4p2/2, 7.16.2.4p3). -/
def vaEnd (ap : Pointer) : Lib Unit := do
  let own ← caller
  if !own.lists.contains ap.address then undefined "7.16.2.4" 2
  setList ap 0 0 0
  onThread (Machine.modifyActivation fun own => { own with lists := own.lists.erase ap.address })

/-- The value of an argument with one type, taken as one of another type (C23 7.16.2.2p2/6). `isOfLibrary` where the library itself has asked for it (C23 L.2p2/10). -/
def takenAs (wanted own : Ty) (value : Value) (isOfLibrary : Bool := false) : Lib Value := do
  let types ← types
  let (profile, tags) := (types.profile, types.tags)
  let (wanted, own) := (wanted.unqualified, own.unqualified)
  if wanted = own || tags.compatibleUnqualified wanted own then return value
  match wanted, own, value with
  -- C23 7.16.2.2p2/7, 7.16.2.2p2/9
  | .pointer a, .pointer b, _ =>
    if tags.compatibleUnqualified a b || (a.unqualified.isVoid && b.isCharacter) || (b.unqualified.isVoid && a.isCharacter) then return value
  -- C23 7.16.2.2p2/10
  | .pointer _, .nullptr, _ => return nullPointer profile
  | _, _, .integer n =>
    -- C23 7.16.2.2p2/8
    match tags.integer wanted, tags.integer own with
    | some a, some b =>
      if a.toUnsigned = b.toUnsigned && profile.integers.represents a n && profile.integers.represents b n then return value
    | _, _ => pure ()
  | _, _, _ => pure ()
  throw (Stop.undefined ⟨"7.16.2.2", 2⟩ (some isOfLibrary))

/-- C23 7.16.2.2: a pointer to the next argument, which the macro reads as an object of the type that it names. `isPassed` where the list is a parameter of the function that asks (C23 7.16.2.2p2/3, 7.16.2.2p3/1, 7.16.2.2p3/2). -/
def vaArg (ap : Pointer) (isPassed : Int) (rest : Rest) : Lib Pointer := do
  let [(_, .pointer wanted)] := rest.arguments | unsupported "7.16.2.2" 2
  let (call, next) ← listOf ap
  -- C23 7.16.2.2p2/4
  let some (storage, own) := call.more[next]? | undefined "7.16.2.2" 2
  let here ← inMemory (Memory.start storage)
  let value ← load here own
  let taken ← takenAs wanted own value
  let types ← types
  if wanted.unqualified ≠ own.unqualified then
    -- The object is one of the wanted type from here on.
    let some bytes := bytesOf types.profile types.tags wanted.unqualified taken | unsupported "7.16.2.2" 2
    modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify storage fun own => { own with bytes := bytes.toArray, declared := some wanted.unqualified } } }
  setList ap (call.id + 1) (next + 1) (← if isPassed = 1 then (·.id + 1) <$> caller else lastOf ap)
  return here

/-! ## Arguments for a format -/

/-- The arguments that are left of a `va_list`, each with its value and its type. -/
def argumentsOf (ap : Pointer) : Lib (List (Value × Ty)) := do
  let (call, next) ← listOf ap
  (call.more.drop next).mapM fun (storage, type) => do return (← load (← inMemory (Memory.start storage)) type, type)

/-- A function with such an argument has returned: nobody can count on the object any more (C23 7.16.1p4/5). -/
def forgetList (ap : Pointer) : Lib Unit := do
  let (call, next) ← listOf ap
  setList ap (call.id + 1) next 0

/-- The functions of <stdarg.h> by their names (C23 7.16). -/
def argumentEntries : List Entry :=
  [entry "__iso_va_start" vaStart, entry "__iso_va_copy" vaCopy, entry "__iso_va_end" vaEnd, entry "__iso_va_next" vaArg]

end IsoC.Library
