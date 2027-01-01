import IsoC.Machine

/-!
# What the functions of the library have in common

C23 7.1. A function gets the values of its arguments and the state of the machine, and returns a value. Here is what the library remembers between its calls, how arguments are read, and how a function looks at an array or a string that it
gets a pointer to.
-/

namespace IsoC.Library

open Floating (Number)

/-! ## State -/

/-- The six categories of a locale (C23 7.11.1p3). -/
inductive LocaleCategory where
  | collate
  | ctype
  | monetary
  | numeric
  | time
deriving DecidableEq, Repr, Inhabited

/-- How a stream gives its bytes on (C23 7.23.3p3). -/
inductive Buffering where
  | full
  | line
  | none
deriving DecidableEq, Repr, Inhabited

/-- C23 7.23.2p5 -/
inductive Orientation where
  | unset
  | byte
  | wide
deriving DecidableEq, Repr, Inhabited

/-- A stream (C23 7.23.1p2, 7.23.2, 7.23.3). -/
structure Stream where
  /-- The number of its file among `Data.contents`. -/
  file : Nat
  canRead : Bool
  canWrite : Bool
  isAppending : Bool := false
  isBinary : Bool := false
  buffering : Buffering := .full
  orientation : Orientation := .unset
  /-- The file position indicator: how many bytes are in front of it. -/
  position : Nat := 0
  isAtEnd : Bool := false
  hasError : Bool := false
  /-- What was pushed back, the last one first, as bytes or as wide characters (C23 7.23.7.10p2). -/
  pushed : List Nat := []
  /-- Bytes that were written and haven't been given on, and where the first one of them belongs. -/
  unwritten : Array UInt8 := #[]
  start : Nat := 0
  /-- Whether the last operation has written; none behind a positioning, `fflush` and the end of the file (C23 7.23.5.3p7). -/
  wrote : Option Bool := none
  /-- Whether nothing was done with it, so that `setvbuf` can still be called (C23 7.23.5.6p2). -/
  isFresh : Bool := true
  isOpen : Bool := true
  /-- A file that is removed when the stream is closed (C23 7.23.4.3p2). -/
  isTemporary : Bool := false
deriving Repr, Inhabited

/-- How far the sorting of an array is: the elements in front of `next` are in order, and that with this number is put in between them. -/
structure Sorting where
  base : Pointer
  size : Nat
  count : Nat
  /-- The function that compares, its type, and what else it gets (C23 K.3.6.4.3p5/4). -/
  compare : Value
  type : Ty
  context : Option Value := none
  next : Nat
  /-- The element belongs in front of `high`, and not in front of `low`. -/
  low : Nat
  high : Nat
  middle : Nat := 0
  /-- One to which it has compared equal. -/
  equal : Option Nat := none
  /-- How often the array had been written when the function was called. -/
  version : Nat := 0
  /-- What the function returns that sorts. -/
  result : Value := .nothing
deriving Repr, Inhabited

/-- How far the search for an element is. -/
structure Searching where
  key : Pointer
  base : Pointer
  size : Nat
  compare : Value
  type : Ty
  context : Option Value := none
  low : Nat
  high : Nat
  middle : Nat := 0
  found : Option Nat := none
  version : Nat := 0
deriving Repr, Inhabited

/-- What a function of the library has to do when one of the program returns that it has called. -/
inductive Task where
  /-- The functions that were registered are called one after the other, and then the program ends (C23 7.24.5.4p3). -/
  | exiting (status : Int)
  | quickExiting (status : Int)
  /-- An array is sorted (C23 7.24.6.3). -/
  | sorting (own : Sorting)
  /-- An element is looked for in an array (C23 7.24.6.2). -/
  | searching (own : Searching)
  /-- `call_once` has called its function, for a flag by the storage instance and the place there (C23 7.28.2.1p2). -/
  | once (flag : Nat × Nat)
  /-- A handler for a signal has been called (C23 7.14.2.1p3), by `abort` or by `raise`. -/
  | signal (number : Nat) (isAbort : Bool)
  /-- A handler for a violated constraint has been called, and the function returns this (C23 K.3.6.2.1p3). -/
  | constraint (result : Value)
  /-- A thread begins with this function and this argument, and that has returned (C23 7.28.5.1p2/1, 7.28.5.1p3). -/
  | beginning (function argument : Value)
  | returned
  /-- A thread ends: the destructors of its specific storage are called, in so many rounds at most, for the keys that are left in this one (C23 7.28.5.5p2, 7.28.5.5p3). `count` is how many keys there were when that began. -/
  | ending (result : Int) (rounds : Nat) (keys : List Nat) (count : Nat)
  /-- It waits for a mutex, as long as that takes or up to a time (C23 7.28.4.4, 7.28.4.5). -/
  | locking (mutex : Nat) (deadline : Option Int)
  /-- It waits for a condition, and then for the mutex; `isOdd` where it goes on for no reason (C23 7.28.3.5, 7.28.3.6). -/
  | awaiting (condition mutex : Nat) (deadline : Option Int) (isOdd : Bool)
  /-- It waits for the end of a thread, whose result goes to a place (C23 7.28.5.6). -/
  | joining (thread : Nat) (result : Pointer)
  /-- It waits for a time (C23 7.28.5.7), or a signal has ended that when so much of the time was left, which goes to a place (C23 7.28.5.7p2). -/
  | sleeping (deadline : Int) (remaining : Pointer)
  | awakened (left : Int) (remaining : Pointer)
  /-- A handler has been called for a signal that came from outside, with the floating-point environment as it was before (C23 5.2.2.4p5). -/
  | interrupted (number : Nat) (environment : Environment)
  /-- Another thread runs the function for a flag (C23 7.28.2.1p2/2). -/
  | other (flag : Nat × Nat)
  /-- What is returned is no matter, and the value is this one. -/
  | returning (value : Value)
deriving Repr, Inhabited

/-- The environment of a call of `setjmp` (C23 7.13.1p3/4). -/
structure Jump where
  thread : Nat
  /-- The execution of the function that has called it, and where that was. -/
  activation : Nat
  evaluation : Option Evaluation
  next : List Next
  /-- How often its objects had been written (C23 7.13.3.1p3). -/
  versions : List (Nat × Nat)
deriving Repr, Inhabited

/-- C23 7.28.4. -/
structure Mutex where
  /-- What it was made for (C23 7.28.4.3p2). -/
  kind : Int
  /-- The thread that has locked it, and how often. -/
  owner : Option Nat := none
  depth : Nat := 0
  /-- What all that have unlocked it give to the next one that locks it (C23 7.28.4.4p2/3). -/
  message : Atomics.Message := {}
  isThere : Bool := true
deriving Repr, Inhabited

/-- C23 7.28.3: the threads that are blocked on it. -/
structure Condition where
  waiting : List Nat := []
  isThere : Bool := true
deriving Repr, Inhabited

/-- What is left of a thread that has ended, and whether anybody can still join it (C23 7.28.5.6p2). -/
structure Past where
  result : Option Int := none
  message : Atomics.Message := {}
  isGone : Bool := false
deriving Repr, Inhabited

/-- How far a flag of `call_once` is. -/
inductive Once where
  | running (thread : Nat)
  | over (message : Atomics.Message)
deriving Repr, Inhabited

/-- Everything that the library remembers. -/
structure Data where
  /-- `errno` of each thread that has no object for it in the program (C23 7.5p2/5). -/
  errors : Std.HashMap Nat Int := {}
  /-- The locale of each category by its name; `"C"` at the start of a program (C23 7.11.2p4). -/
  locale : LocaleCategory → String := fun _ => "C"
  /-- The files by their names, and what each has, by its number. The first three are what the standard streams are connected with. -/
  names : Std.HashMap String Nat := {}
  contents : Array (Array UInt8) := #[#[], #[], #[]]
  streams : Array Stream := #[]
  /-- The storage instances of the `FILE` objects that functions of the library have made, with the numbers of their streams. -/
  handles : Std.HashMap Nat Nat := {}
  /-- What `ftell` has returned for a file, by the number of that (C23 7.23.9.2p4). -/
  told : Std.HashMap Nat (List Nat) := {}
  /-- The functions of `atexit` and `at_quick_exit`, the last one first. -/
  atExit : List Value := []
  atQuickExit : List Value := []
  /-- Whether the program is ending already (C23 7.24.5.4p2/3, 7.24.5.7p2/3). -/
  isExiting : Bool := false
  /-- The handlers of the signals that aren't treated in the default way; none for one that is ignored. -/
  handlers : Std.HashMap Nat (Option Value) := {}
  /-- The signals whose handlers are running, the last one first. -/
  handling : List Nat := []
  /-- What `rand` goes on from. -/
  random : Nat := 1
  /-- Where `strtok` goes on (C23 7.26.5.9p4/4). -/
  token : Option Pointer := none
  /-- Objects that the library makes for what it returns a pointer to, by what they are for. -/
  own : Std.HashMap String Nat := {}
  /-- The name by which the program was started (C23 5.2.2.3.2p2/7). -/
  program : String := "program"
  /-- The environment of the program (C23 7.24.5.6). -/
  environment : List (String × String) := []
  /-- The time in nanoseconds since the beginning of the epoch, and the processor time that the program has used, each time that somebody asks. -/
  clock : Nat → Int := fun count => 1767225600 * 1000000000 + 1000000 * count
  processor : Nat → Int := fun count => 1000000 * count
  asked : Nat := 0
  /-- Where `setjmp` was called (C23 7.13.2.1p2). -/
  jumps : Array Jump := #[]
  /-- The handler for violated constraints (C23 K.3.6.1). -/
  constraint : Option Value := none
  /-- How many names `tmpnam` has given. -/
  made : Nat := 0
  /-- The time that threads have spent with one another and with waiting, in nanoseconds. -/
  passed : Int := 0
  /-- By the numbers that the objects of the program have. -/
  mutexes : Std.HashMap Nat Mutex := {}
  conditions : Std.HashMap Nat Condition := {}
  /-- How many mutexes and conditions there have been. -/
  identified : Nat := 0
  past : Std.HashMap Nat Past := {}
  onces : Std.HashMap (Nat × Nat) Once := {}
  /-- The keys of thread-specific storage with their destructors, none for one that was deleted; and the values by the thread and the key (C23 7.28.6). -/
  keys : Array (Option Value) := #[]
  specific : Std.HashMap (Nat × Nat) Value := {}
deriving Inhabited

abbrev OfLibrary : LibraryTypes := ⟨Task, Data⟩

abbrev LibraryRun := Run OfLibrary

/-- What holds where a function of the library is called. -/
structure Context where
  types : Types
  program : Program
  /-- What the pragmas say there. -/
  pragmas : Pragmas := {}

/-- What a function of the library can use: what doesn't change, and the state. -/
abbrev Lib := ReaderT Context LibraryRun

def types : Lib Types := return (← read).types
def profile : Lib Profile := return (← read).types.profile
def program : Lib Program := return (← read).program

def inMemory {α : Type} (own : InMemory α) : Lib α := fun _ => Machine.inMemory own

def data : Lib Data := fun _ state => pure (state.data, state)

def modifyData (change : Data → Data) : Lib Unit := fun _ state => pure ((), { state with data := change state.data })

/-- This function touches something of the library that isn't protected against other threads, as the paragraph says (C23 7.1.4p5/1). -/
def alone (name clause : String) (paragraph : Nat) (isWrite : Bool := true) : Lib Unit := inMemory (Memory.noteLibrary name isWrite clause paragraph)

/-- Whether anything of what the library keeps is another one. The time that somebody has asked for counts, too, for the next one gets another one. -/
def isOtherData (a b : Data) : Bool :=
  let categories : List LocaleCategory := [.collate, .ctype, .monetary, .numeric, .time]
  let isSameStream (x y : Stream) : Bool :=
    x.file = y.file && x.position = y.position && x.pushed = y.pushed && x.wrote = y.wrote && x.isOpen = y.isOpen && x.isAtEnd = y.isAtEnd && x.hasError = y.hasError && x.unwritten = y.unwritten
  categories.any (fun own => a.locale own ≠ b.locale own) || a.random ≠ b.random || a.token ≠ b.token || a.made ≠ b.made || a.asked ≠ b.asked || a.names.size ≠ b.names.size || a.contents ≠ b.contents
    || a.streams.size ≠ b.streams.size || !((a.streams.zip b.streams).all fun (x, y) => isSameStream x y) || a.atExit ≠ b.atExit || a.atQuickExit ≠ b.atQuickExit || a.constraint ≠ b.constraint || a.keys ≠ b.keys || a.identified ≠ b.identified
    || a.errors.fold (fun differs thread n => differs || b.errors[thread]? ≠ some n) false || b.errors.fold (fun differs thread n => differs || a.errors[thread]? ≠ some n) false

/-- The locale that holds for a category (C23 7.11.2p2/3). -/
def localeOf (category : LocaleCategory) : Lib Locale := do
  alone "locale" "7.11.2" 5 false
  let name := (← data).locale category
  return ((← profile).library.locales.find? fun own => own.name = name || own.others.contains name).getD .c

def onThread {α : Type} (own : LibraryRun α) : Lib α := fun _ => own

def environment : Lib Environment := return (← onThread Machine.thread).environment

def raise (flags : Floating.Exceptions) : Lib Unit := onThread (Machine.raise flags)

/-- The direction of rounding for a function that a pragma counts for, as Tables 7.1 and 7.2 have them (C23 7.6.3p4, 7.6.4p2): that of the pragma, or else that of the environment. -/
def directionFor (isDecimal : Bool) : Lib Floating.Direction := do
  let (pragmas, environment) := ((← read).pragmas, ← environment)
  return if isDecimal then pragmas.decimalRounding.getD environment.decimalRounding else pragmas.rounding.getD environment.rounding

/-- The same with what the implementation chooses. -/
def modeFor (isDecimal : Bool) : Lib Floating.Mode := do
  let own := (← profile).floating
  return { direction := ← directionFor isDecimal, isTinyBefore := own.isTinyBefore, isNanNegative := own.isNanNegative }

/-! ## Arguments and results -/

/-- What a parameter of a function of the library can be in Lean. -/
class Argument (α : Type) where
  of : Value → Lib α

instance : Argument Int where
  of
    | .integer n => pure n
    | _ => unsupported "7.1.4" 1

instance : Argument Nat where
  of
    | .integer n => pure n.toNat
    | _ => unsupported "7.1.4" 1

instance : Argument Number where
  of
    | .floating x => pure x
    | _ => unsupported "7.1.4" 1

instance : Argument (Number × Number) where
  of
    | .complex a b => pure (a, b)
    | _ => unsupported "7.1.4" 1

instance : Argument Pointer where
  of
    | .pointer own => pure own
    | .nullptr => return { address := (← profile).storage.null }
    | _ => unsupported "7.1.4" 1

instance : Argument Value := ⟨pure⟩

/-- What a function can return. -/
class Result (α : Type) where
  of : α → Lib Value

instance : Result Unit := ⟨fun _ => pure .nothing⟩
instance : Result Int := ⟨fun n => pure (.integer n)⟩
instance : Result Nat := ⟨fun n => pure (.integer n)⟩
instance : Result Bool := ⟨fun own => pure (truthValue own)⟩
instance : Result Number := ⟨fun x => pure (.floating x)⟩
instance : Result (Number × Number) := ⟨fun (a, b) => pure (.complex a b)⟩
instance : Result Pointer := ⟨fun own => pure (.pointer own)⟩
instance : Result Value := ⟨pure⟩

/-- A null pointer where there is none. -/
instance : Result (Option Pointer) where
  of
    | some own => pure (.pointer own)
    | none => return nullPointer (← profile)

abbrev Implementation := List (Value × Ty) → Lib (Outcome OfLibrary)

/-- The arguments behind those that a function names, each with its type. -/
structure Rest where
  arguments : List (Value × Ty)

/-- A Lean function as one of the library. -/
class Callable (α : Type) where
  call : α → Implementation

instance {α : Type} [Result α] : Callable (Lib α) := ⟨fun own _ => do return .returned (← Result.of (← own))⟩
instance : Callable (Lib (Outcome OfLibrary)) := ⟨fun own _ => own⟩

instance {α β : Type} [Argument α] [Callable β] : Callable (α → β) where
  call own arguments :=
    match arguments with
    | (first, _) :: rest => do Callable.call (own (← Argument.of first)) rest
    | [] => unsupported "7.1.4" 1

instance {β : Type} [Callable β] : Callable (Rest → β) where
  call own arguments := Callable.call (own ⟨arguments⟩) []

/-- A function of the library with its name. -/
abbrev Entry := String × Implementation

def entry {α : Type} [Callable α] (name : String) (own : α) : Entry := (name, Callable.call own)

/-! ## Objects of the program -/

def isNull (pointer : Pointer) : Lib Bool := return !isTrue (← profile) (.pointer pointer)

def null : Lib Pointer := return { address := (← profile).storage.null }

/-- The value of an object of a type that a pointer points to. -/
def load (pointer : Pointer) (type : Ty) : Lib Value := do
  let value ← inMemory (Memory.load (← types) pointer none type)
  if let .pointer own := value then inMemory (Memory.checkUsable own)
  return value

def store (pointer : Pointer) (type : Ty) (value : Value) : Lib Unit := do
  inMemory (Memory.store (← types) pointer none type value)

/-- The object right behind this one, in an array of its type. -/
def element (pointer : Pointer) (type : Ty) (number : Int) : Lib Pointer := do
  inMemory (Memory.move pointer (number * (← types).size type))

/-- The member of a structure of the library by its name, with its type. -/
def member (pointer : Pointer) (tag name : String) : Lib (Pointer × Ty) := do
  let types ← types
  let some number := types.tags.records.findIdx? fun own => own.tag = some tag && own.members.isSome | unsupported "7.1.2" 1
  let some own := findMember types.profile types.tags noLengths deepest number name | unsupported "7.1.2" 1
  return ({ pointer with address := pointer.address + own.offset / types.profile.integers.byteBits, range := none }, own.member.type)

def loadMember (pointer : Pointer) (tag name : String) : Lib Value := do
  let (own, type) ← member pointer tag name
  load own type

def storeMember (pointer : Pointer) (tag name : String) (value : Value) : Lib Unit := do
  let (own, type) ← member pointer tag name
  store own type.unqualified value

/-! ## Arrays and strings -/

/-- So many bytes at a pointer, which have to be there (C23 7.1.4p1/3, 7.26.1p1/4). Also for none of them the pointer has to be a valid one (C23 7.26.1p3/2). -/
def readArray (pointer : Pointer) (count : Nat) : Lib (List Byte) := do
  if ← isNull pointer then undefined "7.1.4" 1
  let (number, offset) ← inMemory (Memory.locate pointer count)
  inMemory (Memory.checkAccess (← types) pointer number offset count .unsignedChar false)
  inMemory (Memory.readBytes number offset count)

/-- The same as numbers, as if each had the type `unsigned char` (C23 7.26.1p4). One that nobody has set has any value (C23 6.2.6.1p5). -/
def numbersOf (bytes : List Byte) : Lib (List UInt8) :=
  bytes.mapM fun byte => do
    match byte with
    | .value own => return own
    | .pointer own number =>
      if let .storage instance_ := own.origin then inMemory (Memory.expose instance_)
      return (Byte.pointer own number).number?.getD 0
    | .indeterminate => return UInt8.ofNat (← ask "6.2.6.1" 5 256)

def readCharacters (pointer : Pointer) (count : Nat) : Lib (List UInt8) := do
  numbersOf (← readArray pointer count)

/-- Bytes go into an array of characters. -/
def writeArray (pointer : Pointer) (bytes : List Byte) : Lib Unit := do
  if ← isNull pointer then undefined "7.1.4" 1
  let (number, offset) ← inMemory (Memory.locate pointer bytes.length)
  inMemory (Memory.checkAccess (← types) pointer number offset bytes.length .unsignedChar true)
  inMemory (Memory.writeBytes number offset bytes)
  modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify number fun own =>
    if own.declared.isSome then own else { own with effective := Memory.without own.effective offset bytes.length } } }

def writeCharacters (pointer : Pointer) (all : List UInt8) : Lib Unit := writeArray pointer (all.map .value)

/-- How many bytes can be looked at from a pointer on. -/
def room (pointer : Pointer) : Lib Nat := do
  if ← isNull pointer then undefined "7.1.4" 1
  let (number, offset) ← inMemory (Memory.locate pointer 0)
  let some own := (← get).memory.storages[number]? | undefined "6.2.4" 2
  let here := own.bytes.size - offset
  return match (Memory.settle pointer true).range with
    | some (start, length) => min here (start + length - pointer.address)
    | none => here

/-- The string that a pointer points to, without its null character (C23 7.1.1p1), or its first characters, when it has more than `most`. An array without a null character is none. -/
def stringAt (pointer : Pointer) (most : Option Nat := none) : Lib (List UInt8) := do
  let count ← room pointer
  let limit := match most with
    | some most => min most count
    | none => count
  let (number, offset) ← inMemory (Memory.locate pointer 0)
  let bytes ← inMemory (Memory.readBytes number offset limit)
  let rec go : List Byte → List UInt8 → Lib (List UInt8)
    | [], found =>
      -- C23 7.1.4p1/3
      if most.any (· ≤ count) then pure found.reverse else undefined "7.1.4" 1
    | byte :: rest, found => do
      let n ← match byte with
        | .value own => pure own
        | byte => pure ((← numbersOf [byte]).headD 0)
      if n = 0 then return found.reverse else go rest (n :: found)
  let found ← go bytes []
  inMemory (Memory.checkAccess (← types) pointer number offset (min limit (found.length + 1)) .char false)
  return found

/-- A string with its null character goes into an array (C23 7.1.1p1). -/
def writeString (pointer : Pointer) (text : List UInt8) : Lib Unit := writeCharacters pointer (text ++ [0])

/-- The text that some bytes are. -/
def textOf (bytes : List UInt8) : String := (String.fromUTF8? ⟨bytes.toArray⟩).getD (String.ofList (bytes.map fun byte => Char.ofNat byte.toNat))

def bytesOfText (text : String) : List UInt8 := text.toUTF8.toList

/-- The wide string that a pointer points to, without its null wide character (C23 7.1.1p4). -/
def wideStringAt (pointer : Pointer) (most : Option Nat := none) : Lib (List Int) := do
  let type : Ty := .integer (← profile).integers.wideCharacters
  let count := (← room pointer) / (← types).size type
  let rec go : Nat → Pointer → List Int → Lib (List Int)
    | 0, _, found => if most.any (· ≤ count) then pure found.reverse else undefined "7.1.4" 1
    | fuel + 1, own, found => do
      let .integer n ← load own type | unsupported "7.1.1" 4
      if n = 0 then return found.reverse else go fuel { own with address := own.address + (← types).size type } (n :: found)
  go (match most with | some most => min most count | none => count) pointer []

def writeWide (pointer : Pointer) (units : List Int) : Lib Unit := do
  let type : Ty := .integer (← profile).integers.wideCharacters
  let size := (← types).size type
  for (unit, at_) in units.zipIdx do
    store (← inMemory (Memory.move pointer (at_ * size))) type (.integer unit)

/-- Whether two arrays share some bytes: a copy from the one to the other is undefined then, but for the functions that say otherwise (C23 7.26.2.1p2/2). -/
def overlap (a b : Pointer) (countA countB : Nat) : Bool :=
  a.address < b.address + countB && b.address < a.address + countA

/-! ## Errors and storage of the library -/

/-- The number of an error by its name (C23 7.5p2). -/
def errorNumber (name : String) : Lib Int := do
  return (((← profile).library.errors.find? fun (own, _, _) => own = name).map fun (_, number, _) => (number : Int)).getD 1

/-- Where `errno` of this thread is, when the program has an object for it. -/
def errnoAt : Lib (Option Pointer) := do
  let some number := (← program).objects.findIdx? fun own => own.name = "__iso_errno" | return none
  match (← onThread Machine.thread).objects[number]? with
  | some storage => return some (← inMemory (Memory.start storage))
  | none => return none

def setErrno (n : Int) : Lib Unit := do
  match ← errnoAt with
  | some pointer => store pointer .int (.integer n)
  | none =>
    let current := (← get).current
    modifyData fun data => { data with errors := data.errors.insert current n }

/-- C23 7.5p2/5 -/
def fail (name : String) : Lib Unit := do setErrno (← errorNumber name)

/-- An object of the library itself, with these bytes, to which it returns a pointer. The one before for the same thing is over (C23 7.26.6.3p4/3). -/
def ownObject (name : String) (type : Ty) (bytes : List Byte) : Lib Pointer := do
  let types ← types
  if let some before := (← data).own[name]? then inMemory (Memory.release before)
  let alignment := ((types.extent type).map (·.alignment)).getD 1
  let number ← inMemory (Memory.allocate types bytes.toArray alignment { address := 0, bytes := #[], duration := .static, declared := some type })
  modifyData fun data => { data with own := data.own.insert name number }
  inMemory (Memory.start number)

def ownString (name : String) (text : List UInt8) : Lib Pointer :=
  ownObject name (.array .char (.known (text.length + 1))) ((text ++ [0]).map .value)

/-- Nothing of the program may change an object of the library, by this paragraph. -/
def makeReadOnly (own : Pointer) (clause : String) (paragraph : Nat) : Lib Unit := do
  if let .storage number := own.origin then
    modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify number fun own => { own with readOnly := some ⟨clause, paragraph⟩ } } }

/-- A structure of the library with some values for its members. -/
def structureOf (tag : String) (members : List (String × Value)) : Lib Value := do
  let types ← types
  let some number := types.tags.records.findIdx? fun own => own.tag = some tag && own.members.isSome | unsupported "7.1.2" 1
  let mut bytes : Array Byte := .replicate (types.size (.record number)) .indeterminate
  for (name, value) in members do
    let some own := findMember types.profile types.tags noLengths deepest number name | unsupported "7.1.2" 1
    match writePart types.profile types.tags bytes { type := own.member.type, offset := own.offset, bits := own.member.bits } value with
    | some new => bytes := new
    | none => unsupported "7.1.2" 1
  return .bytes bytes.toList

end IsoC.Library
