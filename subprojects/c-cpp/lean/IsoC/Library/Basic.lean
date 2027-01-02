import IsoC.Headers.Reserved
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

/-- A stream (C23 7.23.1p2, 7.23.2, 7.23.3, 7.23.2p1/1, 7.23.2p1/2, 7.23.2p2/1, 7.23.2p3/1, 7.23.2p3/2, 7.23.2p4/1, 7.23.3p1/4). -/
structure Stream where
  /-- The number of its file among `Data.contents`. -/
  file : Nat
  /-- The paragraph by which nobody knows where it is, for an element could not be read or written whole (C23 7.23.8.1p2/4, 7.23.8.2p2/4). -/
  lost : Option Place := none
  canRead : Bool
  canWrite : Bool
  isAppending : Bool := false
  isBinary : Bool := false
  buffering : Buffering := .full
  orientation : Orientation := .unset
  /-- The locale whose encoding its file has, which it gets with its orientation for wide characters (C23 7.23.2p6/1, 7.23.3p10). -/
  encoding : Option String := none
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
  /-- The array that `setvbuf` was given: its storage instance, its place there, and its size, which says when it is full (C23 7.23.5.6p2/5). -/
  array : Option (Nat × Nat × Nat) := none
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
  /-- What the array had when the function was called, and how often it had been written. -/
  content : Nat × Array Byte := (0, #[])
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
  count : Nat := 0
  content : Nat × Array Byte := (0, #[])
  /-- The same of the key, for `bsearch_s` (C23 K.3.6.4.1p3/1). -/
  keyContent : Nat × Array Byte := (0, #[])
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

/-- The environment of a call of `setjmp` (C23 7.13.1p3/4, 7.13.1p3/5). -/
structure Jump where
  /-- The object that it was called with: its storage instance, and the place there. -/
  object : Nat × Nat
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
  /-- What all that have unlocked it give to the next one that locks it (C23 7.28.4.4p2/3, 7.28.4.1p1/1, 7.28.4.1p1/2). -/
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

/-- The three ways in which a signal is treated (C23 7.14.2.1p2). -/
inductive Handling where
  | default
  | ignored
  | calls (handler : Value)
deriving Repr, Inhabited

/-- Everything that the library remembers. -/
structure Data where
  /-- `errno` of each thread that has no object for it in the program (C23 7.5p2/5). -/
  errors : Std.HashMap Nat Int := {}
  /-- The locale of each category by its name; `"C"` at the start of a program (C23 7.11.2p4/1 to 7.11.2p4/3). -/
  locale : LocaleCategory → String := fun _ => "C"
  /-- The files by their names, and what each has, by its number. The first three are what the standard streams are connected with. -/
  names : Std.HashMap String Nat := {}
  contents : Array (Array UInt8) := #[#[], #[], #[]]
  streams : Array Stream := #[]
  /-- Whether the three standard streams go to an interactive device (C23 5.2.2.4p7). -/
  isInteractive : Bool := false
  /-- The storage instances of the `FILE` objects that functions of the library have made, with the numbers of their streams. -/
  handles : Std.HashMap Nat Nat := {}
  /-- What `ftell` has returned for a file that a text stream has open, and what `fgetpos` has stored, by the number of the file, each with the position that it stands for (C23 7.23.9.2p4, 7.23.9.3p2/1, 7.23.9.4p2/3). -/
  told : Std.HashMap Nat (List (Int × Nat)) := {}
  /-- Whether `mblen`, `mbtowc`, `wctomb` and `wctomb_s` have a conversion state that another locale has left behind (C23 7.24.8.1p2, K.3.6.5.1p1/5). -/
  isStale : String → Bool := fun _ => false
  /-- The functions of `atexit` and `at_quick_exit`, the last one first. -/
  atExit : List Value := []
  atQuickExit : List Value := []
  /-- Whether the program is ending already (C23 7.24.5.4p2/3, 7.24.5.7p2/3). -/
  isExiting : Bool := false
  /-- How the signals are treated for which the program has said it. -/
  handlers : Std.HashMap Nat Handling := {}
  /-- The signals whose handlers are running, the last one first. -/
  handling : List Nat := []
  /-- The signals that don't come as long as a handler is running, with the signal of that, and those that have come meanwhile (C23 7.14.2.1p3/1). -/
  held : List (Nat × List Nat) := []
  delayed : List Nat := []
  /-- What `rand` goes on from (C23 7.24.3.2p2/3). -/
  random : Nat := 1
  /-- Where `strtok` goes on (C23 7.26.5.9p4/4), and the thread that has begun with the string (C23 7.26.5.9p2/3). -/
  token : Option Pointer := none
  tokenThread : Option Nat := none
  /-- For conversion states by the storage instance and the place there: whether they were used for a conversion to wide characters, and in which locale (C23 7.31.6.1p3/4). -/
  shifts : Std.HashMap (Nat × Nat) (Bool × String) := {}
  /-- What `wcstok` and the like have stored last in an object of the program, by the storage instance and the place there. -/
  sequences : Std.HashMap (Nat × Nat) Value := {}
  /-- The locales for which `wctype` and `wctrans` have given each of their values (C23 7.32.2.3.2p2/2, 7.32.3.2.2p2/2). -/
  described : Std.HashMap (Bool × Nat) (List String) := {}
  /-- Files that can't be read or written from a place on, by their numbers: reading or writing there is an error (C23 7.23.7.1p3/3, 7.23.7.3p3/2). -/
  readFails : List (Nat × Nat) := []
  writeFails : List (Nat × Nat) := []
  /-- The keys that were deleted while some threads were calling destructors, with the destructor and these threads (C23 7.28.6.2p3). -/
  deleted : List (Nat × Value × List Nat) := []
  /-- Those of them that are still keys for a thread. -/
  left : List (Nat × Nat × Value) := []
  /-- Objects that the library makes for what it returns a pointer to, by what they are for. -/
  own : Std.HashMap String Nat := {}
  /-- The name by which the program was started (C23 5.2.2.3.2p2/7). -/
  program : String := "program"
  /-- The environment of the program: which names it has comes from outside, and nothing in C changes it (C23 7.24.5.6p2/2, K.3.6.3.1p7/1). -/
  environment : List (String × String) := []
  /-- The pointers that `%p` has written (C23 7.23.6.3p12/42). -/
  shown : List Pointer := []
  /-- How far from the exact result a mathematical function with a symmetry was for an argument without its sign, in units that count away from zero (C23 F.10.1p3). -/
  distances : List ((String × List Floating.Number) × Int) := []
  /-- The time in nanoseconds since the beginning of the epoch, that of a clock that never goes back, which here begins with the program (C23 7.29.2.6p3/2, 7.29.2.6p3/4), and the processor time that the program or one of its threads has used (C23
  7.29.2.1p3/1, 7.29.2.6p3/5), each time that somebody asks, and none where nobody knows it. -/
  clock : Nat → Option Int := fun count => some (1767225600 * 1000000000 + 1000000 * count)
  /-- C23 7.29.2.6p3/2, 7.29.2.6p3/4 -/
  monotonic : Nat → Option Int := fun count => some (1000000 * count)
  /-- C23 7.29.2.6p3/5 -/
  processor : Option Nat → Nat → Option Int := fun _ count => some (1000000 * count)
  /-- The last time of the clock that never goes back that somebody was told (C23 7.29.2.6p3/3). -/
  latest : Option Int := none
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

/-- What this library leaves to do and what it keeps. -/
abbrev OfLibrary : LibraryTypes := ⟨Task, Data⟩

/-- What the machine does with this library. -/
abbrev LibraryRun := Run OfLibrary

/-- What holds where a function of the library is called. -/
structure Context where
  types : Types
  program : Program
  /-- What the pragmas say there. -/
  pragmas : Pragmas := {}
  /-- Which function it is, and the real numbers among its arguments. -/
  name : String := ""
  numbers : List Number := []

/-- What a function of the library can use: what doesn't change, and the state (C23 7.1.4p6). -/
abbrev Lib := ReaderT Context LibraryRun

/-- The types of the program, its profile, and the program itself. -/
def types : Lib Types := return (← read).types
def profile : Lib Profile := return (← read).types.profile
def program : Lib Program := return (← read).program

/-- Something that is done in the memory. -/
def inMemory {α : Type} (own : InMemory α) : Lib α := fun _ => Machine.inMemory own

/-- What the library keeps. -/
def data : Lib Data := fun _ state => pure (state.data, state)

/-- What the library keeps becomes something else. -/
def modifyData (change : Data → Data) : Lib Unit := fun _ state => pure ((), { state with data := change state.data })

/-- This function touches something of the library that isn't protected against other threads, as the paragraph says (C23 7.1.4p5/1, 7.1.4p4, 7.1.4p5/3). -/
def alone (name clause : String) (paragraph : Nat) (isWrite : Bool := true) : Lib Unit := inMemory (Memory.noteLibrary name isWrite clause paragraph)

/-- Whether anything of what the library keeps is another one. The time that somebody has asked for counts, too, for the next one gets another one. -/
def isOtherData (a b : Data) : Bool :=
  let categories : List LocaleCategory := [.collate, .ctype, .monetary, .numeric, .time]
  let isSameStream (x y : Stream) : Bool :=
    x.file = y.file && x.position = y.position && x.pushed = y.pushed && x.wrote = y.wrote && x.isOpen = y.isOpen && x.isAtEnd = y.isAtEnd && x.hasError = y.hasError && x.unwritten = y.unwritten
  categories.any (fun own => a.locale own ≠ b.locale own) || a.random ≠ b.random || a.token ≠ b.token || a.made ≠ b.made || a.asked ≠ b.asked || a.names.size ≠ b.names.size || a.contents ≠ b.contents
    || a.streams.size ≠ b.streams.size || !((a.streams.zip b.streams).all fun (x, y) => isSameStream x y) || a.atExit ≠ b.atExit || a.atQuickExit ≠ b.atQuickExit || a.constraint ≠ b.constraint || a.keys ≠ b.keys || a.identified ≠ b.identified
    || a.errors.fold (fun differs thread n => differs || b.errors[thread]? ≠ some n) false || b.errors.fold (fun differs thread n => differs || a.errors[thread]? ≠ some n) false

/-- The locale with this name. -/
def localeCalled (name : String) : Lib Locale := return ((← profile).library.locales.find? fun own => own.name = name || own.others.contains name).getD .c

/-- The locale that holds for a category (C23 7.11.2p2/3, 7.11.2p2/4 to 7.11.2p2/8, 7.11.2p5/1, 7.11.2p5/2). -/
def localeOf (category : LocaleCategory) : Lib Locale := do
  alone "locale" "7.11.2" 5 false
  localeCalled ((← data).locale category)

/-- Something that the machine does. -/
def onThread {α : Type} (own : LibraryRun α) : Lib α := fun _ => own

/-- The floating-point environment of this thread (C23 7.6.1p3). -/
def environment : Lib Environment := return (← onThread Machine.thread).environment

/-- Raises floating-point exceptions. -/
def raise (flags : Floating.Exceptions) : Lib Unit := onThread (Machine.raise flags)

/-- The direction of rounding for a function that a pragma counts for, which the call says (C23 7.6.3p4/2, 7.6.4p2/3): that of the pragma, or else that of the environment. -/
def directionFor (isDecimal : Bool) : Lib Floating.Direction := do
  let (pragmas, environment) := ((← read).pragmas, ← environment)
  return environment.direction pragmas isDecimal

/-- The same with what the implementation chooses. -/
def modeFor (isDecimal : Bool) : Lib Floating.Mode := do
  let own := (← profile).floating
  return { direction := ← directionFor isDecimal, isTinyBefore := own.isTinyBefore, isNanNegative := own.isNanNegative }

/-! ## Arguments and results -/

/-- What a parameter of a function of the library can be in Lean (C23 7.1.4p1/2). -/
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

/-- A function of the library: what it does with its arguments, each with its type. -/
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

/-- A Lean function by the name that it has in C. -/
def entry {α : Type} [Callable α] (name : String) (own : α) : Entry := (name, Callable.call own)

/-! ## Objects of the program -/

/-- Whether a pointer is a null pointer (C23 6.3.3.3p3). -/
def isNull (pointer : Pointer) : Lib Bool := return !isTrue (← profile) (.pointer pointer)

/-- A null pointer. -/
def null : Lib Pointer := return { address := (← profile).storage.null }

/-- The value of an object of a type that a pointer points to. -/
def load (pointer : Pointer) (type : Ty) : Lib Value := do
  let value ← inMemory (Memory.load (← types) pointer none type)
  if let .pointer own := value then inMemory (Memory.checkUsable own)
  return value

/-- An object that a pointer points to gets a value. -/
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

/-- The value of a member of a structure, by the tag and the name of the member. -/
def loadMember (pointer : Pointer) (tag name : String) : Lib Value := do
  let (own, type) ← member pointer tag name
  load own type

/-- Such a member gets a value. -/
def storeMember (pointer : Pointer) (tag name : String) (value : Value) : Lib Unit := do
  let (own, type) ← member pointer tag name
  store own type.unqualified value

/-! ## Arrays and strings -/

/-- How many bytes can be looked at from a pointer on. -/
def room (pointer : Pointer) : Lib Nat := do
  if ← isNull pointer then critical "7.1.4" 1
  let (number, offset) ← inMemory (Memory.locate pointer 0)
  let some own := (← get).memory.storages[number]? | critical "6.2.4" 2
  let here := own.bytes.size - offset
  return match (Memory.settle pointer true).range with
    | some (start, length) => min here (start + length - pointer.address)
    | none => here

/-- A function goes on behind the last element of an array: those of <string.h> and those for wide strings have a sentence of their own for that (C23 7.26.1p1/4, 7.31.4.1p1/3), and the others that for all arrays (C23 7.1.4p1/3, L.2p2/13). -/
def beyond {α : Type} : Lib α := do
  let clause := ((Headers.functions[(← read).name]?).map (·.place.clause)).getD ""
  if clause.startsWith "7.26." then critical "7.26.1" 1 else if clause.startsWith "7.31.4." then critical "7.31.4.1" 1 else critical "7.1.4" 1

/-- Whether an array has so many bytes from a pointer on, as a function asks for (C23 7.1.4p1/3). -/
def checkLength (pointer : Pointer) (count : Nat) : Lib Unit := do if (← room pointer) < count then beyond

/-- So many bytes at a pointer, which have to be there (C23 7.1.4p1/3, L.2p2/10). Also for none of them the pointer has to be a valid one (C23 7.26.1p3/2, 7.26.1p3/1, 7.26.1p3/3). -/
def readArray (pointer : Pointer) (count : Nat) : Lib (List Byte) := do
  if ← isNull pointer then critical "7.1.4" 1
  checkLength pointer count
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
    | .partly own known _ => return own ||| (UInt8.ofNat (← ask "6.2.6.1" 5 256) &&& (known ^^^ 255))

/-- So many bytes from a pointer on. -/
def readCharacters (pointer : Pointer) (count : Nat) : Lib (List UInt8) := do
  numbersOf (← readArray pointer count)

/-- Bytes go into an array of characters (C23 7.1.4p5/2, L.2p2/10). -/
def writeArray (pointer : Pointer) (bytes : List Byte) : Lib Unit := do
  if ← isNull pointer then critical "7.1.4" 1
  checkLength pointer bytes.length
  let (number, offset) ← inMemory (Memory.locate pointer bytes.length)
  inMemory (Memory.checkAccess (← types) pointer number offset bytes.length .unsignedChar true)
  inMemory (Memory.writeBytes number offset bytes)
  modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify number fun own =>
    if own.declared.isSome then own else { own with effective := Memory.without own.effective offset bytes.length } } }

/-- Bytes go into an array. -/
def writeCharacters (pointer : Pointer) (all : List UInt8) : Lib Unit := writeArray pointer (all.map .value)

/-- The string that a pointer points to, without its null character (C23 7.1.1p1/1, 7.1.1p1/3, 7.1.1p1/4), or its first characters, when it has more than `most`. An array without a null character is none (C23 7.23.6.2p8/48 to
7.23.6.2p8/50). -/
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
      if most.any (· ≤ count) then pure found.reverse else beyond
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

/-- A text as bytes. -/
def bytesOfText (text : String) : List UInt8 := text.toUTF8.toList

/-- The wide string that a pointer points to, without its null wide character (C23 7.1.1p4/1 to 7.1.1p4/3, 7.1.1p3). -/
def wideStringAt (pointer : Pointer) (most : Option Nat := none) : Lib (List Int) := do
  let type : Ty := .integer (← profile).integers.wideCharacters
  let count := (← room pointer) / (← types).size type
  let rec go : Nat → Pointer → List Int → Lib (List Int)
    | 0, _, found => if most.any (· ≤ count) then pure found.reverse else beyond
    | fuel + 1, own, found => do
      let .integer n ← load own type | unsupported "7.1.1" 4
      if n = 0 then return found.reverse else go fuel { own with address := own.address + (← types).size type } (n :: found)
  go (match most with | some most => min most count | none => count) pointer []

/-- Wide characters go into an array. -/
def writeWide (pointer : Pointer) (units : List Int) : Lib Unit := do
  let type : Ty := .integer (← profile).integers.wideCharacters
  let size := (← types).size type
  checkLength pointer (units.length * size)
  for (unit, at_) in units.zipIdx do
    store (← inMemory (Memory.move pointer (at_ * size))) type (.integer unit)

/-- Whether two arrays share some bytes: a copy from the one to the other is undefined then, but for the functions that say otherwise (C23 7.26.2.1p2/2). -/
def overlap (a b : Pointer) (countA countB : Nat) : Bool :=
  a.address < b.address + countB && b.address < a.address + countA

/-! ## Errors and storage of the library -/

/-- Functions that see one thing of the library each: a sequence of calls begins with a pointer and goes on with what the call before has stored (C23 7.31.4.6.8p3/2, K.3.7.4.1p5/3, K.3.9.3.3.1p5/3). `what` is the object of the program for it, and `value` what it has now. -/
def checkSequence (what : Pointer) (value : Value) (place : Place) : Lib Unit := do
  let key ← inMemory (Memory.locate what 1)
  let plain : Value → Value := fun value => match value with | .pointer own => .pointer { origin := own.origin, address := own.address } | other => other
  if ((← data).sequences[key]?).any fun before => before ≠ plain value then throw (Stop.undefined place)
  if ((← data).sequences[key]?).isNone then throw (Stop.undefined place)

/-- What such an object has after a call. -/
def noteSequence (what : Pointer) (value : Value) : Lib Unit := do
  let key ← inMemory (Memory.locate what 1)
  let plain : Value := match value with | .pointer own => .pointer { origin := own.origin, address := own.address } | other => other
  modifyData fun data => { data with sequences := data.sequences.insert key plain }

/-- The number of an error by its name (C23 7.5p2). -/
def errorNumber (name : String) : Lib Int := do
  return (((← profile).library.errors.find? fun (own, _, _) => own = name).map fun (_, number, _) => (number : Int)).getD 1

/-- Where `errno` of this thread is, when the program has an object for it (C23 7.5p2/5). -/
def errnoAt : Lib (Option Pointer) := do
  let some number := (← program).objects.findIdx? fun own => own.name = "__iso_errno" | return none
  match (← onThread Machine.thread).objects[number]? with
  | some storage => return some (← inMemory (Memory.start storage))
  | none => return none

/-- C23 7.5p3/1, K.3.1.3p1 -/
def setErrno (n : Int) : Lib Unit := do
  match ← errnoAt with
  | some pointer => store pointer .int (.integer n)
  | none =>
    let current := (← get).current
    modifyData fun data => { data with errors := data.errors.insert current n }

/-- C23 7.5p2/5 -/
def fail (name : String) : Lib Unit := do setErrno (← errorNumber name)

/-- An object of the library itself, with these bytes, to which it returns a pointer. Nobody can use the one before for the same thing any more, by this paragraph. -/
def ownObject (name : String) (type : Ty) (bytes : List Byte) (place : Place := ⟨"7.1.4", 1⟩) : Lib Pointer := do
  let types ← types
  if let some before := (← data).own[name]? then
    modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify before fun own => { own with closed := some place } } }
  let alignment := ((types.extent type).map (·.alignment)).getD 1
  let number ← inMemory (Memory.allocate types bytes.toArray alignment { address := 0, bytes := #[], duration := .static, declared := some type })
  modifyData fun data => { data with own := data.own.insert name number }
  inMemory (Memory.start number)

def ownString (name : String) (text : List UInt8) (place : Place := ⟨"7.1.4", 1⟩) : Lib Pointer :=
  ownObject name (.array .char (.known (text.length + 1))) ((text ++ [0]).map .value) place

/-- A result of which the text only says that it is greater than 0, not less than 0, less than 0, or another one than 0: which one it is nobody knows, by this paragraph. -/
def positive (clause : String) (paragraph : Nat) : Lib Int := return 1 + (← ask clause paragraph (2 ^ 31 - 1))
def notNegative (clause : String) (paragraph : Nat) : Lib Int := return (1 + (← ask clause paragraph (2 ^ 31)) : Int) % 2 ^ 31
def negative (clause : String) (paragraph : Nat) : Lib Int := return -1 - (← ask clause paragraph (2 ^ 31))
def notZero (clause : String) (paragraph : Nat) : Lib Int := do
  let n : Int := ← ask clause paragraph (2 ^ 32 - 1)
  return if n < 2 ^ 31 - 1 then n + 1 else 2 ^ 31 - 2 - n

/-- WEOF: −1 as a value of `wint_t` (C23 7.31.1p4/4, 7.31.1p4/5). -/
def wideEnd : Lib Int := do
  let integers := (← profile).integers
  return if integers.isSigned integers.wideOrEnd then -1 else integers.greatestOf integers.wideOrEnd

/-- Nobody may use an object of the library behind the end of the thread that has asked for it, by this paragraph. -/
def untilEnd (own : Pointer) (clause : String) (paragraph : Nat) : Lib Unit := do
  if let .storage number := own.origin then
    let current := (← get).current
    modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify number fun own => { own with reader := some (current, ⟨clause, paragraph⟩) } } }

/-- Nothing of the program may change an object of the library, by this paragraph. -/
def makeReadOnly (own : Pointer) (clause : String) (paragraph : Nat) : Lib Unit := do
  if let .storage number := own.origin then
    modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify number fun own => { own with readOnly := some ⟨clause, paragraph⟩ } } }

/-- A structure of the library with some values for its members. -/
def structureOf (tag : String) (members : List (String × Value)) : Lib Value := do
  let types ← types
  let some number := types.tags.records.findIdx? fun own => own.tag = some tag && own.members.isSome | unsupported "7.1.2" 1
  let mut bytes : Array Byte := .replicate (types.size (.record number)) .unspecified
  for (name, value) in members do
    let some own := findMember types.profile types.tags noLengths deepest number name | unsupported "7.1.2" 1
    match writePart types.profile types.tags bytes { type := own.member.type, offset := own.offset, bits := own.member.bits } value with
    | some new => bytes := new
    | none => unsupported "7.1.2" 1
  return .bytes bytes.toList

end IsoC.Library
