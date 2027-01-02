import IsoC.Environment
import IsoC.Memory

/-!
# The abstract machine

C23 5.2.2.4, 6.2.4, 6.8 and 6.9.2: a run of a program in small steps. A state has the objects, and for each thread the functions that were called and haven't returned. A step does one thing that could be seen: it reads or writes an object, calls a
function, or goes on to the next statement. What the text leaves unspecified is asked, and what has no meaning stops with its paragraph.

What a function of the library does is no matter of this file: `Library` says it.
-/

namespace IsoC

/-- What the library keeps: `Task` is what is left to do of a function that has called back, and `Data` is everything that it remembers between two calls. -/
structure LibraryTypes where
  Task : Type
  Data : Type

/-- What comes next in a function, the innermost first. -/
inductive Next where
  | statements (own : List Statement)
  /-- The end of a block and of the lifetimes of its objects (C23 6.2.4p6). -/
  | leave (number : Nat) (objects : List Nat)
  /-- The end of the body of a loop (C23 6.8.6.1p3, 6.8.6.3p1). -/
  | loop (condition step : Option Expr) (body : Statement) (since : Option Nat)
  /-- Behind the step of a loop: its condition is next (C23 6.8.6.1p3/1, 6.8.6.2p1). -/
  | test (condition step : Option Expr) (body : Statement) (since : Option Nat)
  | endSwitch
deriving Repr, Inhabited

/-- What the value of a full expression is for. -/
inductive Purpose where
  | discard
  | choose (whenTrue whenFalse : Statement)
  | again (condition step : Option Expr) (body : Statement) (since : Option Nat)
  | select (cases : List (Int × Nat)) (default : Option Nat) (body : Statement)
  | return_
  /-- How many elements the array has to have that a parameter points to (C23 6.7.7.4p6/2). -/
  | atLeast (parameter : Nat) (element : Ty)
deriving Repr, Inhabited

/-- A side effect that is still to come: an object gets a value (C23 6.5.17.1p3/4). -/
structure Pending where
  /-- What the value comes from, and where it goes to (C23 5.2.2.5p14). -/
  sources : List Nat := []
  number : Nat
  /-- What is sequenced before it. -/
  before : List Nat
  place : Operand
  type : Ty
  value : Value
deriving Repr, Inhabited

/-- A full expression that is being evaluated (C23 6.8.1p4/1). -/
structure Evaluation where
  expression : Expr
  purpose : Purpose
  events : List Touched := []
  pending : List Pending := []
  /-- How many evaluations there have been. -/
  count : Nat := 0
  /-- Objects with temporary lifetime, which are over with it (C23 6.2.4p8/3). -/
  temporaries : List Nat := []
deriving Repr, Inhabited

/-- One execution of a function of the program (C23 5.3.4p1/1, 6.2.4p6/2). -/
structure Activation where
  /-- Its number among all of them, which `longjmp` asks for (C23 7.13.2.1p2). -/
  id : Nat
  function : Nat
  /-- The storage instances of its objects, as far as they exist. -/
  objects : Array (Option Nat)
  lengths : Array (Option Nat)
  /-- The arguments behind the named parameters, and their types (C23 7.16.1p3). -/
  more : List (Nat × Ty) := []
  /-- The addresses of the objects that `va_start` or `va_copy` has made ready in it, and that wait for `va_end` (C23 7.16.2.1p1/4). -/
  lists : List Nat := []
  /-- Whether its type says what it does, so that it is watched (C23 6.7.13.8.1); and whether it is the second evaluation of a call, by which one sees whether that is idempotent. -/
  property : Property := .none
  isSecond : Bool := false
  /-- Its arguments, with their types where there are no parameters for them, as long as it is watched. -/
  arguments : List Value := []
  others : List Ty := []
  evaluation : Option Evaluation := none
  next : List Next := []
  /-- The types of the arguments for its parameters, each with the lengths that it has at the call, as far as it has any that were computed (C23 6.7.7.3p6/2). -/
  passed : List (Option Ty) := []
deriving Repr, Inhabited

inductive Frame (Task : Type) where
  | program (own : Activation)
  /-- A function of the library that waits for one of the program. -/
  | library (task : Task)

/-- What one can see of a run from outside (C23 5.2.2.4p6/6, 3.5p1/2). -/
inductive Observation where
  /-- An access to an object by an lvalue with a volatile type: where, and which value it had or got. Each time that the value of one is taken, or one is stored, is an access (C23 6.7.4.1p8/4, 5.2.2.4p2/1, 5.2.2.4p6/2, 6.7.4.1p8/1). -/
  | volatile (isWrite : Bool) (address : Nat) (value : Value)
  /-- Bytes that went to a stream, by its name. -/
  | output (stream : String) (bytes : List UInt8)
deriving Repr, Inhabited

structure Thread (L : LibraryTypes) where
  stack : List (Frame L.Task) := []
  environment : Environment := {}
  /-- The storage instances of the objects with thread storage duration, by the numbers of these (C23 6.2.4p4). -/
  objects : Std.HashMap Nat Nat := {}

/-- What a call that is watched has found. -/
structure Found (L : LibraryTypes) where
  activation : Nat
  data : L.Data
  environment : Environment
  /-- How much could be seen from outside. -/
  observed : Nat
  /-- How many questions there had been. -/
  asked : Nat
  /-- Whether somebody may look at the floating-point environment behind it. -/
  accesses : Bool

/-- A call that is over and has stored something: a second evaluation has to come to the same (C23 6.7.13.8.1p8/1 to 6.7.13.8.1p8/3). -/
structure Repeated where
  function : Nat
  arguments : List Value
  others : List Ty
  result : Value
  /-- The number of the first question of the first one: the second one gets the same answers. -/
  asked : Nat
deriving Inhabited

structure State (L : LibraryTypes) where
  memory : Memory := {}
  threads : Array (Thread L) := #[{}]
  /-- The thread that takes the next step, and how many it can still take before it is asked who goes on. Something that other threads can see makes it none. -/
  current : Nat := 0
  turn : Nat := 0
  /-- Whether no thread will ever go on. -/
  isStuck : Bool := false
  /-- The storage instances of the objects with static storage duration, and of those that a literal shares with another one. -/
  objects : Array Nat := #[]
  literals : Std.HashMap Nat Pointer := {}
  /-- The storage instances of literals that other ones can share. -/
  shareable : List Nat := []
  /-- The addresses of the functions. -/
  functions : Array Nat := #[]
  /-- How many executions of functions there have been. -/
  activations : Nat := 0
  /-- The last one first. -/
  observed : List Observation := []
  /-- The status with which the program has ended (C23 7.24.5.4p5). -/
  ended : Option Int := none
  /-- For calls that are watched: what they found, the one to do again, and what that returned. -/
  found : List (Found L) := []
  repeated : Option Repeated := none
  second : Option Value := none
  data : L.Data

instance (L : LibraryTypes) [Inhabited L.Data] : Inhabited (State L) := ⟨{ data := default }⟩

/-- What the machine does: it can ask, and it can stop. -/
abbrev Run (L : LibraryTypes) := StateT (State L) Open

/-- What a function of the library comes to. -/
inductive Outcome (L : LibraryTypes) where
  | returned (value : Value)
  /-- It calls a function, with the types of the arguments, and goes on with what that returns. -/
  | calls (function : Value) (type : Ty) (arguments : List Value) (task : L.Task)
  /-- The stack is another one from here on, as behind `longjmp`, or there is none any more. -/
  | jumped
  /-- It waits until the library says that this can go on. -/
  | waits (task : L.Task)
  /-- It makes a thread, which begins with this, and returns. -/
  | starts (task : L.Task) (value : Value)

/-- The functions that a program uses and doesn't define. -/
structure Library (L : LibraryTypes) where
  /-- By its name, with the types of its arguments. None for a name that the library doesn't have. -/
  call : Types → Program → Pragmas → String → Option (List (Value × Ty) → Run L (Outcome L))
  resume : Types → Program → L.Task → Value → Run L (Outcome L)
  /-- What happens when `main` returns (C23 5.2.2.3.4p1). -/
  exit : Types → Program → Int → Run L (Outcome L)
  /-- A signal with this number comes from outside (C23 7.14.2.1p3). -/
  receive : Types → Program → Nat → Run L (Outcome L) := fun _ _ _ => pure .jumped
  /-- Whether what a thread waits for is there. -/
  isReady : State L → Nat → L.Task → Bool := fun _ _ _ => true
  /-- Some time goes by. -/
  pass : State L → State L := id
  /-- So much of it that a thread can go on that waits for a time. None if there is no such one. -/
  idle : State L → Option (State L) := fun _ => none
  /-- Whether something is another one than before that the library remembers, as a stream, the locale, or what `rand` goes on from. All of it counts as objects (C23 6.7.13.8.1p4/6). -/
  isChanged : L.Data → L.Data → Bool := fun _ _ => false
  /-- The names of the objects that the library defines. -/
  objects : List String := []
  /-- The strings of the environment, for a `main` with a parameter for it (C23 5.2.2.3.2p1/7). -/
  settings : List (List UInt8) := []
  /-- What the library has of its own, when a program starts. -/
  initial : L.Data

/-- Everything that a run never changes. -/
structure Setup (L : LibraryTypes) where
  types : Types
  program : Program
  library : Library L

namespace Machine

variable {L : LibraryTypes}

/-- Something that is done in the memory. -/
def inMemory {α : Type} (own : InMemory α) : Run L α := fun state choices =>
  let memory := state.memory
  let state := { state with memory := {} }
  match own memory choices with
    | .ok ((value, memory), choices) => .ok ((value, { state with memory }), choices)
    | .error why => .error why

/-- The thread that runs. -/
def thread : Run L (Thread L) := fun state => pure ((state.threads[state.current]?).getD {}, state)

/-- That thread becomes something else. -/
def modifyThread (change : Thread L → Thread L) : Run L Unit :=
  modify fun state => { state with threads := state.threads.modify state.current change }

/-- The execution of a function that is on top. -/
def activation : Run L Activation := do
  match (← thread).stack with
  | .program own :: _ => return own
  | _ => unsupported "5.2.2.4" 3

/-- The execution of a function that runs becomes something else. -/
def modifyActivation (change : Activation → Activation) : Run L Unit :=
  modifyThread fun thread => match thread.stack with
    | .program own :: rest => { thread with stack := .program (change own) :: rest }
    | _ => thread

/-- Raises floating-point exceptions of this thread (C23 7.6.1p3). -/
def raise (flags : Floating.Exceptions) : Run L Unit :=
  modifyThread fun thread => { thread with environment := thread.environment.raise flags }

/-- The exceptions of an operation with these operands. Where an implementation doesn't say that every NaN that signals is heard, it treats one as a quiet NaN or as what it is (C23 F.2.2p3/3, F.2.2p6). -/
def raiseFor (profile : Profile) (pragmas : Pragmas) (operands : List Value) (flags : Floating.Exceptions) : Run L Unit := do
  let isSignaling : Value → Bool
    | .floating x | .imaginary x => x.isSignaling
    | .complex x y => x.isSignaling || y.isSignaling
    | _ => false
  if flags.invalid && pragmas.accesses && !profile.floating.signalsNans && operands.any isSignaling then
    if (← ask "F.2.2" 3 2) = 1 then return ← raise { flags with invalid := false }
  raise flags

/-- A product of complex numbers, or a quotient whose divisor is one, can raise exceptions that have nothing to do with the result (C23 G.5.2p5). -/
def raiseSpurious (pragmas : Pragmas) (operator : Binary) (a b : Value) : Run L Unit := do
  let isOpen := match operator, a, b with
    | .multiply, .complex .., .complex .. | .divide, _, .complex .. => pragmas.accesses
    | _, _, _ => false
  if isOpen then raise (.ofBits (← ask "G.5.2" 5 32))

/-- Execution comes to a part of the program that is for looking at the floating-point environment, or to one that isn't. Coming from the one kind to the other one, nobody knows the flags (C23 7.6.2p2/9, 7.6.3p3/4). -/
def pass (accesses : Bool) (usual : Floating.Direction := .toNearest) : Run L Unit := do
  let environment := (← thread).environment
  -- C23 7.6.2p2/7: a part that isn't for it runs with the default modes only.
  if !accesses && !environment.isFound && (environment.rounding ≠ usual || environment.decimalRounding ≠ .toNearest) then undefined "7.6.2" 2
  if accesses ≠ environment.isObserved then
    modifyThread fun thread => { thread with environment := { thread.environment with isObserved := accesses, unknown := if accesses then .all else thread.environment.unknown } }

/-- The direction of rounding for an operation in a type (C23 7.6.3p4/2). -/
def direction (pragmas : Pragmas) (type : Ty) : Run L Floating.Direction :=
  return (← thread).environment.direction pragmas ((type.correspondingReal.map (·.isDecimal)).getD false)

/-! ## Types with lengths -/

/-- A type with the lengths that its arrays have in this execution (C23 6.7.7.3p5). -/
def resolved (lengths : Array (Option Nat)) : Ty → Ty
  | .array element (.computed number) => .array (resolved lengths element) (match lengths[number]?.bind id with | some count => .known count | none => .computed number)
  | .array element length => .array (resolved lengths element) length
  | .pointer to => .pointer (resolved lengths to)
  | .qualified own type => .qualified own (resolved lengths type)
  | .atomic type => .atomic (resolved lengths type)
  | own => own

/-- A type with the lengths that its arrays have got in this execution (C23 6.7.7.3p5). -/
def typeHere (type : Ty) : Run L Ty := do
  if type.isVariablyModified then return resolved (← activation).lengths type else return type

def sizeOf (setup : Setup L) (type : Ty) : Run L Nat := do
  match setup.types.extent (← typeHere type) with
  | some own => return own.size
  -- A length that no execution has computed comes from a type of which it never will be (C23 6.2.7p3/7).
  | none => if type.isVariablyModified then undefined "6.2.7" 3 else undefined "6.5.4.5" 1

/-! ## Operators that touch nothing -/

/-- C23 6.5.7p8, 6.5.9p5, 6.5.10p8 -/
def pointerTo (number : Nat) : Run L Pointer := inMemory (Memory.start number)

/-- Whether the arrays in two types that have to be compatible are as long in the one as in the other, where both lengths are known by now (C23 6.7.7.3p6/2). Those of the parameters of a function are no matter: in its type they aren't said
(C23 6.7.7.3p5/1). -/
def sameLengths (fuel : Nat) (a b : Ty) : Bool :=
  match fuel, a.unqualified, b.unqualified with
  | fuel + 1, .array x n, .array y m => (match n, m with | .known n, .known m => n = m | _, _ => true) && sameLengths fuel x y
  | fuel + 1, .pointer x, .pointer y | fuel + 1, .atomic x, .atomic y | fuel + 1, .function x .., .function y .. => sameLengths fuel x y
  | _, _, _ => true

/-- Any integer, where nobody knows which one (C23 F.4p1). -/
def anyInteger (setup : Setup L) (type : Ty) (clause : String) (paragraph : Nat) : Run L Value := do
  match setup.types.tags.integer type with
  | some own =>
    let profile := setup.types.profile.integers
    return .integer (profile.least own + (← ask clause paragraph (2 ^ profile.width own)))
  | none => unsupported clause paragraph

/-- A value in another type (C23 6.3, 6.3.3.3p1/1, 6.3.3.3p1/2, 6.3.3.3p2, 6.3.3.3p4/1, 6.3.3.3p5/1, 6.3.3.3p6/1, 6.3.3.3p6/3, 6.3.3.3p6/4, 6.3.3.3p7/1, 6.3.3.3p7/3 to 6.3.3.3p7/5, 6.3.3.3p8/1, 6.3.3.4p1, 7.17.6p2, F.4p1/2). -/
def convert (setup : Setup L) (from_ to : Ty) (pragmas : Pragmas) (value : Value) : Run L Value := do
  let (profile, tags) := (setup.types.profile, setup.types.tags)
  match value, to.nonAtomic with
  -- C23 6.3.2.2p1, 6.3.3.3p4
  | .pointer own, .integer .bool => inMemory (Memory.checkUsable own); return truthValue (isTrue profile value)
  | .nullptr, .integer .bool => return truthValue false
  | .nullptr, .nullptr => return .nullptr
  | _, .nullptr => return .nullptr
  | .nullptr, .pointer _ => return nullPointer profile
  | .pointer own, .pointer target =>
    if isTrue profile value = false then return value
    inMemory (Memory.checkUsable own)
    match own.origin, target with
    -- C23 6.3.3.3p8
    | .function _, .function .. => return value
    | .function _, _ | _, .function .. => if profile.translation.castsFunctions then return value else undefined "6.3.3.3" 8
    | _, _ =>
      let target ← typeHere target
      if let some wanted := setup.types.extent target then
        -- C23 6.3.3.3p7/2
        if wanted.alignment ≠ 0 && own.address % wanted.alignment ≠ 0 then undefined "6.3.3.3" 7
      let isSame := match from_.referenced with
        | some source => tags.compatibleUnqualified source target
        | none => true
      -- As a pointer to another type it is for all of its storage again (TS 6010 6.1.2.1p10).
      return .pointer (if isSame then own else { own with range := none })
  | .pointer own, other =>
    let some type := tags.integer other | unsupported "6.3.3.3" 6
    -- C23 6.3.3.3p6, TS 6010 6.2.1.2p4
    if let .storage number := own.origin then inMemory (Memory.expose number)
    if let .either one second := own.origin then
      inMemory (Memory.expose one)
      inMemory (Memory.expose second)
    let n := if isTrue profile value then profile.storage.ofAddress own.address else 0
    if profile.integers.represents type n then return .integer n
    if profile.integers.width type < 8 * profile.storage.pointer.1 then undefined "6.3.3.3" 6
    return .integer (← (convertInteger profile.integers type n : Except Stop Int))
  | .integer n, .pointer _ =>
    -- C23 6.3.3.3p5, TS 6010 6.2.1.2p2
    let address := profile.storage.toAddress n
    if address = profile.storage.null then return nullPointer profile
    return .pointer { address, origin := ← inMemory (Memory.ownerOf address), based := if (← get).memory.restrictions.isSome then [0] else [] }
  | value, other =>
    if from_.isFloating || to.isFloating then pass pragmas.accesses profile.floating.usual
    let (result, flags) ← (convertArithmetic profile tags (← direction pragmas (if other.isFloating then other else from_)) from_ other value : Except Stop _)
    let result ← match result with
      | some own => pure (some (← (nearOf profile profile.floating.conversionAccuracy other (own, flags) : Open _)).1)
      | none => pure none
    -- Whether a number with a fraction raises something on its way to an integer nobody knows (C23 F.4p1/4).
    let isQuiet ← if pragmas.accesses && flags.inexact && !other.isFloating then ask "F.4" 1 2 else pure 0
    raiseFor profile pragmas [value] (if isQuiet = 1 then {} else flags)
    match result with
    | some own => return own
    | none => anyInteger setup other "F.4" 1

/-- An operand that is a value. What a function returned that had nothing to return isn't any (C23 6.9.2p13, 6.3.3.2p1/1). -/
def valueOf : Operand → Run L Value
  | .value .nothing => undefined "6.9.2" 13
  | .value own => return own
  | _ => unsupported "6.5.1" 1

/-- An operand that is an integer. -/
def integerOf (own : Operand) : Run L Int := do
  match ← valueOf own with
  | .integer n => return n
  | _ => unsupported "6.5.1" 1

def pointerOf (own : Operand) : Run L Pointer := do
  match ← valueOf own with
  | .pointer own => return own
  | _ => unsupported "6.5.1" 1

/-- The storage instance of an object that is declared, and that nothing defines (C23 6.9.1p5). -/
def notThere : Nat := 2 ^ 62

/-- A pointer that goes so many bytes on. One that points to no element of an array has no result, not even for 0 (C23 6.5.7p9/5). -/
def addTo (pointer : Pointer) (distance : Int) : Run L Pointer := do
  match pointer.origin with
  | .none | .function _ => throw (.undefined ⟨"6.5.7", 9⟩)
  | _ => inMemory (Memory.move pointer distance)

/-- The result of an operator that touches nothing but its operands (C23 6.5, L.2p2/7). -/
def compute (setup : Setup L) (operator : Operator) (operands : List Operand) : Run L Operand := do
  let (profile, tags) := (setup.types.profile, setup.types.tags)
  match operator, operands with
  | .object (.static number) _, _ =>
    if ((setup.program.objects[number]?).map (·.isThread)).getD false then
      match (← thread).objects[number]? with
      | some storage => return .place (← pointerTo storage)
      | none => unsupported "6.2.4" 4
    if let some own := (← get).literals[number]? then return .place own
    match (← get).objects[number]? with
    -- C23 6.9.1p5/2
    | some storage => if storage = notThere then critical "6.9.1" 5 else return .place (← pointerTo storage)
    | none => unsupported "6.2.4" 3
  | .object (.automatic number) _, _ =>
    match ((← activation).objects[number]?).bind id with
    | some storage => return .place (← pointerTo storage)
    -- The declaration of an array with a variable length hasn't been reached (C23 6.2.4p7/1).
    | none => critical "6.2.4" 2
  | .function number _, _ => return .function number
  | .indirect type, [own] =>
    let pointer ← pointerOf own
    if type.isFunction then
      match pointer.origin with
      | .function number => return .function number
      | _ => critical "6.5.4.3" 4
    if !isTrue profile (.pointer pointer) then critical "6.5.4.3" 4
    let type ← typeHere type
    match setup.types.extent type with
    | some extent =>
      inMemory (Memory.checkAlignment setup.types pointer type)
      let _ ← inMemory (Memory.locate pointer (max 1 extent.size))
      return .place { Memory.settle pointer true with range := some (pointer.address, extent.size) }
    | none => inMemory (Memory.checkUsable pointer); return .place pointer
  | .member part isFlexible padding location, [.place at_ _ beside] =>
    let bits := profile.integers.byteBits
    let address := at_.address + part.offset / bits
    let inner := beside ++ padding.map fun (start, length) => (at_.address + start, length)
    match part.bits with
    | some width =>
      let range := match location with
        | some (start, length) => some (at_.address + start, length)
        | none => at_.range
      return .place { at_ with address, range } (some (part.offset % bits, width)) inner
    | none =>
      let length ← if isFlexible then
          match at_.origin with
          | .storage number =>
            let found : Option Storage := (← get).memory.storages[number]?
            -- As many elements as there is room for, and where there is none nobody can use it (C23 6.7.3.2p20/5, 6.7.3.2p20/6).
            let element := max 1 (match part.type with | .array element _ => setup.types.size element | _ => 1)
            pure ((found.map fun own => own.address + own.bytes.size - address).getD 0 / element * element)
          | _ => pure 0
        else pure (setup.types.size part.type)
      return .place { at_ with address, range := some (address, length) } none inner
  | .part part, [own] =>
    match ← valueOf own with
    | .bytes bytes =>
      match readPart profile tags bytes.toArray part (setup.types.size part.type) with
      | .value own => return .value own
      | .noValue => .value <$> inMemory (Memory.anyValue setup.types part.type)
    | _ => unsupported "6.5.3.4" 3
  | .address _, [.place at_ ..] => return .value (.pointer at_)
  | .address _, [.function number] => return .value (.pointer { origin := .function number, address := (← get).functions[number]?.getD 0 })
  | .decay _, [.place at_ ..] => return .value (.pointer at_)
  | .convert from_ to pragmas, [own] => return .value (← convert setup from_ to pragmas (← valueOf own))
  | .unary operator type, [own] => return .value (← (unaryValue profile tags operator type (← valueOf own) : Except Stop Value))
  | .binary operator type pragmas, [a, b] =>
    if type.isFloating then pass pragmas.accesses profile.floating.usual
    let (a, b) := (← valueOf a, ← valueOf b)
    let result ← (binaryValue profile tags (← direction pragmas type) operator type a b : Except Stop _)
    let (value, flags) ← (nearOf profile (if operator.isComparison then 0 else profile.floating.accuracy) type result : Open _)
    raiseFor profile pragmas [a, b] flags
    raiseSpurious pragmas operator a b
    return .value value
  | .fused type isProductNegative isSummandNegative pragmas, [a, b, c] =>
    pass pragmas.accesses profile.floating.usual
    let (.floating real, .floating a, .floating b, .floating c) := (type, ← valueOf a, ← valueOf b, ← valueOf c) | unsupported "6.5.1" 8
    let (x, flags) := Floating.fusedMultiplyAdd (profile.format real) (profile.mode (← direction pragmas type)) (if isProductNegative then a.negate else a) b (if isSummandNegative then c.negate else c)
    if pragmas.accesses && Floating.isOpenProduct a b c then
      if (← ask "F.10.11.1" 1 2) = 1 then raise { invalid := true }
    raiseFor profile pragmas [.floating a, .floating b, .floating c] flags
    return .value (.floating x)
  | .advance isBack element, [pointer, by_] =>
    let pointer ← pointerOf pointer
    let n ← integerOf by_
    let size ← sizeOf setup element
    return .value (.pointer (← addTo pointer ((if isBack then -n else n) * size)))
  | .distance element, [a, b] =>
    let n ← inMemory (Memory.difference (← pointerOf a) (← pointerOf b) (← sizeOf setup element))
    -- C23 6.5.7p10/3
    if !profile.integers.represents profile.integers.differences n then undefined "6.5.7" 10
    return .value (.integer n)
  | .compare operator, [a, b] =>
    let (x, y) := (← pointerOf a, ← pointerOf b)
    if operator = .equal || operator = .unequal then
      return .value (truthValue ((← inMemory (Memory.isEqual x y)) == (operator = .equal)))
    return .value (truthValue (operator.holds (some (← inMemory (Memory.order x y)))))
  | .sizeOf type, _ => return .value (.integer (← sizeOf setup type))
  | .choose clause paragraph, _ => return .value (.integer (← ask clause paragraph 2))
  | .complex _, [a, b] =>
    match ← valueOf a, ← valueOf b with
    | .floating a, .floating b => return .value (.complex a b)
    | _, _ => unsupported "7.3.9.3" 1
  | .truth isNot, [own] => return .value (truthValue (isTrue profile (← valueOf own) != isNot))
  | .forget, _ => return .value .nothing
  | .kill, [own] => return own
  | .agree a b, [own] => if sameLengths deepest (← typeHere a) (← typeHere b) then return own else undefined "6.7.7.3" 6
  | .unwrap, [own] =>
    match ← valueOf own with
    | .imaginary x => return .value (.floating x)
    | _ => unsupported "G.2" 3
  | .rotate, [own] =>
    match ← valueOf own with
    | .floating x => return .value (.imaginary x)
    | _ => unsupported "G.2" 3
  | .stop why, _ => throw why
  | _, _ => unsupported "6.5.1" 1

/-- What the operators of C are for the order in which they are evaluated (C23 F.8.2p1/2). -/
def operators (setup : Setup L) : Operators Operator Operand where
  order
    | .initialize .. => .oneByOne
    | _ => .free
  holds
    | .value own => isTrue setup.types.profile own
    | _ => true
  isSequencePoint
    | .call .. | .atomic .. | .initialize .. | .lengths _ => true
    | _ => false
  isAction
    | .load _ | .assign .. | .update .. | .call .. | .atomic .. | .initialize .. | .keep _ | .lengths _ => true
    -- What sets flags and looks at the modes is a side effect like others, and has its sequence points, when the program may see that (C23 F.8.2p1/2, 7.6.2p2).
    | .binary _ type pragmas => pragmas.accesses && type.isFloating
    | .convert from_ to pragmas => pragmas.accesses && (from_.isFloating || to.isFloating)
    | .fused _ _ _ pragmas => pragmas.accesses
    | _ => false
  isApart own := own = .kill

/-- Something is done with operands that come from these loads, and the result has what its result comes from (C23 5.2.2.5p14/9). -/
def withSources {α : Type} (sources : List Nat) (own : Run L α) : Run L (α × List Nat) := do
  if (← get).memory.shared.isNone then return (← own, [])
  modify fun state => { state with memory := { state.memory with sources } }
  let result ← own
  let sources := (← get).memory.sources
  modify fun state => { state with memory := { state.memory with sources := [] } }
  return (result, sources)

/-! ## Operators that touch an object -/

/-- The bits that an lvalue designates, from the address 0 on. -/
def bitsOf (setup : Setup L) (pointer : Pointer) (bits : Option (Nat × Nat)) (type : Ty) : Nat × Nat :=
  let byteBits := setup.types.profile.integers.byteBits
  match bits with
  | some (first, width) => (pointer.address * byteBits + first, width)
  | none => (pointer.address * byteBits, setup.types.size type * byteBits)

/-- The expression that is evaluated becomes something else. -/
def modifyEvaluation (change : Evaluation → Evaluation) : Run L Unit :=
  modifyActivation fun own => { own with evaluation := own.evaluation.map change }

/-- An evaluation touches an object. Where it is unsequenced with another one that touches the same, and one of them is a side effect, the program has no meaning (C23 6.5.1p2). -/
def touch (setup : Setup L) (pointer : Pointer) (bits : Option (Nat × Nat)) (type : Ty) (isSideEffect : Bool) (before : List Nat) (number : Option Nat := none) : Run L Nat := do
  let some own := (← activation).evaluation | unsupported "6.5.1" 2
  let (start, size) := bitsOf setup pointer bits type
  let event : Touched := { number := number.getD own.count, start, size, isSideEffect }
  if isUnsequenced own.events before event then undefined "6.5.1" 2
  modifyEvaluation fun own => { own with events := event :: own.events, count := if number.isNone then own.count + 1 else own.count }
  return event.number

/-- Something has happened that other threads can see: one of them can be next (C23 5.2.2.5p1). -/
def pause : Run L Unit := modify fun state => { state with turn := 0, memory := { state.memory with changes := state.memory.changes + 1 } }

/-- Something that one sees from outside (C23 5.2.2.4p6). -/
def observe (own : Observation) : Run L Unit := do
  pause
  modify fun state => { state with observed := own :: state.observed }

/-- Whether the value of a part of an expression goes to an operator `*` above it, as it is, converted or moved, or to a function of the library: then an object is referred to by it, or an argument has an invalid value (C23 L.2p2/2, L.2p2/7,
L.2p2/10). `path` is where the part is. -/
def isForObject (program : Program) (own : Expr) (isFor : Bool) : (path : List Nat) → Bool
  | [] => isFor
  | step :: path =>
    let inner (operands : List Expr) (isFor : Bool) : Bool := match operands[step]? with
      | some own => isForObject program own isFor path
      | none => isFor
    match own with
    | .node operator operands =>
      inner operands (match operator, operands with
        | .indirect type, _ => !type.isFunction
        | .convert .., _ | .advance .., _ => isFor && step = 0
        | .call .., .done (.value (.pointer { origin := .function number, .. })) _ :: _ | .call .., .node (.address _) [.node (.function number _) _] :: _ => 0 < step && (program.functions[number]?).any (·.body.isNone)
        | _, _ => false)
    | .branch a b c => inner [a, b, c] (isFor && 0 < step)
    | .comma a b => inner [a, b] (isFor && step = 1)
    | .after _ rest => inner [rest] isFor
    | _ => isFor

/-- The value of an object by an lvalue (C23 6.3.3.1p2). -/
def load (setup : Setup L) (pointer : Pointer) (bits : Option (Nat × Nat)) (type : Ty) (path : List Nat := []) : Run L Value := do
  let value ← inMemory (Memory.load setup.types pointer bits (← typeHere type))
  if type.isAtomic then pause
  if let .pointer own := value then
    let isFor := ((← activation).evaluation).any fun own => isForObject setup.program own.expression false path
    inMemory (Memory.checkUsable own isFor)
  if type.qualifiers.isVolatile then observe (.volatile false pointer.address value)
  return value

/-- A store, behind which another thread can come when the object is atomic. -/
def store (setup : Setup L) (pointer : Pointer) (bits : Option (Nat × Nat)) (type : Ty) (value : Value) (beside : List (Nat × Nat)) : Run L Unit := do
  inMemory (Memory.store setup.types pointer bits (← typeHere type) value beside)
  if type.isAtomic then pause
  if type.qualifiers.isVolatile then observe (.volatile true pointer.address value)

/-- The value that an object has after an assignment: a bit-field has fewer bits than its type (C23 6.5.17.1p3/2, 6.7.3.2p12). -/
def fitted (setup : Setup L) (bits : Option (Nat × Nat)) (type : Ty) (value : Value) : Run L Value := do
  match bits, value, setup.types.tags.integer type with
  | some (_, width), .integer n, some own =>
    let integers := setup.types.profile.integers
    if own = .bool then return value
    let (least, greatest) : Int × Int := if integers.isSigned own then (-(2 ^ (width - 1)), 2 ^ (width - 1) - 1) else (0, 2 ^ width - 1)
    if least ≤ n && n ≤ greatest then return value
    if !integers.isSigned own then return .integer (n % 2 ^ width)
    match integers.overflowed width n with
    | some own => return .integer own
    | none => unsupported "6.3.2.3" 3
  | _, _, _ => return value

/-- The new value of an object in a compound assignment, `++` or `--` (C23 6.5.17.3p4). -/
def operate (setup : Setup L) (type : Ty) (operation : Operation) (pragmas : Pragmas) (old other : Value) : Run L Value := do
  let (profile, tags) := (setup.types.profile, setup.types.tags)
  match operation with
  | .arithmetic operator common =>
    let left ← convert setup type common pragmas old
    let result ← (binaryValue profile tags (← direction pragmas common) operator common left other : Except Stop _)
    let (value, flags) ← (nearOf profile profile.floating.accuracy common result : Open _)
    raiseFor profile pragmas [left, other] flags
    raiseSpurious pragmas operator left other
    convert setup common type pragmas value
  | .advance isBack element =>
    match old, other with
    | .pointer pointer, .integer n =>
      return .pointer (← addTo pointer ((if isBack then -n else n) * (← sizeOf setup element)))
    | _, _ => unsupported "6.5.17.3" 1

/-! ## Calls -/

/-- New storage for an object of this execution, with an indeterminate representation (C23 6.2.4p6/4, 6.7.11p11/1). -/
def newObject (setup : Setup L) (type : Ty) (alignment : Option Nat) (isUntouched : Bool) : Run L Nat := do
  let type ← typeHere type
  let some extent := setup.types.extent type | undefined "6.7.1" 8
  let current := (← get).current
  inMemory (Memory.allocate setup.types (.replicate extent.size .indeterminate) (max extent.alignment (alignment.getD 0))
    { address := 0, bytes := #[], duration := .automatic current, declared := some type, isUntouched, hasQualified := mentionsQualified setup.types.tags deepest type, hasAtomic := mentionsAtomic setup.types.tags deepest type })

/-- The storage instance that a declaration designates now. -/
def setObject (number : Nat) (storage : Option Nat) : Run L Unit :=
  modifyActivation fun own => { own with objects := own.objects.setIfInBounds number storage }

/-- Whether a literal is the same object as another one that is there, which nobody knows (C23 6.4.6p7/1, 6.5.3.6p10/1): one with the same elements, or one that ends with these, as `"bc"` does in `"abc"`. The result is that one. -/
def sharedWith (setup : Setup L) (type : Ty) (bytes : Array Byte) : Run L (Option Pointer) := do
  let state ← get
  let elementOf (type : Ty) : Ty × Bool := match type.unqualified with | .array element _ => (element.unqualified, true) | other => (other, false)
  let (element, isArray) := elementOf type
  let size := max 1 (setup.types.size element)
  let all := state.shareable.filterMap fun number => do
    let other ← state.memory.storages[number]?
    guard (other.duration = .static || other.duration = .automatic state.current)
    let (element', isArray') := elementOf (← other.declared)
    let front := other.bytes.size - bytes.size
    guard (element = element' && isArray = isArray' && bytes.size ≤ other.bytes.size && (front = 0 || (isArray && front % size = 0)) && other.bytes.extract front other.bytes.size = bytes)
    return { origin := .storage number, address := other.address + front, range := some (other.address + front, bytes.size) }
  if all.isEmpty then return none
  return match ← ask "6.4.6" 7 (all.length + 1) with
    | 0 => none
    | chosen + 1 => all[chosen]?

/-- The end of the lifetimes of some objects (C23 6.2.4p6). -/
def endObjects (objects : List Nat) : Run L Unit := do
  for number in objects do
    if let some storage := ((← activation).objects[number]?).bind id then
      inMemory (Memory.release storage)
      setObject number none

/-- The objects of a block begin to exist (C23 6.2.4p6/1, 6.2.4p6/3), but for arrays with a variable length, which do so at their declaration (C23 6.2.4p7/2, 6.2.4p7/3). -/
def beginObjects (setup : Setup L) (objects : List Nat) : Run L Unit := do
  let own ← activation
  let some function := setup.program.functions[own.function]? | unsupported "6.9.2" 12
  modify fun state => { state with memory := { state.memory with time := state.memory.time + 1 } }
  for number in objects do
    if let some object := function.objects[number]? then
      if !object.type.isVariableLength then
        setObject number (some (← newObject setup object.type object.alignment object.isUntouched))

/-- A function of the program is called: its parameters are objects with the values of the arguments, and its body is next (C23 6.5.3.3p4/2, 6.9.2p11, 6.9.2p12, 6.5.3.3p9). -/
def enter (setup : Setup L) (number : Nat) (function : Function) (body : Statement) (arguments : List Value) (more : List Ty) (sources : List (List Nat) := []) (property : Property := .none) (isSecond : Bool := false) (accesses : Bool := false) (passed : List (Option Ty) := []) : Run L Unit := do
  pass function.accesses setup.types.profile.floating.usual
  let id := (← get).activations
  if (← get).memory.watching.isSome then
    -- C23 6.7.13.8.1p5: also of a function that one calls that is `unsequenced`.
    let state ← get
    let isStateless := property = .unsequenced || (state.memory.watching.map (·.calls)).any (·.any fun call => call.thread = state.current && call.property = .unsequenced)
    if function.isStateful && isStateless then undefined "6.7.13.8.1" 3
    if property ≠ .none then
      let asked ← (fun state => do return ((← getThe Choices).count, state) : Run L Nat)
      set { state with found := { activation := id, data := state.data, environment := (← thread).environment, observed := state.observed.length, asked, accesses } :: state.found }
    inMemory (Memory.beginCall property id number)
  modify fun state => { state with memory := { state.memory with time := state.memory.time + 1 } }
  modify fun state => { state with activations := id + 1 }
  let own : Activation := { id, property, isSecond, arguments := if property = .none then [] else arguments, others := if property = .none then [] else more, function := number, objects := .replicate function.objects.size none, lengths := .replicate function.lengths none }
  modifyThread fun thread => { thread with stack := .program own :: thread.stack }
  for ((parameter, value), at_) in (function.parameters.zip arguments).zipIdx do
    if let some object := function.objects[parameter]? then
      let storage ← newObject setup object.type object.alignment object.isUntouched
      setObject parameter (some storage)
      let type := object.type.unqualified
      if property ≠ .none && type.isPointer then inMemory (Memory.watchParameter storage)
      if value ≠ .nothing then
        match bytesOf setup.types.profile setup.types.tags type value with
        | some bytes =>
          inMemory (Memory.assignRestricted (← pointerTo storage) storage 0 bytes.length object.type value)
          let _ ← withSources (sources.getD at_ []) (inMemory (Memory.writeBytes storage 0 bytes))
        | none => unsupported "6.5.3.3" 4
  let mut others : List (Nat × Ty) := []
  for (value, type) in (arguments.drop function.parameters.length).zip more do
    let storage ← newObject setup type none false
    match bytesOf setup.types.profile setup.types.tags type value with
    | some bytes => inMemory (Memory.writeBytes storage 0 bytes)
    | none => unsupported "6.5.3.3" 6
    others := others ++ [(storage, type)]
  let sizes : List Statement := function.sizes.toList.map .expression
  modifyActivation fun own => { own with more := others, passed, next := [.statements (sizes ++ (if passed.isEmpty then [] else [.agree]) ++ [body])] }

/-- Whether a call that is over has left the rest of the state as it was: what the library remembers, and the floating-point environment (C23 6.7.13.8.1p4/6, 6.7.13.8.1p7). The flags are no matter where nobody may look at them (C23 7.6.2p2). -/
def checkState (setup : Setup L) (found : Found L) : Run L Unit := do
  let environment := (← thread).environment
  if setup.library.isChanged found.data (← get).data || environment.rounding ≠ found.environment.rounding || environment.decimalRounding ≠ found.environment.decimalRounding || (found.accesses && environment.flags ≠ found.environment.flags)
      || (← get).observed.length ≠ found.observed then undefined "6.7.13.8.1" 3

/-- A function of the library is called by a type that says what it does. -/
def watchedCall (setup : Setup L) (number : Nat) (property : Property) (call : Run L (Outcome L)) (accesses : Bool) : Run L (Outcome L) := do
  let id := (← get).activations
  let state ← get
  let asked ← (fun state => do return ((← getThe Choices).count, state) : Run L Nat)
  let found : Found L := { activation := id, data := state.data, environment := (← thread).environment, observed := state.observed.length, asked, accesses }
  set { state with activations := id + 1 }
  inMemory (Memory.beginCall property id number)
  let outcome ← call
  let watch ← inMemory (Memory.endCall id number)
  checkState setup found
  let some watch := watch | return outcome
  if ← inMemory (Memory.checkEffects watch) then
    -- C23 6.7.13.8.1p8
    let saved ← get
    let again ← call
    let isSame := match outcome, again with
      | .returned a, .returned b => a = b
      | _, _ => false
    let now ← get
    if !isSame || watch.seen.fold (fun differs (number, offset) _ => differs || ((saved.memory.storages[number]?).map (·.bytes[offset]?)) ≠ ((now.memory.storages[number]?).map (·.bytes[offset]?))) false then undefined "6.7.13.8.1" 3
    set saved
  return outcome

/-- A function is called by a pointer to it, with its type at the call (C23 6.5.3.3p7, 5.2.1.2p1/22, 6.3.3.3p8/2, 7.1.4p3, 7.23.2p8/1, 7.23.2p8/2, 7.23.6.1p1, 7.31.2.1p1, L.2p2/4). -/
def callFunction (setup : Setup L) (function : Value) (type : Ty) (arguments : List Value) (more : List Ty) (pragmas : Pragmas) (sources : List (List Nat) := []) (passed : List (Option Ty) := []) : Run L (Option (Outcome L)) := do
  let .pointer { origin := .function number, .. } := function | critical "6.5.4.3" 4
  let some own := setup.program.functions[number]? | unsupported "6.5.3.3" 7
  -- C23 6.7.5p7/6: the inline definition of the unit that calls it, or the external one.
  let unit : Option Nat := match (← thread).stack with
    | .program caller :: _ => (setup.program.functions[caller.function]?).map fun (own : Function) => own.unit
    | _ => none
  let inline : Option Nat := if own.body.isSome then unit.bind fun unit => own.inlines.lookup unit else none
  let (number, own) ← match inline with
    | some other => if (← ask "6.7.5" 7 2) = 1 then pure (other, (setup.program.functions[other]?).getD own) else pure (number, own)
    | none => pure (number, own)
  if own.type ≠ type && !setup.types.tags.compatible own.type type then critical "6.5.3.3" 7
  let propertyOf (type : Ty) : Property := match type with
    | .function _ _ _ property => property
    | _ => .none
  let property := (propertyOf type).join (propertyOf own.type)
  match own.body with
  | some body => enter setup number own body arguments more sources (if (← get).memory.watching.isSome then property else .none) (accesses := pragmas.accesses) (passed := passed); return none
  | none =>
    match setup.library.call setup.types setup.program pragmas own.name with
    | some call =>
      let parameters := match own.type with
        | .function _ parameters .. => parameters.toList
        | _ => []
      let outcome ← if property = .none then call (arguments.zip (parameters ++ more)) else watchedCall setup number property (call (arguments.zip (parameters ++ more))) pragmas.accesses
      pause
      return some outcome
    -- C23 6.9.1p5/2
    | none => undefined "6.9.1" 5

/-! ## Objects that exist as long as the program, or as a thread -/

/-- The bytes of an object before its initializers give it their values: 0, but for the padding of each structure and each union that gets any value by a list, which has unspecified values (C23 6.2.6.1p6/1), and its members without a name, which are indeterminate (C23 6.7.11p10/2). -/
def openPadding (setup : Setup L) (type : Ty) (parts : List Part) (bytes : Array Byte) : Array Byte :=
  let profile := setup.types.profile
  let bits := profile.integers.byteBits
  let places := parts.map (·.offset)
  let rec go (fuel : Nat) (type : Ty) (offset : Nat) (bytes : Array Byte) : Array Byte :=
    match fuel, type.unqualified with
    | fuel + 1, .record number =>
      let size := setup.types.size (.record number)
      let touched := places.filter fun own => offset ≤ own && own < offset + size * bits
      -- One that gets its value as a whole, or none at all, is as it is.
      if touched.isEmpty || parts.any (fun own => own.offset = offset && own.type.unqualified = .record number && own.bits.isNone) then bytes
      else
        let members := (((setup.types.layouts[number]?).bind id).map (·.members)).getD []
        let isIn (own : Placed) : Bool :=
          let length := match own.member.bits with | some width => width | none => setup.types.size own.member.type * bits
          touched.any fun place => offset + own.offset ≤ place && place < offset + own.offset + max 1 length
        let isUnion := setup.types.tags.isUnion number
        -- Of a union only the member counts that gets the value.
        let members := if isUnion then ((members.filter isIn).head?).toList else members
        -- Of each bit whether it is one of a member with a name, or one of a member without any; the others are padding.
        let isUnnamed (own : Placed) : Bool := own.member.name.isNone && !(match own.member.type.unqualified with | .record _ => true | _ => false)
        let kinds := members.foldl (fun (kinds : Array (Option Bool)) own =>
          let length := match own.member.bits with | some width => width | none => setup.types.size own.member.type * bits
          (List.range length).foldl (fun (kinds : Array (Option Bool)) i => kinds.setIfInBounds (own.offset + i) (some !(isUnnamed own))) kinds) (.replicate (size * bits) none)
        let maskOf (kind : Option Bool) (i : Nat) : UInt8 := UInt8.ofNat ((List.range bits).foldl (fun mask bit =>
          if kinds.getD (i * bits + bit) none = kind then mask + 2 ^ (if profile.storage.isLowFirst then bit else 7 - bit) else mask) 0)
        let bytes := (List.range size).foldl (fun (bytes : Array Byte) i => bytes.setIfInBounds (offset / bits + i) (.of 0 (maskOf (some true) i) (maskOf none i))) bytes
        members.foldl (fun bytes own => if own.member.bits.isNone then go fuel own.member.type (offset + own.offset) bytes else bytes) bytes
    | fuel + 1, .array element (.known count) =>
      let size := setup.types.size element * bits
      if !(mentionsRecord deepest element) then bytes else (List.range count).foldl (fun bytes i => go fuel element (offset + i * size) bytes) bytes
    | _, _ => bytes
  go deepest type 0 bytes
where
  mentionsRecord : (fuel : Nat) → Ty → Bool
    | 0, _ => false
    | fuel + 1, type => match type.unqualified with
      | .record _ => true
      | .array element _ => mentionsRecord fuel element
      | _ => false

/-- The bytes of an object that exists before the program runs, from its initializer (C23 6.2.4p3/2). That is a constant expression, so that there is nothing in it that could be done in another order (C23 7.17.2.1p1/2, 7.21.3p2/4). -/
def initialBytes (setup : Setup L) (own : StaticObject) : Run L (Array Byte) := do
  let (profile, tags) := (setup.types.profile, setup.types.tags)
  let size := setup.types.size own.type
  let zero : Array Byte := .replicate size (.value 0)
  -- As if at translation time: in the modes of the beginning, and without a flag that the program could find.
  let evaluated (expression : Expr) : Run L Operand := do
    let environment := (← thread).environment
    modifyThread ({ · with environment := .atStartup profile.floating })
    let result ← expression.reduce (operators setup) (compute setup) []
    modifyThread ({ · with environment })
    match result with
    | .done result _ => return result
    | _ => unsupported "6.6" 2
  match own.initializer with
  | none =>
    -- C23 7.17.8.1p4/2
    let isFlag (type : Ty) : Bool := match type with | .record number => (tags.records[number]?).any (·.tag = some "__iso_flag") | _ => false
    return (Memory.within setup.types isFlag deepest own.type 0 size).foldl (fun bytes (start, length) => (List.range length).foldl (fun (bytes : Array Byte) i => bytes.setIfInBounds (start + i) .indeterminate) bytes) zero
  | some (.node (.initialize _ _ parts) values) =>
    let mut bytes := openPadding setup own.type parts zero
    for (part, value) in parts.zip values do
      match ← evaluated value with
      | .value .nothing => pure ()
      | result =>
        match writePart profile tags bytes part (← valueOf result) with
        | some new => bytes := new
        | none => unsupported "6.7.11" 12
    return bytes
  | some value =>
    match ← evaluated value with
    | .value (.bytes all) => return all.toArray
    | result =>
      match bytesOf profile tags own.type (← valueOf result) with
      | some all => return all.toArray
      | none => unsupported "6.7.11" 12

/-- Storage for an object with static storage duration, or with that of a thread. -/
def newStatic (setup : Setup L) (own : StaticObject) (duration : Duration) : Run L Nat := do
  let some extent := setup.types.extent own.type | undefined "6.9.1" 5
  inMemory (Memory.allocate setup.types (.replicate extent.size (.value 0)) (max extent.alignment (own.alignment.getD 0))
    { address := 0, bytes := #[], duration, declared := some own.type, isLiteral := own.isLiteral, owner := own.owner, isConstexpr := own.isConstexpr, hasQualified := mentionsQualified setup.types.tags deepest own.type, hasAtomic := mentionsAtomic setup.types.tags deepest own.type })

/-- A new thread, which begins with something of the library. Its objects have their values before it does anything (C23 6.2.4p4/2), and its floating-point environment is that of the one that makes it (C23 7.6.1p3/2, 7.6.1p3/3). -/
def startThread (setup : Setup L) (task : L.Task) : Run L Unit := do
  let (old, new) := ((← get).current, (← get).threads.size)
  inMemory Memory.fork
  let environment := (← thread).environment
  let to (number : Nat) : Run L Unit := modify fun state => { state with current := number, memory := { state.memory with current := number } }
  modify fun state => { state with threads := state.threads.push { stack := [.library task], environment } }
  to new
  for (own, number) in setup.program.objects.zipIdx do
    if own.isThread && (own.isDefined || setup.library.objects.contains own.name) then
      let storage ← newStatic setup own (.thread new)
      modifyThread fun thread => { thread with objects := thread.objects.insert number storage }
      if own.isDefined then inMemory (Memory.writeBytes storage 0 (← initialBytes setup own).toList)
  to old

mutual

/-- What a function of the library comes to, for the one that has called it. -/
def finish (setup : Setup L) (fuel : Nat) (outcome : Outcome L) : Run L Unit := do
  match fuel, outcome with
  | 0, _ => unsupported "5.3.5.2" 1
  | _, .jumped => return
  | _, .waits task => modifyThread fun thread => { thread with stack := .library task :: thread.stack }
  | fuel + 1, .starts task value => startThread setup task; deliver setup fuel value
  | fuel + 1, .returned value => deliver setup fuel value
  | fuel + 1, .calls function type arguments task =>
    modifyThread fun thread => { thread with stack := .library task :: thread.stack }
    if let some outcome ← callFunction setup function type arguments [] {} then finish setup fuel outcome

/-- A value goes to what is on top of the stack, and waits for it (C23 5.2.2.3.4p1/2). -/
def deliver (setup : Setup L) (fuel : Nat) (value : Value) : Run L Unit := do
  match fuel, (← thread).stack with
  | 0, _ => unsupported "5.3.5.2" 1
  | fuel + 1, .library task :: rest =>
    modifyThread fun thread => { thread with stack := rest }
    finish setup fuel (← setup.library.resume setup.types setup.program task value)
  | _, .program _ :: _ =>
    let sources := (← get).memory.sources
    modifyEvaluation fun own => { own with expression := own.expression.resume (.value value) sources }
  | fuel + 1, [] =>
    -- The initial call of `main` returns (C23 5.2.2.3.4p1).
    match value with
    | .integer n => finish setup fuel (← setup.library.exit setup.types setup.program n)
    | _ => finish setup fuel (← setup.library.exit setup.types setup.program (← ask "5.2.2.3.4" 1 256))

end

/-- So many functions of the library can call one another without a function of the program between them. -/
def deepestCalls : Nat := 4096

/-- An execution of a function ends (C23 6.8.7.5p2/1, 5.3.5.3.3p26/10, 6.7.5p8/1, 6.7.5p8/2, 6.7.13.7p4): its objects are over, and the value goes to the caller. -/
def leave (setup : Setup L) (value : Value) : Run L Unit := do
  let own ← activation
  let some function := setup.program.functions[own.function]? | unsupported "6.8.7.5" 2
  if function.hasSpecifier then undefined "6.7.5" 8
  if function.isNoReturn then undefined "6.7.13.7" 4
  -- C23 7.16.2.4p2/3
  if !own.lists.isEmpty then undefined "7.16.2.4" 2
  endObjects (List.range own.objects.size)
  for (storage, _) in own.more do inMemory (Memory.release storage)
  modifyThread fun thread => { thread with stack := thread.stack.tail }
  if own.isSecond then
    modify fun state => { state with second := some value }
    return
  if let some watch ← inMemory (Memory.endCall own.id own.function) then
    if let some found := (← get).found.find? (·.activation = own.id) then
      modify fun state => { state with found := state.found.filter (·.activation ≠ own.id) }
      checkState setup found
      -- One that has stored nothing finds the same when it is evaluated again, and comes to the same.
      if (← inMemory (Memory.checkEffects watch)) || function.isStateful then
        modify fun state => { state with repeated := some { function := own.function, arguments := own.arguments, others := own.others, result := value, asked := found.asked } }
  deliver setup deepestCalls value

/-! ## Atomic objects -/

/-- The order that an argument says (C23 7.17.3.1p1/3). Our header gives these numbers to the constants. -/
def orderOf (n : Int) : Run L Atomics.Order :=
  match n with
  | 0 => return .relaxed
  | 1 => return .consume
  | 2 => return .acquire
  | 3 => return .release
  | 4 => return .acqRel
  | 5 => return .seqCst
  | _ => critical "7.17.3.1" 1

/-- An operation that has read an atomic object stores a value in it, too (C23 5.2.2.5p5/5). -/
def updateAtomic (setup : Setup L) (pointer : Pointer) (type : Ty) (order : Atomics.Order) (begun : Memory.Begun) (new : Value) : Run L Unit := do
  let some bytes := bytesOf setup.types.profile setup.types.tags type new | unsupported "6.2.6.1" 4
  inMemory (Memory.finish setup.types begun type order true (some (bytes ++ List.replicate (begun.size - bytes.length) .indeterminate)))
  if type.qualifiers.isVolatile then observe (.volatile true pointer.address new)

/-- Whether two objects have the same contents (C23 7.17.7.5p3/1). Of bytes that nobody has set, nobody knows it. -/
def isSameContent (a b : List Byte) : Run L Bool := do
  let pairs := (a.zip b).map fun (x, y) => (x.number?, y.number?)
  if pairs.any fun (x, y) => x.isSome && y.isSome && x ≠ y then return false
  if pairs.all fun (x, y) => x.isSome && y.isSome then return true
  return (← ask "7.17.7.5" 3 2) = 0

/-- What a generic function of <stdatomic.h> does (C23 7.17.2.2p2/1, 7.17.2.2p2/2, 7.17.2.2p4, 7.17.2.2p5, 7.17.7.2p2/2, 7.17.7.2p2/3, 7.17.7.2p3, 7.17.7.3p2/2, 7.17.7.3p3, 7.17.7.4p2/1 to 7.17.7.4p2/3, 7.17.7.4p3, 7.17.7.5p2/1,
7.17.7.5p2/2, 7.17.7.5p3/2, 7.17.7.5p3/3, 7.17.7.5p5/1, 7.17.7.5p5/2, 7.17.7.5p8, 7.17.7.6p3/1 to 7.17.7.6p3/3, 7.17.7.6p4). -/
def performAtomic (setup : Setup L) (operation : AtomicOperation) (type : Ty) (operands : List Value) : Run L Value := do
  let (profile, tags) := (setup.types.profile, setup.types.tags)
  let .pointer pointer :: rest := operands | unsupported "7.17.7.1" 1
  if !isTrue profile (.pointer pointer) then critical "7.1.4" 1
  let see (isWrite : Bool) (value : Value) : Run L Unit := if type.qualifiers.isVolatile then observe (.volatile isWrite pointer.address value) else pure ()
  match operation, rest with
  | .init, [value] =>
    -- C23 7.17.2.2p4
    if !(← get).memory.interrupted.isEmpty then undefined "7.17.2.2" 4
    -- C23 7.17.2.2p2, 7.17.2.2p3: no operation that is atomic, but the object is one behind it.
    let begun ← inMemory (Memory.begin_ setup.types pointer type true false)
    let some bytes := bytesOf profile tags type value | unsupported "7.17.2.2" 2
    inMemory (Memory.writeBytes begun.number begun.offset (bytes ++ List.replicate (begun.size - bytes.length) .indeterminate))
    inMemory (Memory.setEffective begun.number begun.offset begun.size type)
    see true value
    return .nothing
  | .store, [value, .integer order] =>
    let order ← orderOf order
    -- C23 7.17.7.2p2/1
    if [.acquire, .consume, .acqRel].contains order then critical "7.17.7.2" 2
    inMemory (Memory.storeAtomic setup.types pointer type order value)
    see true value
    return .nothing
  | .load, [.integer order] =>
    let order ← orderOf order
    -- C23 7.17.7.3p2/1
    if [.release, .acqRel].contains order then critical "7.17.7.3" 2
    let value ← inMemory (Memory.loadAtomic setup.types pointer type order)
    see false value
    return value
  | .exchange, [value, .integer order] =>
    let begun ← inMemory (Memory.begin_ setup.types pointer type true (stores := fun _ => true))
    let old ← inMemory (Memory.valueOf setup.types type false begun.bytes)
    see false old
    updateAtomic setup pointer type (← orderOf order) begun value
    return old
  | .compareExchange isWeak, [.pointer expected, value, .integer success, .integer failure] =>
    let (success, failure) := (← orderOf success, ← orderOf failure)
    -- C23 7.17.7.5p2
    if [.release, .acqRel].contains failure then critical "7.17.7.5" 2
    let strength : Atomics.Order → Nat := fun order => match order with | .relaxed => 0 | .consume => 1 | .acquire | .release => 2 | .acqRel => 3 | .seqCst => 4
    if strength success < strength failure || (failure = .acquire && success = .release) then critical "7.17.7.5" 2
    let plain := type.nonAtomic
    let size := setup.types.size plain
    inMemory (Memory.checkAlignment setup.types expected plain)
    let (number, offset) ← inMemory (Memory.locate expected size)
    inMemory (Memory.checkAccess setup.types expected number offset size plain true)
    let wanted ← inMemory (Memory.readBytes number offset size)
    -- C23 7.17.7.5p5
    let fails ← if isWeak then ask "7.17.7.5" 5 2 else pure 0
    let couldBeSame (bytes : List Byte) : Bool := (wanted.zip bytes).all fun (x, y) => x.number?.isNone || y.number?.isNone || x.number? = y.number?
    let begun ← inMemory (Memory.begin_ setup.types pointer type true (stores := fun bytes => fails = 0 && couldBeSame bytes))
    let isSame ← isSameContent wanted (begun.bytes.take size)
    see false (← if begun.bytes.any (·.isOpen) then pure .nothing else inMemory (Memory.valueOf setup.types type false begun.bytes))
    if isSame && fails = 0 then
      updateAtomic setup pointer type success begun value
      return truthValue true
    inMemory (Memory.finish setup.types begun type failure true none)
    inMemory (Memory.writeBytes number offset (begun.bytes.take size))
    inMemory (Memory.setEffective number offset size plain)
    return truthValue false
  | .fetch operator element, [operand, .integer order] =>
    let begun ← inMemory (Memory.begin_ setup.types pointer type true (stores := fun _ => true))
    let old ← inMemory (Memory.valueOf setup.types type false begun.bytes)
    see false old
    let new ← match old, operand, element with
      | .integer a, .integer b, none =>
        let some own := tags.integer type | unsupported "7.17.7.6" 1
        let width := profile.integers.width own
        let modulus : Int := 2 ^ width
        let (x, y) := ((a % modulus).toNat, (b % modulus).toNat)
        let result : Int ← match operator with
          | .add => pure (a + b)
          | .subtract => pure (a - b)
          | .or => pure (x ||| y : Nat)
          | .xor => pure (x ^^^ y : Nat)
          | .and => pure (x &&& y : Nat)
          | _ => unsupported "7.17.7.6" 1
        -- C23 7.17.7.6p3/4
        let wrapped := result % modulus
        pure (Value.integer (if profile.integers.isSigned own && modulus / 2 ≤ wrapped then wrapped - modulus else wrapped))
      | .pointer a, .integer n, some element =>
        -- C23 7.17.7.6p3/5: the address can be one that nothing has.
        let distance := n * (← sizeOf setup element)
        let address := if operator = .subtract then (a.address : Int) - distance else a.address + distance
        pure (Value.pointer { a with address := (address % 2 ^ (8 * profile.storage.pointer.1)).toNat })
      | _, _, _ => unsupported "7.17.7.6" 1
    updateAtomic setup pointer type (← orderOf order) begun new
    return old
  | _, _ => unsupported "7.17.7.1" 1

/-! ## Full expressions -/

/-- Puts something at a place of the expression that is evaluated. -/
def put (path : List Nat) (new : Expr) : Run L Unit :=
  modifyEvaluation fun own => { own with expression := own.expression.put new path }

/-- One thing of an expression that can be done next. -/
def perform (setup : Setup L) (own : Ready Operator Operand) : Run L Unit := do
  let value (result : Operand) (settled loose : List Nat) : Run L Unit := do
    let sources := (← get).memory.sources
    put own.path (.done result ⟨own.trace.settled ++ settled, own.trace.loose ++ loose, if sources.isEmpty then own.trace.sources else (sources ++ own.trace.sources).eraseDups⟩)
  match own.operator, own.operands with
  | .load type, [.place at_ bits _] =>
    let number ← touch setup at_ bits type type.qualifiers.isVolatile own.before
    value (.value (← load setup at_ bits type own.path)) [number] []
  | .assign type source, [.place at_ bits beside, operand] =>
    -- The value is there at once, and the object has it at the next sequence point at the latest (C23 6.5.17.1p3).
    let result ← fitted setup bits type (← valueOf operand)
    let some evaluation := (← activation).evaluation | unsupported "6.5.17.1" 3
    -- A value that comes out of an object which shares bytes with this one: both have to be the very same place, and of one type (C23 6.5.17.2p3).
    if let some source := source then
      if let some read := ((own.last[1]?).bind id).bind fun number => evaluation.events.find? (·.number = number) then
        let (start, size) := bitsOf setup at_ bits type
        if read.start < start + size && start < read.start + read.size then
          if read.start ≠ start || read.size ≠ size || !setup.types.tags.compatibleUnqualified type.nonAtomic source.nonAtomic then undefined "6.5.17.2" 3
    let pending : Pending := { number := evaluation.count, before := own.before, place := .place at_ bits beside, type, value := result, sources := own.trace.sources }
    modifyEvaluation fun evaluation => { evaluation with pending := evaluation.pending ++ [pending], count := evaluation.count + 1 }
    value (.value result) [] [pending.number]
  | .update type operation isOld pragmas, [.place at_ bits beside, operand] =>
    -- For a function that is called elsewhere in the expression this is one evaluation (C23 6.5.3.5p2/5, 6.5.17.3p4/1).
    let other ← valueOf operand
    let read ← touch setup at_ bits type type.qualifiers.isVolatile own.before
    if type.isAtomic && bits.isNone then
      -- C23 6.5.17.3p4/2, 6.5.3.5p2/6
      let begun ← inMemory (Memory.begin_ setup.types at_ type true (stores := fun _ => true))
      let old ← inMemory (Memory.valueOf setup.types type false begun.bytes)
      let new ← operate setup type operation pragmas old other
      let written ← touch setup at_ bits type true (read :: own.before)
      updateAtomic setup at_ type .seqCst begun new
      value (.value (if isOld then old else new)) [read] [written]
    else
      let old ← load setup at_ bits type
      let new ← fitted setup bits type (← operate setup type operation pragmas old other)
      let written ← touch setup at_ bits type true (read :: own.before)
      store setup at_ bits type new beside
      value (.value (if isOld then old else new)) [read] [written]
  | .atomic operation type, operands =>
    let operands ← operands.mapM valueOf
    let some evaluation := (← activation).evaluation | unsupported "6.5.3.3" 3
    modifyEvaluation fun evaluation => { evaluation with count := evaluation.count + 1 }
    let result ← performAtomic setup operation type operands
    pause
    value (.value result) (evaluation.count :: own.trace.all) []
  | .call type more pragmas passed, function :: arguments =>
    pass pragmas.accesses setup.types.profile.floating.usual
    let passed ← passed.mapM fun own => own.mapM typeHere
    let function ← match function with
      | .value own => pure own
      | _ => unsupported "6.5.3.3" 1
    let arguments ← arguments.mapM valueOf
    let some evaluation := (← activation).evaluation | unsupported "6.5.3.3" 3
    modifyEvaluation fun evaluation => { evaluation with count := evaluation.count + 1 }
    -- All of the arguments is over, and what the function does comes behind it (C23 6.5.3.3p8).
    put own.path (.waiting (evaluation.count :: own.trace.all))
    if let some outcome ← callFunction setup function type arguments more pragmas (own.sources.drop 1) passed then finish setup deepestCalls outcome
  | .initialize object type parts, operands =>
    let .place at_ .. ← compute setup (.object object type) [] | unsupported "6.7.11" 9
    let number ← touch setup at_ none type true own.before
    let type ← typeHere type
    let size := setup.types.size type
    let (profile, tags) := (setup.types.profile, setup.types.tags)
    -- What is initialized by default has zeros in its padding, too, and of the rest of it nobody knows the value (C23 6.7.11p10/2, 6.7.11p11/6, 6.2.6.1p6/1).
    let mut bytes : Array Byte := openPadding setup type parts (.replicate size (.value 0))
    for (part, operand) in parts.zip operands do
      match operand with
      -- One that gave way to another one (C23 6.7.11p20).
      | .value .nothing => if part.type.isVoid then pure ()
      | operand =>
        match writePart profile tags bytes part (← valueOf operand) with
        | some new => bytes := new
        | none => unsupported "6.7.11" 12
    let .storage storage := at_.origin | unsupported "6.7.11" 9
    if let .automatic local_ := object then
      if (((setup.program.functions[(← activation).function]?).bind (·.objects[local_]?)).any (·.canShare)) then
        if let some other ← sharedWith setup type (bytes.extract 0 size) then
          if other.origin ≠ .storage storage then return ← value (.place other) [number] []
        modify fun state => { state with shareable := storage :: state.shareable.filter (· ≠ storage) }
    for (part, operand) in parts.zip operands do
      if let .value own := operand then inMemory (Memory.assignRestricted at_ storage (part.offset / profile.integers.byteBits) (setup.types.size part.type) part.type own)
    inMemory (Memory.writeBytes storage 0 (bytes.toList.take size))
    if type.qualifiers.isVolatile then observe (.volatile true at_.address (.bytes bytes.toList))
    value (.place at_) [number] []
  | .keep type, [operand] =>
    -- C23 6.2.4p8/2
    let .bytes bytes ← valueOf operand | unsupported "6.2.4" 8
    let some extent := setup.types.extent type | unsupported "6.2.4" 8
    let storage ← inMemory (Memory.allocate setup.types bytes.toArray extent.alignment { address := 0, bytes := #[], duration := .temporary, declared := some type })
    modifyEvaluation fun evaluation => { evaluation with temporaries := storage :: evaluation.temporaries }
    value (.place (← pointerTo storage)) [] []
  | .lengths numbers, operands =>
    for (number, operand) in numbers.zip operands do
      let n ← integerOf operand
      -- C23 6.7.7.3p5/1
      if n ≤ 0 then undefined "6.7.7.3" 5
      modifyActivation fun own => { own with lengths := own.lengths.setIfInBounds number (some n.toNat) }
    value (.value .nothing) [] []
  | operator, operands => value (← compute setup operator operands) [] []

/-- A side effect that was still to come. -/
def complete (setup : Setup L) (own : Pending) : Run L Unit := do
  let .place at_ bits beside := own.place | unsupported "6.5.17.1" 3
  modifyEvaluation fun evaluation => { evaluation with pending := evaluation.pending.filter (·.number ≠ own.number) }
  let _ ← touch setup at_ bits own.type true own.before (some own.number)
  let _ ← withSources own.sources (store setup at_ bits own.type own.value beside)

/-! ## Statements -/

/-- C23 6.8.1p2/2 -/
def continueWith (next : List Next) : Run L Unit :=
  modifyActivation fun own => { own with next }

/-- An expression is evaluated next, and its value is for this purpose. -/
def evaluate (expression : Expr) (purpose : Purpose) : Run L Unit :=
  modifyActivation fun own => { own with evaluation := some { expression, purpose } }

/-- What comes behind a label: the statement that has it, and all that is around that, as if one had come there from the beginning of the function (C23 6.8.5.2p2/3, 6.8.6.1p3/2). -/
def find (label : Nat) (own : Statement) (next : List Next) : Option (List Next) :=
  match own with
  | .label number body => if number = label then some (.statements [body] :: next) else find label body next
  | .block number objects body => findIn label body (.leave number objects :: next)
  | .if_ _ a b => find label a next <|> find label b next
  | .loop _ condition step body mayEnd => find label body (.loop condition step body (if mayEnd then some 0 else none) :: next)
  | .switch _ _ _ body => find label body (.endSwitch :: next)
  | _ => none
where
  findIn (label : Nat) : List Statement → List Next → Option (List Next)
    | [], _ => none
    | first :: rest, next => find label first (.statements rest :: next) <|> findIn label rest next

/-- The blocks that something is in, the innermost one first. -/
def blocksOf (next : List Next) : List (Nat × List Nat) :=
  next.filterMap fun own => match own with
    | .leave number objects => some (number, objects)
    | _ => none

/-- A jump (C23 6.8.7.2p2): the blocks that one leaves are over, and those begin in which the label is. An array with a variable length is over, too, when one goes back to a place in front of its declaration (C23 6.2.4p7). -/
def jump (setup : Setup L) (target : List Next) : Run L Unit := do
  let own ← activation
  let (from_, to) := ((blocksOf own.next).reverse, (blocksOf target).reverse)
  let common := ((from_.zip to).takeWhile fun (a, b) => a.1 = b.1).length
  for (_, objects) in (from_.drop common).reverse do endObjects objects
  for next in target do
    if let .statements rest := next then
      for statement in rest do
        if let .declare number := statement then
          if ((setup.program.functions[own.function]?).bind (·.objects[number]?)).any (·.type.isVariableLength) then endObjects [number]
  for (_, objects) in to.drop common do beginObjects setup objects
  continueWith target

/-- Everything up to a loop, or up to a loop or a `switch`, goes (C23 6.8.7.3p2/1 to 6.8.7.3p2/9, 6.8.7.4p2). -/
def unwind (isLoop : Bool) : List Next → Run L (List Next)
  | [] => unsupported "6.8.7.1" 2
  | .leave _ objects :: rest => do endObjects objects; unwind isLoop rest
  | .loop condition step body since :: rest => if isLoop then return .loop condition step body since :: rest else return rest
  | .endSwitch :: rest => if isLoop then unwind isLoop rest else return rest
  | _ :: rest => unwind isLoop rest

/-- One statement (C23 6.8, 6.8.2p4/3). -/
def execute (setup : Setup L) (own : Statement) (next : List Next) : Run L Unit := do
  continueWith next
  match own with
  | .empty => return
  | .unobserved => pass false
  | .agree =>
    let activation ← activation
    let some function := setup.program.functions[activation.function]? | unsupported "6.9.2" 11
    for (parameter, passed) in function.parameters.zip activation.passed do
      if let (some object, some passed) := (function.objects[parameter]?, passed) then
        if !sameLengths deepest (← typeHere object.type) passed then undefined "6.7.7.3" 6
  | .expression own => evaluate own .discard
  | .atLeast parameter element count => evaluate count (.atLeast parameter element)
  | .declare number =>
    let activation ← activation
    let some object := (setup.program.functions[activation.function]?).bind (·.objects[number]?) | unsupported "6.2.4" 6
    if object.type.isVariableLength then
      endObjects [number]
      setObject number (some (← newObject setup object.type object.alignment object.isUntouched))
    else if let some storage := (activation.objects[number]?).bind id then
      modify fun state => { state with memory := { state.memory with storages := state.memory.storages.modify storage fun own => { own with bytes := .replicate own.bytes.size .indeterminate } } }
  | .block number objects body =>
    beginObjects setup objects
    continueWith (.statements body :: .leave number objects :: next)
  | .if_ condition a b => evaluate condition (.choose a b)
  | .loop isAfter condition step body mayEnd =>
    let since := if mayEnd then some 0 else none
    if isAfter then continueWith (.statements [body] :: .loop condition step body since :: next)
    else continueWith (.test condition step body since :: next)
  | .switch value cases default body => evaluate value (.select cases default body)
  | .label _ body => continueWith (.statements [body] :: next)
  | .goto label =>
    let activation ← activation
    let some body := (setup.program.functions[activation.function]?).bind (·.body) | unsupported "6.8.7.2" 2
    match find label body [] with
    | some target => jump setup target
    | none => unsupported "6.8.7.2" 1
  | .continue_ => continueWith (← unwind true next)
  | .break_ => continueWith (← unwind false next)
  | .return_ none => leave setup .nothing
  | .return_ (some value) => evaluate value .return_

/-- The value of a full expression is there, and all of its side effects are over (C23 6.8.1p4/3, 6.8.5.2p2/1, 6.8.5.2p2/2, 6.8.5.3p4/1, 6.8.5.3p5/3 to 6.8.5.3p5/5, 6.8.7.5p3/1). -/
def conclude (setup : Setup L) (own : Evaluation) (result : Operand) (sources : List Nat := []) : Run L Unit := do
  for storage in own.temporaries do inMemory (Memory.release storage)
  modifyActivation fun activation => { activation with evaluation := none }
  let next := (← activation).next
  let holds : Run L Bool := return isTrue setup.types.profile (← valueOf result)
  match own.purpose with
  | .discard => return
  | .choose a b => continueWith (.statements [if ← holds then a else b] :: next)
  | .again condition step body since =>
    if ← holds then
      -- Nothing has happened since the condition was asked before, so that it will never be another one. An implementation may take such a loop to end all the same, and nobody says what is behind it (C23 6.8.6.1p4).
      let asked ← (fun state => do return ((← getThe Choices).count, state) : Run L Nat)
      let now := (← get).memory.changes + asked + 1
      if since = some now then undefined "6.8.6.1" 4
      continueWith (.statements [body] :: .loop condition step body (since.map fun _ => now) :: next)
  | .select cases default body =>
    -- C23 6.8.5.3p5
    match (cases.lookup (← integerOf result)) <|> default with
    | some label =>
      match find label body (.endSwitch :: next) with
      | some target => jump setup target
      | none => unsupported "6.8.5.3" 5
    | none => return
  | .return_ =>
    let _ ← withSources sources (do leave setup (← valueOf result))
  | .atLeast parameter element =>
    let .integer count ← valueOf result | unsupported "6.7.7.4" 6
    let some storage := ((← activation).objects[parameter]?).bind id | unsupported "6.7.7.4" 6
    let declared := (((← get).memory.storages[storage]?).bind (·.declared)).getD .void
    let .pointer pointer ← inMemory (Memory.load setup.types (← pointerTo storage) none declared.unqualified) | undefined "6.7.7.4" 6
    let size ← sizeOf setup element
    if pointer.origin = .none then undefined "6.7.7.4" 6
    let .storage number := (Memory.settle pointer true).origin | undefined "6.7.7.4" 6
    let some own := (← get).memory.storages[number]? | undefined "6.7.7.4" 6
    let stop := match pointer.range with
      | some (start, length) => min (start + length) (own.address + own.bytes.size)
      | none => own.address + own.bytes.size
    if stop < pointer.address + (count.toNat * size) then undefined "6.7.7.4" 6

/-- One step of the execution of a function (C23 5.2.2.4p4/1, 6.5.1p2/2, 6.7.4.1p8/2, 6.7.4.1p8/3). -/
def stepActivation (setup : Setup L) (own : Activation) : Run L Unit := do
  match own.evaluation with
  | some evaluation =>
    let pending := evaluation.pending.map (·.number)
    let language := operators setup
    let expression ← evaluation.expression.reduce language (compute setup) pending
    match expression, evaluation.pending with
    | .done result trace, [] => conclude setup evaluation result trace.sources
    | expression, _ =>
      modifyEvaluation fun evaluation => { evaluation with expression }
      let ready := expression.ready language pending [] []
      let count := evaluation.pending.length + ready.length
      if count = 0 then unsupported "6.5.1" 3
      -- C23 6.5.1p3/2
      let chosen ← ask "6.5.1" 3 count
      match evaluation.pending[chosen]? with
      | some own => complete setup own
      | none =>
        match ready[chosen - evaluation.pending.length]? with
        | some own =>
          let _ ← withSources own.trace.sources (perform setup own)
        | none => unsupported "6.5.1" 3
  | none =>
    match own.next with
    -- The end of a function without `return`: there is no value that could be used (C23 6.9.2p13); `main` returns 0 (C23 5.2.2.3.4p1/1).
    | [] => leave setup (if (← thread).stack.length = 1 && own.id = 0 then .integer 0 else .nothing)
    | .statements [] :: next => continueWith next
    | .statements (first :: rest) :: next => execute setup first (if rest.isEmpty then next else .statements rest :: next)
    | .leave _ objects :: next => endObjects objects; continueWith next
    | .loop condition step body since :: next =>
      continueWith (.test condition step body since :: next)
      if let some step := step then evaluate step .discard
    | .test condition step body since :: next =>
      continueWith next
      match condition with
      | some condition => evaluate condition (.again (some condition) step body since)
      -- C23 6.8.6.4p2/2
      | none => continueWith (.statements [body] :: .loop none step body since :: next)
    | .endSwitch :: next => continueWith next

/-! ## Threads -/

/-- How many steps a thread takes at most before it is asked who goes on. As long as it does nothing that another one could see, that is no matter to anyone, but for a loop that never ends. -/
def patience : Nat := 1000

/-- Whether a thread can go on (C23 6.8.6.1p4/1 to 6.8.6.1p4/4). -/
def canGoOn (setup : Setup L) (state : State L) (number : Nat) : Bool :=
  match state.threads[number]? with
  | some { stack := .program _ :: _, .. } => true
  | some { stack := .library task :: _, .. } => setup.library.isReady state number task
  | _ => false

/-- One step of a thread: of a function of the program, or what one of the library does that has waited (C23 5.2.2.5p1/2). -/
def stepThread (setup : Setup L) : Run L Unit := do
  match (← thread).stack with
  | .program own :: _ => stepActivation setup own
  | .library task :: rest =>
    modifyThread fun thread => { thread with stack := rest }
    finish setup deepestCalls (← setup.library.resume setup.types setup.program task .nothing)
    pause
  | [] => unsupported "5.2.2.3.4" 1

/-- Another thread goes on, or the same one: nobody knows which of those that can (C23 5.2.2.5p1/1). -/
def choose (setup : Setup L) : Run L Unit := do
  modify setup.library.pass
  let state ← get
  let count := state.threads.size
  let all := ((List.range count).map fun i => (state.current + 1 + i) % count).filter (canGoOn setup state)
  match all with
  | [] =>
    match setup.library.idle state with
    | some state => set state
    | none => set { state with isStuck := true }
  | first :: _ =>
    let number := all.getD (← ask "5.2.2.5" 1 all.length) first
    modify fun state => { state with current := number, turn := patience, memory := { state.memory with current := number } }

/-- A signal comes between two steps (C23 5.2.2.4p5/1). When and which one that is, comes from outside. -/
def receive (setup : Setup L) (number : Nat) : Run L Unit := do
  if (← get).ended.isNone && !(← get).isStuck then finish setup deepestCalls (← setup.library.receive setup.types setup.program number)

/-- A call is evaluated once more, right behind the first time. If it returns something else, or leaves anything else behind, it isn't idempotent (C23 6.7.13.8.1p8). Nothing of it stays. -/
def evaluateAgain (setup : Setup L) (own : Repeated) : Run L Unit := do
  let some function := setup.program.functions[own.function]? | unsupported "6.7.13.8.1" 8
  let some body := function.body | unsupported "6.7.13.8.1" 8
  let saved ← get
  let setCount (count : Nat) : Run L Nat := fun state choices => .ok ((choices.count, state), { choices with count })
  let asked ← setCount own.asked
  modify fun state => { state with second := none, memory := { state.memory with watching := some {} } }
  modifyThread fun thread => { thread with stack := [] }
  enter setup own.function function body own.arguments own.others (property := .reproducible) (isSecond := true)
  let id := (← activation).id
  let rec go : Nat → Run L Unit
    | 0 => unsupported "6.7.13.8.1" 8
    | fuel + 1 => do
      if (← get).second.isNone then
        stepThread setup
        go fuel
  go 10000000
  let now ← get
  let seen := ((now.memory.watching.bind fun own => own.calls.find? (·.activation = id)).map (·.seen)).getD {}
  let isOther := seen.fold (fun differs (number, offset) seen => differs || (seen.isWritten && ((saved.memory.storages[number]?).map (·.bytes[offset]?)) ≠ ((now.memory.storages[number]?).map (·.bytes[offset]?)))) false
  if now.second ≠ some own.result || isOther || now.observed.length ≠ saved.observed.length || setup.library.isChanged saved.data now.data then undefined "6.7.13.8.1" 3
  set saved
  let _ ← setCount asked

/-- One step of the program (C23 5.2.2.5p1/3). -/
def step (setup : Setup L) : Run L Unit := do
  if let some own := (← get).repeated then
    modify fun state => { state with repeated := none }
    evaluateAgain setup own
  let isAlone := (← get).threads.size = 1 && match (← thread).stack with
    | .program _ :: _ => true
    | _ => false
  if isAlone then stepThread setup
  else if (← get).turn = 0 || !canGoOn setup (← get) (← get).current then choose setup
  else
    modify fun state => { state with turn := state.turn - 1 }
    stepThread setup

end Machine

end IsoC
