import Ecma.Machine.Run
import EcmaEngine.Model
import EcmaEngine.Profile
import Node.Cpp.Number
import NodeHost.Files
import NodeHost.Openssl.Types

/-!
# What is around Node's C++

The functions of Node's C++ work on a memory of their own (`Node.Cpp.Memory`) and hand on a world that they don't look into. Here is that world: the store of the machine that runs JavaScript, the
values of JavaScript that C++ has handles of, the files and threads of the system, and the answers to what a function has asked so far.

**At once, or as a question.** Most of what C++ calls of V8 runs no JavaScript, and is done at once, on the machine's store. Where JavaScript runs, and where the system has to wait, the function asks:
it stops, and the machine does in its own steps what was asked. Then the function begins anew, from the memory that it began with, and gets that answer at the same place. So nothing is ever held open
but data: the memory at the beginning, and the answers.
-/

namespace NodeHost

open Ecma Ecma.Machine

/-- The machine's model: V8's answers where ECMA-262 leaves the choice to engines. -/
abbrev Js : Model := EcmaEngine.model EcmaEngine.Profile.v8

/-- A value of the machine: one of JavaScript, or one that its algorithms work with. -/
abbrev Val := Value Js

/-- Something that an algorithm of V8 does, with its arguments. -/
structure Call where
  alg : AlgId
  args : List Val

/-- A thread of the process: what it runs, whether it is over, and whether somebody waits for no more of it. -/
structure Thread where
  function : Node.Cpp.Ptr
  data : Node.Cpp.Ptr
  isOver : Bool := false

/-- A heap of V8 for objects of C++ (`cppgc`): where it is, whose it is, its objects with the number of what V8 knows of their class, and the nodes of its weak handles, the last one first. -/
structure CppHeap where
  place : Node.Cpp.Ptr
  isolate : Node.Cpp.Ptr := .null
  objects : List (Node.Cpp.Ptr × Nat) := []
  nodes : List Node.Cpp.Ptr := []

/-- What the system keeps of the process. -/
structure Kernel where
  files : Disk.Files := {}
  /-- What the process was started with, a character for each byte. -/
  arguments : List String := []
  /-- The names of Node's own JavaScript files, which are a part of the program. -/
  sources : List String := []
  /-- The places of the variables `stdout`, `stderr` and `environ`, and of an address of zeros, `in6addr_any`. -/
  stdout : Node.Cpp.Ptr := .null
  stderr : Node.Cpp.Ptr := .null
  environ : Node.Cpp.Ptr := .null
  anyAddress : Node.Cpp.Ptr := .null
  /-- The variables of the environment, `NAME=value`, a character for each byte. -/
  environment : List String := []
  /-- The latest time that the process knows, in nanoseconds since 1970, and the time at which the system was started. -/
  now : Nat := 0
  booted : Nat := 0
  /-- The threads from 1 on. -/
  threads : List Thread := []
  /-- Who waits for a condition: where the condition is, and the number of the wait. -/
  waits : List (Node.Cpp.Ptr × Nat) := []
  waitCount : Nat := 0
  /-- What is called when the process ends, the last one first. -/
  atExit : List Node.Cpp.Ptr := []
  /-- What `sigaction` has set for a signal: its bytes. -/
  signals : List (Nat × List Node.Cpp.Byte) := []
  /-- Random bits that nobody has used. -/
  random : List UInt64 := []
  /-- The limits of the process that it has changed: the resource, what it has now, and the most that it can ask for. -/
  limits : List (Nat × Nat × Nat) := []
  /-- What the process has done to the world outside and nobody has written down yet, the last one first. -/
  effects : List Host.Effect := []
  /-- With what the process has ended. -/
  exited : Option Int := none
  /-- The object that V8 asks for its threads (`v8::Platform`), and for each isolate the `std::shared_ptr` to the one that runs its tasks. -/
  platform : Node.Cpp.Ptr := .null
  taskRunners : List (Node.Cpp.Ptr × Node.Cpp.Ptr) := []
  openssl : Openssl.Library := {}
  /-- V8's heaps for objects of C++, and for each class of such an object, from the number 1 on, the function that ends one. -/
  heaps : List CppHeap := []
  classes : List Node.Cpp.Ptr := []
deriving Inhabited

/-- What C++ works with beside its own memory. -/
structure Inner where
  /-- The store of the machine. -/
  store : Js.Store
  /-- The number of the thread, and its Agent Record. -/
  thread : Nat := 0
  agent : Ref
  /-- Where the thread has its `errno`. -/
  errno : Node.Cpp.Ptr := .null
  /-- The execution contexts, the running one first. C++ can enter others (`v8::Context::Enter`). -/
  contexts : List Ref
  /-- The values that C++ has handles of, by their numbers. The first one is no value: a handle with the number 0 is empty. -/
  handles : Array Val
  /-- The Data Blocks that C++ has as objects: the address of each, and the number of the object. -/
  blocks : List (Ref × Nat)
  /-- The handles that are weak: where each of them is, with what its callback is given. -/
  weak : List (Node.Cpp.Ptr × Node.Cpp.Ptr)
  /-- The isolates that the thread has entered, the last one first, and how many there are. -/
  isolates : List Node.Cpp.Ptr := []
  isolateCount : Nat := 0
  /-- The errors of OpenSSL in the thread, the earliest first. -/
  errors : List Openssl.Fault := []
  kernel : Kernel

/-- The answer to a question, with the memory and the world that there were then, and which of the calls of the function it was. -/
structure Reply where
  number : Nat
  value : Val
  objects : Node.Cpp.Store
  inner : Inner

/-- The world of a function that runs. -/
structure World where
  inner : Inner
  /-- How many calls of V8 and of the system it has made. -/
  calls : Nat := 0
  /-- The answers that are there and not yet taken. -/
  replies : List Reply := []
  /-- What it asks, once it has stopped for that. -/
  question : Option Call := none
  /-- What it has called of others, the last one first, when somebody looks at the run. -/
  notes : List String := []

/-- How far the addresses of two isolates are apart. Nobody reads anything there, but C++ takes an isolate for an address. -/
def isolatePage : Nat := 65536

/-- The bytes of a Data Block from a place on. -/
def bytesOf (σ : Js.Store) (r : Ref) : (n i : Nat) → List UInt8
  | 0, _ => []
  | n + 1, i => match Js.elem σ r i with
    | some (.math (.int k)) => k.toNat.toUInt8 :: bytesOf σ r n (i + 1)
    | _ => []

/-- A block with other bytes from a place on. -/
def withBytes (σ : Js.Store) (r : Ref) (i : Nat) : List UInt8 → Js.Store
  | [] => σ
  | b :: bs => withBytes (Js.setElem σ r i (.math (.int b.toNat))) r (i + 1) bs

/-- What is around C++ here. -/
instance surroundings : Node.Cpp.Surroundings where
  World := World
  any := { inner := { store := Js.empty, agent := 0, contexts := [], handles := #[], blocks := [], weak := [], kernel := {} } }
  size w r := Js.length w.inner.store r
  read w r i n := bytesOf w.inner.store r n i
  write w r i bytes := { w with inner := { w.inner with store := withBytes w.inner.store r i bytes } }

open Node.Cpp (M Ptr Stop State Answer load store alloc undefined missing broken limit)

/-- The world that a function works with. -/
@[inline] def inner : M Inner := fun σ => .ok σ.world.inner σ

/-- Notes the call of a function. -/
def note (what : String) : M Unit := fun σ => .ok () { σ with world := { σ.world with notes := what :: σ.world.notes } }

/-- Changes it. -/
@[inline] def modify (f : Inner → Inner) : M Unit := fun σ => .ok () { σ with world := { σ.world with inner := f σ.world.inner } }

@[inline] def kernel : M Kernel := return (← inner).kernel
@[inline] def modifyKernel (f : Kernel → Kernel) : M Unit := modify fun w => { w with kernel := f w.kernel }

/-- One more call, which doesn't ask. -/
@[inline] def counted (σ : State) : State := { σ with world := { σ.world with calls := σ.world.calls + 1 } }

/-- Whether the next call has its answer already. -/
def isAnswered (σ : State) : Bool := match σ.world.replies with
  | r :: _ => Nat.beq r.number σ.world.calls
  | [] => false

/-- A question. It takes the next answer, with the memory and the world that come with it; when there is none, the function stops. -/
def ask (question : Call) : M Val := fun σ => match σ.world.replies with
  | r :: replies => .ok r.value ⟨r.objects, { σ.world with inner := r.inner, calls := σ.world.calls + 1, replies }⟩
  | [] => .error .asks { σ with world := { σ.world with question := some question } }

/-! ## Values of JavaScript in the memory of C++

A `v8::Local` is the address of a slot, and the slot has a number: that of a value here. It is the same word that V8 has for the address of a value, and only V8 looks at it. -/

/-- A number for a value. -/
def handleOf (v : Val) : M UInt64 := fun σ =>
  let n := σ.world.inner.handles.size
  .ok (UInt64.ofNat n) { σ with world := { σ.world with inner := { σ.world.inner with handles := σ.world.inner.handles.push v } } }

/-- The value with a number. -/
def valueOf (n : UInt64) : M Val := fun σ => match σ.world.inner.handles[n.toNat]? with
  | some v => .ok v σ
  | none => .error (.undefined "a handle of nothing") σ

/-- A new slot with a value: what a `v8::Local` points to. -/
def slotOf (v : Val) : M Ptr := do
  let n ← handleOf v
  let slot ← alloc 8
  store slot n
  return slot

/-- The value in a slot. -/
def inSlot (slot : Ptr) : M Val := do valueOf (← load UInt64 slot)

/-- The value of a `v8::Local` by its place; ~empty~ when it has none. -/
def atLocal (place : Ptr) : M Val := do
  let slot ← load Ptr place
  if slot == .null then return .enum n%"empty" else inSlot slot

/-- A `v8::Local` at a place: of a value, or an empty one. -/
def putLocal (place : Ptr) (v : Val) : M Unit := do
  match v with
  | .enum e => if e == n%"empty" then store place Ptr.null else store place (← slotOf v)
  | v => store place (← slotOf v)

/-! ## Pointers of C++ among the values of algorithms -/

/-- How far a place in an object can be from its beginning: as far as an address of this processor goes. -/
def farthest : Nat := 2 ^ 48

/-- A pointer as a value that an algorithm hands on: null is ~nullptr~, and any other one a number. -/
def ofPtr : Ptr → Val
  | .address 0 => .enum n%"nullptr"
  | .address n => .math (.int (4 * n : Nat))
  | .code f => .math (.int (4 * f + 1 : Nat))
  | .to o k => .math (.int (4 * (o * farthest + k) + 2 : Nat))
  | .ahead o k => .math (.int (4 * (o * farthest + k) + 3 : Nat))
  | .unwritten => .enum n%"unwritten"

/-- The pointer that such a value is. -/
def toPtr? : Val → Option Ptr
  | .enum e => if e == n%"nullptr" then some .null else none
  | .math (.int (.ofNat n)) => match n % 4 with
    | 0 => some (.address (n / 4))
    | 1 => some (.code (n / 4))
    | 2 => some (.to (n / 4 / farthest) (n / 4 % farthest))
    | _ => some (.ahead (n / 4 / farthest) (n / 4 % farthest))
  | _ => none

theorem toPtr_ofPtr (p : Ptr) (h : ∀ o k, p = .to o k ∨ p = .ahead o k → k < farthest) (hp : p ≠ .unwritten) : toPtr? (ofPtr p) = some p := by
  cases p with
  | address n => cases n with
    | zero => rfl
    | succ n =>
      show toPtr? (.math (.int (Int.ofNat (4 * (n + 1))))) = _
      simp only [toPtr?, show 4 * (n + 1) % 4 = 0 by omega, show 4 * (n + 1) / 4 = n + 1 by omega]
  | code f =>
    show toPtr? (.math (.int (Int.ofNat (4 * f + 1)))) = _
    simp only [toPtr?, show (4 * f + 1) % 4 = 1 by omega, show (4 * f + 1) / 4 = f by omega]
  | to o k =>
    have hk := h o k (.inl rfl)
    show toPtr? (.math (.int (Int.ofNat (4 * (o * farthest + k) + 2)))) = _
    have hpos : 0 < farthest := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
    simp only [toPtr?, show (4 * (o * farthest + k) + 2) % 4 = 2 by omega, show (4 * (o * farthest + k) + 2) / 4 = o * farthest + k by omega]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.zero_add]
  | ahead o k =>
    have hk := h o k (.inr rfl)
    show toPtr? (.math (.int (Int.ofNat (4 * (o * farthest + k) + 3)))) = _
    have hpos : 0 < farthest := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
    simp only [toPtr?, show (4 * (o * farthest + k) + 3) % 4 = 3 by omega, show (4 * (o * farthest + k) + 3) / 4 = o * farthest + k by omega]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.zero_add]
  | unwritten => exact absurd rfl hp

/-- The pointer of a value. A Data Block is the object that C++ has for it, and gets one when it has none yet. -/
def toPtr (v : Val) : M Ptr := do
  match v with
  | .record r =>
    match (← inner).blocks.find? (·.1 == r) with
    | some (_, o) => return .to o 0
    | none =>
      let p ← Node.Cpp.allocAs (.block r)
      if let .to o _ := p then modify fun w => { w with blocks := (r, o) :: w.blocks }
      return p
  | v => match toPtr? v with
    | some p => return p
    | none => broken "a value as a pointer"

end NodeHost
