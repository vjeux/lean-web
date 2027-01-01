import Node.Cpp.Number

/-!
# What a container is told of its elements

The containers of C++'s library are templates. One function here is each of their members for all elements, and gets what differs from one type to the next:
how many bytes an element has, and what its own functions do (spec 021 FR25). N4861, the last draft before C++20, says what the members do; its clauses are
cited by number and name.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std

/-- What the library asks of a type of elements: `T` in `vector<T>`. The functions get places in memory; where one is made there was nothing before. One that a
program could not call for this type stops with its name. -/
structure Element where
  /-- `sizeof(T)` -/
  size : Nat
  /-- Whether its bytes are all that it is ([class.prop], *trivially copyable*), so that many can be copied at once, and none needs an end. -/
  isPlain : Bool
  /-- `T()`: what an element is that nobody gives a value ([container.requirements.general], *DefaultInsertable*). -/
  fresh : (place : Ptr) → M Unit
  /-- `T(from)` -/
  copy : (place from_ : Ptr) → M Unit
  /-- `T(std::move(from))` -/
  move : (place from_ : Ptr) → M Unit
  /-- `*place = *from` -/
  assign : (place from_ : Ptr) → M Unit
  /-- `*place = std::move(*from)` -/
  moveAssign : (place from_ : Ptr) → M Unit
  /-- `place->~T()` -/
  finish : (place : Ptr) → M Unit

/-- An element whose bytes are all that it is, such as a number or a pointer ([class.prop]). `zero` says whether one without a value has only zeros. -/
def Element.plain (size : Nat) (name : String) (hasFresh : Bool := true) : Element where
  size
  isPlain := true
  fresh p := if hasFresh then zero size p else missing s!"a new {name} without a value"
  copy p q := Node.Cpp.copy size p q
  move p q := Node.Cpp.copy size p q
  assign p q := Node.Cpp.copy size p q
  moveAssign p q := Node.Cpp.copy size p q
  finish _ := pure ()

/-- Something for each number below `n`, from 0 on. -/
def each (n : Nat) (f : Nat → M Unit) : M Unit := go n 0
where
  go : Nat → Nat → M Unit
    | 0, _ => pure ()
    | left + 1, i => do f i; go left (i + 1)

/-- Something for each number below `n`, from the last one down. -/
def eachBack (f : Nat → M Unit) : Nat → M Unit
  | 0 => pure ()
  | n + 1 => do f n; eachBack f n

/-- What a `unique_ptr` calls in the end ([unique.ptr.single]). -/
structure Deleter where
  /-- How many bytes the deleter has: none when there is nothing in it. -/
  rest : Nat
  /-- The deleter, by its place, is called with the pointer. -/
  call : (f p : Ptr) → M Unit

/-- What calls a function by its address: the one that ends something which is shared. -/
abbrev Ends := (f p : Ptr) → M Unit

/-- A pointer to a class as one to a base that begins `up` bytes behind it; null stays null ([conv.ptr]). -/
def asBase (up : Nat) (p : Ptr) : Ptr := if p = .null then .null else p +ₚ up

/-- The place of the element `i` behind the first one. -/
def Element.place (Tp : Element) (p : Ptr) (i : Nat) : Ptr := p +ₚ i * Tp.size

/-- `n` elements get to memory where nothing is, each a copy of the one at its place there. -/
def Element.copyAll (Tp : Element) (n : Nat) (to_ from_ : Ptr) : M Unit :=
  if Tp.isPlain then Node.Cpp.copy (n * Tp.size) to_ from_ else each n fun i => Tp.copy (Tp.place to_ i) (Tp.place from_ i)

/-- `n` elements end. -/
def Element.finishAll (Tp : Element) (n : Nat) (p : Ptr) : M Unit := if Tp.isPlain then pure () else each n fun i => Tp.finish (Tp.place p i)

/-- `n` elements go to memory where nothing is: each is moved, and ends where it was. -/
def Element.relocate (Tp : Element) (n : Nat) (to_ from_ : Ptr) : M Unit :=
  if Tp.isPlain then Node.Cpp.copy (n * Tp.size) to_ from_ else each n fun i => do
    Tp.move (Tp.place to_ i) (Tp.place from_ i)
    Tp.finish (Tp.place from_ i)

/-- The elements that two iterators bound ([iterator.requirements.general]), and how one of a container is made from one of them. -/
structure Range where
  /-- Where each of them is. -/
  places : (first last : Ptr) → M (List Ptr)
  /-- `T(*i)` -/
  make : (place from_ : Ptr) → M Unit
  /-- `*place = *i` -/
  assign : (place from_ : Ptr) → M Unit
  /-- The container's element, when they are of the same type. -/
  same? : Option Element

def Range.same (places : (first last : Ptr) → M (List Ptr)) (Tp : Element) : Range := ⟨places, Tp.copy, Tp.assign, some Tp⟩

/-- What throws an exception ends the program: a release of Node is built without them ([except.terminate]). -/
def thrown {α : Type} (what : String) : M α := stop (.check s!"C++ throws {what}")

/-- What a type has no function for, or what no program asks of it. -/
def noSuch (what : String) : M Unit := missing what

/-- `size_t` as a number. -/
@[inline] def toSize (n : Nat) : UInt64 := UInt64.ofNat n

/-- `npos` of a string or a view ([string.view.template]): the largest `size_type`. -/
def npos : UInt64 := 0xFFFFFFFFFFFFFFFF

end Node.Cpp.Std
