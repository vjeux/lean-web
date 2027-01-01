import Node.Cpp.Std.Element

/-!
# Iterators into one piece of memory

[iterator.requirements]: an iterator leads to an element. That of a `vector`, a `string` or an `array` is a pointer in an object of 8 bytes ([vector.overview] leaves
open what it is), and here that object is what C++'s declarations in the tree call `__wrap_iter`. `size` is the number of bytes of an element.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std

/-- The places of the elements between two pointers, each with `size` bytes. -/
def placesBetween (size : Nat) (first last : Ptr) : M (List Ptr) := do
  let n ← distance last first size
  if n < 0 then undefined "a range whose end is before its beginning"
  return (List.range n.toNat).map fun i => first +ₚ i * size

/-- What an algorithm is told of an iterator. -/
structure Steps where
  /-- The places of the elements between two of them. -/
  places : (first last : Ptr) → M (List Ptr)
  /-- `result = std::next(first, n)`: the iterator so many elements further. -/
  further : (result first : Ptr) → (n : Nat) → M Unit

/-- What an algorithm is told of a container or a range: where its elements are, and the iterator so many elements behind its first one. -/
structure Whole_ where
  places : (range : Ptr) → M (List Ptr)
  further : (result range : Ptr) → (n : Nat) → M Unit

/-- As many steps as `n`, each by a function of an iterator. -/
def stepped (next : (this : Ptr) → M Ptr) (result first : Ptr) (n : Nat) : M Unit := do
  copy 8 result first
  each n fun _ => discard (next result)

/-- Pointers into an array: they are given themselves, and not where they stand. -/
def Pointers.steps (size : Nat) : Steps := ⟨placesBetween size, fun result first n => store result (first +ₚ n * size)⟩

namespace Contiguous

/-- `sizeof(wrap_iter)` -/
def size_of : Nat := 8

variable (size : Nat)

/-- The places between two of these iterators. -/
def places (first last : Ptr) : M (List Ptr) := do placesBetween size (← load Ptr first) (← load Ptr last)
def steps : Steps := ⟨places size, fun result first n => do store result ((← load Ptr first) +ₚ n * size)⟩

/-- `wrap_iter::wrap_iter()`: [iterator.concept.forward]: one that leads nowhere. -/
def empty (this : Ptr) : M Unit := store this Ptr.null
/-- `wrap_iter::wrap_iter(const wrap_iter &)`, `wrap_iter::wrap_iter(wrap_iter &&)`: [iterator.iterators]; an iterator becomes one that doesn't let its element be changed ([container.requirements.general]). -/
def ofIterator (this other : Ptr) : M Unit := copy 8 this other
/-- `wrap_iter::operator=(const wrap_iter &)`, `wrap_iter::operator=(wrap_iter &&)` -/
def assign (this other : Ptr) : M Ptr := do
  copy 8 this other
  return this
/-- `wrap_iter::~wrap_iter()` -/
def finish (_this : Ptr) : M Unit := pure ()

/-- `wrap_iter::operator*()`, `wrap_iter::operator->()`, `wrap_iter::base()`: [input.iterators] -/
def value (this : Ptr) : M Ptr := load Ptr this
/-- `wrap_iter::operator[](difference_type)`: [random.access.iterators] -/
def index (this : Ptr) (n : Int64) : M Ptr := do forward (← load Ptr this) n.toInt size

/-- `wrap_iter::operator+=(difference_type)`: [random.access.iterators] -/
def advance (this : Ptr) (n : Int64) : M Ptr := do
  store this (← forward (← load Ptr this) n.toInt size)
  return this
/-- `wrap_iter::operator-=(difference_type)` -/
def back (this : Ptr) (n : Int64) : M Ptr := do
  store this (← forward (← load Ptr this) (-n.toInt) size)
  return this
/-- `wrap_iter::operator++()`: [input.iterators] -/
def next (this : Ptr) : M Ptr := advance size this 1
/-- `wrap_iter::operator--()`: [bidirectional.iterators] -/
def previous (this : Ptr) : M Ptr := back size this 1
/-- `wrap_iter::operator++(int)` -/
def nextAfter (result this : Ptr) : M Unit := do
  copy 8 result this
  discard (next size this)
/-- `wrap_iter::operator--(int)` -/
def previousAfter (result this : Ptr) : M Unit := do
  copy 8 result this
  discard (previous size this)
/-- `wrap_iter::operator+(difference_type)` -/
def further (result this : Ptr) (n : Int64) : M Unit := do store result (← index size this n)
/-- `wrap_iter::operator-(difference_type)` -/
def closer (result this : Ptr) (n : Int64) : M Unit := do store result (← forward (← load Ptr this) (-n.toInt) size)

/-- `operator-(const wrap_iter &, const wrap_iter &)`, `wrap_iter::operator-(const wrap_iter &, const wrap_iter &)`: [random.access.iterators] -/
def difference (a b : Ptr) : M Int64 := return Int64.ofInt (← distance (← load Ptr a) (← load Ptr b) size)
/-- `operator==(const wrap_iter &, const wrap_iter &)`: [iterator.iterators] -/
def equal (a b : Ptr) : M Bool := return (← load Ptr a) == (← load Ptr b)
/-- `operator!=(const wrap_iter &, const wrap_iter &)` -/
def differ (a b : Ptr) : M Bool := return (← load Ptr a) != (← load Ptr b)
/-- `operator<(const wrap_iter &, const wrap_iter &)`: [random.access.iterators] -/
def isBefore (a b : Ptr) : M Bool := return before (← load Ptr a) (← load Ptr b)

end Contiguous

end Node.Cpp.Std
