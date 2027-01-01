import Node.Cpp.Std.Iterator
import Node.Cpp.Std.Vector

/-!
# `std::span` and `std::reverse_iterator`

[views.span]: where the first of some elements is, and how many there are, in 16 bytes. [reverse.iterators]: an iterator that goes the other way: it keeps the one behind its element.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.SpanOf

variable (Tp : Element)

def set (this p : Ptr) (n : UInt64) : M Unit := do
  store this p
  store (this +ₚ 8) n

/-- `span::span()`: [span.cons] -/
def empty (this : Ptr) : M Unit := set this .null 0
/-- `span::span(It, size_type)` -/
def ofPointer (this p : Ptr) (n : UInt64) : M Unit := set this p n
/-- `span::span(const span &)` -/
def ofSpan (this other : Ptr) : M Unit := copy 16 this other
/-- `span::span(Range &&)`: of a vector. -/
def ofVector (Value : Element) (this vector : Ptr) : M Unit := do set this (← Vector.first vector) (← Vector.size Value vector)
/-- `span::span(const array &)`, `span::span(array &)` -/
def ofArray (N : Nat) (this array : Ptr) : M Unit := set this array (toSize N)
/-- `span::operator=(const span &)` -/
def assign (this other : Ptr) : M Ptr := do
  copy 16 this other
  return this

/-- `span::size()`: [span.obs] -/
def size (this : Ptr) : M UInt64 := load UInt64 (this +ₚ 8)
/-- `span::empty()` -/
def isEmpty (this : Ptr) : M Bool := return (← size this) == 0
/-- `span::data()`: [span.elem] -/
def data (this : Ptr) : M Ptr := load Ptr this
/-- `span::operator[](size_type)`: [span.elem] -/
def index (this : Ptr) (i : UInt64) : M Ptr := do
  if i ≥ (← size this) then undefined "an element behind the end of a span"
  return Tp.place (← data this) i.toNat
/-- `span::begin()`: [span.iterators] -/
def begin (result this : Ptr) : M Unit := do store result (← data this)
/-- `span::end()` -/
def end_ (result this : Ptr) : M Unit := do store result (Tp.place (← data this) (← size this).toNat)
/-- `span::subspan(size_type, size_type)`: [span.sub]: with the largest number of all, all that are left. -/
def subspan (result this : Ptr) (offset count : UInt64) : M Unit := do
  let n ← size this
  if offset > n || count ≠ npos && count > n - offset then undefined "a part of a span that isn't in it"
  set result (Tp.place (← data this) offset.toNat) (if count = npos then n - offset else count)

end Node.Cpp.Std.SpanOf

namespace Node.Cpp.Std.Reverse

/-- `sizeof(reverse_iterator)` -/
def size_of : Nat := 8

/-- `reverse_iterator::reverse_iterator(Iter)`: [reverse.iter.cons] -/
def ofIterator (this other : Ptr) : M Unit := copy 8 this other
/-- `reverse_iterator::reverse_iterator(const reverse_iterator &)`, `reverse_iterator::reverse_iterator(reverse_iterator &&)` -/
def ofReverse (this other : Ptr) : M Unit := copy 8 this other
/-- `reverse_iterator::base()`: [reverse.iter.conv] -/
def base (result this : Ptr) : M Unit := copy 8 result this
/-- `operator==(const reverse_iterator &, const reverse_iterator &)`: [reverse.iter.cmp] -/
def equal (a b : Ptr) : M Bool := return (← load Ptr a) == (← load Ptr b)
/-- `operator!=(const reverse_iterator &, const reverse_iterator &)` -/
def differ (a b : Ptr) : M Bool := return (← load Ptr a) != (← load Ptr b)
/-- `reverse_iterator::operator*()`, `reverse_iterator::operator->()`: [reverse.iter.elem]: the element before the one that it keeps. `backwards` is `--` of that iterator, and `leads` where one leads to. -/
def value (backwards leads : (this : Ptr) → M Ptr) (this : Ptr) : M Ptr := do
  let apart ← alloc 8
  copy 8 apart this
  discard (backwards apart)
  let p ← leads apart
  free apart
  return p
/-- `reverse_iterator::operator++()`: [reverse.iter.nav] -/
def next (backwards : (this : Ptr) → M Ptr) (this : Ptr) : M Ptr := do
  discard (backwards this)
  return this
/-- `reverse_iterator::operator++(int)` -/
def nextAfter (backwards : (this : Ptr) → M Ptr) (result this : Ptr) : M Unit := do
  copy 8 result this
  discard (backwards this)

end Node.Cpp.Std.Reverse
