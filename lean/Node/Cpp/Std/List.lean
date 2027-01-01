import Node.Cpp.Std.Iterator

/-!
# `std::list`

[list]: elements that each have memory of their own, so that the place of one stays while others come and go. In memory a list is 24 bytes: the first element, the last one, and how
many there are. An element has the next one, the one before, and from 16 on its value. The list itself stands behind its last element and before its first, so an iterator is where
its element is, and `end()` is the place of the list.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Chain

/-! ## A chain with a head, which sorted tables have too -/

def next (node : Ptr) : M Ptr := load Ptr node
def previous (node : Ptr) : M Ptr := load Ptr (node +ₚ 8)

/-- The second one comes right behind the first one. -/
def tie (a b : Ptr) : M Unit := do
  store a b
  store (b +ₚ 8) a

/-- A chain with nothing but its head. -/
def begin (head : Ptr) : M Unit := tie head head

/-- An element comes before another one, or to the end when that is the head. -/
def put (node before_ : Ptr) : M Unit := do
  let behind ← previous before_
  tie behind node
  tie node before_

/-- An element goes, and stays as it is. The one behind it. -/
def take (node : Ptr) : M Ptr := do
  let after ← next node
  tie (← previous node) after
  return after

/-- All elements from one on until another one. -/
def walk (last node : Ptr) (found : List Ptr) : M (List Ptr) := do
  if node = last then return found.reverse
  walk last (← next node) (node :: found)
partial_fixpoint

def nodes (head : Ptr) : M (List Ptr) := do walk head (← next head) []

/-- The elements of one chain are those of another head then, and the first one has none. -/
def hand (from_ to_ : Ptr) : M Unit := do
  let (first, last) := (← next from_, ← previous from_)
  if first = from_ then begin to_ else
    tie to_ first
    tie last to_
    begin from_

end Node.Cpp.Std.Chain

namespace Node.Cpp.Std.ListOf

open Chain

/-- `sizeof(list)` -/
def size_of : Nat := 24

variable (Tp : Element)

def valueAt (node : Ptr) : Ptr := node +ₚ 16
def count (this : Ptr) : M Nat := return (← load UInt64 (this +ₚ 16)).toNat
def counted (this : Ptr) (change : Nat → Nat) : M Unit := do store (this +ₚ 16) (toSize (change (← count this)))

/-- An element that is in no list, with its value. -/
def made (make : Ptr → M Unit) : M Ptr := do
  let node ← alloc (16 + Tp.size)
  make (valueAt node)
  return node

def drop (node : Ptr) : M Unit := do
  Tp.finish (valueAt node)
  free node

/-- A new element before another one. -/
def insertBefore (this before_ : Ptr) (make : Ptr → M Unit) : M Ptr := do
  let node ← made Tp make
  put node before_
  counted this (· + 1)
  return node

def remove (this node : Ptr) : M Ptr := do
  if node = this then undefined "the element behind all of a list"
  let after ← take node
  counted this (· - 1)
  drop Tp node
  return after

/-- `list::list()`: [list.cons] -/
def empty (this : Ptr) : M Unit := do
  begin this
  store (this +ₚ 16) (0 : UInt64)
/-- `list::list(const list &)`: [container.requirements.general] -/
def ofList (this other : Ptr) : M Unit := do
  empty this
  (← nodes other).forM fun x => discard (insertBefore Tp this this (Tp.copy · (valueAt x)))
/-- `list::list(initializer_list)`: [sequence.reqmts] -/
def ofInitializers (this list : Ptr) : M Unit := do
  empty this
  let p ← load Ptr list
  each (← load UInt64 (list +ₚ 8)).toNat fun i => discard (insertBefore Tp this this (Tp.copy · (Tp.place p i)))
/-- `list::list(list &&)`: the elements go over, and the other one is empty. -/
def ofMoved (this other : Ptr) : M Unit := do
  hand other this
  copy 8 (this +ₚ 16) (other +ₚ 16)
  store (other +ₚ 16) (0 : UInt64)
/-- `list::clear()`: [list.modifiers] -/
def clear (this : Ptr) : M Unit := do
  let all ← nodes this
  empty this
  all.forM (drop Tp)
/-- `list::~list()` -/
def finish (this : Ptr) : M Unit := clear Tp this
/-- `list::operator=(list &&)` -/
def assignMoved (this other : Ptr) : M Ptr := do
  if this ≠ other then
    clear Tp this
    ofMoved this other
  return this

/-- `list::begin()`, `list::cbegin()` -/
def begin_ (result this : Ptr) : M Unit := do store result (← next this)
/-- `list::end()`, `list::cend()` -/
def end_ (result this : Ptr) : M Unit := store result this
/-- `list::rbegin()`: [reverse.iterators]: a reverse iterator keeps the one behind its element. -/
def rbegin (result this : Ptr) : M Unit := store result this
/-- `list::rend()` -/
def rend (result this : Ptr) : M Unit := do store result (← next this)
/-- `list::size()`: [container.requirements.general] -/
def size (this : Ptr) : M UInt64 := load UInt64 (this +ₚ 16)
/-- `list::empty()` -/
def isEmpty (this : Ptr) : M Bool := return (← next this) == this

/-- `list::front()`: [sequence.reqmts] -/
def front (this : Ptr) : M Ptr := do
  let node ← next this
  if node = this then undefined "the first element of an empty list"
  return valueAt node
/-- `list::back()` -/
def back (this : Ptr) : M Ptr := do
  let node ← previous this
  if node = this then undefined "the last element of an empty list"
  return valueAt node

/-- `list::emplace_front(Args &&...)`: [list.modifiers] -/
def emplaceFront (make : Ptr → M Unit) (this : Ptr) : M Ptr := return valueAt (← insertBefore Tp this (← next this) make)
/-- `list::emplace_back(Args &&...)` -/
def emplaceBack (make : Ptr → M Unit) (this : Ptr) : M Ptr := return valueAt (← insertBefore Tp this this make)
/-- `list::push_front(const value_type &)` -/
def pushFront (this x : Ptr) : M Unit := do discard (insertBefore Tp this (← next this) (Tp.copy · x))
/-- `list::push_front(value_type &&)` -/
def pushFrontMoved (this x : Ptr) : M Unit := do discard (insertBefore Tp this (← next this) (Tp.move · x))
/-- `list::push_back(const value_type &)` -/
def pushBack (this x : Ptr) : M Unit := discard (insertBefore Tp this this (Tp.copy · x))
/-- `list::push_back(value_type &&)` -/
def pushBackMoved (this x : Ptr) : M Unit := discard (insertBefore Tp this this (Tp.move · x))
/-- `list::pop_front()` -/
def popFront (this : Ptr) : M Unit := do discard (remove Tp this (← next this))
/-- `list::pop_back()` -/
def popBack (this : Ptr) : M Unit := do discard (remove Tp this (← previous this))
/-- `list::erase(const_iterator)`: the one behind it. -/
def erase (result this position : Ptr) : M Unit := do store result (← remove Tp this (← load Ptr position))

/-- `list::splice(const_iterator, list &, const_iterator)`: [list.ops]: an element of another list, or of this one, comes before `position`; it keeps its place. -/
def splice (this position other i : Ptr) : M Unit := do
  let (before_, node) := (← load Ptr position, ← load Ptr i)
  if before_ = node ∨ before_ = (← next node) then return
  discard (take node)
  counted other (· - 1)
  put node before_
  counted this (· + 1)

end Node.Cpp.Std.ListOf

namespace Node.Cpp.Std.ListIterator

/-- `sizeof(list_iterator)`, `sizeof(list_const_iterator)` -/
def size_of : Nat := 8

/-- `list_iterator::list_iterator()`, `list_const_iterator::list_const_iterator()` -/
def empty (this : Ptr) : M Unit := store this Ptr.null
/-- `list_iterator::list_iterator(const list_iterator &)`, `list_iterator::list_iterator(list_iterator &&)`, `list_const_iterator::list_const_iterator(const list_const_iterator &)`, `list_const_iterator::list_const_iterator(list_const_iterator &&)`, `list_const_iterator::list_const_iterator(const list_iterator &)` -/
def ofIterator (this other : Ptr) : M Unit := copy 8 this other
/-- `list_iterator::operator=(const list_iterator &)`, `list_iterator::operator=(list_iterator &&)`, `list_const_iterator::operator=(const list_const_iterator &)`, `list_const_iterator::operator=(list_const_iterator &&)` -/
def assign (this other : Ptr) : M Ptr := do
  copy 8 this other
  return this
/-- `list_iterator::~list_iterator()`, `list_const_iterator::~list_const_iterator()` -/
def finish (_this : Ptr) : M Unit := pure ()
/-- `list_iterator::operator*()`, `list_iterator::operator->()`, `list_const_iterator::operator*()`, `list_const_iterator::operator->()`: [input.iterators] -/
def value (this : Ptr) : M Ptr := return ListOf.valueAt (← load Ptr this)
/-- `list_iterator::operator++()`, `list_const_iterator::operator++()` -/
def next (this : Ptr) : M Ptr := do
  store this (← Chain.next (← load Ptr this))
  return this
/-- `list_iterator::operator--()`, `list_const_iterator::operator--()`: [bidirectional.iterators] -/
def previous (this : Ptr) : M Ptr := do
  store this (← Chain.previous (← load Ptr this))
  return this
/-- `list_iterator::operator++(int)`, `list_const_iterator::operator++(int)` -/
def nextAfter (result this : Ptr) : M Unit := do
  copy 8 result this
  discard (next this)
/-- `list_iterator::operator--(int)`, `list_const_iterator::operator--(int)` -/
def previousAfter (result this : Ptr) : M Unit := do
  copy 8 result this
  discard (previous this)
/-- `list_iterator::operator==(const list_iterator &, const list_iterator &)`, `list_const_iterator::operator==(const list_const_iterator &, const list_const_iterator &)` -/
def equal (a b : Ptr) : M Bool := return (← load Ptr a) == (← load Ptr b)
/-- `list_iterator::operator!=(const list_iterator &, const list_iterator &)`, `list_const_iterator::operator!=(const list_const_iterator &, const list_const_iterator &)` -/
def differ (a b : Ptr) : M Bool := return (← load Ptr a) != (← load Ptr b)

def steps : Steps := ⟨fun first last => return (← Chain.walk (← load Ptr last) (← load Ptr first) []).map ListOf.valueAt, stepped next⟩

end Node.Cpp.Std.ListIterator
