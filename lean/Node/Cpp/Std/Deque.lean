import Node.Cpp.Std.Iterator

/-!
# `std::deque`

[deque]: elements that come and go at both ends while the place of the others stays. Here each element has memory of its own, and a list has their places one behind the other, with
room at both ends. In memory a deque is 80 bytes: the list, for how many it has room, where its first one is, and how many there are; the rest is empty. An iterator is a place in that
list, 32 bytes long.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Deque

/-- `sizeof(deque)` -/
def size_of : Nat := 80

variable (Tp : Element)

def slots (this : Ptr) : M Ptr := load Ptr this
def room (this : Ptr) : M Nat := return (← load UInt64 (this +ₚ 8)).toNat
def first (this : Ptr) : M Nat := return (← load UInt64 (this +ₚ 16)).toNat
def count (this : Ptr) : M Nat := return (← load UInt64 (this +ₚ 24)).toNat
def set (this slots : Ptr) (room first count : Nat) : M Unit := do
  store this slots
  store (this +ₚ 8) (toSize room)
  store (this +ₚ 16) (toSize first)
  store (this +ₚ 24) (toSize count)

/-- Where the place of the element `i` is noted. -/
def slot (this : Ptr) (i : Nat) : M Ptr := return (← slots this) +ₚ 8 * ((← first this) + i)
def element (this : Ptr) (i : Nat) : M Ptr := do
  if i ≥ (← count this) then undefined "an element behind the end of a deque"
  load Ptr (← slot this i)

/-- The list gets longer, with as much room before its elements as behind them. -/
def grow (this : Ptr) : M Unit := do
  let (old, n) := (← slots this, ← count this)
  let new ← alloc (8 * (3 * n + 8))
  copy (8 * n) (new +ₚ 8 * (n + 4)) (← slot this 0)
  free old
  set this new (3 * n + 8) (n + 4) n

def drop (p : Ptr) : M Unit := do
  Tp.finish p
  free p

/-- A new element at the end. -/
def append (this : Ptr) (make : Ptr → M Unit) : M Ptr := do
  let p ← alloc Tp.size
  make p
  if (← first this) + (← count this) = (← room this) then grow this
  let n ← count this
  store (← slot this n) p
  store (this +ₚ 24) (toSize (n + 1))
  return p
/-- A new element at the beginning. -/
def prepend (this : Ptr) (make : Ptr → M Unit) : M Ptr := do
  let p ← alloc Tp.size
  make p
  if (← first this) = 0 then grow this
  store (this +ₚ 16) (toSize ((← first this) - 1))
  store (this +ₚ 24) (toSize ((← count this) + 1))
  store (← slot this 0) p
  return p

/-- The places of all elements. -/
def all (this : Ptr) : M (List Ptr) := do
  let n ← count this
  (List.range n).mapM fun i => do load Ptr (← slot this i)

/-- The elements from `n` on go. -/
def cut (this : Ptr) (n : Nat) : M Unit := do
  let gone := (← all this).drop n
  store (this +ₚ 24) (toSize (min n (← count this)))
  gone.forM (drop Tp)

/-- `deque::deque()`: [deque.cons] -/
def empty (this : Ptr) : M Unit := set this .null 0 0 0
/-- `deque::deque(const deque &)` -/
def ofDeque (this other : Ptr) : M Unit := do
  empty this
  (← all other).forM fun x => discard (append Tp this (Tp.copy · x))
/-- `deque::deque(initializer_list)`: [sequence.reqmts] -/
def ofInitializers (this list : Ptr) : M Unit := do
  empty this
  let p ← load Ptr list
  each (← load UInt64 (list +ₚ 8)).toNat fun i => discard (append Tp this (Tp.copy · (Tp.place p i)))
/-- `deque::deque(deque &&)` -/
def ofMoved (this other : Ptr) : M Unit := do
  copy 32 this other
  empty other
/-- `deque::clear()`: [sequence.reqmts] -/
def clear (this : Ptr) : M Unit := cut Tp this 0
/-- `deque::~deque()` -/
def finish (this : Ptr) : M Unit := do
  clear Tp this
  free (← slots this)
/-- `deque::operator=(const deque &)` -/
def assign (this other : Ptr) : M Ptr := do
  if this ≠ other then
    finish Tp this
    ofDeque Tp this other
  return this
/-- `deque::operator=(deque &&)` -/
def assignMoved (this other : Ptr) : M Ptr := do
  if this ≠ other then
    finish Tp this
    ofMoved this other
  return this
/-- `deque::swap(deque &)`: [container.requirements.general] -/
def swap (this other : Ptr) : M Unit := do
  let (a, b) := (← readBytes this 32, ← readBytes other 32)
  writeBytes this b
  writeBytes other a

/-- `deque::size()` -/
def size (this : Ptr) : M UInt64 := load UInt64 (this +ₚ 24)
/-- `deque::empty()` -/
def isEmpty (this : Ptr) : M Bool := return (← count this) == 0
/-- `deque::begin()`, `deque::cbegin()` -/
def begin (result this : Ptr) : M Unit := do store result (← slot this 0)
/-- `deque::end()`, `deque::cend()` -/
def end_ (result this : Ptr) : M Unit := do store result (← slot this (← count this))
/-- `deque::operator[](size_type)`: [sequence.reqmts] -/
def index (this : Ptr) (i : UInt64) : M Ptr := element this i.toNat
/-- `deque::at(size_type)` -/
def at_ (this : Ptr) (i : UInt64) : M Ptr := do
  if i.toNat ≥ (← count this) then thrown "std::out_of_range"
  element this i.toNat
/-- `deque::front()` -/
def front (this : Ptr) : M Ptr := element this 0
/-- `deque::back()` -/
def back (this : Ptr) : M Ptr := do element this ((← count this) - 1)

/-- `deque::emplace_back(Args &&...)`: [deque.modifiers] -/
def emplaceBack (make : Ptr → M Unit) (this : Ptr) : M Ptr := append Tp this make
/-- `deque::emplace_front(Args &&...)` -/
def emplaceFront (make : Ptr → M Unit) (this : Ptr) : M Ptr := prepend Tp this make
/-- `deque::push_back(const value_type &)` -/
def pushBack (this x : Ptr) : M Unit := discard (append Tp this (Tp.copy · x))
/-- `deque::push_back(value_type &&)` -/
def pushBackMoved (this x : Ptr) : M Unit := discard (append Tp this (Tp.move · x))
/-- `deque::push_front(const value_type &)` -/
def pushFront (this x : Ptr) : M Unit := discard (prepend Tp this (Tp.copy · x))
/-- `deque::push_front(value_type &&)` -/
def pushFrontMoved (this x : Ptr) : M Unit := discard (prepend Tp this (Tp.move · x))
/-- `deque::pop_back()` -/
def popBack (this : Ptr) : M Unit := do
  let n ← count this
  if n = 0 then undefined "the last element of an empty deque"
  cut Tp this (n - 1)
/-- `deque::pop_front()` -/
def popFront (this : Ptr) : M Unit := do
  let p ← element this 0
  store (this +ₚ 16) (toSize ((← first this) + 1))
  store (this +ₚ 24) (toSize ((← count this) - 1))
  drop Tp p

/-- `deque::resize(size_type)`: [deque.capacity] -/
def resize (this : Ptr) (n : UInt64) : M Unit := do
  let old ← count this
  if n.toNat ≤ old then cut Tp this n.toNat else each (n.toNat - old) fun _ => discard (append Tp this Tp.fresh)
/-- `deque::shrink_to_fit()`: [deque.capacity]: a request that binds nobody. -/
def shrinkToFit (_this : Ptr) : M Unit := pure ()

/-- `deque::erase(const_iterator)`: [deque.modifiers]: the elements on the shorter side move by one, and the last one there goes. -/
def erase (result this position : Ptr) : M Unit := do
  let n ← count this
  let i := (← distance (← load Ptr position) (← slot this 0) 8).toNat
  if i ≥ n then undefined "an element behind the end of a deque"
  if i < n - i - 1 then
    eachBack (fun k => do Tp.moveAssign (← element this (k + 1)) (← element this k)) i
    popFront Tp this
  else
    each (n - i - 1) fun k => do Tp.moveAssign (← element this (i + k)) (← element this (i + k + 1))
    popBack Tp this
  store result (← slot this i)

end Node.Cpp.Std.Deque

namespace Node.Cpp.Std.DequeIterator

/-- `sizeof(deque_iterator)` -/
def size_of : Nat := 32

/-- `deque_iterator::deque_iterator()` -/
def empty (this : Ptr) : M Unit := store this Ptr.null
/-- `deque_iterator::deque_iterator(const deque_iterator &)`, `deque_iterator::deque_iterator(deque_iterator &&)` -/
def ofIterator (this other : Ptr) : M Unit := copy 8 this other
/-- `deque_iterator::operator=(const deque_iterator &)`, `deque_iterator::operator=(deque_iterator &&)` -/
def assign (this other : Ptr) : M Ptr := do
  copy 8 this other
  return this
/-- `deque_iterator::~deque_iterator()` -/
def finish (_this : Ptr) : M Unit := pure ()
/-- `deque_iterator::operator*()`, `deque_iterator::operator->()`: [input.iterators] -/
def value (this : Ptr) : M Ptr := do load Ptr (← load Ptr this)
/-- `deque_iterator::operator++()` -/
def next (this : Ptr) : M Ptr := Contiguous.next 8 this
/-- `deque_iterator::operator--()` -/
def previous (this : Ptr) : M Ptr := Contiguous.previous 8 this
/-- `deque_iterator::operator++(int)` -/
def nextAfter (result this : Ptr) : M Unit := Contiguous.nextAfter 8 result this
/-- `deque_iterator::operator+=(difference_type)` -/
def advance (this : Ptr) (n : Int64) : M Ptr := Contiguous.advance 8 this n
/-- `deque_iterator::operator+(difference_type)` -/
def further (result this : Ptr) (n : Int64) : M Unit := Contiguous.further 8 result this n
/-- `deque_iterator::operator-(const deque_iterator &, const deque_iterator &)` -/
def difference (a b : Ptr) : M Int64 := Contiguous.difference 8 a b
/-- `deque_iterator::operator==(const deque_iterator &, const deque_iterator &)` -/
def equal (a b : Ptr) : M Bool := Contiguous.equal a b
/-- `deque_iterator::operator!=(const deque_iterator &, const deque_iterator &)` -/
def differ (a b : Ptr) : M Bool := Contiguous.differ a b

def steps : Steps := ⟨fun first last => do (← Contiguous.places 8 first last).mapM fun p => load Ptr p, (Contiguous.steps 8).further⟩

end Node.Cpp.Std.DequeIterator
