import Node.Cpp.Std.Open
import Node.Cpp.Std.Iterator

/-!
# `std::vector`

[vector], with what [container.requirements.general] and [sequence.reqmts] ask of every container and of every sequence. The elements stand one behind the other in
one piece of memory. In memory a vector is 24 bytes, as GNU's library has it: where the first element is, the end of the last one, and the end of the memory; all
three are null as long as it has none.

The names in backticks in front of a comment are those of the functions of C++, by their declaration; the program that reads Node's C++ takes them from here.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Vector

/-- `sizeof(vector)` -/
def size_of : Nat := 24

variable (Tp : Element)

def first (this : Ptr) : M Ptr := load Ptr this
def behind (this : Ptr) : M Ptr := load Ptr (this +ₚ 8)

/-- How many elements there are. -/
def count (this : Ptr) : M Nat := return (← distance (← behind this) (← first this) Tp.size).toNat
/-- For how many there is memory. -/
def room (this : Ptr) : M Nat := return (← distance (← load Ptr (this +ₚ 16)) (← first this) Tp.size).toNat

/-- The place of the element `i` in some memory. -/
def place (p : Ptr) (i : Nat) : Ptr := Tp.place p i

def set (this first : Ptr) (count room : Nat) : M Unit := do
  store this first
  store (this +ₚ 8) (place Tp first count)
  store (this +ₚ 16) (place Tp first room)

/-- Memory for so many elements; none for 0. -/
def memory (n : Nat) : M Ptr := if n = 0 then pure .null else alloc (n * Tp.size)

/-- `vector::vector()` -/
def empty (this : Ptr) : M Unit := set Tp this .null 0 0
/-- `vector::vector(const allocator_type &)` -/
def emptyWith (this _allocator : Ptr) : M Unit := empty Tp this

/-- A new vector with `n` elements, each made by its number. -/
def ofEach (this : Ptr) (n : Nat) (make : Nat → Ptr → M Unit) : M Unit := do
  let p ← memory Tp n
  set Tp this p n n
  each n fun i => make i (place Tp p i)

/-- `vector::vector(size_type)`: [vector.cons] -/
def ofCount (this : Ptr) (n : UInt64) : M Unit := ofEach Tp this n.toNat fun _ p => Tp.fresh p
/-- `vector::vector(size_type, const allocator_type &)` -/
def ofCountWith (this : Ptr) (n : UInt64) (_allocator : Ptr) : M Unit := ofCount Tp this n
/-- `vector::vector(size_type, const value_type &)`: [vector.cons] -/
def ofCopies (this : Ptr) (n : UInt64) (x : Ptr) : M Unit := ofEach Tp this n.toNat fun _ p => Tp.copy p x

/-- `vector::vector(const vector &)`: [container.requirements.general] -/
def ofVector (this other : Ptr) : M Unit := do
  let n ← count Tp other
  let p ← memory Tp n
  set Tp this p n n
  Tp.copyAll n p (← first other)

/-- `vector::vector(ForwardIterator, ForwardIterator)`: [vector.cons] -/
def ofRange (ForwardIterator : Range) (this first last : Ptr) : M Unit := do
  let all := (← ForwardIterator.places first last).toArray
  ofEach Tp this all.size fun i p => ForwardIterator.make p all[i]!

/-- `vector::vector(vector &&)`: the memory goes over, and the other one is empty ([container.requirements.general]: it takes no time that depends on the size). -/
def ofMoved (this other : Ptr) : M Unit := do
  copy size_of this other
  empty Tp other

/-- `vector::vector(initializer_list)`: a list is where its first element is and how many there are ([support.initlist]). -/
def ofList (this list : Ptr) : M Unit := do
  let p ← load Ptr list
  ofEach Tp this (← load UInt64 (list +ₚ 8)).toNat fun i q => Tp.copy q (place Tp p i)

/-- The elements from `i` on end. -/
def endFrom (this : Ptr) (i : Nat) : M Unit := do
  let p ← first this
  Tp.finishAll ((← count Tp this) - i) (place Tp p i)
  store (this +ₚ 8) (place Tp p i)

/-- `vector::~vector()`: [container.requirements.general] -/
def finish (this : Ptr) : M Unit := do
  endFrom Tp this 0
  free (← first this)

/-- `vector::clear()`: [sequence.reqmts]; [vector.capacity] lets nothing but `shrink_to_fit` give memory back. -/
def clear (this : Ptr) : M Unit := endFrom Tp this 0

/-- `vector::size()` -/
def size (this : Ptr) : M UInt64 := return toSize (← count Tp this)
/-- `vector::capacity()`: [vector.capacity] -/
def capacity (this : Ptr) : M UInt64 := return toSize (← room Tp this)
/-- `vector::empty()` -/
def isEmpty (this : Ptr) : M Bool := return (← first this) == (← behind this)

/-- `vector::data()`: [vector.data] -/
def data (this : Ptr) : M Ptr := first this
/-- `vector::begin()`: an iterator is where its element is ([iterator.concept.contiguous]). -/
def begin (result this : Ptr) : M Unit := do store result (← first this)
/-- `vector::end()` -/
def end_ (result this : Ptr) : M Unit := do store result (← behind this)
/-- `vector::rbegin()`: a reverse iterator keeps the one behind its element ([reverse.iterators]). -/
def rbegin (result this : Ptr) : M Unit := end_ result this
/-- `vector::rend()` -/
def rend (result this : Ptr) : M Unit := begin result this

/-- `vector::operator[](size_type)`: [sequence.reqmts]; behind the end C++ gives it no meaning. -/
def index (this : Ptr) (i : UInt64) : M Ptr := do
  if i.toNat ≥ (← count Tp this) then undefined "an element behind the end of a vector"
  return place Tp (← first this) i.toNat

/-- `vector::at(size_type)`: [sequence.reqmts] -/
def at_ (this : Ptr) (i : UInt64) : M Ptr := do
  if i.toNat ≥ (← count Tp this) then thrown "std::out_of_range"
  index Tp this i

/-- `vector::front()` -/
def front (this : Ptr) : M Ptr := index Tp this 0
/-- `vector::back()` -/
def back (this : Ptr) : M Ptr := do
  let n ← count Tp this
  if n = 0 then undefined "the last element of an empty vector"
  return place Tp (← first this) (n - 1)

/-- Other memory for the elements, for `n` of them. -/
def grow (this : Ptr) (n : Nat) : M Unit := do
  let (old, k) := (← first this, ← count Tp this)
  let p ← memory Tp n
  Tp.relocate k p old
  free old
  set Tp this p k n

/-- `vector::reserve(size_type)`: [vector.capacity] -/
def reserve (this : Ptr) (n : UInt64) : M Unit := do if n.toNat > (← room Tp this) then grow Tp this n.toNat

/-- One more element at the end, made by `make`. What it is made from can be an element itself, so it is made before the others move. -/
def append (this : Ptr) (make : Ptr → M Unit) : M Ptr := do
  let (old, n) := (← first this, ← count Tp this)
  if n < (← room Tp this) then
    let p := place Tp old n
    make p
    store (this +ₚ 8) (place Tp old (n + 1))
    return p
  let more := Open.ofVector n 1
  let q ← memory Tp more
  let p := place Tp q n
  make p
  Tp.relocate n q old
  free old
  set Tp this q (n + 1) more
  return p

/-- `vector::emplace_back(Args &&...)`: [sequence.reqmts] -/
def emplaceBack (make : Ptr → M Unit) (this : Ptr) : M Ptr := append Tp this make
/-- `vector::push_back(const_reference)` -/
def pushBack (this x : Ptr) : M Unit := do discard <| append Tp this fun p => Tp.copy p x
/-- `vector::push_back(value_type &&)` -/
def pushBackMoved (this x : Ptr) : M Unit := do discard <| append Tp this fun p => Tp.move p x

/-- `vector::pop_back()` -/
def popBack (this : Ptr) : M Unit := do
  let n ← count Tp this
  if n = 0 then undefined "the last element of an empty vector"
  endFrom Tp this (n - 1)

/-- `vector::resize(size_type)`: [vector.capacity] -/
def resize (this : Ptr) (n : UInt64) : M Unit := do
  let old ← count Tp this
  if n.toNat ≤ old then endFrom Tp this n.toNat else do
    if n.toNat > (← room Tp this) then grow Tp this (Open.ofVector old (n.toNat - old))
    let p ← first this
    each (n.toNat - old) fun i => Tp.fresh (place Tp p (old + i))
    store (this +ₚ 8) (place Tp p n.toNat)

/-- The number of the element that an iterator leads to. -/
def numberOf (this iterator : Ptr) : M Nat := return (← distance (← load Ptr iterator) (← first this) Tp.size).toNat

/-- `n` more elements before the element `at_`, each made or assigned by its number ([sequence.reqmts]). `isApart` says that they are made from nothing in this vector. When
they are, they're made first, somewhere else. Then those behind move up. -/
def insertEach (this : Ptr) (at_ n : Nat) (isApart : Bool) (make assign : Nat → Ptr → M Unit) : M Unit := do
  if n = 0 then return
  let old ← count Tp this
  if at_ > old then undefined "a place behind the end of a vector"
  if old + n > (← room Tp this) then do
    let more := Open.ofVector old n
    let (p, q) := (← first this, ← memory Tp more)
    each n fun i => make i (place Tp q (at_ + i))
    Tp.relocate at_ q p
    Tp.relocate (old - at_) (place Tp q (at_ + n)) (place Tp p at_)
    free p
    set Tp this q (old + n) more
  else do
    let new ← if isApart then pure .null else memory Tp n
    if !isApart then each n fun i => make i (place Tp new i)
    let p ← first this
    -- From the last one down: into memory that nobody uses it is made, into that of another one it is assigned.
    eachBack (fun i => do
      let (from_, to_) := (place Tp p (at_ + i), at_ + i + n)
      if to_ ≥ old then Tp.move (place Tp p to_) from_ else Tp.moveAssign (place Tp p to_) from_) (old - at_)
    each n fun i => do
      let (from_, to_) := (place Tp new i, at_ + i)
      match isApart, decide (to_ ≥ old) with
      | true, true => make i (place Tp p to_)
      | true, false => assign i (place Tp p to_)
      | false, isNew =>
        if isNew then Tp.move (place Tp p to_) from_ else Tp.moveAssign (place Tp p to_) from_
        Tp.finish from_
    free new
    store (this +ₚ 8) (place Tp p (old + n))

/-- What an insertion gives: where the first new element is. -/
def inserted (result this : Ptr) (at_ : Nat) : M Unit := do store result (place Tp (← first this) at_)

/-- `vector::insert(const_iterator, const_reference)` -/
def insert (result this position x : Ptr) : M Unit := do
  let i ← numberOf Tp this position
  insertEach Tp this i 1 false (fun _ p => Tp.copy p x) fun _ p => Tp.assign p x
  inserted Tp result this i
/-- `vector::insert(const_iterator, value_type &&)` -/
def insertMoved (result this position x : Ptr) : M Unit := do
  let i ← numberOf Tp this position
  insertEach Tp this i 1 true (fun _ p => Tp.move p x) fun _ p => Tp.moveAssign p x
  inserted Tp result this i
/-- `vector::insert(const_iterator, size_type, const_reference)` -/
def insertMany (result this position : Ptr) (n : UInt64) (x : Ptr) : M Unit := do
  let i ← numberOf Tp this position
  insertEach Tp this i n.toNat false (fun _ p => Tp.copy p x) fun _ p => Tp.assign p x
  inserted Tp result this i

/-- `vector::insert(const_iterator, ForwardIterator, ForwardIterator)`: none of the range is an element of this one ([sequence.reqmts]). -/
def insertRange (ForwardIterator : Range) (result this position first last : Ptr) : M Unit := do
  let i ← numberOf Tp this position
  let all := (← ForwardIterator.places first last).toArray
  insertEach Tp this i all.size true (fun k p => ForwardIterator.make p all[k]!) fun k p => ForwardIterator.assign p all[k]!
  inserted Tp result this i

/-- `n` elements from the element `i` on go, and those behind move down ([vector.modifiers]). -/
def eraseFrom (this : Ptr) (i n : Nat) : M Unit := do
  if n = 0 then return
  let old ← count Tp this
  if i + n > old then undefined "an element behind the end of a vector"
  let p ← first this
  each (old - i - n) fun k => Tp.moveAssign (place Tp p (i + k)) (place Tp p (i + n + k))
  endFrom Tp this (old - n)

/-- `vector::erase(const_iterator)`: [sequence.reqmts] -/
def erase (result this position : Ptr) : M Unit := do
  let i ← numberOf Tp this position
  eraseFrom Tp this i 1
  inserted Tp result this i
/-- `vector::erase(const_iterator, const_iterator)` -/
def eraseRange (result this first last : Ptr) : M Unit := do
  let (i, j) := (← numberOf Tp this first, ← numberOf Tp this last)
  eraseFrom Tp this i (j - i)
  inserted Tp result this i

/-- The elements are `n` others then: some are assigned, the others made or ended ([sequence.reqmts], `assign`). -/
def assignEach (this : Ptr) (n : Nat) (make assign : Nat → Ptr → M Unit) : M Unit := do
  let old ← count Tp this
  if n > (← room Tp this) then do
    let p ← memory Tp n
    each n fun i => make i (place Tp p i)
    finish Tp this
    set Tp this p n n
  else do
    let p ← first this
    each (min n old) fun i => assign i (place Tp p i)
    if n ≤ old then endFrom Tp this n else do
      each (n - old) fun i => make (old + i) (place Tp p (old + i))
      store (this +ₚ 8) (place Tp p n)

/-- `vector::operator=(const vector &)`: [container.requirements.general] -/
def assign (this other : Ptr) : M Ptr := do
  if this ≠ other then
    let p ← first other
    assignEach Tp this (← count Tp other) (fun i q => Tp.copy q (place Tp p i)) fun i q => Tp.assign q (place Tp p i)
  return this
/-- `vector::operator=(vector &&)`: its own elements end, and the memory of the other one goes over. -/
def assignMoved (this other : Ptr) : M Ptr := do
  if this ≠ other then
    finish Tp this
    ofMoved Tp this other
  return this
/-- `vector::operator=(initializer_list)` -/
def assignList (this list : Ptr) : M Ptr := do
  let p ← load Ptr list
  assignEach Tp this (← load UInt64 (list +ₚ 8)).toNat (fun i q => Tp.copy q (place Tp p i)) fun i q => Tp.assign q (place Tp p i)
  return this
/-- `vector::assign(ForwardIterator, ForwardIterator)`: [sequence.reqmts] -/
def assignRange (ForwardIterator : Range) (this first last : Ptr) : M Unit := do
  let all := (← ForwardIterator.places first last).toArray
  assignEach Tp this all.size (fun i q => ForwardIterator.make q all[i]!) fun i q => ForwardIterator.assign q all[i]!
/-- `vector::assign(size_type, const_reference)`: the value is none of the elements. -/
def assignMany (this : Ptr) (n : UInt64) (x : Ptr) : M Unit := assignEach Tp this n.toNat (fun _ q => Tp.copy q x) fun _ q => Tp.assign q x

/-- `swap(vector &, vector &)`: [vector.erasure], as are the others of a container ([container.requirements.general]). -/
def swapped (a b : Ptr) : M Unit := do
  let (p, q) := (← readBytes a size_of, ← readBytes b size_of)
  writeBytes a q
  writeBytes b p
/-- `vector::swap(vector &)`: [vector.capacity] -/
def swap (this other : Ptr) : M Unit := do
  let (a, b) := (← readBytes this size_of, ← readBytes other size_of)
  writeBytes this b
  writeBytes other a

/-- A vector as an element of a container. -/
def element : Element where
  size := size_of
  isPlain := false
  fresh := empty Tp
  copy := ofVector Tp
  move := ofMoved Tp
  assign p q := discard (assign Tp p q)
  moveAssign p q := discard (assignMoved Tp p q)
  finish := finish Tp

end Node.Cpp.Std.Vector

namespace Node.Cpp.Std.Vector

/-- A vector as a range, whose elements have `size` bytes. -/
def whole (size : Nat) : Whole_ := ⟨fun this => do placesBetween size (← first this) (← behind this), fun result this n => do store result ((← first this) +ₚ n * size)⟩

end Node.Cpp.Std.Vector

namespace Node.Cpp.Std.Array

/-- An array as a range. -/
def whole (size n : Nat) : Whole_ := ⟨fun this => pure ((List.range n).map fun i => this +ₚ i * size), fun result this k => store result (this +ₚ k * size)⟩

end Node.Cpp.Std.Array
