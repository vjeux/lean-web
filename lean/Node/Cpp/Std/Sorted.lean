import Node.Cpp.Std.List

/-!
# `std::map`, `std::set` and `std::multiset`

[associative]: elements in the order of their keys. The draft says how many comparisons a search may take, and nothing of the form. Here the elements are a chain in their order, each
with memory of its own so that its place stays, and beside the chain stands a list of their places, in which a search goes by halves. In memory a table is 48 bytes: the first
element, the last one, how many there are, the list of their places, and for how many it has room. `end()` is the place of the table, as in a list. Of an element the key is the
first part. `Compare` is `a < b` of two keys.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Sorted

open Chain ListOf

/-- `sizeof(map)`, `sizeof(set)`, `sizeof(multiset)` -/
def size_of : Nat := 48

variable (value_type : Element) (Compare : (a b : Ptr) → M Bool)

def places (this : Ptr) : M Ptr := load Ptr (this +ₚ 24)
def room (this : Ptr) : M Nat := return (← load UInt64 (this +ₚ 32)).toNat

/-- The element with a number, and the table itself behind the last one. -/
def nodeAt (this : Ptr) (n i : Nat) : M Ptr := do if i < n then load Ptr ((← places this) +ₚ 8 * i) else pure this

/-- How many of the elements between two numbers a question holds for, when it holds for none behind one for which it doesn't. -/
def split (holds : Ptr → M Bool) (at_ : Ptr) : (fuel low high : Nat) → M Nat
  | 0, low, _ => pure low
  | fuel + 1, low, high => do
    if low ≥ high then return low
    let middle := (low + high) / 2
    if ← holds (valueAt (← load Ptr (at_ +ₚ 8 * middle))) then split holds at_ fuel (middle + 1) high else split holds at_ fuel low middle

/-- The number of the first element whose key isn't smaller: [associative.reqmts], `lower_bound`. -/
def lower (this key : Ptr) : M Nat := do
  let n ← count this
  split (Compare · key) (← places this) (n + 1) 0 n
/-- The number of the first element whose key is larger: `upper_bound`. -/
def upper (this key : Ptr) : M Nat := do
  let n ← count this
  split (fun x => return !(← Compare key x)) (← places this) (n + 1) 0 n

/-- The first element with an equivalent key, or the table itself. -/
def find (this key : Ptr) : M Ptr := do
  let n ← count this
  let node ← nodeAt this n (← lower Compare this key)
  if node = this then return this
  if ← Compare key (valueAt node) then return this
  return node

def begin (this : Ptr) : M Unit := do
  Chain.begin this
  store (this +ₚ 16) (0 : UInt64)
  store (this +ₚ 24) Ptr.null
  store (this +ₚ 32) (0 : UInt64)

/-- An element that is in no table comes to a number. -/
def insertAt (this node : Ptr) (i : Nat) : M Unit := do
  let n ← count this
  put node (← nodeAt this n i)
  let old ← places this
  if n < (← room this) then
    copy (8 * (n - i)) (old +ₚ 8 * (i + 1)) (old +ₚ 8 * i)
    store (old +ₚ 8 * i) node
  else
    let more := 2 * n + 4
    let new ← alloc (8 * more)
    copy (8 * i) new old
    copy (8 * (n - i)) (new +ₚ 8 * (i + 1)) (old +ₚ 8 * i)
    store (new +ₚ 8 * i) node
    free old
    store (this +ₚ 24) new
    store (this +ₚ 32) (toSize more)
  counted this (· + 1)

/-- The number of an element. -/
def numberOf (this node : Ptr) : M Nat := do
  let (n, p) := (← count this, ← places this)
  go p node n (← lower Compare this (valueAt node))
where
  go (p node : Ptr) : Nat → Nat → M Nat
    | 0, _ => undefined "an element of another table"
    | left + 1, i => do if (← load Ptr (p +ₚ 8 * i)) = node then return i else go p node left (i + 1)

/-- An element goes. The one behind it. -/
def remove (this node : Ptr) : M Ptr := do
  if node = this then undefined "the element behind all of a table"
  let (n, i, p) := (← count this, ← numberOf Compare this node, ← places this)
  copy (8 * (n - i - 1)) (p +ₚ 8 * i) (p +ₚ 8 * (i + 1))
  let after ← take node
  counted this (· - 1)
  drop value_type node
  return after

/-- [associative.reqmts], `emplace` with unique keys: the value is made, and goes again when there is an equivalent key. The element, and whether it is new. -/
def insertUnique (this : Ptr) (make : Ptr → M Unit) : M (Ptr × Bool) := do
  let node ← ListOf.made value_type make
  let old ← find Compare this (valueAt node)
  if old ≠ this then
    drop value_type node
    return (old, false)
  insertAt this node (← lower Compare this (valueAt node))
  return (node, true)
/-- [map.modifiers], `try_emplace`: the value is only made when no element has the key. -/
def insertKey (this key : Ptr) (make : Ptr → M Unit) : M (Ptr × Bool) := do
  let old ← find Compare this key
  if old ≠ this then return (old, false)
  let i ← lower Compare this key
  let node ← ListOf.made value_type make
  insertAt this node i
  return (node, true)
/-- [associative.reqmts], `insert` with equivalent keys: behind all equivalent ones. -/
def insertMulti (this : Ptr) (make : Ptr → M Unit) : M Ptr := do
  let node ← ListOf.made value_type make
  insertAt this node (← upper Compare this (valueAt node))
  return node

/-- All elements with an equivalent key. -/
def allWith (this key : Ptr) : M (List Ptr) := do
  let n ← count this
  let (i, j) := (← lower Compare this key, ← upper Compare this key)
  walk (← nodeAt this n j) (← nodeAt this n i) []

/-! ## The members -/

/-- `map::map()`, `set::set()`, `multiset::multiset()`: [map.cons], [set.cons], [multiset.cons] -/
def empty (this : Ptr) : M Unit := begin this
/-- `map::map(const map &)`, `set::set(const set &)`, `multiset::multiset(const multiset &)` -/
def ofTable (this other : Ptr) : M Unit := do
  begin this
  let mut i := 0
  for x in ← nodes other do
    insertAt this (← ListOf.made value_type (value_type.copy · (valueAt x))) i
    i := i + 1
/-- `map::map(map &&)`, `set::set(set &&)`, `multiset::multiset(multiset &&)` -/
def ofMoved (this other : Ptr) : M Unit := do
  hand other this
  copy 24 (this +ₚ 16) (other +ₚ 16)
  begin other
/-- `map::clear()`, `set::clear()`, `multiset::clear()`: [associative.reqmts] -/
def clear (this : Ptr) : M Unit := do
  let (all, p) := (← nodes this, ← places this)
  begin this
  free p
  all.forM (drop value_type)
/-- `map::~map()`, `set::~set()`, `multiset::~multiset()` -/
def finish (this : Ptr) : M Unit := clear value_type this
/-- `map::operator=(const map &)`, `set::operator=(const set &)` -/
def assign (this other : Ptr) : M Ptr := do
  if this ≠ other then
    clear value_type this
    ofTable value_type this other
  return this
/-- `map::operator=(map &&)`, `set::operator=(set &&)` -/
def assignMoved (this other : Ptr) : M Ptr := do
  if this ≠ other then
    clear value_type this
    ofMoved this other
  return this

/-- `map::begin()`, `map::cbegin()`, `set::begin()`, `set::cbegin()`, `multiset::begin()` -/
def begin_ (result this : Ptr) : M Unit := do store result (← next this)
/-- `map::end()`, `map::cend()`, `set::end()`, `set::cend()`, `multiset::end()` -/
def end_ (result this : Ptr) : M Unit := store result this
/-- `map::size()`, `set::size()`, `multiset::size()` -/
def size (this : Ptr) : M UInt64 := load UInt64 (this +ₚ 16)
/-- `map::empty()`, `set::empty()`, `multiset::empty()` -/
def isEmpty (this : Ptr) : M Bool := return (← next this) == this

/-- `map::find(const key_type &)`, `set::find(const key_type &)`, `multiset::find(const key_type &)`: [associative.reqmts] -/
def find_ (result this key : Ptr) : M Unit := do store result (← find Compare this key)
/-- `map::contains(const key_type &)`, `set::contains(const key_type &)`, `multiset::contains(const key_type &)` -/
def contains (this key : Ptr) : M Bool := return (← find Compare this key) != this
/-- `map::count(const key_type &)`, `set::count(const key_type &)`, `multiset::count(const key_type &)` -/
def count_ (this key : Ptr) : M UInt64 := return toSize (← allWith Compare this key).length
/-- `map::lower_bound(const key_type &)`, `set::lower_bound(const key_type &)`, `multiset::lower_bound(const key_type &)` -/
def lowerBound (result this key : Ptr) : M Unit := do store result (← nodeAt this (← count this) (← lower Compare this key))
/-- `map::upper_bound(const key_type &)`, `set::upper_bound(const key_type &)`, `multiset::upper_bound(const key_type &)` -/
def upperBound (result this key : Ptr) : M Unit := do store result (← nodeAt this (← count this) (← upper Compare this key))

/-- A new element and whether it is one, as a `pair<iterator, bool>`. -/
def told (result : Ptr) (x : Ptr × Bool) : M Unit := do
  store result x.1
  store (result +ₚ 8) x.2

/-- `map::emplace(Args &&...)`, `set::emplace(Args &&...)`: [associative.reqmts] -/
def emplace (make : Ptr → M Unit) (result this : Ptr) : M Unit := do told result (← insertUnique value_type Compare this make)
/-- `map::insert(const value_type &)`, `set::insert(const value_type &)` -/
def insert (result this x : Ptr) : M Unit := do told result (← insertUnique value_type Compare this (value_type.copy · x))
/-- `map::insert(value_type &&)`, `set::insert(value_type &&)` -/
def insertMoved (result this x : Ptr) : M Unit := do told result (← insertUnique value_type Compare this (value_type.move · x))
/-- `map::insert(InputIterator, InputIterator)`, `set::insert(InputIterator, InputIterator)` -/
def insertRange (InputIterator : Range) (this first last : Ptr) : M Unit := do
  (← InputIterator.places first last).forM fun x => discard (insertUnique value_type Compare this (InputIterator.make · x))
/-- `multiset::insert(InputIterator, InputIterator)` -/
def insertRangeMulti (InputIterator : Range) (this first last : Ptr) : M Unit := do
  (← InputIterator.places first last).forM fun x => discard (insertMulti value_type Compare this (InputIterator.make · x))
/-- `multiset::operator=(const multiset &)`: [associative.reqmts] -/
def assignMulti (this other : Ptr) : M Ptr := assign value_type this other
/-- `multiset::operator=(multiset &&)` -/
def assignMultiMoved (this other : Ptr) : M Ptr := assignMoved value_type this other
/-- `set::set(InputIterator, InputIterator)`: [set.cons] -/
def ofRange (InputIterator : Range) (this first last : Ptr) : M Unit := do
  begin this
  insertRange value_type Compare InputIterator this first last
/-- `multiset::multiset(InputIterator, InputIterator)`: [multiset.cons] -/
def ofRangeMulti (InputIterator : Range) (this first last : Ptr) : M Unit := do
  begin this
  insertRangeMulti value_type Compare InputIterator this first last
/-- `multiset::multiset(InputIterator, InputIterator, const value_compare &)` -/
def ofRangeMultiWith (InputIterator : Range) (this first last _compare : Ptr) : M Unit := ofRangeMulti value_type Compare InputIterator this first last
/-- `set::set(InputIterator, InputIterator, const value_compare &)` -/
def ofRangeWith (InputIterator : Range) (this first last _compare : Ptr) : M Unit := ofRange value_type Compare InputIterator this first last
/-- `multiset::insert(const value_type &)` -/
def insertOneMulti (result this x : Ptr) : M Unit := do store result (← insertMulti value_type Compare this (value_type.copy · x))
/-- `multiset::insert(value_type &&)` -/
def insertOneMultiMoved (result this x : Ptr) : M Unit := do store result (← insertMulti value_type Compare this (value_type.move · x))
/-- `set::set(initializer_list)`, `map::map(initializer_list)` -/
def ofList (this list : Ptr) : M Unit := do
  begin this
  let p ← load Ptr list
  each (← load UInt64 (list +ₚ 8)).toNat fun i => discard (insertUnique value_type Compare this (value_type.copy · (value_type.place p i)))
/-- `set::set(initializer_list, const value_compare &)`, `map::map(initializer_list, const key_compare &)` -/
def ofListWith (this list _compare : Ptr) : M Unit := ofList value_type Compare this list

/-- `map::operator[](const key_type &)`: [map.access] -/
def index (Key Tp : Element) (second : Nat) (this key : Ptr) : M Ptr := do
  let (node, _) ← insertKey value_type Compare this key fun p => do Key.copy p key; Tp.fresh (p +ₚ second)
  return valueAt node +ₚ second
/-- `map::operator[](key_type &&)` -/
def indexMoved (Key Tp : Element) (second : Nat) (this key : Ptr) : M Ptr := do
  let (node, _) ← insertKey value_type Compare this key fun p => do Key.move p key; Tp.fresh (p +ₚ second)
  return valueAt node +ₚ second
/-- `map::at(const key_type &)`: [map.access] -/
def at_ (second : Nat) (this key : Ptr) : M Ptr := do
  let node ← find Compare this key
  if node = this then thrown "std::out_of_range"
  return valueAt node +ₚ second
/-- `map::insert_or_assign(const key_type &, Vp &&)`, `map::insert_or_assign(key_type &&, Vp &&)`: [map.modifiers] -/
def insertOrAssign (make : Ptr → M Unit) (assign_second : Ptr → M Unit) (second : Nat) (result this key : Ptr) : M Unit := do
  let x ← insertKey value_type Compare this key make
  if !x.2 then assign_second (valueAt x.1 +ₚ second)
  told result x

/-- `map::erase(iterator)`, `map::erase(const_iterator)`, `set::erase(const_iterator)`, `multiset::erase(const_iterator)`: [associative.reqmts] -/
def erase (result this position : Ptr) : M Unit := do store result (← remove value_type Compare this (← load Ptr position))
/-- `map::erase(const key_type &)`, `set::erase(const key_type &)`, `multiset::erase(const key_type &)` -/
def eraseKey (this key : Ptr) : M UInt64 := do
  let all ← allWith Compare this key
  -- The key can be that of the element itself, so nothing is asked of it any more.
  all.forM fun node => discard (remove value_type Compare this node)
  return toSize all.length

end Node.Cpp.Std.Sorted

namespace Node.Cpp.Std.SortedIterator

/-- `sizeof(map_iterator)`, `sizeof(map_const_iterator)`, `sizeof(tree_const_iterator)`, `sizeof(tree_iterator)` -/
def size_of : Nat := 8

/-- `map_iterator::map_iterator()`, `map_const_iterator::map_const_iterator()`, `tree_const_iterator::tree_const_iterator()` -/
def empty (this : Ptr) : M Unit := store this Ptr.null
/-- `map_iterator::map_iterator(const map_iterator &)`, `map_iterator::map_iterator(map_iterator &&)`, `map_const_iterator::map_const_iterator(const map_const_iterator &)`, `map_const_iterator::map_const_iterator(map_const_iterator &&)`, `map_const_iterator::map_const_iterator(map_iterator)`, `tree_const_iterator::tree_const_iterator(const tree_const_iterator &)`, `tree_const_iterator::tree_const_iterator(tree_const_iterator &&)`, `tree_const_iterator::tree_const_iterator(non_const_iterator)` -/
def ofIterator (this other : Ptr) : M Unit := copy 8 this other
/-- `map_iterator::operator=(const map_iterator &)`, `map_iterator::operator=(map_iterator &&)`, `map_const_iterator::operator=(const map_const_iterator &)`, `map_const_iterator::operator=(map_const_iterator &&)`, `tree_const_iterator::operator=(const tree_const_iterator &)`, `tree_const_iterator::operator=(tree_const_iterator &&)` -/
def assign (this other : Ptr) : M Ptr := do
  copy 8 this other
  return this
/-- `map_iterator::~map_iterator()`, `map_const_iterator::~map_const_iterator()`, `tree_const_iterator::~tree_const_iterator()` -/
def finish (_this : Ptr) : M Unit := pure ()
/-- `map_iterator::operator*()`, `map_iterator::operator->()`, `map_const_iterator::operator*()`, `map_const_iterator::operator->()`, `tree_const_iterator::operator*()`, `tree_const_iterator::operator->()`: [input.iterators] -/
def value (this : Ptr) : M Ptr := return ListOf.valueAt (← load Ptr this)
/-- `map_iterator::operator++()`, `map_const_iterator::operator++()`, `tree_const_iterator::operator++()` -/
def next (this : Ptr) : M Ptr := do
  store this (← Chain.next (← load Ptr this))
  return this
/-- `map_iterator::operator--()`, `map_const_iterator::operator--()`, `tree_const_iterator::operator--()` -/
def previous (this : Ptr) : M Ptr := do
  store this (← Chain.previous (← load Ptr this))
  return this
/-- `map_iterator::operator++(int)`, `map_const_iterator::operator++(int)`, `tree_const_iterator::operator++(int)` -/
def nextAfter (result this : Ptr) : M Unit := do
  copy 8 result this
  discard (next this)
/-- `map_iterator::operator==(const map_iterator &, const map_iterator &)`, `map_const_iterator::operator==(const map_const_iterator &, const map_const_iterator &)`, `tree_const_iterator::operator==(const tree_const_iterator &, const tree_const_iterator &)` -/
def equal (a b : Ptr) : M Bool := return (← load Ptr a) == (← load Ptr b)
/-- `map_iterator::operator!=(const map_iterator &, const map_iterator &)`, `map_const_iterator::operator!=(const map_const_iterator &, const map_const_iterator &)`, `tree_const_iterator::operator!=(const tree_const_iterator &, const tree_const_iterator &)` -/
def differ (a b : Ptr) : M Bool := return (← load Ptr a) != (← load Ptr b)

/-- The elements between two of them. -/
def places (first last : Ptr) : M (List Ptr) := return (← Chain.walk (← load Ptr last) (← load Ptr first) []).map ListOf.valueAt
def steps : Steps := ⟨places, stepped next⟩

end Node.Cpp.Std.SortedIterator

namespace Node.Cpp.Std.Sorted

/-- A table as a range. -/
def whole : Whole_ := ⟨fun this => return (← Chain.nodes this).map ListOf.valueAt, fun result this n => do
  begin_ result this
  each n fun _ => discard (SortedIterator.next result)⟩

end Node.Cpp.Std.Sorted
