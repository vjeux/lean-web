import Node.Cpp.Std.Iterator
import Node.Cpp.Std.Text

/-!
# `std::unordered_map`, `std::unordered_set` and `std::unordered_multimap`

[unord.req]: elements in buckets by the hash of their keys. The elements of a table stand in one chain, those of a bucket one behind the other. In memory a table is 56
bytes: the first of the chain, how many elements there are, how many buckets, and where the first element of each bucket is noted; with one bucket that is the first of all.
Each element has memory of its own, so its place stays ([unord.req]): the next one, the one before, the hash, and from 24 on the value, whose key is its first part.

The order is open, and `Open` says how many buckets there are. A new element comes to the front of its bucket, and the first one of a bucket to the front of all.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Hash

/-! ## `std::hash`, for the types that the library has it for ([unord.hash]) -/

/-- Of a number: itself. -/
def whole (α : Type) [Scalar α] [Whole α] (key : Ptr) : M UInt64 := return UInt64.ofInt (toInt (← load α key))
def pointer (key : Ptr) : M UInt64 := return Open.ofPointer (← load Ptr key)
def view (unit : Nat) (key : Ptr) : M UInt64 := do
  let v ← View.read key
  return Open.ofBytes (← if v.size = 0 then pure [] else Library.bytesFrom v.data (unit * v.size))
def text (unit : Nat) (key : Ptr) : M UInt64 := do
  let v ← Text.view key
  return Open.ofBytes (← if v.size = 0 then pure [] else Library.bytesFrom v.data (unit * v.size))

/-- `hash::operator()(int)` -/
def ofInt (_this : Ptr) (key : Int32) : M UInt64 := return UInt64.ofInt key.toInt
/-- `hash::operator()(void *)` -/
def ofPointer (_this key : Ptr) : M UInt64 := return Open.ofPointer key

end Node.Cpp.Std.Hash

namespace Node.Cpp.Std.Table

variable (value_type : Element) (Hash : (key : Ptr) → M UInt64) (Pred : (a b : Ptr) → M Bool)

def first (this : Ptr) : M Ptr := load Ptr this
def count (this : Ptr) : M Nat := return (← load UInt64 (this +ₚ 8)).toNat
def buckets (this : Ptr) : M Nat := return (← load UInt64 (this +ₚ 16)).toNat
def heads (this : Ptr) : M Ptr := load Ptr (this +ₚ 24)

/-- Where the value of an element is. -/
def valueAt (node : Ptr) : Ptr := node +ₚ 24
def next (node : Ptr) : M Ptr := load Ptr node
def previous (node : Ptr) : M Ptr := load Ptr (node +ₚ 8)
def hashAt (node : Ptr) : M UInt64 := load UInt64 (node +ₚ 16)
def bucketAt (node : Ptr) (buckets : Nat) : M Nat := return (← hashAt node).toNat % buckets

/-- The first element of a bucket, or null. -/
def head (this : Ptr) (bucket : Nat) : M Ptr := do if (← buckets this) = 1 then first this else load Ptr ((← heads this) +ₚ 8 * bucket)
def setHead (this : Ptr) (bucket : Nat) (node : Ptr) : M Unit := do if (← buckets this) = 1 then pure () else store ((← heads this) +ₚ 8 * bucket) node

/-- All elements of the chain from one on, as many as `n`. -/
def chain : (n : Nat) → (node : Ptr) → M (List Ptr)
  | 0, _ => pure []
  | n + 1, node => if node = .null then pure [] else return node :: (← chain n (← next node))

def nodes (this : Ptr) : M (List Ptr) := do chain (← count this) (← first this)

/-- An empty table with so many buckets. -/
def begin (this : Ptr) (n : Nat) : M Unit := do
  store this Ptr.null
  store (this +ₚ 8) (0 : UInt64)
  store (this +ₚ 16) (toSize n)
  let p ← if n = 1 then pure Ptr.null else alloc (8 * n)
  if n ≠ 1 then zero (8 * n) p
  store (this +ₚ 24) p

/-- An element comes behind another one, or to the front of all when that is null. -/
def link (this node behind : Ptr) : M Unit := do
  let after ← if behind = .null then first this else next behind
  store node after
  store (node +ₚ 8) behind
  if behind = .null then store this node else store behind node
  if after ≠ .null then store (after +ₚ 8) node

/-- An element comes to the front of its bucket, and that to the front of all when it had none. -/
def put (this node : Ptr) : M Unit := do
  let b ← bucketAt node (← buckets this)
  let h ← head this b
  link this node (← if h = .null then pure Ptr.null else previous h)
  setHead this b node

/-- Another number of buckets: every element comes anew, in the order of the chain. Equivalent ones stay beside each other and in their order ([unord.req]); `isMulti` says whether there can be any. -/
def rehash (isMulti : Bool) (this : Ptr) (n : Nat) : M Unit := do
  let (all, k, old) := (← nodes this, ← count this, ← heads this)
  if old ≠ .null then free old
  begin this n
  store (this +ₚ 8) (toSize k)
  go all .null 0
where
  go : List Ptr → (last : Ptr) → (bucket : Nat) → M Unit
    | [], _, _ => pure ()
    | node :: rest, last, bucket => do
      let b ← bucketAt node n
      if isMulti && last != .null && b = bucket then link this node last else put this node
      go rest node b

/-- Room for `more` elements. -/
def makeRoom (isMulti : Bool) (this : Ptr) (more : Nat) : M Unit := do
  let now ← buckets this
  let n := Open.bucketsBefore now (← count this) more
  if n ≠ now then rehash isMulti this n

/-- The first element with a key equivalent to one, or null: in one bucket all have the hash or another one with the same rest. -/
def lookIn (n : Nat) (h : UInt64) (key : Ptr) : (left : Nat) → (node : Ptr) → M Ptr
  | 0, _ => pure .null
  | left + 1, node => do
    if node = .null then return .null
    let own ← hashAt node
    if own.toNat % n ≠ h.toNat % n then return .null
    if own = h && (← Pred key (valueAt node)) then return node
    lookIn n h key left (← next node)

def look (this : Ptr) (h : UInt64) (key : Ptr) : M Ptr := do
  let k ← count this
  if k = 0 then return .null
  let n ← buckets this
  lookIn Pred n h key k (← head this (h.toNat % n))

def find (this key : Ptr) : M Ptr := do look Pred this (← Hash key) key

/-- Memory for an element, with its value. -/
def made (make : Ptr → M Unit) : M Ptr := do
  let node ← alloc (24 + value_type.size)
  make (valueAt node)
  return node

/-- An element that isn't in the table any more goes. -/
def drop (node : Ptr) : M Unit := do
  value_type.finish (valueAt node)
  free node

def counted (this : Ptr) (change : Nat → Nat) : M Unit := do store (this +ₚ 8) (toSize (change (← count this)))

/-- An element with a key that none has yet. -/
def add (this node : Ptr) (h : UInt64) : M Unit := do
  store (node +ₚ 16) h
  makeRoom false this 1
  put this node
  counted this (· + 1)

/-- [unord.req], `emplace` with unique keys: the value is made, and goes again when there is one with an equivalent key. The element, and whether it is new. -/
def insertUnique (this : Ptr) (make : Ptr → M Unit) : M (Ptr × Bool) := do
  let node ← made value_type make
  let h ← Hash (valueAt node)
  let old ← look Pred this h (valueAt node)
  if old ≠ .null then
    drop value_type node
    return (old, false)
  add this node h
  return (node, true)

/-- [unord.map.modifiers], `try_emplace`: the value is only made when no element has the key. -/
def insertKey (this key : Ptr) (make : Ptr → M Unit) : M (Ptr × Bool) := do
  let h ← Hash key
  let old ← look Pred this h key
  if old ≠ .null then return (old, false)
  let node ← made value_type make
  add this node h
  return (node, true)

/-- [unord.req], `emplace` with equivalent keys. `isText` says whether the hash is that of a text, for which few elements are looked at one by one. -/
def insertMulti (isText : Bool) (this : Ptr) (make : Ptr → M Unit) : M Ptr := do
  let node ← made value_type make
  let h ← Hash (valueAt node)
  store (node +ₚ 16) h
  let isBehind := isText && (← count this) ≤ Open.few
  let same ← if isBehind then firstOf (← nodes this) node else pure .null
  makeRoom true this 1
  let same ← if isBehind then pure same else look Pred this h (valueAt node)
  if same = .null then put this node
  else if isBehind then link this node same
  else
    let b ← bucketAt node (← buckets this)
    if (← head this b) = same then put this node else link this node (← previous same)
  counted this (· + 1)
  return node
where
  firstOf : List Ptr → Ptr → M Ptr
    | [], _ => pure .null
    | x :: rest, node => do if ← Pred (valueAt node) (valueAt x) then return x else firstOf rest node

/-- [unord.req], `erase` of one element: the one behind it. -/
def remove (this node : Ptr) : M Ptr := do
  let (after, behind) := (← next node, ← previous node)
  let n ← buckets this
  let b ← bucketAt node n
  if (← head this b) = node then
    let isLast ← if after = .null then pure true else pure ((← bucketAt after n) != b)
    setHead this b (if isLast then .null else after)
  if behind = .null then store this after else store behind after
  if after ≠ .null then store (after +ₚ 8) behind
  counted this (· - 1)
  drop value_type node
  return after

/-- `n` elements from one on, as long as their keys are equivalent to that of the first one. -/
def alike : (n : Nat) → (key node : Ptr) → M (List Ptr)
  | 0, _, _ => pure []
  | n + 1, key, node => do
    if node = .null then return []
    if ← Pred key (valueAt node) then return node :: (← alike n key (← next node)) else return []

/-- All elements with a key equivalent to one: they stand one behind the other. -/
def allWith (this key : Ptr) : M (List Ptr) := do alike Pred (← count this) key (← find Hash Pred this key)

/-! ## The members, by their declarations

An iterator leads to an element, and the one behind all is null. It is in an object of 8 bytes. -/

/-- `unordered_map::unordered_map()`, `unordered_set::unordered_set()`, `unordered_multimap::unordered_multimap()`: [unord.map.cnstr], [unord.set.cnstr], [unord.multimap.cnstr] -/
def empty (this : Ptr) : M Unit := begin this 1

/-- [unord.req], the copy: the elements in the same order, in as many buckets. -/
def copyFrom (this other : Ptr) : M Unit := do
  let n ← buckets other
  begin this n
  go n (← nodes other) .null
  counted this fun _ => 0
  store (this +ₚ 8) (toSize (← count other))
where
  go (n : Nat) : List Ptr → Ptr → M Unit
    | [], _ => pure ()
    | x :: rest, last => do
      let node ← made value_type (value_type.copy · (valueAt x))
      store (node +ₚ 16) (← hashAt x)
      link this node last
      let b ← bucketAt node n
      if (← head this b) = .null then setHead this b node
      go n rest node

/-- `unordered_map::unordered_map(const unordered_map &)`, `unordered_set::unordered_set(const unordered_set &)` -/
def ofTable (this other : Ptr) : M Unit := copyFrom value_type this other

/-- `unordered_map::unordered_map(unordered_map &&)`, `unordered_set::unordered_set(unordered_set &&)`, `unordered_multimap::unordered_multimap(unordered_multimap &&)`: the other one is empty then. -/
def ofMoved (this other : Ptr) : M Unit := do
  copy 32 this other
  begin other 1

/-- `unordered_map::clear()`, `unordered_set::clear()`, `unordered_multimap::clear()`: [unord.req] -/
def clear (this : Ptr) : M Unit := do
  let (all, n) := (← nodes this, ← buckets this)
  let p ← heads this
  if p ≠ .null then zero (8 * n) p
  store this Ptr.null
  counted this fun _ => 0
  all.forM (drop value_type)

/-- `unordered_map::~unordered_map()`, `unordered_set::~unordered_set()`, `unordered_multimap::~unordered_multimap()` -/
def finish (this : Ptr) : M Unit := do
  clear value_type this
  free (← heads this)

/-- `unordered_map::operator=(const unordered_map &)`, `unordered_set::operator=(const unordered_set &)` -/
def assign (this other : Ptr) : M Ptr := do
  if this ≠ other then
    finish value_type this
    copyFrom value_type this other
  return this
/-- `unordered_map::operator=(unordered_map &&)`, `unordered_set::operator=(unordered_set &&)` -/
def assignMoved (this other : Ptr) : M Ptr := do
  if this ≠ other then
    finish value_type this
    ofMoved this other
  return this

/-- `unordered_map::begin()`, `unordered_set::begin()`, `unordered_multimap::begin()`, `unordered_map::cbegin()` -/
def begin_ (result this : Ptr) : M Unit := do store result (← first this)
/-- `unordered_map::end()`, `unordered_set::end()`, `unordered_multimap::end()`, `unordered_map::cend()` -/
def end_ (result _this : Ptr) : M Unit := store result Ptr.null
/-- `unordered_map::size()`, `unordered_set::size()`, `unordered_multimap::size()` -/
def size (this : Ptr) : M UInt64 := load UInt64 (this +ₚ 8)
/-- `unordered_map::empty()`, `unordered_set::empty()`, `unordered_multimap::empty()` -/
def isEmpty (this : Ptr) : M Bool := return (← size this) == 0

/-- `unordered_map::find(const key_type &)`, `unordered_set::find(const key_type &)`, `unordered_multimap::find(const key_type &)`: [unord.req] -/
def find_ (result this key : Ptr) : M Unit := do store result (← find Hash Pred this key)
/-- `unordered_map::contains(const key_type &)`, `unordered_set::contains(const key_type &)` -/
def contains (this key : Ptr) : M Bool := return (← find Hash Pred this key) != .null
/-- `unordered_map::count(const key_type &)`, `unordered_set::count(const key_type &)`, `unordered_multimap::count(const key_type &)` -/
def count_ (this key : Ptr) : M UInt64 := return toSize (← allWith Hash Pred this key).length
/-- `unordered_multimap::equal_range(const key_type &)`, `unordered_map::equal_range(const key_type &)`: two iterators -/
def equalRange (result this key : Ptr) : M Unit := do
  let all ← allWith Hash Pred this key
  store result (all.headD .null)
  store (result +ₚ 8) (← match all.getLast? with | some x => next x | none => pure .null)

/-- A new element and whether it is one, as a `pair<iterator, bool>`. -/
def told (result : Ptr) (x : Ptr × Bool) : M Unit := do
  store result x.1
  store (result +ₚ 8) x.2

/-- `unordered_map::emplace(Args &&...)`, `unordered_set::emplace(Args &&...)`: [unord.req] -/
def emplace (make : Ptr → M Unit) (result this : Ptr) : M Unit := do told result (← insertUnique value_type Hash Pred this make)
/-- `unordered_map::insert(const value_type &)`, `unordered_set::insert(const value_type &)` -/
def insert (result this x : Ptr) : M Unit := do told result (← insertUnique value_type Hash Pred this (value_type.copy · x))
/-- `unordered_map::insert(value_type &&)`, `unordered_set::insert(value_type &&)` -/
def insertMoved (result this x : Ptr) : M Unit := do told result (← insertUnique value_type Hash Pred this (value_type.move · x))
/-- `unordered_map::insert(InputIterator, InputIterator)`, `unordered_set::insert(InputIterator, InputIterator)`: each one like `insert` of it. -/
def insertRange (InputIterator : Range) (this first last : Ptr) : M Unit := do
  (← InputIterator.places first last).forM fun x => discard (insertUnique value_type Hash Pred this (InputIterator.make · x))
/-- `unordered_set::unordered_set(InputIterator, InputIterator)`, `unordered_map::unordered_map(InputIterator, InputIterator)`: [unord.set.cnstr] -/
def ofRange (InputIterator : Range) (this first last : Ptr) : M Unit := do
  begin this 1
  insertRange value_type Hash Pred InputIterator this first last
/-- `unordered_set::unordered_set(initializer_list)`, `unordered_map::unordered_map(initializer_list)` -/
def ofList (this list : Ptr) : M Unit := do
  begin this 1
  let p ← load Ptr list
  each (← load UInt64 (list +ₚ 8)).toNat fun i => discard (insertUnique value_type Hash Pred this (value_type.copy · (p +ₚ i * value_type.size)))
/-- `unordered_multimap::insert(const value_type &)` -/
def insertCopyMulti (isText : Bool) (result this x : Ptr) : M Unit := do store result (← insertMulti value_type Hash Pred isText this (value_type.copy · x))
/-- `unordered_multimap::insert(value_type &&)` -/
def insertMovedMulti (isText : Bool) (result this x : Ptr) : M Unit := do store result (← insertMulti value_type Hash Pred isText this (value_type.move · x))
/-- `unordered_map::find(const K2 &)`, `unordered_set::find(const K2 &)`: [unord.req]: a key of another type, which the hash and the comparison take as it is. -/
def findOther (OtherHash : (key : Ptr) → M UInt64) (OtherPred : (a b : Ptr) → M Bool) (result this key : Ptr) : M Unit := do
  store result (← look (fun k x => OtherPred x k) this (← OtherHash key) key)
/-- `unordered_map::max_size()`, `unordered_set::max_size()`: [container.requirements.general]: more than there is memory for. Node only asks for it to take the smaller one of it and a
number of 32 bits, so nobody sees which it is. -/
def maxSize (_this : Ptr) : M UInt64 := pure (toSize ((2 ^ 64 - 1) / (16 + value_type.size)))
/-- `unordered_multimap::emplace(Args &&...)`: [unord.req] -/
def emplaceMulti (make : Ptr → M Unit) (isText : Bool) (result this : Ptr) : M Unit := do store result (← insertMulti value_type Hash Pred isText this make)

/-- `unordered_map::operator[](const key_type &)`: [unord.map.elem]: a new element has a copy of the key and a value that nobody gave. -/
def index (Key Tp : Element) (second : Nat) (this key : Ptr) : M Ptr := do
  let (node, _) ← insertKey value_type Hash Pred this key fun p => do Key.copy p key; Tp.fresh (p +ₚ second)
  return valueAt node +ₚ second
/-- `unordered_map::operator[](key_type &&)` -/
def indexMoved (Key Tp : Element) (second : Nat) (this key : Ptr) : M Ptr := do
  let (node, _) ← insertKey value_type Hash Pred this key fun p => do Key.move p key; Tp.fresh (p +ₚ second)
  return valueAt node +ₚ second
/-- `unordered_map::at(const key_type &)`: [unord.map.elem] -/
def at_ (second : Nat) (this key : Ptr) : M Ptr := do
  let node ← find Hash Pred this key
  if node = .null then thrown "std::out_of_range"
  return valueAt node +ₚ second
/-- `unordered_map::insert_or_assign(const key_type &, Vp &&)`, `unordered_map::insert_or_assign(key_type &&, Vp &&)`: [unord.map.modifiers] -/
def insertOrAssign (make : Ptr → M Unit) (assign_second : Ptr → M Unit) (second : Nat) (result this key : Ptr) : M Unit := do
  let x ← insertKey value_type Hash Pred this key make
  if !x.2 then assign_second (valueAt x.1 +ₚ second)
  told result x

/-- `unordered_map::erase(iterator)`, `unordered_map::erase(const_iterator)`, `unordered_set::erase(const_iterator)`, `unordered_multimap::erase(iterator)`: [unord.req] -/
def erase (result this position : Ptr) : M Unit := do
  let node ← load Ptr position
  if node = .null then undefined "the element behind all of a table"
  store result (← remove value_type this node)
/-- `unordered_map::erase(const key_type &)`, `unordered_set::erase(const key_type &)`, `unordered_multimap::erase(const key_type &)` -/
def eraseKey (this key : Ptr) : M UInt64 := do
  let all ← allWith Hash Pred this key
  -- The key can be that of the element itself, so nothing is asked of it any more.
  all.forM fun node => discard (remove value_type this node)
  return toSize all.length

/-- `unordered_map::reserve(size_type)`, `unordered_set::reserve(size_type)`: [unord.req] -/
def reserve (this : Ptr) (n : UInt64) : M Unit := do
  let k := Open.bucketsFor (max n.toNat ((← count this) + 1))
  if k ≠ (← buckets this) then rehash false this k
/-- `unordered_map::bucket_count()` -/
def bucketCount (this : Ptr) : M UInt64 := load UInt64 (this +ₚ 16)
/-- `unordered_map::swap(unordered_map &)`, `unordered_set::swap(unordered_set &)` -/
def swap (this other : Ptr) : M Unit := do
  let (a, b) := (← readBytes this 32, ← readBytes other 32)
  writeBytes this b
  writeBytes other a

/-- `sizeof(unordered_map)`, `sizeof(unordered_set)`, `sizeof(unordered_multimap)` -/
def size_of : Nat := 56

end Node.Cpp.Std.Table

namespace Node.Cpp.Std.TableIterator

/-- `sizeof(hash_map_iterator)`, `sizeof(hash_map_const_iterator)`, `sizeof(hash_const_iterator)`, `sizeof(hash_iterator)` -/
def size_of : Nat := 8

/-- `hash_map_iterator::hash_map_iterator()`, `hash_map_const_iterator::hash_map_const_iterator()`, `hash_const_iterator::hash_const_iterator()` -/
def empty (this : Ptr) : M Unit := store this Ptr.null
/-- `hash_map_iterator::hash_map_iterator(const hash_map_iterator &)`, `hash_map_const_iterator::hash_map_const_iterator(const hash_map_const_iterator &)`, `hash_const_iterator::hash_const_iterator(const hash_const_iterator &)`, `hash_map_const_iterator::hash_map_const_iterator(hash_map_iterator)`, `hash_const_iterator::hash_const_iterator(const non_const_iterator &)`, `hash_map_iterator::hash_map_iterator(hash_map_iterator &&)`, `hash_map_const_iterator::hash_map_const_iterator(hash_map_const_iterator &&)`, `hash_const_iterator::hash_const_iterator(hash_const_iterator &&)` -/
def ofIterator (this other : Ptr) : M Unit := copy 8 this other
/-- `hash_map_iterator::operator=(const hash_map_iterator &)`, `hash_map_iterator::operator=(hash_map_iterator &&)`, `hash_map_const_iterator::operator=(const hash_map_const_iterator &)`, `hash_map_const_iterator::operator=(hash_map_const_iterator &&)`, `hash_const_iterator::operator=(const hash_const_iterator &)`, `hash_const_iterator::operator=(hash_const_iterator &&)` -/
def assign (this other : Ptr) : M Ptr := do
  copy 8 this other
  return this
/-- `hash_map_iterator::~hash_map_iterator()`, `hash_map_const_iterator::~hash_map_const_iterator()`, `hash_const_iterator::~hash_const_iterator()` -/
def finish (_this : Ptr) : M Unit := pure ()

/-- `hash_map_iterator::operator*()`, `hash_map_iterator::operator->()`, `hash_map_const_iterator::operator*()`, `hash_map_const_iterator::operator->()`, `hash_const_iterator::operator*()`, `hash_const_iterator::operator->()`: [input.iterators] -/
def value (this : Ptr) : M Ptr := do
  let node ← load Ptr this
  if node = .null then undefined "the element behind all of a table"
  return Table.valueAt node
/-- `hash_map_iterator::operator++()`, `hash_map_const_iterator::operator++()`, `hash_const_iterator::operator++()` -/
def next (this : Ptr) : M Ptr := do
  let node ← load Ptr this
  if node = .null then undefined "the element behind all of a table"
  store this (← Table.next node)
  return this
/-- `hash_map_iterator::operator++(int)`, `hash_map_const_iterator::operator++(int)`, `hash_const_iterator::operator++(int)` -/
def nextAfter (result this : Ptr) : M Unit := do
  copy 8 result this
  discard (next this)
/-- `hash_map_iterator::operator==(const hash_map_iterator &, const hash_map_iterator &)`, `hash_map_const_iterator::operator==(const hash_map_const_iterator &, const hash_map_const_iterator &)`, `hash_const_iterator::operator==(const hash_const_iterator &, const hash_const_iterator &)` -/
def equal (a b : Ptr) : M Bool := return (← load Ptr a) == (← load Ptr b)
/-- `hash_map_iterator::operator!=(const hash_map_iterator &, const hash_map_iterator &)`, `hash_map_const_iterator::operator!=(const hash_map_const_iterator &, const hash_map_const_iterator &)`, `hash_const_iterator::operator!=(const hash_const_iterator &, const hash_const_iterator &)` -/
def differ (a b : Ptr) : M Bool := return (← load Ptr a) != (← load Ptr b)

/-- The elements between two of them. -/
def places (first last : Ptr) : M (List Ptr) := fun σ => (do go σ.store.size (← load Ptr first) (← load Ptr last) : M (List Ptr)) σ
where
  go : Nat → Ptr → Ptr → M (List Ptr)
    | 0, _, _ => undefined "a range without an end"
    | left + 1, node, last => do
      if node = last then return []
      if node = .null then undefined "a range without an end"
      return Table.valueAt node :: (← go left (← Table.next node) last)

def steps : Steps := ⟨places, stepped next⟩

end Node.Cpp.Std.TableIterator

namespace Node.Cpp.Std.Table

/-- A table as a range. -/
def whole : Whole_ := ⟨fun this => return (← nodes this).map valueAt, fun result this n => do
  begin_ result this
  each n fun _ => discard (TableIterator.next result)⟩

end Node.Cpp.Std.Table
