import Node.Cpp.Std.Element

/-!
# `std::pair`, `std::array`, and functions for two or more values

[pairs], [array], [alg.min.max] and [alg.clamp]. The parts of a pair stand one behind the other, the second one at `second`; the elements of an array too, and it has at least one byte.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Pair

variable (T1 T2 : Element) (second : Nat)

/-- `pair::pair()`: [pairs.pair] -/
def empty (this : Ptr) : M Unit := do
  T1.fresh this
  T2.fresh (this +ₚ second)
/-- `pair::pair(const pair &)` -/
def ofPair (this other : Ptr) : M Unit := do
  T1.copy this other
  T2.copy (this +ₚ second) (other +ₚ second)
/-- `pair::pair(pair &&)` -/
def ofMoved (this other : Ptr) : M Unit := do
  T1.move this other
  T2.move (this +ₚ second) (other +ₚ second)
/-- `pair::pair(U1 &&, U2 &&)`, `pair::pair(const T1 &, const T2 &)`: [pairs.pair]: each part from what is given for it. -/
def ofBoth (make_first make_second : Ptr → M Unit) (this : Ptr) : M Unit := do
  make_first this
  make_second (this +ₚ second)
/-- `pair::pair(const pair &)`, `pair::pair(pair &&)`: of a pair of other types: each part from that one's. -/
def ofOther (make_first make_second : Ptr → M Unit) (this : Ptr) : M Unit := ofBoth second make_first make_second this
/-- `pair::operator=(const pair &)` -/
def assign (this other : Ptr) : M Ptr := do
  T1.assign this other
  T2.assign (this +ₚ second) (other +ₚ second)
  return this
/-- `pair::operator=(pair &&)` -/
def assignMoved (this other : Ptr) : M Ptr := do
  T1.moveAssign this other
  T2.moveAssign (this +ₚ second) (other +ₚ second)
  return this
/-- `pair::~pair()`: the last part ends first ([class.dtor]). -/
def finish (this : Ptr) : M Unit := do
  T2.finish (this +ₚ second)
  T1.finish this

end Node.Cpp.Std.Pair

namespace Node.Cpp.Std.Array

variable (Tp : Element) (N : Nat)

/-- `array::array()`: [array.cons]: each element without a value. -/
def empty (this : Ptr) : M Unit := each N fun i => Tp.fresh (Tp.place this i)
/-- `array::array(const array &)` -/
def ofArray (this other : Ptr) : M Unit := Tp.copyAll N this other
/-- `array::array(array &&)` -/
def ofMoved (this other : Ptr) : M Unit := if Tp.isPlain then copy (N * Tp.size) this other else each N fun i => Tp.move (Tp.place this i) (Tp.place other i)
/-- `array::~array()`: the last element ends first ([class.dtor]). -/
def finish (this : Ptr) : M Unit := eachBack (fun i => Tp.finish (Tp.place this i)) N
/-- `array::begin()`, `array::data()`, `array::cbegin()`: [array.overview]: an iterator is a pointer to an element. -/
def data (this : Ptr) : M Ptr := pure this
/-- `array::end()`, `array::cend()` -/
def end_ (this : Ptr) : M Ptr := pure (Tp.place this N)
/-- `array::size()`: [array.members] -/
def size (_this : Ptr) : M UInt64 := pure (toSize N)
/-- `array::empty()` -/
def isEmpty (_this : Ptr) : M Bool := pure (N == 0)
/-- `array::operator[](size_type)`: [sequence.reqmts] -/
def index (this : Ptr) (i : UInt64) : M Ptr := do
  if i.toNat ≥ N then undefined "an element behind the end of an array"
  return Tp.place this i.toNat
/-- `array::at(size_type)` -/
def at_ (this : Ptr) (i : UInt64) : M Ptr := do
  if i.toNat ≥ N then thrown "std::out_of_range"
  return Tp.place this i.toNat
/-- `array::front()` -/
def front (this : Ptr) : M Ptr := index Tp N this 0
/-- `array::back()` -/
def back (this : Ptr) : M Ptr := index Tp N this (toSize (N - 1))

end Node.Cpp.Std.Array

namespace Node.Cpp.Std.Choice

/-- `min(const Tp &, const Tp &)`: [alg.min.max]: the first one, unless the second is smaller. -/
def least (Less : (a b : Ptr) → M Bool) (a b : Ptr) : M Ptr := do if ← Less b a then return b else return a
/-- `max(const Tp &, const Tp &)`: [alg.min.max]: the first one, unless the second is larger. -/
def most (Less : (a b : Ptr) → M Bool) (a b : Ptr) : M Ptr := do if ← Less a b then return b else return a
/-- `clamp(const Tp &, const Tp &, const Tp &)`: [alg.clamp] -/
def clamp (Less : (a b : Ptr) → M Bool) (v low high : Ptr) : M Ptr := do
  if ← Less v low then return low
  if ← Less high v then return high
  return v

/-- `begin(Cp &)`, `begin(const Cp &)`, `end(Cp &)`, `end(const Cp &)`, `cbegin(const Cp &)`, `cend(const Cp &)`, `data(Cp &)`, `size(const Cp &)`: [iterator.range]: what the container's own function gives. -/
def ofContainer (call : M Ptr) : M Ptr := call
/-- `begin(Cp &)`, `begin(const Cp &)`, `end(Cp &)`, `end(const Cp &)`, `cbegin(const Cp &)`, `cend(const Cp &)` -/
def ofContainerInto (call : M Unit) : M Unit := call

/-- `numeric_limits::max()`: [numeric.limits.members] -/
def largest (α : Type) [Whole α] : M α := pure (ofInt (Node.Cpp.most α))
/-- `numeric_limits::min()` -/
def smallest (α : Type) [Whole α] : M α := pure (ofInt (Node.Cpp.least α))

/-- `numeric_limits::max()`: the largest `double` that is a number. -/
def largestDouble : M Double := pure (EcmaEngine.Binary64.ofBits 0x7FEFFFFFFFFFFFFF)
/-- `numeric_limits::min()`: the smallest one above 0 that is written with all its digits. -/
def smallestDouble : M Double := pure (EcmaEngine.Binary64.ofBits 0x0010000000000000)
/-- `numeric_limits::infinity()` -/
def infinity : M Double := pure (EcmaEngine.Binary64.ofBits 0x7FF0000000000000)
/-- `numeric_limits::quiet_NaN()` -/
def noNumber : M Double := pure (EcmaEngine.Binary64.ofBits 0x7FF8000000000000)

/-- `make_pair(T1 &&, T2 &&)`: [pairs.spec]: a pair of the two. -/
def pair (call : M Unit) : M Unit := call

end Node.Cpp.Std.Choice
