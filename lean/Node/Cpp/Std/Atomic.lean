import Node.Cpp.Std.Element

/-!
# `std::atomic`

[atomics.types.generic]: a value that threads can read and write at the same time. Here a thread goes on until it waits for something ([intro.races] allows any order), so nothing
comes between two steps, and `memory_order` says nothing more. In memory it is the value. `α` is its type.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Atomic

variable (α : Type) [Scalar α] [BEq α]

/-- `atomic::atomic(Tp)`: [atomics.types.operations] -/
def ofValue (this : Ptr) (desired : α) : M Unit := store this desired
/-- `atomic::atomic()`: [atomics.types.operations], the value of `T()`. -/
def empty (this : Ptr) : M Unit := zero (Scalar.size α) this
/-- `atomic::store(Tp, memory_order)` -/
def store_ (this : Ptr) (desired : α) (_order : UInt32) : M Unit := store this desired
/-- `atomic::operator=(Tp)` -/
def assign (this : Ptr) (desired : α) : M α := do
  store this desired
  return desired
/-- `atomic::load(memory_order)` -/
def load_ (this : Ptr) (_order : UInt32) : M α := load α this
/-- `atomic::operator bool()`, `atomic::operator long()`, `atomic::operator unsigned long()`, `atomic::operator int()`, `atomic::operator unsigned int()` -/
def value (this : Ptr) : M α := load α this
/-- `atomic::exchange(Tp, memory_order)` -/
def exchange (this : Ptr) (desired : α) (_order : UInt32) : M α := do
  let old ← load α this
  store this desired
  return old
/-- `atomic::compare_exchange_strong(Tp &, Tp, memory_order)`: when it isn't what was expected, that becomes what is there. -/
def compareExchange (this expected : Ptr) (desired : α) (_order : UInt32) : M Bool := do
  let (own, other) := (← load α this, ← load α expected)
  if own == other then
    store this desired
    return true
  store expected own
  return false
/-- `atomic::is_lock_free()`: a value of eight bytes or less is ([atomics.lockfree]), and Node has no larger one. -/
def isLockFree (_this : Ptr) : M Bool := pure (decide (Scalar.size α ≤ 8))

/-! ## Numbers ([atomics.types.int]): a sum that has no room goes round -/

variable [Whole α]

/-- The value changes by a number. What it was, and what it is. -/
def change (this : Ptr) (n : Int) : M (α × α) := do
  let old ← load α this
  let new : α := ofInt (toInt old + n)
  store this new
  return (old, new)

/-- `atomic::fetch_add(Tp, memory_order)` -/
def fetchAdd (this : Ptr) (n : α) (_order : UInt32) : M α := return (← change α this (toInt n)).1
/-- `atomic::fetch_sub(Tp, memory_order)` -/
def fetchSub (this : Ptr) (n : α) (_order : UInt32) : M α := return (← change α this (-toInt n)).1
/-- `atomic::operator++(int)` -/
def nextAfter (this : Ptr) (_n : Int32) : M α := return (← change α this 1).1
/-- `atomic::operator--(int)` -/
def previousAfter (this : Ptr) (_n : Int32) : M α := return (← change α this (-1)).1
/-- `atomic::operator++()` -/
def next (this : Ptr) : M α := return (← change α this 1).2
/-- `atomic::operator--()` -/
def previous (this : Ptr) : M α := return (← change α this (-1)).2
/-- `atomic::operator+=(Tp)` -/
def add (this : Ptr) (n : α) : M α := return (← change α this (toInt n)).2
/-- `atomic::operator-=(Tp)` -/
def subtract (this : Ptr) (n : α) : M α := return (← change α this (-toInt n)).2

end Node.Cpp.Std.Atomic

namespace Node.Cpp.Std.AtomicRef

variable (α : Type) [Scalar α]

/-- `atomic_ref::atomic_ref(Tp &)`: [atomics.ref.generic]: where the value is. -/
def ofPlace (this p : Ptr) : M Unit := store this p
/-- `atomic_ref::load(memory_order)` -/
def load_ (this : Ptr) (_order : UInt32) : M α := do load α (← load Ptr this)
/-- `atomic_ref::store(Tp, memory_order)` -/
def store_ (this : Ptr) (desired : α) (_order : UInt32) : M Unit := do store (← load Ptr this) desired

end Node.Cpp.Std.AtomicRef
