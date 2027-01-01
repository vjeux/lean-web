import Node.Cpp.Std.Vector
import Node.Cpp.Std.Deque

/-!
# `std::priority_queue`, `std::queue` and `std::stack`

[container.adaptors]: each keeps its elements in another container, and gives only some of them. A stack and a queue have a `deque`. A `priority_queue` has a vector in the order of a heap
([alg.heap.operations]): the element `i` isn't smaller than those at `2 i + 1` and `2 i + 2`, so the first one is the largest.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Heap

/-- `sizeof(priority_queue)` -/
def size_of : Nat := 32

variable (Tp : Element) (Compare : (a b : Ptr) → M Bool)

/-- Two elements change places. -/
def swap (p : Ptr) (i k : Nat) : M Unit := do
  let apart ← alloc Tp.size
  Tp.move apart (Tp.place p i)
  Tp.moveAssign (Tp.place p i) (Tp.place p k)
  Tp.moveAssign (Tp.place p k) apart
  Tp.finish apart
  free apart

/-- The element `i` goes up until the one above it isn't smaller. -/
def rise (p : Ptr) : (fuel i : Nat) → M Unit
  | 0, _ => pure ()
  | fuel + 1, i => do
    let up := (i - 1) / 2
    if i ≠ 0 && (← Compare (Tp.place p up) (Tp.place p i)) then
      swap Tp p up i
      rise p fuel up

/-- The element `i` goes down until none below it is larger, among `n`. -/
def sink (p : Ptr) (n : Nat) : (fuel i : Nat) → M Unit
  | 0, _ => pure ()
  | fuel + 1, i => do
    let (left, right) := (2 * i + 1, 2 * i + 2)
    if left ≥ n then return
    let larger ← if right < n && (← Compare (Tp.place p left) (Tp.place p right)) then pure right else pure left
    if ← Compare (Tp.place p i) (Tp.place p larger) then
      swap Tp p i larger
      sink p n fuel larger

/-- `priority_queue::priority_queue()`: [priqueue.cons] -/
def empty (this : Ptr) : M Unit := Vector.empty Tp this
/-- `priority_queue::~priority_queue()` -/
def finish (this : Ptr) : M Unit := Vector.finish Tp this
/-- `priority_queue::empty()`: [priqueue.overview] -/
def isEmpty (this : Ptr) : M Bool := Vector.isEmpty this
/-- `priority_queue::size()` -/
def size (this : Ptr) : M UInt64 := Vector.size Tp this
/-- `priority_queue::top()` -/
def top (this : Ptr) : M Ptr := Vector.front Tp this

/-- A new element, at its place. -/
def pushWith (this : Ptr) (make : Ptr → M Unit) : M Unit := do
  discard (Vector.append Tp this make)
  let n ← Vector.count Tp this
  rise Tp Compare (← Vector.first this) n (n - 1)
/-- `priority_queue::push(const value_type &)`: [priqueue.members] -/
def push (this x : Ptr) : M Unit := pushWith Tp Compare this (Tp.copy · x)
/-- `priority_queue::push(value_type &&)` -/
def pushMoved (this x : Ptr) : M Unit := pushWith Tp Compare this (Tp.move · x)
/-- `priority_queue::emplace(Args &&...)` -/
def emplace (make : Ptr → M Unit) (this : Ptr) : M Unit := pushWith Tp Compare this make
/-- `priority_queue::pop()`: [priqueue.members]: the first one and the last one change places, and the last one goes. -/
def pop (this : Ptr) : M Unit := do
  let (n, p) := (← Vector.count Tp this, ← Vector.first this)
  if n = 0 then undefined "the first element of an empty priority_queue"
  if n > 1 then
    swap Tp p 0 (n - 1)
    sink Tp Compare p (n - 1) n 0
  Vector.popBack Tp this

end Node.Cpp.Std.Heap

namespace Node.Cpp.Std.QueueOf

/-- `sizeof(queue)`, `sizeof(stack)` -/
def size_of : Nat := 80

variable (Tp : Element)

/-- `queue::queue()`, `stack::stack()`: [queue.cons], [stack.cons] -/
def empty (this : Ptr) : M Unit := Deque.empty this
/-- `queue::~queue()`, `stack::~stack()` -/
def finish (this : Ptr) : M Unit := Deque.finish Tp this
/-- `queue::empty()`, `stack::empty()`: [queue.defn], [stack.defn] -/
def isEmpty (this : Ptr) : M Bool := Deque.isEmpty this
/-- `queue::size()`, `stack::size()` -/
def size (this : Ptr) : M UInt64 := Deque.size this
/-- `queue::front()` -/
def front (this : Ptr) : M Ptr := Deque.front this
/-- `queue::back()`, `stack::top()` -/
def back (this : Ptr) : M Ptr := Deque.back this
/-- `queue::push(const value_type &)`, `stack::push(const value_type &)` -/
def push (this x : Ptr) : M Unit := Deque.pushBack Tp this x
/-- `queue::push(value_type &&)`, `stack::push(value_type &&)` -/
def pushMoved (this x : Ptr) : M Unit := Deque.pushBackMoved Tp this x
/-- `queue::emplace(Args &&...)`, `stack::emplace(Args &&...)` -/
def emplace (make : Ptr → M Unit) (this : Ptr) : M Ptr := Deque.append Tp this make
/-- `queue::pop()` -/
def pop (this : Ptr) : M Unit := Deque.popFront Tp this
/-- `stack::pop()` -/
def popBack (this : Ptr) : M Unit := Deque.popBack Tp this

end Node.Cpp.Std.QueueOf
