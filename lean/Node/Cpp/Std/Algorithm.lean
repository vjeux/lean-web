import Node.Cpp.Std.Iterator
import Node.Cpp.Std.Vector

/-!
# Functions over the elements between two iterators

[algorithms]. Each is told how its iterators get from one element to the next (`Steps`), and what it asks of an element: how it calls the object `pred` that it's given (`Predicate`),
or how two elements compare (`Equal`). An iterator that is a pointer is given itself, and any other one by its place; the first ones give a pointer then. Those of `std::ranges` are the
same with a container in place of two iterators.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Algorithm

/-- The number of the first element for which the answer is yes; how many there are when there is none. -/
def firstWith (holds : Ptr → M Bool) : List Ptr → (i : Nat := 0) → M Nat
  | [], i => pure i
  | x :: rest, i => do if ← holds x then return i else firstWith holds rest (i + 1)

/-- The pointer to an element, for an algorithm that gives an iterator. -/
def pointerAt (all : List Ptr) (last : Ptr) (i : Nat) : Ptr := all[i]?.getD last

section Questions

variable (Iterator : Steps) (Predicate : (f a : Ptr) → M Bool)

/-- `find_if(InputIterator, InputIterator, Predicate)`: [alg.find] -/
def findIf (result first last pred : Ptr) : M Unit := do Iterator.further result first (← firstWith (Predicate pred) (← Iterator.places first last))
/-- `find_if(InputIterator, InputIterator, Predicate)` -/
def findIfPointer (first last pred : Ptr) : M Ptr := do
  let all ← Iterator.places first last
  return pointerAt all last (← firstWith (Predicate pred) all)
/-- `any_of(InputIterator, InputIterator, Predicate)`: [alg.any.of] -/
def anyOf (first last pred : Ptr) : M Bool := do
  let all ← Iterator.places first last
  return (← firstWith (Predicate pred) all) < all.length
/-- `none_of(InputIterator, InputIterator, Predicate)`: [alg.none.of] -/
def noneOf (first last pred : Ptr) : M Bool := return !(← anyOf Iterator Predicate first last pred)
/-- `all_of(InputIterator, InputIterator, Predicate)`: [alg.all.of] -/
def allOf (first last pred : Ptr) : M Bool := do
  let all ← Iterator.places first last
  return (← firstWith (fun x => return !(← Predicate pred x)) all) == all.length
/-- `count_if(InputIterator, InputIterator, Predicate)`: [alg.count] -/
def countIf (first last pred : Ptr) : M Int64 := do
  let mut n := 0
  for x in ← Iterator.places first last do if ← Predicate pred x then n := n + 1
  return Int64.ofNat n

variable (Equal : (a b : Ptr) → M Bool)

/-- `find(InputIterator, InputIterator, const Tp &)`: [alg.find] -/
def find (result first last value : Ptr) : M Unit := do Iterator.further result first (← firstWith (Equal · value) (← Iterator.places first last))
/-- `find(InputIterator, InputIterator, const Tp &)` -/
def findPointer (first last value : Ptr) : M Ptr := do
  let all ← Iterator.places first last
  return pointerAt all last (← firstWith (Equal · value) all)

end Questions

section Ranges

variable (Range_ : Whole_) (Pred : (f a : Ptr) → M Bool)

/-- `ranges::find_if::operator()(Rp &&, Pred, Proj)`: [alg.find] -/
def findIfIn (result _this range pred _proj : Ptr) : M Unit := do Range_.further result range (← firstWith (Pred pred) (← Range_.places range))
/-- `ranges::any_of::operator()(Range &&, Pred, Proj)`: [alg.any.of] -/
def anyOfIn (_this range pred _proj : Ptr) : M Bool := do
  let all ← Range_.places range
  return (← firstWith (Pred pred) all) < all.length
/-- `ranges::none_of::operator()(Range &&, Pred, Proj)`: [alg.none.of] -/
def noneOfIn (this range pred proj : Ptr) : M Bool := return !(← anyOfIn Range_ Pred this range pred proj)
/-- `ranges::find::operator()(Rp &&, const Tp &, Proj)`: [alg.find] -/
def findIn (Equal : (a b : Ptr) → M Bool) (result _this range value _proj : Ptr) : M Unit := do
  Range_.further result range (← firstWith (Equal · value) (← Range_.places range))

end Ranges

/-! ## Elements that move -/

/-- `n` elements of memory in the order of a list of their numbers: each goes to memory of its own, and then to its new place. -/
def arrange (Tp : Element) (all : Array Ptr) (order : List Nat) : M Unit := do
  let apart ← alloc (all.size * Tp.size)
  each all.size fun i => do
    Tp.move (Tp.place apart i) all[i]!
    Tp.finish all[i]!
  let mut i := 0
  for k in order do
    Tp.move all[i]! (Tp.place apart k)
    Tp.finish (Tp.place apart k)
    i := i + 1
  free apart

/-- A merge of two sorted lists of numbers: of equivalent ones that of the left first. -/
def merge (less : Nat → Nat → M Bool) : (fuel : Nat) → List Nat → List Nat → List Nat → M (List Nat)
  | 0, _, _, done => pure done.reverse
  | _ + 1, [], right, done => pure (done.reverse ++ right)
  | _ + 1, left, [], done => pure (done.reverse ++ left)
  | fuel + 1, a :: left, b :: right, done => do
    if ← less b a then merge less fuel (a :: left) right (b :: done) else merge less fuel left (b :: right) (a :: done)

/-- The numbers of some elements, sorted. -/
def sorted (less : Nat → Nat → M Bool) : (fuel : Nat) → List Nat → M (List Nat)
  | 0, l => pure l
  | fuel + 1, l => do
    if l.length < 2 then return l
    let half := l.length / 2
    merge less (l.length + 1) (← sorted less fuel (l.take half)) (← sorted less fuel (l.drop half)) []

/-- `[alg.sort]`: any order of the elements in which none is smaller than one before it. Equivalent ones keep their order here, which the draft leaves open. -/
def sortPlaces (Tp : Element) (less : (a b : Ptr) → M Bool) (all : List Ptr) : M Unit := do
  let places := all.toArray
  arrange Tp places (← sorted (fun i k => less places[i]! places[k]!) places.size (List.range places.size))

/-- `sort(RandomAccessIterator, RandomAccessIterator)`: [sort] -/
def sort (Iterator : Steps) (Value : Element) (Less : (a b : Ptr) → M Bool) (first last : Ptr) : M Unit := do sortPlaces Value Less (← Iterator.places first last)
/-- `ranges::sort::operator()(Range &&, Comp, Proj)`: [sort]: the iterator behind all. -/
def sortIn (Range_ : Whole_) (Value : Element) (Comp : (f a b : Ptr) → M Bool) (result _this range comp _proj : Ptr) : M Unit := do
  let all ← Range_.places range
  sortPlaces Value (Comp comp) all
  Range_.further result range all.length
/-- `ranges::sort::operator()(Range &&, Comp, Proj)`: of an array, whose iterator is a pointer. -/
def sortArray (Range_ : Whole_) (Value : Element) (Comp : (f a b : Ptr) → M Bool) (this range comp proj : Ptr) : M Ptr := do
  let result ← alloc 8
  sortIn Range_ Value Comp result this range comp proj
  load Ptr result

/-- The elements that stay come one behind the other from the first place on, each at most once assigned: [alg.remove], [alg.unique]. `isGone` is asked of the last one that has stayed and of
each. How many stay. -/
def compact (Tp : Element) (isGone : (last? : Option Ptr) → (x : Ptr) → M Bool) (all : Array Ptr) : M Nat := do
  let mut kept := 0
  for i in List.range all.size do
    let x := all[i]!
    if !(← isGone (if kept = 0 then none else some all[kept - 1]!) x) then
      if kept ≠ i then Tp.moveAssign all[kept]! x
      kept := kept + 1
  return kept

/-- `remove(ForwardIterator, ForwardIterator, const Tp &)`: [alg.remove] -/
def remove (Iterator : Steps) (Value : Element) (Equal : (a b : Ptr) → M Bool) (result first last value : Ptr) : M Unit := do
  Iterator.further result first (← compact Value (fun _ x => Equal x value) (← Iterator.places first last).toArray)
/-- `unique(ForwardIterator, ForwardIterator)`: [alg.unique] -/
def unique (Iterator : Steps) (Value : Element) (Same : (a b : Ptr) → M Bool) (result first last : Ptr) : M Unit := do
  Iterator.further result first (← compact Value isGone (← Iterator.places first last).toArray)
where
  isGone (last? : Option Ptr) (x : Ptr) : M Bool := match last? with
    | some y => Same y x
    | none => pure false

/-- A vector without some of its elements: how many went ([vector.erasure]). -/
def eraseWith (Tp : Element) (isGone : Ptr → M Bool) (vector : Ptr) : M UInt64 := do
  let (n, p) := (← Vector.count Tp vector, ← Vector.first vector)
  let kept ← compact Tp (fun _ x => isGone x) ((List.range n).map (Tp.place p)).toArray
  Vector.endFrom Tp vector kept
  return toSize (n - kept)
/-- `erase_if(vector &, Predicate)`: [vector.erasure] -/
def eraseIf (Tp : Element) (Predicate : (f a : Ptr) → M Bool) (vector pred : Ptr) : M UInt64 := eraseWith Tp (Predicate pred) vector
/-- `erase(vector &, const Up &)`: [vector.erasure] -/
def erase (Tp : Element) (Equal : (a b : Ptr) → M Bool) (vector value : Ptr) : M UInt64 := eraseWith Tp (Equal · value) vector

/-- `ranges::reverse::operator()(Range &&)`: [alg.reverse]: the iterator behind all. -/
def reverseIn (Range_ : Whole_) (Value : Element) (result _this range : Ptr) : M Unit := do
  let all := (← Range_.places range).toArray
  each (all.size / 2) fun i => do
    let (a, b) := (all[i]!, all[all.size - 1 - i]!)
    let apart ← alloc Value.size
    Value.move apart a
    Value.moveAssign a b
    Value.moveAssign b apart
    Value.finish apart
    free apart
  Range_.further result range all.size

/-- `ranges::for_each::operator()(Range &&, Func, Proj)`: [alg.foreach] -/
def forEachIn (Range_ : Whole_) (Func : (f a : Ptr) → M Unit) (result _this range func _proj : Ptr) : M Unit := do
  (← Range_.places range).forM (Func func)
  copy 0 result func

/-- `lower_bound(ForwardIterator, ForwardIterator, const Tp &, Compare)`: [lower.bound]: the first element that isn't before the value; the search goes by halves. -/
def lowerBound (Iterator : Steps) (Compare : (f a b : Ptr) → M Bool) (result first last value comp : Ptr) : M Unit := do
  let all := (← Iterator.places first last).toArray
  Iterator.further result first (← go all (all.size + 1) 0 all.size)
where
  go (all : Array Ptr) : Nat → Nat → Nat → M Nat
    | 0, low, _ => pure low
    | fuel + 1, low, high => do
      if low ≥ high then return low
      let middle := (low + high) / 2
      if ← Compare comp all[middle]! value then go all fuel (middle + 1) high else go all fuel low middle

/-- `accumulate(InputIterator, InputIterator, Tp, BinaryOperation)`: [accumulate]: `BinaryOperation` gets what there is so far, in a place, and an element. -/
def accumulate (α : Type) [Scalar α] (Iterator : Steps) (BinaryOperation : (f a b : Ptr) → M α) (first last : Ptr) (init : α) (op : Ptr) : M α := do
  let sofar ← alloc (Scalar.size α)
  store sofar init
  for x in ← Iterator.places first last do store sofar (← BinaryOperation op sofar x)
  load α sofar

/-- `equal(InputIterator1, InputIterator1, InputIterator2)`: [alg.equal] -/
def equal (Iterator : Steps) (Same : (a b : Ptr) → M Bool) (first last other : Ptr) : M Bool := do
  let all ← Iterator.places first last
  let end_ ← alloc 32
  Iterator.further end_ other all.length
  for (x, y) in all.zip (← Iterator.places other end_) do if !(← Same x y) then return false
  return true

section Copies

variable (Iterator Output : Steps)

/-- For each element of a range the place of the result that belongs to it: `move` is asked for both. -/
def toResult (all : List Ptr) (place : Nat → M Ptr) (move : (to_ from_ : Ptr) → M Unit) : M Unit := do
  let mut i := 0
  for x in all do
    move (← place i) x
    i := i + 1

/-- The place of the element `i` of the result, of which only the first iterator is known. -/
def placeOf (result : Ptr) (i : Nat) : M Ptr := do
  let (a, b) := (← alloc 32, ← alloc 32)
  Output.further a result i
  Output.further b result (i + 1)
  match ← Output.places a b with
  | [p] => return p
  | _ => undefined "a result without a place"

/-- `copy(InputIterator, InputIterator, OutputIterator)`: [alg.copy]: into an array. -/
def copy_ (written : Nat) (assign_element : (to_ from_ : Ptr) → M Unit) (first last result : Ptr) : M Ptr := do
  let all ← Iterator.places first last
  toResult all (fun i => pure (result +ₚ i * written)) assign_element
  return result +ₚ all.length * written
/-- `transform(InputIterator, InputIterator, OutputIterator, UnaryOperation)`: [alg.transform] -/
def transform (transforms : (f to_ from_ : Ptr) → M Unit) (result_ first last result op : Ptr) : M Unit := do
  let all ← Iterator.places first last
  toResult all (placeOf Output result) (transforms op)
  Output.further result_ result all.length

/-- `fill(ForwardIterator, ForwardIterator, const Tp &)`: [alg.fill] -/
def fill (Value : Element) (first last value : Ptr) : M Unit := do (← Iterator.places first last).forM (Value.assign · value)
/-- `fill_n(OutputIterator, Size, const Tp &)`: [alg.fill]: into an array. -/
def fillN {α : Type} [Whole α] (Tp : Element) (first : Ptr) (n : α) (value : Ptr) : M Ptr := do
  each (toInt n).toNat fun i => Tp.assign (Tp.place first i) value
  return Tp.place first (toInt n).toNat

/-- `next(InputIter, iterator_traits::difference_type)`: [iterator.operations] -/
def next (result first : Ptr) (n : Int64) : M Unit := do
  if n < 0 then missing "`next` that goes back"
  Iterator.further result first n.toInt.toNat
/-- `distance(InputIter, InputIter)`: [iterator.operations] -/
def distance_ (first last : Ptr) : M Int64 := return Int64.ofNat (← Iterator.places first last).length

end Copies

/-- `operator==(const vector &, const vector &)`, `operator==(const array &, const array &)`: [container.requirements.general]: as many elements, and equal ones. -/
def equalVectors (Range_ : Whole_) (Same : (a b : Ptr) → M Bool) (a b : Ptr) : M Bool := do
  let (all, others) := (← Range_.places a, ← Range_.places b)
  if all.length ≠ others.length then return false
  for (x, y) in all.zip others do if !(← Same x y) then return false
  return true

end Node.Cpp.Std.Algorithm
