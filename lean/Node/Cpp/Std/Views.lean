import Node.Cpp.Std.Hash
import Node.Cpp.Std.Sorted

/-!
# Views

[range.adaptors]: a range that has no elements of its own. Of the many ones Node uses the keys and the values of a table, the pieces of a text between commas, and two iterators as a range.
In memory a view of a container is where that is; a `subrange` is its two iterators, of 8 bytes each.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Subrange

/-! ## `subrange` ([range.subrange]) -/

/-- `ranges::subrange::subrange(Iter, Iter)`: [range.subrange.ctor] -/
def ofBoth (this first last : Ptr) : M Unit := do
  copy 8 this first
  copy 8 (this +ₚ 8) last
/-- `ranges::subrange::subrange(const subrange &)`, `ranges::subrange::subrange(subrange &&)` -/
def ofOther (this other : Ptr) : M Unit := copy 16 this other
/-- `ranges::subrange::begin()`: [range.subrange.access] -/
def begin (result this : Ptr) : M Unit := copy 8 result this
/-- `ranges::subrange::end()` -/
def end_ (result this : Ptr) : M Unit := copy 8 result (this +ₚ 8)
/-- `ranges::subrange::size()`: of iterators into one piece of memory with elements of one byte, which are all that Node has. -/
def size (this : Ptr) : M UInt64 := return UInt64.ofInt (← distance (← load Ptr (this +ₚ 8)) (← load Ptr this) 1)
/-- `ranges::view_interface::data()`: [view.interface.members] -/
def data (this : Ptr) : M Ptr := load Ptr this
/-- As a range: what lies between the two. -/
def whole (Iterator : Steps) : Whole_ := ⟨fun this => Iterator.places this (this +ₚ 8), Iterator.further⟩

end Node.Cpp.Std.Subrange

namespace Node.Cpp.Std.Elements

/-! ## `elements_view`: a part of each element, as with `views::keys` and `views::values` ([range.elements]) -/

/-- `ranges::views::elements::fn::operator()(Range &&)`: [range.adaptor.object], [range.all]: a view of a container keeps where that is, and one of a view has it itself. -/
def of (isView : Bool) (result _this range : Ptr) : M Unit := if isView then copy 16 result range else store result range
/-- `ranges::operator|(Range &&, Closure &&)`: [range.adaptor.object]: `r | views::values` is `views::values(r)`. -/
def piped (isView : Bool) (result range closure : Ptr) : M Unit := of isView result closure range
/-- `ranges::elements_view::elements_view(const elements_view &)`, `ranges::elements_view::elements_view(elements_view &&)` -/
def ofOther (isView : Bool) (this other : Ptr) : M Unit := copy (if isView then 16 else 8) this other

/-- The part of each element that stands so many bytes behind its beginning, of a view that is where its container is. -/
def ofContainer (whole : Whole_) (part : Nat) : Whole_ :=
  ⟨fun this => return (← whole.places (← load Ptr this)).map (· +ₚ part), fun result this n => do whole.further result (← load Ptr this) n⟩
/-- The same of a view with two iterators. -/
def ofRange (whole : Whole_) (part : Nat) : Whole_ := ⟨fun this => return (← whole.places this).map (· +ₚ part), whole.further⟩

variable (Range_ : Whole_)

/-- `ranges::elements_view::begin()`: [range.elements.view] -/
def begin (result this : Ptr) : M Unit := Range_.further result this 0
/-- `ranges::elements_view::end()` -/
def end_ (result this : Ptr) : M Unit := do Range_.further result this (← Range_.places this).length
/-- `ranges::elements_view::size()` -/
def size (this : Ptr) : M UInt64 := return toSize (← Range_.places this).length

/-- `ranges::elements_view::iterator::operator*()`: [range.elements.iterator]: the part of the element that its iterator leads to. `leads` says where that is. -/
def value (leads : Ptr → M Ptr) (part : Nat) (this : Ptr) : M Ptr := return (← leads this) +ₚ part
/-- `ranges::elements_view::iterator::operator++()` -/
def next (steps : Ptr → M Ptr) (this : Ptr) : M Ptr := steps this
/-- `ranges::elements_view::iterator::operator==(const iterator &, const iterator &)` -/
def equal (a b : Ptr) : M Bool := return (← load Ptr a) == (← load Ptr b)
/-- `advance(InputIter &, Distance)`: [iterator.operations]: as many steps. -/
def advance (steps : Ptr → M Ptr) (iterator : Ptr) (n : Int32) : M Unit := each n.toInt.toNat fun _ => discard (steps iterator)

end Node.Cpp.Std.Elements

namespace Node.Cpp.Std.Split

/-! ## `split_view` ([range.split])

The pieces of a text between others. In C++'s draft a piece has no `data()`; that came with P2210R2, which the libraries give to C++20 too and which Node's text needs. So this is what that
paper says: a piece is a `subrange` of the text. A view has the place of the text, and the text between as a view; an iterator has its view, where its piece begins, where the next text
between begins and ends, and whether an empty piece is left behind the last one. -/

/-- `ranges::views::split_view::fn::operator()(Range &&, Pattern &&)` -/
def of (result _this range pattern : Ptr) : M Unit := do
  store result range
  copy 16 (result +ₚ 8) pattern

/-- The next text between from a place on: where it begins and ends, or the end of all twice. An empty one stands behind each byte. -/
def findNext (this at_ : Ptr) : M (Ptr × Ptr) := do
  let all ← Text.view (← load Ptr this)
  let (from_, end_) := ((← distance at_ all.data 1).toNat, all.data +ₚ all.size)
  let between ← View.read (this +ₚ 8)
  let i ← View.find .find 1 all between (toSize from_)
  if i = npos then return (end_, end_)
  let p := all.data +ₚ i.toNat
  if between.size = 0 then (if p = end_ then return (end_, end_) else return (p +ₚ 1, p +ₚ 1)) else return (p, p +ₚ between.size)

def lead (iterator view at_ next last : Ptr) (hasEmpty : Bool) : M Unit := do
  store iterator view
  store (iterator +ₚ 8) at_
  store (iterator +ₚ 16) next
  store (iterator +ₚ 24) last
  store (iterator +ₚ 32) hasEmpty

/-- `ranges::split_view::begin()` -/
def begin (result this : Ptr) : M Unit := do
  let first := (← Text.view (← load Ptr this)).data
  let (next, last) ← findNext this first
  lead result this first next last false
/-- `ranges::split_view::end()` -/
def end_ (result this : Ptr) : M Unit := do
  let all ← Text.view (← load Ptr this)
  lead result this (all.data +ₚ all.size) .null .null false
/-- `ranges::split_view::iterator::operator*()` -/
def value (result this : Ptr) : M Unit := copy 16 result (this +ₚ 8)
/-- `ranges::split_view::iterator::operator++()` -/
def next (this : Ptr) : M Ptr := do
  let view ← load Ptr this
  let all ← Text.view (← load Ptr view)
  let end_ := all.data +ₚ all.size
  let (at_, last) := (← load Ptr (this +ₚ 16), ← load Ptr (this +ₚ 24))
  if at_ = end_ then lead this view at_ at_ last false
  else if last = end_ then lead this view last last last true
  else do
    let (n, m) ← findNext view last
    lead this view last n m false
  return this
/-- `ranges::split_view::iterator::operator==(const iterator &, const iterator &)` -/
def equal (a b : Ptr) : M Bool := return (← load Ptr (a +ₚ 8)) == (← load Ptr (b +ₚ 8)) && (← load Bool (a +ₚ 32)) == (← load Bool (b +ₚ 32))

end Node.Cpp.Std.Split
