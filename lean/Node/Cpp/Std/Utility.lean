import Node.Cpp.Std.Element

/-!
# Small functions and classes

[utility], [cmp.categories], [support.srcloc], [syserr] and others of which Node uses a few members.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Utility

/-- `exchange(T1 &, T2 &&)`: [utility.exchange]: the old value, and the new one in its place. -/
def exchange {α : Type} [Scalar α] (assign_value : Ptr → M Unit) (place _new : Ptr) : M α := do
  let old ← load α place
  assign_value place
  return old
/-- `exchange(T1 &, T2 &&)` -/
def exchangeObject (T1 : Element) (assign_value : Ptr → M Unit) (result place _new : Ptr) : M Unit := do
  T1.move result place
  assign_value place

/-- `swap(Tp &, Tp &)`: [utility.swap] -/
def swap (Tp : Element) (a b : Ptr) : M Unit := do
  let apart ← alloc Tp.size
  Tp.move apart a
  Tp.moveAssign a b
  Tp.moveAssign b apart
  Tp.finish apart
  free apart

/-- `allocator::allocator()`, `allocator::allocator(const allocator &)`, `allocator::~allocator()`, `nullopt_t::nullopt_t(const nullopt_t &)`, `once_flag::once_flag()`, `exception::exception()`, `exception::~exception()`: [default.allocator], [optional.nullopt], [thread.once.onceflag], [exception]: nothing in it that Node asks for. -/
def nothing (_this : Ptr) : M Unit := pure ()
/-- `allocator::allocator(const allocator &)`, `nullopt_t::nullopt_t(const nullopt_t &)` -/
def nothingFrom (_this _other : Ptr) : M Unit := pure ()
/-- `ignore_type::operator=(const Tp &)`: [tuple.creation], `ignore` -/
def ignored (this _value : Ptr) : M Ptr := pure this

/-! ## `isnan`, `isinf`, `isfinite` ([c.math]) -/

/-- `math::isnan(double)`, `isnan(double)` -/
def isNaN (x : Double) : M Bool := pure x.isNaN
/-- `math::isinf(double)`, `isinf(double)` -/
def isInfinite (x : Double) : M Bool := pure (!x.isNaN && !x.isFinite)
/-- `math::isfinite(double)`, `isfinite(double)` -/
def isFinite (x : Double) : M Bool := pure x.isFinite
/-- `math::signbit(double)`, `signbit(double)` -/
def isNegative (x : Double) : M Bool := pure (EcmaEngine.Binary64.toBits x ≥ 2 ^ 63)

/-! ## `once_flag` and `call_once` ([thread.once]) -/

/-- `call_once(once_flag &, Callable &&, Args &&...)`: [thread.once.callonce]: the first call does it. In memory the flag is a number that is 0 before. -/
def callOnce (Callable : (f : Ptr) → M Unit) (flag f : Ptr) : M Unit := do
  if (← load UInt64 flag) = 0 then
    Callable f
    store flag (0xFFFFFFFFFFFFFFFF : UInt64)

end Node.Cpp.Std.Utility

namespace Node.Cpp.Std.Order

/-! ## What `<=>` gives ([cmp.categories])

In memory it is a number: -1 for less, 0 for equal, 1 for greater, and for `partial_ordering` also -127 for numbers that have no order. -/

variable (α : Type) [Whole α]

/-- `CmpUnspecifiedParam::CmpUnspecifiedParam(Tp)`: [cmp.categories.pre]: nothing but a 0 can stand there. -/
def zeroOnly (_this : Ptr) (_zero : Int32) : M Unit := pure ()
/-- `partial_ordering::partial_ordering(const partial_ordering &)`, `strong_ordering::strong_ordering(const strong_ordering &)`, `weak_ordering::weak_ordering(const weak_ordering &)` -/
def ofOther (this other : Ptr) : M Unit := copy 1 this other
def value (a : Ptr) : M Int := return (← load Int8 a).toInt
/-- `partial_ordering::operator==(partial_ordering, partial_ordering)`, `strong_ordering::operator==(strong_ordering, strong_ordering)`: [cmp.partialord], [cmp.strongord] -/
def equal (a b : Ptr) : M Bool := return (← value a) == (← value b)
/-- `partial_ordering::operator==(partial_ordering, CmpUnspecifiedParam)`, `strong_ordering::operator==(strong_ordering, CmpUnspecifiedParam)` -/
def isEqual (a _zero : Ptr) : M Bool := return (← value a) == 0
/-- `partial_ordering::operator<(partial_ordering, CmpUnspecifiedParam)`, `strong_ordering::operator<(strong_ordering, CmpUnspecifiedParam)` -/
def isLess (a _zero : Ptr) : M Bool := return (← value a) == -1
/-- `partial_ordering::operator>(partial_ordering, CmpUnspecifiedParam)`, `strong_ordering::operator>(strong_ordering, CmpUnspecifiedParam)` -/
def isGreater (a _zero : Ptr) : M Bool := return (← value a) == 1
/-- `partial_ordering::operator<=(partial_ordering, CmpUnspecifiedParam)`, `strong_ordering::operator<=(strong_ordering, CmpUnspecifiedParam)` -/
def isLessOrEqual (a _zero : Ptr) : M Bool := do
  let n ← value a
  return n == -1 || n == 0
/-- `partial_ordering::operator>=(partial_ordering, CmpUnspecifiedParam)`, `strong_ordering::operator>=(strong_ordering, CmpUnspecifiedParam)` -/
def isGreaterOrEqual (a _zero : Ptr) : M Bool := do
  let n ← value a
  return n == 1 || n == 0

end Node.Cpp.Std.Order

namespace Node.Cpp.Std.InitializerList

/-! ## `initializer_list` ([support.initlist]): where its elements are, and how many -/

/-- `initializer_list::initializer_list(const initializer_list &)`, `initializer_list::initializer_list(initializer_list &&)` -/
def ofList (this other : Ptr) : M Unit := copy 16 this other
/-- `initializer_list::begin()`: [support.initlist.access] -/
def begin (this : Ptr) : M Ptr := load Ptr this
/-- `initializer_list::size()` -/
def size (this : Ptr) : M UInt64 := load UInt64 (this +ₚ 8)
/-- `initializer_list::end()` -/
def end_ (Ep : Element) (this : Ptr) : M Ptr := return Ep.place (← begin this) (← size this).toNat

/-- `min(initializer_list)`: [alg.min.max]: the first of the smallest. -/
def least {α : Type} [Scalar α] (Tp : Element) (Less : (a b : Ptr) → M Bool) (list : Ptr) : M α := do pick (fun a b => Less b a)
where
  pick (isBetter : Ptr → Ptr → M Bool) : M α := do
    let p ← begin list
    let mut found := p
    for i in List.range ((← size list).toNat - 1) do
      let x := Tp.place p (i + 1)
      if ← isBetter found x then found := x
    load α found
/-- `max(initializer_list)`: [alg.min.max]: the first of the largest. -/
def most {α : Type} [Scalar α] (Tp : Element) (Less : (a b : Ptr) → M Bool) (list : Ptr) : M α := do least.pick Tp list (fun a b => Less a b)

end Node.Cpp.Std.InitializerList

namespace Node.Cpp.Std.SourceLocation

/-! ## `source_location` ([support.srcloc]): where the compiler has written down a place in the source -/

/-- `source_location::source_location()`: [support.srcloc.cons] -/
def empty (this : Ptr) : M Unit := store this Ptr.null
/-- `source_location::source_location(const source_location &)` -/
def ofOther (this other : Ptr) : M Unit := copy 8 this other
/-- `source_location::current(bsl_ty)`: [support.srcloc.cons]: where the compiler has it. -/
def current (result place : Ptr) : M Unit := store result place

end Node.Cpp.Std.SourceLocation
