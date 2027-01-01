import Node.Cpp.Std.Element

/-!
# `std::unique_ptr`

[unique.ptr]: a pointer, and what is called with it in the end. The pointer stands first; behind it is the deleter, when that has something in it.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Owner

variable (Dp : Deleter)

/-- Where the deleter is. -/
def deleter (this : Ptr) : Ptr := this +ₚ 8

/-- `unique_ptr::unique_ptr()`: [unique.ptr.single.ctor] -/
def empty (this : Ptr) : M Unit := do
  store this Ptr.null
  zero Dp.rest (deleter this)
/-- `unique_ptr::unique_ptr(nullptr_t)` -/
def ofNull (this _null : Ptr) : M Unit := empty Dp this
/-- `unique_ptr::unique_ptr(pointer)`, `unique_ptr::unique_ptr(Pp)`: [unique.ptr.single.ctor], [unique.ptr.runtime.ctor] -/
def ofPointer (this p : Ptr) : M Unit := do
  store this p
  zero Dp.rest (deleter this)

/-- `unique_ptr::unique_ptr(pointer, LValRefType)`, `unique_ptr::unique_ptr(pointer, GoodRValRefType)`: [unique.ptr.single.ctor]: with a deleter that somebody gives. -/
def withDeleter (this p other : Ptr) : M Unit := do
  store this p
  copy Dp.rest (deleter this) other

/-- `unique_ptr::get()`: [unique.ptr.single.observers] -/
def get (this : Ptr) : M Ptr := load Ptr this
/-- `unique_ptr::operator bool()` -/
def isOwner (this : Ptr) : M Bool := return (← get this) != .null
/-- `unique_ptr::operator->()`, `unique_ptr::operator*()`: null leads to no object. -/
def value (this : Ptr) : M Ptr := do
  let p ← get this
  if p = .null then undefined "what a unique_ptr has that has nothing"
  return p

/-- `unique_ptr::release()`: [unique.ptr.single.modifiers] -/
def release (this : Ptr) : M Ptr := do
  let p ← get this
  store this Ptr.null
  return p

/-- `unique_ptr::unique_ptr(unique_ptr &&)`: [unique.ptr.single.ctor]: the other one has nothing then. A pointer to a class becomes one to its base. -/
def ofMoved (up : Nat) (this other : Ptr) : M Unit := do
  store this (asBase up (← release other))
  copy Dp.rest (deleter this) (deleter other)

/-- `unique_ptr::reset(pointer)`, `unique_ptr::reset(Pp)`: [unique.ptr.single.modifiers]: the new pointer is there before the old one's object ends, for that can end this one. -/
def reset (this p : Ptr) : M Unit := do
  let old ← get this
  store this p
  if old ≠ .null then Dp.call (deleter this) old

/-- `unique_ptr::operator=(unique_ptr &&)`: [unique.ptr.single.asgn] -/
def assign (up : Nat) (this other : Ptr) : M Ptr := do
  reset Dp this (asBase up (← release other))
  copy Dp.rest (deleter this) (deleter other)
  return this
/-- `unique_ptr::operator=(nullptr_t)` -/
def assignNull (this _null : Ptr) : M Ptr := do
  reset Dp this .null
  return this

/-- `unique_ptr::~unique_ptr()`: [unique.ptr.single.dtor] -/
def finish (this : Ptr) : M Unit := do
  let p ← get this
  if p ≠ .null then Dp.call (deleter this) p

/-- `unique_ptr::operator[](size_t)`: [unique.ptr.runtime.observers] -/
def index (this : Ptr) (i : UInt64) (Tp : Element) : M Ptr := return Tp.place (← value this) i.toNat

/-- `operator==(const unique_ptr &, nullptr_t)`: [unique.ptr.special] -/
def isNull (this _null : Ptr) : M Bool := return (← get this) == .null
/-- `operator!=(const unique_ptr &, nullptr_t)` -/
def isThere (this _null : Ptr) : M Bool := return (← get this) != .null

/-- `make_unique(Args &&...)`: [unique.ptr.create] -/
def made (bytes : Nat) (make : Ptr → M Unit) (result : Ptr) : M Unit := do
  let p ← alloc bytes
  make p
  store result p

/-- `make_unique(size_t)`: [unique.ptr.create]: so many elements that nobody gives a value. -/
def madeArray (Tp : Element) (result : Ptr) (n : UInt64) : M Unit := do
  let p ← alloc (n.toNat * Tp.size)
  each n.toNat fun i => Tp.fresh (Tp.place p i)
  store result p
/-- `make_unique_for_overwrite(size_t)`: [unique.ptr.create]: nobody has written them ([dcl.init], default-initialization). -/
def madeBlank (Tp : Element) (result : Ptr) (n : UInt64) : M Unit := do
  if !Tp.isPlain then missing "make_unique_for_overwrite of a class"
  store result (← alloc (n.toNat * Tp.size))

end Node.Cpp.Std.Owner
