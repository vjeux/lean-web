import Node.Cpp.Std.Element

/-!
# `std::optional`

[optional]: a value, or none. In memory the value stands first, and behind it a `bool` that says whether there is one. As long as there is none nobody has written
the bytes of the value.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Optional

variable (Tp : Element)

def flag (this : Ptr) : Ptr := this +ₚ Tp.size

/-- `optional::has_value()`, `optional::operator bool()`, `optional_storage_base::has_value()`: [optional.observe] -/
def hasValue (this : Ptr) : M Bool := load Bool (flag Tp this)

/-- `optional::optional()`: [optional.ctor] -/
def empty (this : Ptr) : M Unit := store (flag Tp this) false
/-- `optional::optional(nullopt_t)` -/
def ofNone (this _none : Ptr) : M Unit := empty Tp this

/-- A value comes where there was none. -/
def begin (this : Ptr) (make : Ptr → M Unit) : M Unit := do
  make this
  store (flag Tp this) true

/-- `optional::optional(Up &&)`: [optional.ctor] -/
def ofValue (make : Ptr → M Unit) (this _value : Ptr) : M Unit := begin Tp this make
/-- `optional::optional(const optional &)` -/
def ofOptional (this other : Ptr) : M Unit := do if ← hasValue Tp other then begin Tp this (Tp.copy · other) else empty Tp this
/-- `optional::optional(optional &&)`: the other one has its value still, moved from. -/
def ofMoved (this other : Ptr) : M Unit := do if ← hasValue Tp other then begin Tp this (Tp.move · other) else empty Tp this

/-- `optional::~optional()`: [optional.dtor] -/
def finish (this : Ptr) : M Unit := do if ← hasValue Tp this then Tp.finish this
/-- `optional::reset()`, `optional_destruct_base::reset()`: [optional.mod] -/
def reset (this : Ptr) : M Unit := do
  if ← hasValue Tp this then
    Tp.finish this
    empty Tp this

/-- `optional::operator=(nullopt_t)`: [optional.assign] -/
def assignNone (this _none : Ptr) : M Ptr := do
  reset Tp this
  return this

/-- The table of [optional.assign]: a value is assigned to the one that is there, or made; and where the other one has none, this one ends. -/
def assignFrom (this : Ptr) (hasOther : Bool) (make assign : Ptr → M Unit) : M Ptr := do
  match ← hasValue Tp this, hasOther with
  | true, true => assign this
  | false, true => begin Tp this make
  | true, false => reset Tp this
  | false, false => pure ()
  return this

/-- `optional::operator=(const optional &)` -/
def assign (this other : Ptr) : M Ptr := do assignFrom Tp this (← hasValue Tp other) (Tp.copy · other) (Tp.assign · other)
/-- `optional::operator=(optional &&)` -/
def assignMoved (this other : Ptr) : M Ptr := do assignFrom Tp this (← hasValue Tp other) (Tp.move · other) (Tp.moveAssign · other)

/-- `optional::emplace(Args &&...)`: [optional.assign]: the value that is there ends first. -/
def emplace (make : Ptr → M Unit) (this : Ptr) : M Ptr := do
  reset Tp this
  begin Tp this make
  return this

/-- `optional::operator=(Up &&)`: [optional.assign]: a value is assigned to the one that is there, or made. -/
def assignValue (make assign_value : Ptr → M Unit) (this _value : Ptr) : M Ptr := do
  if ← hasValue Tp this then assign_value this else begin Tp this make
  return this
/-- `make_optional(Tp &&)`, `make_optional(Args &&...)`: [optional.specalg] -/
def made (call : M Unit) : M Unit := call
/-- `optional::value_or(Up &&)`: [optional.observe] -/
def valueOr {α : Type} [Scalar α] (other : M α) (this : Ptr) : M α := do if ← hasValue Tp this then load α this else other
/-- `optional::value_or(Up &&)` -/
def valueOrInto (isMove : Bool) (make_other : Ptr → M Unit) (result this : Ptr) : M Unit := do
  if ← hasValue Tp this then (if isMove then Tp.move else Tp.copy) result this else make_other result

/-- `optional::operator->()`, `optional::operator*()`: [optional.observe] -/
def value (this : Ptr) : M Ptr := do if ← hasValue Tp this then return this else undefined "the value of an optional that has none"
/-- `optional::value()`: [optional.observe] -/
def valueOrThrow (this : Ptr) : M Ptr := do if ← hasValue Tp this then return this else thrown "std::bad_optional_access"

/-- `operator==(const optional &, const Up &)`: [optional.comp.with.t]: a value is there, and it's equal. -/
def isValue (Same : (a b : Ptr) → M Bool) (this value : Ptr) : M Bool := do if ← hasValue Tp this then Same this value else return false
/-- `operator==(const optional &, const optional &)`: [optional.relops] -/
def equal (Same : (a b : Ptr) → M Bool) (a b : Ptr) : M Bool := do
  match ← hasValue Tp a, ← hasValue Tp b with
  | true, true => Same a b
  | false, false => return true
  | _, _ => return false

/-- An optional as an element of a container. -/
def element (size : Nat) : Element where
  size
  isPlain := false
  fresh := empty Tp
  copy := ofOptional Tp
  move := ofMoved Tp
  assign p q := discard (assign Tp p q)
  moveAssign p q := discard (assignMoved Tp p q)
  finish := finish Tp

end Node.Cpp.Std.Optional
