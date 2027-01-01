import Node.Cpp.Std.Element

/-!
# `std::variant`

[variant]: a value of one of some types. In memory the value stands first, and behind the longest one a number says which one it is ([variant.status]). Nothing throws here, so there's always one.
`Types` is what each of them is, `alternative` which one a function is about, and `indexAt` where the number is.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.VariantOf

variable (Types : List Element) (indexAt alternative : Nat)

def which (this : Ptr) : M Nat := return (← load UInt32 (this +ₚ indexAt)).toNat
def setWhich (this : Ptr) (i : Nat) : M Unit := store (this +ₚ indexAt) (UInt32.ofNat i)
/-- One of the types, by its number. -/
def ofNumber (i : Nat) : M Element := match Types[i]? with
  | some T => pure T
  | none => undefined "a variant without a value"

/-- `variant::variant()`: [variant.ctor]: a value of the first type. -/
def empty (this : Ptr) : M Unit := do
  (← ofNumber Types 0).fresh this
  setWhich indexAt this 0
/-- `variant::variant(const variant &)` -/
def ofVariant (this other : Ptr) : M Unit := do
  let i ← which indexAt other
  (← ofNumber Types i).copy this other
  setWhich indexAt this i
/-- `variant::variant(variant &&)` -/
def ofMoved (this other : Ptr) : M Unit := do
  let i ← which indexAt other
  (← ofNumber Types i).move this other
  setWhich indexAt this i
/-- `variant::variant(Arg &&)`: [variant.ctor]: clang has found out which one is meant. -/
def ofValue (made_at : Nat) (make : Ptr → M Unit) (this _value : Ptr) : M Unit := do
  make this
  setWhich indexAt this made_at
/-- `variant::~variant()`: [variant.dtor] -/
def finish (this : Ptr) : M Unit := do (← ofNumber Types (← which indexAt this)).finish this

/-- The value ends, and another one is made in its place: there, or somewhere else first, from where it moves. -/
def replace (this : Ptr) (j : Nat) (isDirect : Bool) (make : Ptr → M Unit) : M Unit := do
  let (old, T) := (← ofNumber Types (← which indexAt this), ← ofNumber Types j)
  if isDirect then
    old.finish this
    make this
    setWhich indexAt this j
  else
    let apart ← alloc T.size
    make apart
    old.finish this
    T.move this apart
    setWhich indexAt this j
    T.finish apart
    free apart

/-- `variant::operator=(const variant &)`: [variant.assign]. Where a copy can throw and moving can't, the copy is made somewhere else first; `areDirect` says of which types that isn't so. -/
def assign (areDirect : List Bool) (this other : Ptr) : M Ptr := do
  let (i, j) := (← which indexAt this, ← which indexAt other)
  let T ← ofNumber Types j
  if i = j then T.assign this other else replace Types indexAt this j (areDirect.getD j true) (T.copy · other)
  return this
/-- `variant::operator=(variant &&)` -/
def assignMoved (this other : Ptr) : M Ptr := do
  let (i, j) := (← which indexAt this, ← which indexAt other)
  if i = j then (← ofNumber Types j).moveAssign this other
  else
    (← ofNumber Types i).finish this
    (← ofNumber Types j).move this other
    setWhich indexAt this j
  return this
/-- `variant::operator=(Arg &&)`: [variant.assign]: to a value of the same type it is assigned. Else the old one ends and a new one is made, there or, when that could throw, somewhere else first. -/
def assignValue (made_at : Nat) (isDirect : Bool) (make : Ptr → M Unit) (assign_value : Ptr → M Unit) (this _value : Ptr) : M Ptr := do
  if (← which indexAt this) = made_at then assign_value this else replace Types indexAt this made_at isDirect make
  return this

/-- `variant::index()`: [variant.status] -/
def index (this : Ptr) : M UInt64 := return toSize (← which indexAt this)
/-- `holds_alternative(const variant &)`: [variant.get] -/
def holds (this : Ptr) : M Bool := return (← which indexAt this) == alternative
/-- `get(variant &)`, `get(const variant &)`, `get(variant &&)`: [variant.get] -/
def get (this : Ptr) : M Ptr := do if ← holds indexAt alternative this then return this else thrown "std::bad_variant_access"
/-- `get_if(variant *)`, `get_if(const variant *)`: [variant.get] -/
def getIf (this : Ptr) : M Ptr := do
  if this = .null then return .null
  if ← holds indexAt alternative this then return this else return .null

/-- `visit(Visitor &&, Vs &&...)`: [variant.visit]: the visitor is called with the value; `visits` has the call for each type. -/
def visit {α : Type} (visits : List ((f a : Ptr) → M α)) (visitor this : Ptr) : M α := do
  match visits[← which indexAt this]? with
  | some call => call visitor this
  | none => undefined "a variant without a value"
/-- `visit(Visitor &&, Vs &&...)` -/
def visitInto (visits : List ((f a : Ptr) → M Unit)) (_result visitor this : Ptr) : M Unit := visit indexAt visits visitor this

end Node.Cpp.Std.VariantOf
