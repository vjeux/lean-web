import Node.Cpp.Std.Element

/-!
# `std::function`

[func.wrap.func]: something that can be called, whatever its class is. In memory it is 32 bytes: where its target is, in memory of its own and null when there is none, and the addresses
of three functions of the program that know the class of the target: how it's copied, how it ends, and how it's called.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.FunctionOf

/-- `sizeof(function)` -/
def size_of : Nat := 32

def target (this : Ptr) : M Ptr := load Ptr this

/-- `function::function()`: [func.wrap.func.con] -/
def empty (this : Ptr) : M Unit := store this Ptr.null
/-- `function::function(nullptr_t)` -/
def ofNull (this _null : Ptr) : M Unit := empty this

/-- A target comes, moved from where it is. -/
def begin (this : Ptr) (Fp : Element) (copyCode endCode callCode from_ : Ptr) : M Unit := do
  let p ← alloc Fp.size
  Fp.move p from_
  store this p
  store (this +ₚ 8) copyCode
  store (this +ₚ 16) endCode
  store (this +ₚ 24) callCode

/-- `function::function(Fp)`: [func.wrap.func.con]: a pointer to a function that is null is no target. `isPointer` says that the target is one, and `isValue` that the call gives it itself and not its
place. -/
def ofTarget (Fp : Element) (isPointer isValue : Bool) (copyCode endCode callCode : Ptr) (this f : Ptr) : M Unit := do
  if isPointer then
    let to_ ← if isValue then pure f else load Ptr f
    if to_ = .null then return ← empty this
    let own ← alloc 8
    store own to_
    begin this Fp copyCode endCode callCode own
    free own
  else begin this Fp copyCode endCode callCode f

/-- `function::function(const function &)` -/
def ofFunction (copies : (code from_ : Ptr) → M Ptr) (this other : Ptr) : M Unit := do
  let p ← target other
  if p = .null then return ← empty this
  store this (← copies (← load Ptr (other +ₚ 8)) p)
  copy 24 (this +ₚ 8) (other +ₚ 8)
/-- `function::function(function &&)` -/
def ofMoved (this other : Ptr) : M Unit := do
  if (← target other) = .null then return ← empty this
  copy 32 this other
  empty other

/-- `function::~function()`: [func.wrap.func.con] -/
def finish (call : Ends) (this : Ptr) : M Unit := do
  let p ← target this
  if p ≠ .null then call (← load Ptr (this +ₚ 16)) p

/-- `function::operator=(function &&)` -/
def assignMoved (call : Ends) (this other : Ptr) : M Ptr := do
  if this ≠ other then
    finish call this
    ofMoved this other
  return this
/-- `function::operator=(const function &)` -/
def assign (call : Ends) (copies : (code from_ : Ptr) → M Ptr) (this other : Ptr) : M Ptr := do
  if this ≠ other then
    finish call this
    ofFunction copies this other
  return this
/-- `function::operator=(nullptr_t)` -/
def assignNull (call : Ends) (this _null : Ptr) : M Ptr := do
  finish call this
  empty this
  return this
/-- `function::operator=(Fp &&)`: [func.wrap.func.con]: the new target is there before the old one ends. -/
def assignTarget (call : Ends) (Fp : Element) (isPointer isValue : Bool) (copyCode endCode callCode : Ptr) (this f : Ptr) : M Ptr := do
  let new ← alloc 32
  ofTarget Fp isPointer isValue copyCode endCode callCode new f
  discard (assignMoved call this new)
  return this

/-- `function::operator bool()`: [func.wrap.func.cap] -/
def isThere (this : Ptr) : M Bool := return (← target this) != .null
/-- `operator==(const function &, nullptr_t)`: [func.wrap.func.nullptr] -/
def isNull (this _null : Ptr) : M Bool := return (← target this) == .null
/-- `operator!=(const function &, nullptr_t)` -/
def isNotNull (this _null : Ptr) : M Bool := return (← target this) != .null
/-- `function::swap(function &)`: [func.wrap.func.mod] -/
def swap (this other : Ptr) : M Unit := do
  let (a, b) := (← readBytes this 32, ← readBytes other 32)
  writeBytes this b
  writeBytes other a

/-- `function::operator()(ArgTypes...)`: [func.wrap.func.inv]: `invoke` calls the third function with the target and with where each argument is. -/
def call (α : Type) (invoke : (code f : Ptr) → M α) (this : Ptr) : M α := do
  let p ← target this
  if p = .null then thrown "std::bad_function_call"
  invoke (← load Ptr (this +ₚ 24)) p

end Node.Cpp.Std.FunctionOf
