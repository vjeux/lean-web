import Node.Cpp.Std.Element

/-!
# `std::shared_ptr`, `std::weak_ptr` and `std::enable_shared_from_this`

[util.smartptr.shared]: a pointer, and an ownership that others can have too. Both are pointers here, at 0 and at 8, and an empty one has null for the second. The ownership
is an object of its own, 32 bytes long: how many `shared_ptr` have it, how many `weak_ptr` know of it, and one more of these as long as any `shared_ptr` is left; what is
called in the end; and the pointer that it is called with. An object of `make_shared` has memory of its own: the draft only recommends a single piece for both, and no
program sees it.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Shared

def pointer (this : Ptr) : M Ptr := load Ptr this
def owned (this : Ptr) : M Ptr := load Ptr (this +ₚ 8)
def set (this p own : Ptr) : M Unit := do
  store this p
  store (this +ₚ 8) own

def users (own : Ptr) : M Nat := return (← load UInt64 own).toNat
def knowers (own : Ptr) : M Nat := return (← load UInt64 (own +ₚ 8)).toNat
def countUsers (own : Ptr) (change : Nat → Nat) : M Unit := do store own (toSize (change (← users own)))
def countKnowers (own : Ptr) (change : Nat → Nat) : M Unit := do store (own +ₚ 8) (toSize (change (← knowers own)))

/-- One that nobody has yet but who asks for it. -/
def begin (ends p : Ptr) : M Ptr := do
  let own ← alloc 32
  store own (1 : UInt64)
  store (own +ₚ 8) (1 : UInt64)
  store (own +ₚ 16) ends
  store (own +ₚ 24) p
  return own

/-- One less who knows of it. With the last one it goes. -/
def forget (own : Ptr) : M Unit := do
  if own ≠ .null then
    countKnowers own (· - 1)
    if (← knowers own) = 0 then free own

/-- One less who has it: [util.smartptr.shared.dest]. With the last one the object ends. -/
def leave (call : Ends) (own : Ptr) : M Unit := do
  if own ≠ .null then
    countUsers own (· - 1)
    if (← users own) = 0 then
      call (← load Ptr (own +ₚ 16)) (← load Ptr (own +ₚ 24))
      forget own

/-- One more who has it. -/
def join (own : Ptr) : M Unit := if own = .null then pure () else countUsers own (· + 1)

/-- [util.smartptr.shared.const]: an object whose class has `enable_shared_from_this` as a base learns who shares it, if nobody does yet. `enables` says where its `weak_this` is, and
where the class is that this one leads to. -/
def enable (enables : Option (Nat × Nat)) (p own : Ptr) : M Unit := do
  match enables with
  | none => pure ()
  | some (at_, up) =>
    if p = .null then return
    let weak := p +ₚ at_
    let old ← owned weak
    if old ≠ .null then if (← users old) ≠ 0 then return
    forget old
    set weak (p +ₚ up) own
    countKnowers own (· + 1)

/-- `shared_ptr::shared_ptr()`: [util.smartptr.shared.const] -/
def empty (this : Ptr) : M Unit := set this .null .null
/-- `shared_ptr::shared_ptr(nullptr_t)` -/
def ofNull (this _null : Ptr) : M Unit := empty this
/-- `shared_ptr::shared_ptr(Yp *)` -/
def ofPointer (ends : Ptr) (up : Nat) (enables : Option (Nat × Nat)) (this p : Ptr) : M Unit := do
  let own ← begin ends p
  set this (asBase up p) own
  enable enables p own
/-- `shared_ptr::shared_ptr(const shared_ptr &)` -/
def ofShared (up : Nat) (this other : Ptr) : M Unit := do
  let own ← owned other
  set this (asBase up (← pointer other)) own
  join own
/-- `shared_ptr::shared_ptr(shared_ptr &&)`: the other one is empty then. -/
def ofMoved (up : Nat) (this other : Ptr) : M Unit := do
  let (p, own) := (← pointer other, ← owned other)
  empty other
  set this (asBase up p) own
/-- `shared_ptr::shared_ptr(unique_ptr &&)` -/
def ofOwner (ends : Ptr) (up : Nat) (enables : Option (Nat × Nat)) (this other : Ptr) : M Unit := do
  let p ← load Ptr other
  store other Ptr.null
  if p = .null then empty this else ofPointer ends up enables this p
/-- `make_shared(Args &&...)`: [util.smartptr.shared.create] -/
def made (bytes : Nat) (make : Ptr → M Unit) (ends : Ptr) (enables : Option (Nat × Nat)) (result : Ptr) : M Unit := do
  let p ← alloc bytes
  make p
  ofPointer ends 0 enables result p

/-- `shared_ptr::~shared_ptr()`: [util.smartptr.shared.dest] -/
def finish (call : Ends) (this : Ptr) : M Unit := do leave call (← owned this)

/-- What the assignments are ([util.smartptr.shared.assign], [util.smartptr.shared.mod]): a new one changes places with this one, and then ends with what this one had. -/
def replace (call : Ends) (this : Ptr) (begin_ : (new : Ptr) → M Unit) : M Unit := do
  let new ← alloc 16
  begin_ new
  let old ← owned this
  set this (← pointer new) (← owned new)
  free new
  leave call old

/-- `shared_ptr::operator=(const shared_ptr &)` -/
def assign (call : Ends) (up : Nat) (this other : Ptr) : M Ptr := do
  replace call this (ofShared up · other)
  return this
/-- `shared_ptr::operator=(shared_ptr &&)` -/
def assignMoved (call : Ends) (up : Nat) (this other : Ptr) : M Ptr := do
  replace call this (ofMoved up · other)
  return this
/-- `shared_ptr::operator=(unique_ptr &&)` -/
def assignOwner (call : Ends) (ends : Ptr) (up : Nat) (enables : Option (Nat × Nat)) (this other : Ptr) : M Ptr := do
  replace call this (ofOwner ends up enables · other)
  return this
/-- `shared_ptr::reset()`: [util.smartptr.shared.mod] -/
def reset (call : Ends) (this : Ptr) : M Unit := replace call this empty
/-- `shared_ptr::reset(Yp *)` -/
def resetTo (call : Ends) (ends : Ptr) (up : Nat) (enables : Option (Nat × Nat)) (this p : Ptr) : M Unit := replace call this (ofPointer ends up enables · p)
/-- `shared_ptr::swap(shared_ptr &)` -/
def swap (this other : Ptr) : M Unit := do
  let (p, own) := (← pointer this, ← owned this)
  set this (← pointer other) (← owned other)
  set other p own

/-- `shared_ptr::get()`: [util.smartptr.shared.obs] -/
def get (this : Ptr) : M Ptr := pointer this
/-- `shared_ptr::operator->()`, `shared_ptr::operator*()` -/
def value (this : Ptr) : M Ptr := do
  let p ← pointer this
  if p = .null then undefined "what a shared_ptr has that has nothing"
  return p
/-- `shared_ptr::operator bool()` -/
def isThere (this : Ptr) : M Bool := return (← pointer this) != .null
/-- `shared_ptr::use_count()` -/
def useCount (this : Ptr) : M Int64 := do
  let own ← owned this
  if own = .null then return 0
  return Int64.ofNat (← users own)
/-- `operator==(const shared_ptr &, nullptr_t)`: [util.smartptr.shared.cmp] -/
def isNull (this _null : Ptr) : M Bool := return (← pointer this) == .null
/-- `operator!=(const shared_ptr &, nullptr_t)` -/
def isNotNull (this _null : Ptr) : M Bool := return (← pointer this) != .null
/-- `operator==(const shared_ptr &, const shared_ptr &)` -/
def equal (a b : Ptr) : M Bool := return (← pointer a) == (← pointer b)

/-- `sizeof(shared_ptr)`, `sizeof(weak_ptr)` -/
def size_of : Nat := 16

end Node.Cpp.Std.Shared

namespace Node.Cpp.Std.Weak

open Shared

/-- `weak_ptr::weak_ptr()`: [util.smartptr.weak.const] -/
def empty (this : Ptr) : M Unit := set this .null .null
/-- `weak_ptr::weak_ptr(const shared_ptr &)`, `weak_ptr::weak_ptr(const weak_ptr &)` -/
def ofOther (up : Nat) (this other : Ptr) : M Unit := do
  let own ← owned other
  set this (asBase up (← pointer other)) own
  if own ≠ .null then countKnowers own (· + 1)
/-- `weak_ptr::weak_ptr(weak_ptr &&)` -/
def ofMoved (this other : Ptr) : M Unit := do
  set this (← pointer other) (← owned other)
  empty other
/-- `weak_ptr::~weak_ptr()`: [util.smartptr.weak.dest] -/
def finish (this : Ptr) : M Unit := do forget (← owned this)
/-- `weak_ptr::operator=(const shared_ptr &)`, `weak_ptr::operator=(const weak_ptr &)`: [util.smartptr.weak.assign] -/
def assign (up : Nat) (this other : Ptr) : M Ptr := do
  let old ← owned this
  ofOther up this other
  forget old
  return this
/-- `weak_ptr::operator=(weak_ptr &&)` -/
def assignMoved (this other : Ptr) : M Ptr := do
  let old ← owned this
  ofMoved this other
  forget old
  return this
/-- `weak_ptr::reset()`: [util.smartptr.weak.mod] -/
def reset (this : Ptr) : M Unit := do
  let old ← owned this
  empty this
  forget old
/-- `weak_ptr::expired()`: [util.smartptr.weak.obs] -/
def expired (this : Ptr) : M Bool := do
  let own ← owned this
  if own = .null then return true
  return (← users own) == 0
/-- `weak_ptr::lock()`: [util.smartptr.weak.obs] -/
def lock (result this : Ptr) : M Unit := do if ← expired this then Shared.empty result else ofShared 0 result this

end Node.Cpp.Std.Weak

namespace Node.Cpp.Std.SharedFromThis

/-- `enable_shared_from_this::enable_shared_from_this()`: [util.smartptr.enab]: its one part is a `weak_ptr`. -/
def begin (this : Ptr) : M Unit := Weak.empty this
/-- `enable_shared_from_this::enable_shared_from_this(const enable_shared_from_this &)`: a copy is another object, that nobody shares. -/
def ofOther (this _other : Ptr) : M Unit := Weak.empty this
/-- `enable_shared_from_this::operator=(const enable_shared_from_this &)` -/
def assign (this _other : Ptr) : M Ptr := pure this
/-- `enable_shared_from_this::~enable_shared_from_this()` -/
def finish (this : Ptr) : M Unit := Weak.finish this
/-- `enable_shared_from_this::shared_from_this()`: a `shared_ptr` from the `weak_ptr`, which throws when nobody shares the object ([util.smartptr.shared.const]). -/
def share (result this : Ptr) : M Unit := do
  if ← Weak.expired this then thrown "std::bad_weak_ptr"
  Weak.lock result this
/-- `enable_shared_from_this::weak_from_this()` -/
def know (result this : Ptr) : M Unit := Weak.ofOther 0 result this

/-- `sizeof(enable_shared_from_this)` -/
def size_of : Nat := 16

end Node.Cpp.Std.SharedFromThis
