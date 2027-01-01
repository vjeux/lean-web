import Node.Cpp.Std.Element

/-!
# `std::tuple`, and `std::get` of pairs and tuples

[tuple], [pair.astuple]. `Parts` says where each part of a tuple is, and what it is.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.TupleOf

/-- The parts of a tuple: where each is in it. -/
abbrev Parts := List (Nat × Element)

variable (Tp : Parts)

/-- `tuple::tuple(Up &&...)`, `tuple::tuple(const Tp &...)`: [tuple.cnstr]: each part from what is given for it. -/
def ofEach (make_each : List (Ptr → M Unit)) (this : Ptr) : M Unit := (Tp.zip make_each).forM fun (part, make) => make (this +ₚ part.1)
/-- `tie(Tp &...)`: [tuple.creation]: references to each. -/
def tie (call : M Unit) : M Unit := call
/-- `tuple::tuple(const tuple &)` -/
def ofTuple (this other : Ptr) : M Unit := Tp.forM fun part => part.2.copy (this +ₚ part.1) (other +ₚ part.1)
/-- `tuple::tuple(tuple &&)` -/
def ofMoved (this other : Ptr) : M Unit := Tp.forM fun part => part.2.move (this +ₚ part.1) (other +ₚ part.1)
/-- `tuple::~tuple()`: the last part ends first ([class.dtor]). -/
def finish (this : Ptr) : M Unit := Tp.reverse.forM fun part => part.2.finish (this +ₚ part.1)
/-- `tuple::operator=(tuple &&)`, `tuple::operator=(const tuple &)`: [tuple.assign]: part by part. -/
def assign (assign_each : List (M Unit)) (this _other : Ptr) : M Ptr := do
  assign_each.forM id
  return this
/-- `get(tuple &)`, `get(const tuple &)`, `get(tuple &&)`: [tuple.elem]: the part, or what it leads to when it's a reference. -/
def get (Ip : Nat) (references : List Bool) (this : Ptr) : M Ptr := do
  let p := this +ₚ (Tp.map (·.1)).getD Ip 0
  if references.getD Ip false then load Ptr p else return p

end Node.Cpp.Std.TupleOf

namespace Node.Cpp.Std.Pair

/-- `get(pair &)`, `get(const pair &)`, `get(pair &&)`, `get(const pair &&)`: [pair.astuple] -/
def get (Ip second : Nat) (this : Ptr) : M Ptr := pure (if Ip = 0 then this else this +ₚ second)

end Node.Cpp.Std.Pair
