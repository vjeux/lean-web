import Node.Cpp.Std.All

/-! `crates/node-source/tests/forms/read-5.cc`, as `cargo run -p node-source -- forms` makes it: change that file or its calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.Read5Test

open Node.Cpp

local instance : Surroundings := alone

/-- How many bytes a `v::L` has. -/
@[simp] abbrev size_of_v_L : Nat := 4

/-- The place of `v::L::n`. -/
@[simp] abbrev at_v_L_n : Nat := 0

/-- How many bytes a `sample::Der` has. -/
@[simp] abbrev size_of_sample_Der : Nat := 8

/-- The variables of the program, and its texts. -/
def variables : Store := #[
]

/-- The calls that a pointer or an object decides. -/
structure Through where
  virtual_f_31 : Ptr → Ptr → M Int32
  virtual_g_36 : Ptr → Ptr → M Int32

/-- `sample::nested_case`, forms/read-5.cc:6 -/
def sample.nested_case (n : Int32) (m : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut m' : Int32 := m
  let mut r : Int32 := (0 : Int32) -- :6
  missing "a case inside of another statement" -- :6

/-- `sample::Base::Base`, forms/read-5.cc:3 -/
def sample.Base.Base_3 (this : Ptr) : M Unit := do
  store this (Ptr.code 1)

/-- `sample::Der::Der`, forms/read-5.cc:4 -/
def sample.Der.Der_4 (this : Ptr) : M Unit := do
  sample.Base.Base_3 this
  store this (Ptr.code 0)

/-- `v::L::L`, forms/read-5.cc:1 -/
def v.L.L_1 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (unnamed' +ₚ at_v_L_n)
  store (this +ₚ at_v_L_n) t1

/-- `sample::scoped_name`, forms/read-5.cc:5 -/
def sample.scoped_name (through : Through) : M Int32 := do
  let d : Ptr ← alloc size_of_sample_Der -- :5
  sample.Der.Der_4 d
  let mut b : Ptr := d
  let l : Ptr ← alloc size_of_v_L
  store (l +ₚ at_v_L_n) (0 : Int32)
  let t1 : Ptr ← alloc size_of_v_L
  v.L.L_1 t1 l
  let t2 : Int32 ← through.virtual_f_31 b t1
  let t3 : Int32 ← mul t2 (10 : Int32)
  let t4 : Int32 ← through.virtual_g_36 b l
  let t5 : Int32 ← add t3 t4
  return t5

/-- `sample::Base::g`, forms/read-5.cc:3 -/
def sample.Base.g (this : Ptr) (l : Ptr) : M Int32 := do
  return (1 : Int32) -- :3

/-- `sample::Base::f`, forms/read-5.cc:3 -/
def sample.Base.f (this : Ptr) (l : Ptr) : M Int32 := do
  return (1 : Int32) -- :3

/-- `sample::Der::g`, forms/read-5.cc:4 -/
def sample.Der.g (this : Ptr) (l : Ptr) : M Int32 := do
  return (2 : Int32) -- :4

/-- `sample::Der::f`, forms/read-5.cc:4 -/
def sample.Der.f (this : Ptr) (l : Ptr) : M Int32 := do
  return (2 : Int32) -- :4

/-- `a virtual call`, made here -/
def called.virtual_f_31 (object : Ptr) (a0 : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 0 then
    return (← sample.Der.f object a0)
  if t0 == Ptr.code 1 then
    return (← sample.Base.f object a0)
  undefined "a virtual function of an object that has none"

/-- `a virtual call`, made here -/
def called.virtual_g_36 (object : Ptr) (a0 : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 0 then
    return (← sample.Der.g object a0)
  if t0 == Ptr.code 1 then
    return (← sample.Base.g object a0)
  undefined "a virtual function of an object that has none"

/-- One that is too deep never ends. -/
def never : Through where
  virtual_f_31 _ _ := stop .forever
  virtual_g_36 _ _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (through : Thunk Through) : Through where
  virtual_f_31 a0 a1 := called.virtual_f_31 a0 a1
  virtual_g_36 a0 a1 := called.virtual_g_36 a0 a1

/-- The calls with so many of them one in the other. -/
def deep : Nat → Thunk Through
  | 0 => Thunk.pure never
  | n + 1 => Thunk.mk fun _ => decided (deep n)

def through : Through := (deep 1099511627776).get

/-- What is done before `main`. -/
def begin : M Unit := do
  pure ()

/-- The calls, each with what the compiled program gives. -/
def calls : List (String × M String × String) := [
  ("scoped_name", do return shown (← sample.scoped_name through), "0 22"),
  ("nested_case 1 0", do return shown (← sample.nested_case (1 : Int32) (0 : Int32)), "missing"),
  ("nested_case 2 0", do return shown (← sample.nested_case (2 : Int32) (0 : Int32)), "missing"),
  ("nested_case 2 1", do return shown (← sample.nested_case (2 : Int32) (1 : Int32)), "missing"),
  ("nested_case 3 0", do return shown (← sample.nested_case (3 : Int32) (0 : Int32)), "missing"),
  ("nested_case 4 0", do return shown (← sample.nested_case (4 : Int32) (0 : Int32)), "missing")]

/-- spec 021 FR25: each call gives what the program gives that clang makes of the file. -/
def are_as_compiled : Bool := calls.all fun (_, call, wanted) => given variables begin call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.Read5Test
