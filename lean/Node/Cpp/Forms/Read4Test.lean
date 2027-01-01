import Node.Cpp.Std.All

/-! `crates/node-source/tests/forms/read-4.cc`, as `cargo run -p node-source -- forms` makes it: change that file or its calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.Read4Test

open Node.Cpp

local instance : Surroundings := alone

/-- How many bytes a `sample::Hi` has. -/
@[simp] abbrev size_of_sample_Hi : Nat := 12

/-- The place of `sample::Hi::a`. -/
@[simp] abbrev at_sample_Hi_a : Nat := 0

/-- The place of `sample::Hi::b`. -/
@[simp] abbrev at_sample_Hi_b : Nat := 1

/-- The place of `sample::Hi::c`. -/
@[simp] abbrev at_sample_Hi_c : Nat := 4

/-- The place of `sample::Hi::d`. -/
@[simp] abbrev at_sample_Hi_d : Nat := 8

/-- How many bytes a `sample::Opt` has. -/
@[simp] abbrev size_of_sample_Opt : Nat := 1

/-- The place of `sample::Opt::x`. -/
@[simp] abbrev at_sample_Opt_x : Nat := 0

/-- The place of `sample::Opt::y`. -/
@[simp] abbrev at_sample_Opt_y : Nat := 0

/-- The place of `sample::Opt::z`. -/
@[simp] abbrev at_sample_Opt_z : Nat := 0

/-- How many bytes a `sample::Cc` has. -/
@[simp] abbrev size_of_sample_Cc : Nat := 8

/-- The variables of the program, and its texts. -/
def variables : Store := #[
]

/-- The calls that a pointer or an object decides. -/
structure Through where
  virtual_size_191 : Ptr → M Int32

/-- `sample::Aa::Aa`, forms/read-4.cc:7 -/
def sample.Aa.Aa_7 (this : Ptr) : M Unit := do
  store this (Ptr.code 2)

/-- `sample::Bb::Bb`, forms/read-4.cc:7 -/
def sample.Bb.Bb_7 (this : Ptr) : M Unit := do
  sample.Aa.Aa_7 this
  store this (Ptr.code 1)

/-- `sample::Cc::Cc`, forms/read-4.cc:7 -/
def sample.Cc.Cc_7 (this : Ptr) : M Unit := do
  sample.Bb.Bb_7 this
  store this (Ptr.code 0)

/-- `sample::Aa::~Aa`, forms/read-4.cc:7 -/
def sample.Aa.end_Aa (this : Ptr) : M Unit := do
  store this (Ptr.code 2)

/-- `sample::Bb::~Bb`, forms/read-4.cc:7 -/
def sample.Bb.end_Bb (this : Ptr) : M Unit := do
  store this (Ptr.code 1)
  sample.Aa.end_Aa this -- :7

/-- `sample::Cc::~Cc`, forms/read-4.cc:7 -/
def sample.Cc.end_Cc (this : Ptr) : M Unit := do
  store this (Ptr.code 0)
  sample.Bb.end_Bb this -- :7

/-- `sample::mixed`, forms/read-4.cc:7 -/
def sample.mixed (through : Through) : M Int32 := do
  let c : Ptr ← alloc size_of_sample_Cc -- :7
  sample.Cc.Cc_7 c
  let b : Ptr := c
  let t1 : Int32 ← through.virtual_size_191 b
  let t2 : Int32 := t1
  sample.Cc.end_Cc c
  return t2

/-- `sample::Bb::size`, forms/read-4.cc:7 -/
def sample.Bb.size (this : Ptr) : M Int32 := do
  return (2 : Int32) -- :7

/-- `sample::Opt::Opt`, forms/read-4.cc:6 -/
def sample.Opt.Opt_6 (this : Ptr) : M Unit := do
  storeBits 0 1 (this +ₚ at_sample_Opt_x) false
  storeBits 1 1 (this +ₚ at_sample_Opt_y) true
  storeBits 2 1 (this +ₚ at_sample_Opt_z) false

/-- `sample::options`, forms/read-4.cc:6 -/
def sample.options : M Int32 := do
  let o : Ptr ← alloc size_of_sample_Opt -- :6
  sample.Opt.Opt_6 o
  let t1 : Bool ← loadBits Bool 0 1 (o +ₚ at_sample_Opt_x)
  let t2 : Int32 ← mul (cast Int32 t1) (100 : Int32)
  let t3 : Bool ← loadBits Bool 1 1 (o +ₚ at_sample_Opt_y)
  let t4 : Int32 ← mul (cast Int32 t3) (10 : Int32)
  let t5 : Int32 ← add t2 t4
  let t6 : Bool ← loadBits Bool 2 1 (o +ₚ at_sample_Opt_z)
  let t7 : Int32 ← add t5 (cast Int32 t6)
  return t7

/-- `sample::big_malloc`, forms/read-4.cc:5 -/
def sample.big_malloc : M Int32 := do
  let t1 : Ptr ← Library.malloc (cast UInt64 (9223372036854775807 : Int64)) -- :5
  let mut p : Ptr := t1
  return (cast Int32 (p == Ptr.null))

/-- `sample::atomic_compare`, forms/read-4.cc:4 -/
def sample.atomic_compare : M Int32 := do
  let a : Ptr ← alloc 4 -- :4
  store a (1 : Int32)
  let c : Ptr ← alloc 4
  store c (3 : Int32)
  let p : Ptr ← alloc 8
  store p a
  let want : Ptr ← alloc 8
  store want a
  let q : Ptr ← alloc 8
  store q c
  let t1 : Ptr ← load Ptr q
  let t2 : Ptr ← load Ptr p
  let t3 : Ptr ← load Ptr want
  let t4 : Bool := (t2 == t3)
  if t4 then
    store p t1
  else
    store want t2
  let mut r : Bool := t4
  let t5 : Ptr ← load Ptr p
  let t6 : Int32 ← mul (cast Int32 (t5 == c)) (10 : Int32)
  let t7 : Int32 ← add t6 (cast Int32 r)
  return t7

/-- `sample::hole_and_int`, forms/read-4.cc:3 -/
def sample.hole_and_int : M Int32 := do
  let h : Ptr ← alloc size_of_sample_Hi -- :3
  storeBits 0 3 (h +ₚ at_sample_Hi_a) (cast UInt32 (1 : Int32))
  storeBits 0 8 (h +ₚ at_sample_Hi_b) (cast UInt32 (2 : Int32))
  store (h +ₚ at_sample_Hi_c) (3 : Int32)
  store (h +ₚ at_sample_Hi_d) (4 : Int32)
  let t1 : UInt32 ← loadBits UInt32 0 3 (h +ₚ at_sample_Hi_a)
  let t2 : Int32 ← mul (cast Int32 t1) (1000 : Int32)
  let t3 : UInt32 ← loadBits UInt32 0 8 (h +ₚ at_sample_Hi_b)
  let t4 : Int32 ← mul (cast Int32 t3) (100 : Int32)
  let t5 : Int32 ← add t2 t4
  let t6 : Int32 ← load Int32 (h +ₚ at_sample_Hi_c)
  let t7 : Int32 ← mul t6 (10 : Int32)
  let t8 : Int32 ← add t5 t7
  let t9 : Int32 ← load Int32 (h +ₚ at_sample_Hi_d)
  let t10 : Int32 ← add t8 t9
  return t10

/-- `sample::Cc::size`, forms/read-4.cc:7 -/
def sample.Cc.size (this : Ptr) : M Int32 := do
  return (3 : Int32) -- :7

/-- `a virtual call`, made here -/
def called.virtual_size_191 (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 0 then
    return (← sample.Cc.size object)
  if t0 == Ptr.code 1 then
    return (← sample.Bb.size object)
  undefined "a virtual function of an object that has none"

/-- One that is too deep never ends. -/
def never : Through where
  virtual_size_191 _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (through : Thunk Through) : Through where
  virtual_size_191 a0 := called.virtual_size_191 a0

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
  ("hole_and_int", do return shown (← sample.hole_and_int), "0 1234"),
  ("atomic_compare", do return shown (← sample.atomic_compare), "0 11"),
  ("big_malloc", do return shown (← sample.big_malloc), "0 1"),
  ("options", do return shown (← sample.options), "0 10"),
  ("mixed", do return shown (← sample.mixed through), "0 3")]

/-- spec 021 FR25: each call gives what the program gives that clang makes of the file. -/
def are_as_compiled : Bool := calls.all fun (_, call, wanted) => given variables begin call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.Read4Test
