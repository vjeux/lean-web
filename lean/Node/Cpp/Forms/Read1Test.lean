import Node.Cpp.Std.All

/-! `crates/node-source/tests/forms/read-1.cc`, as `cargo run -p node-source -- forms` makes it: change that file or its calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.Read1Test

open Node.Cpp

local instance : Surroundings := alone

/-- How many bytes a `sample::X` has. -/
@[simp] abbrev size_of_sample_X : Nat := 8

/-- How many bytes a `sample::Bits` has. -/
@[simp] abbrev size_of_sample_Bits : Nat := 4

/-- The place of `sample::Bits::a`. -/
@[simp] abbrev at_sample_Bits_a : Nat := 0

/-- The place of `sample::Bits::b`. -/
@[simp] abbrev at_sample_Bits_b : Nat := 0

/-- How many bytes a `sample::Hole` has. -/
@[simp] abbrev size_of_sample_Hole : Nat := 4

/-- The place of `sample::Hole::a`. -/
@[simp] abbrev at_sample_Hole_a : Nat := 0

/-- The place of `sample::Hole::b`. -/
@[simp] abbrev at_sample_Hole_b : Nat := 1

/-- How many bytes a `sample::N` has. -/
@[simp] abbrev size_of_sample_N : Nat := 4

/-- The place of `sample::N::v`. -/
@[simp] abbrev at_sample_N_v : Nat := 0

/-- How many bytes a `sample::E` has. -/
@[simp] abbrev size_of_sample_E : Nat := 4

/-- The place of `sample::E::v`. -/
@[simp] abbrev at_sample_E_v : Nat := 0

/-- How many bytes a `sample::Z` has. -/
@[simp] abbrev size_of_sample_Z : Nat := 4

/-- The place of `sample::Z::n`. -/
@[simp] abbrev at_sample_Z_n : Nat := 0

/-- How many bytes a `sample::A2` has. -/
@[simp] abbrev size_of_sample_A2 : Nat := 16

/-- The place of `sample::A2::a`. -/
@[simp] abbrev at_sample_A2_a : Nat := 8

/-- How many bytes a `sample::B2` has. -/
@[simp] abbrev size_of_sample_B2 : Nat := 16

/-- The place of `sample::B2::b`. -/
@[simp] abbrev at_sample_B2_b : Nat := 8

/-- How many bytes a `sample::D2` has. -/
@[simp] abbrev size_of_sample_D2 : Nat := 32

/-- How many bytes a `sample::T2` has. -/
@[simp] abbrev size_of_sample_T2 : Nat := 8

/-- The variables of the program, and its texts. -/
def variables : Store := #[
  Node.Cpp.zeros 4,
  Node.Cpp.numbers 6 2 [55357, 56832, 0],
  Node.Cpp.numbers 4 4 [1],
  Node.Cpp.zeros 4
]

/-- The calls that a pointer or an object decides. -/
structure Through where
  virtual_end_B2_8280 : Ptr → M Unit
  virtual_f_7727 : Ptr → M Int32
  virtual_f_8360 : Ptr → UInt32 → M Int32

/-- `sample::control`, forms/read-1.cc:59 -/
def sample.control (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← mul n' (2 : Int32) -- :59
  let t2 : Int32 ← add t1 (1 : Int32)
  return t2

/-- `sample::atomic_store`, forms/read-1.cc:58 -/
def sample.atomic_store : M Int32 := do
  let x : Ptr ← alloc 8 -- :58
  store x (cast Int64 (1 : Int32))
  let y : Ptr ← alloc 8
  store y (cast Int64 (7 : Int32))
  let t1 : Int64 ← load Int64 y
  store x t1
  let t2 : Int64 ← load Int64 x
  return (cast Int32 t2)

/-- `sample::T1::T1`, forms/read-1.cc:55 -/
def sample.T1.T1_55 (this : Ptr) : M Unit := do
  store this (Ptr.code 1)

/-- `sample::T2::T2`, forms/read-1.cc:55 -/
def sample.T2.T2_55 (this : Ptr) : M Unit := do
  sample.T1.T1_55 this
  store this (Ptr.code 0)

/-- `sample::other_name`, forms/read-1.cc:56 -/
def sample.other_name (through : Through) : M Int32 := do
  let t' : Ptr ← alloc size_of_sample_T2 -- :56
  sample.T2.T2_55 t'
  let mut p : Ptr := t'
  let t1 : Int32 ← through.virtual_f_8360 p (cast UInt32 (0 : Int32))
  return t1

/-- `sample::T1::f`, forms/read-1.cc:55 -/
def sample.T1.f (this : Ptr) (x : UInt32) : M Int32 := do
  let mut x' : UInt32 := x
  return (1 : Int32) -- :55

/-- `sample::move`, forms/read-1.cc:52 -/
def sample.move (x : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 x -- :52
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store x t3
  let t4 : Int32 ← load Int32 x
  return t4

/-- `sample::own_move`, forms/read-1.cc:53 -/
def sample.own_move : M Int32 := do
  let x : Ptr ← alloc 4 -- :53
  store x (1 : Int32)
  let t1 : Int32 ← sample.move x
  let mut y : Int32 := t1
  let t2 : Int32 ← mul y (10 : Int32)
  let t3 : Int32 ← load Int32 x
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::A2::A2`, forms/read-1.cc:49 -/
def sample.A2.A2_49 (this : Ptr) : M Unit := do
  store this (Ptr.code 5)
  store (this +ₚ at_sample_A2_a) (cast Int64 (1 : Int32))

/-- `sample::B2::B2`, forms/read-1.cc:49 -/
def sample.B2.B2_49 (this : Ptr) : M Unit := do
  store this (Ptr.code 4)
  store (this +ₚ at_sample_B2_b) (cast Int64 (2 : Int32))

/-- `sample::D2::D2`, forms/read-1.cc:49 -/
def sample.D2.D2_49 (this : Ptr) : M Unit := do
  sample.A2.A2_49 this
  sample.B2.B2_49 (this +ₚ 16)
  store this (Ptr.code 2)
  store (this +ₚ 16) (Ptr.code 3)

/-- `sample::delete_second`, forms/read-1.cc:50 -/
def sample.delete_second (through : Through) : M Int32 := do
  let t1 : Int32 := (0 : Int32) -- :50
  store (Ptr.to 0 0) t1
  let t2 : Ptr ← alloc size_of_sample_D2
  sample.D2.D2_49 t2
  let mut b : Ptr := (t2 +ₚ 16)
  let t3 : Ptr := b
  if t3 != Ptr.null then
    let t4 : Ptr ← beginning t3
    through.virtual_end_B2_8280 t3
    free t4
  let t5 : Int32 ← load Int32 (Ptr.to 0 0)
  return t5

/-- `sample::abs_zero`, forms/read-1.cc:47 -/
def sample.abs_zero : M Int32 := do
  let mut z : Double := (Double.neg (Double.ofFraction (0 * 10 ^ 0) 1)) -- :47
  let t1 : Double ← Library.fabs z
  let mut a : Double := t1
  return (cast Int32 (Double.lt (Double.ofWhole (0 : Int32)) (Double.div (Double.ofFraction (1 * 10 ^ 0) 1) a)))

/-- `sample::Z::Z`, forms/read-1.cc:44 -/
def sample.Z.Z_44 (this : Ptr) (k' : Int32) : M Unit := do
  let mut k'2 : Int32 := k'
  store (this +ₚ at_sample_Z_n) k'2

/-- `sample::Z::~Z`, forms/read-1.cc:44 -/
def sample.Z.end_Z (this : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (Ptr.to 0 0) -- :44
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 0 0) t3

/-- `sample::Z::operator bool`, forms/read-1.cc:44 -/
def sample.Z.operator_bool (this : Ptr) : M Bool := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Z_n) -- :44
  return (decide (t1 > (0 : Int32)))

/-- `sample::condition_ends`, forms/read-1.cc:45 :45 -/
def sample.condition_ends.loop_45 (k'₀ : Int32) : M Int32 := do
  let mut k' : Int32 := k'₀
  for _ in Rounds.mk do -- :45
    let z : Ptr ← alloc size_of_sample_Z
    sample.Z.Z_44 z k'
    let t2 : Bool ← sample.Z.operator_bool z
    if !t2 then
      sample.Z.end_Z z
      break
    let t3 : Int32 := k'
    let t4 : Int32 ← sub t3 (1 : Int32)
    let t5 : Int32 := t4
    k' := t5
    sample.Z.end_Z z
  return k'

/-- `sample::condition_ends`, forms/read-1.cc:45 -/
def sample.condition_ends : M Int32 := do
  let t1 : Int32 := (0 : Int32) -- :45
  store (Ptr.to 0 0) t1
  let mut k' : Int32 := (2 : Int32)
  let loop_45 : Int32 ← sample.condition_ends.loop_45 k' -- :45
  k' := loop_45
  let t6 : Int32 ← load Int32 (Ptr.to 0 0)
  return t6

/-- `sample::surrogates`, forms/read-1.cc:42 -/
def sample.surrogates : M Int32 := do
  let mut s : Ptr := (Ptr.to 1 0) -- :42
  let mut t' : Ptr := (Ptr.to 1 0)
  let t1 : Ptr ← forward s (toInt (0 : Int32)) 2
  let t2 : UInt16 ← load UInt16 t1
  let mut t5 : Bool := ((cast Int32 t2) == (55357 : Int32))
  if t5 then
    let t3 : Ptr ← forward t' (toInt (1 : Int32)) 2
    let t4 : UInt16 ← load UInt16 t3
    t5 := ((cast Int32 t4) == (56832 : Int32))
  let t6 : Bool := t5
  return (cast Int32 t6)

/-- `sample::E::E`, forms/read-1.cc:39 -/
def sample.E.E_39 (this : Ptr) (n : Int32) : M Unit := do
  let mut n' : Int32 := n
  store (this +ₚ at_sample_E_v) n'

/-- `sample::E::operator=`, forms/read-1.cc:39 -/
def sample.E.operatorIs (this : Ptr) (o : Ptr) : M Ptr := do
  let t1 : Int32 ← load Int32 (o +ₚ at_sample_E_v) -- :39
  let t2 : Int32 := t1
  store (this +ₚ at_sample_E_v) t2
  return this

/-- `sample::right_first`, forms/read-1.cc:40 -/
def sample.right_first : M Int32 := do
  let e : Ptr ← alloc (3 * size_of_sample_E) -- :40
  sample.E.E_39 e (1 : Int32)
  sample.E.E_39 (e +ₚ 4) (2 : Int32)
  sample.E.E_39 (e +ₚ 8) (3 : Int32)
  let mut p : Ptr := e
  let t1 : Ptr := p
  let t2 : Ptr := p
  let t3 : Ptr ← forward t2 1 4
  let t4 : Ptr := t3
  p := t4
  let t5 : Ptr ← sample.E.operatorIs t2 t1
  let t6 : Ptr ← forward e (toInt (0 : Int32)) 4
  let t7 : Int32 ← load Int32 (t6 +ₚ at_sample_E_v)
  let t8 : Int32 ← mul t7 (10 : Int32)
  let t9 : Ptr ← forward e (toInt (1 : Int32)) 4
  let t10 : Int32 ← load Int32 (t9 +ₚ at_sample_E_v)
  let t11 : Int32 ← add t8 t10
  return t11

/-- `sample::N::f`, forms/read-1.cc:36 -/
def sample.N.f (this : Ptr) (k' : Int32) : M Int32 := do
  let mut k'2 : Int32 := k'
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_N_v) -- :36
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← add t2 k'2
  return t3

/-- `sample::object_first`, forms/read-1.cc:37 -/
def sample.object_first : M Int32 := do
  let n : Ptr ← alloc (2 * size_of_sample_N) -- :37
  store (n +ₚ at_sample_N_v) (1 : Int32)
  store ((n +ₚ 4) +ₚ at_sample_N_v) (2 : Int32)
  let mut p : Ptr := n
  let t1 : Ptr := p
  let t2 : Ptr ← forward n (toInt (1 : Int32)) 4
  let t3 : Ptr := t2
  p := t3
  let t4 : Int32 ← load Int32 (t3 +ₚ at_sample_N_v)
  let t5 : Int32 ← sample.N.f t1 t4
  return t5

/-- `sample::placed`, forms/read-1.cc:34 -/
def sample.placed : M Int32 := do
  let b : Ptr ← alloc 16 -- :34
  store b (9 : Int32)
  store (b +ₚ 4) (9 : Int32)
  store (b +ₚ 8) (9 : Int32)
  store (b +ₚ 12) (9 : Int32)
  let t1 : Nat := (toInt (cast UInt64 (3 : Int32))).toNat
  let t2 : Ptr := b
  blankOut (t1 * 4) t2
  let mut t3' : Nat := 0
  for _ in Rounds.mk do
    if t3' ≥ (t1 - 0) then
      break
    let t3 : Nat := t3'
    let t4 : Ptr ← forward t2 (t3 + 0 : Nat) 4
    store t4 (0 : Int32)
    t3' := t3' + 1
  let mut q : Ptr := t2
  let t5 : Ptr ← forward q (toInt (0 : Int32)) 4
  let t6 : Int32 ← load Int32 t5
  let t7 : Int32 ← mul t6 (1000 : Int32)
  let t8 : Ptr ← forward q (toInt (1 : Int32)) 4
  let t9 : Int32 ← load Int32 t8
  let t10 : Int32 ← mul t9 (100 : Int32)
  let t11 : Int32 ← add t7 t10
  let t12 : Ptr ← forward q (toInt (2 : Int32)) 4
  let t13 : Int32 ← load Int32 t12
  let t14 : Int32 ← mul t13 (10 : Int32)
  let t15 : Int32 ← add t11 t14
  let t16 : Ptr ← forward b (toInt (3 : Int32)) 4
  let t17 : Int32 ← load Int32 t16
  let t18 : Int32 ← add t15 t17
  return t18

/-- `sample::late_constant`, forms/read-1.cc:32 -/
def sample.late_constant : M Int32 := do
  let t1 : Int32 := (5 : Int32) -- :32
  store (Ptr.to 2 0) t1
  let t2 : Int32 ← load Int32 (Ptr.to 3 0)
  let mut r : Int32 := t2
  let t3 : Int32 := (1 : Int32)
  store (Ptr.to 2 0) t3
  return r

/-- `sample::pragma_pack`, forms/read-1.cc:29 -/
def sample.pragma_pack : M Int32 := do
  missing "the `#pragma pack` of `R`" -- :29

/-- `sample::unnamed_align`, forms/read-1.cc:25 -/
def sample.unnamed_align : M Int32 := do
  return (cast Int32 (2 : UInt64)) -- :25

/-- `sample::aligned`, forms/read-1.cc:23 -/
def sample.aligned : M Int32 := do
  return (cast Int32 (((16 : UInt64) * (cast UInt64 (100 : Int32))) + (17 : UInt64))) -- :23

/-- `sample::packed`, forms/read-1.cc:21 -/
def sample.packed : M Int32 := do
  return (cast Int32 (5 : UInt64)) -- :21

/-- `sample::hole`, forms/read-1.cc:18 -/
def sample.hole (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut k' : UInt32 := (cast UInt32 n') -- :18
  let h : Ptr ← alloc size_of_sample_Hole
  storeBits 0 3 (h +ₚ at_sample_Hole_a) (k' &&& (cast UInt32 (7 : Int32)))
  storeBits 0 8 (h +ₚ at_sample_Hole_b) (cast UInt32 (9 : Int32))
  let t1 : UInt32 ← loadBits UInt32 0 3 (h +ₚ at_sample_Hole_a)
  let t2 : Int32 ← mul (cast Int32 t1) (100 : Int32)
  let t3 : UInt32 ← loadBits UInt32 0 8 (h +ₚ at_sample_Hole_b)
  let t4 : Int32 ← add t2 (cast Int32 t3)
  return t4

/-- `sample::bits_up`, forms/read-1.cc:15 -/
def sample.bits_up : M Int32 := do
  let b : Ptr ← alloc size_of_sample_Bits -- :15
  let t1 : UInt32 := (inBits 2 (cast UInt32 (3 : Int32)))
  storeBits 0 2 (b +ₚ at_sample_Bits_a) t1
  let t2 : UInt32 := (inBits 6 (cast UInt32 (1 : Int32)))
  storeBits 2 6 (b +ₚ at_sample_Bits_b) t2
  let t3 : UInt32 ← loadBits UInt32 0 2 (b +ₚ at_sample_Bits_a)
  let t4 : UInt32 := (inBits 2 (t3 + (1 : UInt32)))
  storeBits 0 2 (b +ₚ at_sample_Bits_a) t4
  let mut r : Int32 := (cast Int32 t4)
  let t5 : Int32 ← mul r (10 : Int32)
  let t6 : UInt32 ← loadBits UInt32 0 2 (b +ₚ at_sample_Bits_a)
  let t7 : Int32 ← add t5 (cast Int32 t6)
  return t7

/-- `sample::duff`, forms/read-1.cc:12 -/
def sample.duff (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut r : Int32 := (0 : Int32) -- :12
  missing "a case inside of another statement" -- :12

/-- `sample::if_init`, forms/read-1.cc:10 -/
def sample.if_init (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut x : Int32 := (0 : Int32) -- :10
  let t1 : Int32 := n'
  x := t1
  if (decide (x > (5 : Int32))) then
    return (1 : Int32)
  return (2 : Int32)

/-- `sample::V::V`, forms/read-1.cc:7 -/
def sample.V.V_7 (this : Ptr) : M Unit := do
  store this (Ptr.code 8)

/-- `sample::W::W`, forms/read-1.cc:7 -/
def sample.W.W_7 (this : Ptr) : M Unit := do
  sample.V.V_7 this
  store this (Ptr.code 7)

/-- `sample::X::X`, forms/read-1.cc:7 -/
def sample.X.X_7 (this : Ptr) : M Unit := do
  sample.W.W_7 this
  store this (Ptr.code 6)

/-- `sample::overrides`, forms/read-1.cc:8 -/
def sample.overrides (through : Through) : M Int32 := do
  let x : Ptr ← alloc size_of_sample_X -- :8
  sample.X.X_7 x
  let mut w : Ptr := x
  let t1 : Int32 ← through.virtual_f_7727 w
  return t1

/-- `sample::W::f`, forms/read-1.cc:7 -/
def sample.W.f (this : Ptr) : M Int32 := do
  return (2 : Int32) -- :7

/-- `sample::upcast_null`, forms/read-1.cc:5 -/
def sample.upcast_null : M Int32 := do
  let mut d : Ptr := Ptr.null -- :5
  let mut b : Ptr := (if d == Ptr.null then Ptr.null else (d +ₚ 8))
  return (cast Int32 (b == Ptr.null))

/-- `sample::T2::f`, forms/read-1.cc:55 -/
def sample.T2.f (this : Ptr) (x : UInt32) : M Int32 := do
  let mut x' : UInt32 := x
  return (2 : Int32) -- :55

/-- `sample::X::f`, forms/read-1.cc:7 -/
def sample.X.f (this : Ptr) : M Int32 := do
  return (3 : Int32) -- :7

/-- `sample::B2::~B2`, forms/read-1.cc:49 -/
def sample.B2.end_B2 (this : Ptr) : M Unit := do
  store this (Ptr.code 4)
  let t1 : Int32 ← load Int32 (Ptr.to 0 0) -- :49
  let t2 : Int32 ← add t1 (10 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 0 0) t3

/-- `sample::A2::~A2`, forms/read-1.cc:49 -/
def sample.A2.end_A2 (this : Ptr) : M Unit := do
  store this (Ptr.code 5)

/-- `sample::D2::~D2`, forms/read-1.cc:49 -/
def sample.D2.end_D2 (this : Ptr) : M Unit := do
  store this (Ptr.code 2)
  store (this +ₚ 16) (Ptr.code 3)
  let t1 : Int32 ← load Int32 (Ptr.to 0 0) -- :49
  let t2 : Int32 ← add t1 (100 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 0 0) t3
  sample.B2.end_B2 (this +ₚ 16)
  sample.A2.end_A2 this

/-- `K`, made here -/
def begin_K : M Unit := do
  let t1 : Int32 ← load Int32 (Ptr.to 2 0)
  let t2 : Int32 ← add t1 (1 : Int32)
  store (Ptr.to 3 0) t2

/-- `a virtual call`, made here -/
def called.virtual_end_B2_8280 (object : Ptr) : M Unit := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 3 then
    return (← sample.D2.end_D2 (object -ₚ 16))
  if t0 == Ptr.code 4 then
    return (← sample.B2.end_B2 object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call`, made here -/
def called.virtual_f_7727 (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 6 then
    return (← sample.X.f object)
  if t0 == Ptr.code 7 then
    return (← sample.W.f object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call`, made here -/
def called.virtual_f_8360 (object : Ptr) (a0 : UInt32) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 0 then
    return (← sample.T2.f object a0)
  if t0 == Ptr.code 1 then
    return (← sample.T1.f object a0)
  undefined "a virtual function of an object that has none"

/-- One that is too deep never ends. -/
def never : Through where
  virtual_end_B2_8280 _ := stop .forever
  virtual_f_7727 _ := stop .forever
  virtual_f_8360 _ _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (through : Thunk Through) : Through where
  virtual_end_B2_8280 a0 := called.virtual_end_B2_8280 a0
  virtual_f_7727 a0 := called.virtual_f_7727 a0
  virtual_f_8360 a0 a1 := called.virtual_f_8360 a0 a1

/-- The calls with so many of them one in the other. -/
def deep : Nat → Thunk Through
  | 0 => Thunk.pure never
  | n + 1 => Thunk.mk fun _ => decided (deep n)

def through : Through := (deep 1099511627776).get

/-- What is done before `main`. -/
def begin : M Unit := do
  begin_K
  pure ()

/-- The calls, each with what the compiled program gives. -/
def calls : List (String × M String × String) := [
  ("upcast_null", do return shown (← sample.upcast_null), "0 1"),
  ("overrides", do return shown (← sample.overrides through), "0 3"),
  ("if_init 9", do return shown (← sample.if_init (9 : Int32)), "0 1"),
  ("if_init 1", do return shown (← sample.if_init (1 : Int32)), "0 2"),
  ("duff 0", do return shown (← sample.duff (0 : Int32)), "missing"),
  ("duff 1", do return shown (← sample.duff (1 : Int32)), "missing"),
  ("bits_up", do return shown (← sample.bits_up), "0 0"),
  ("hole 13", do return shown (← sample.hole (13 : Int32)), "0 509"),
  ("packed", do return shown (← sample.packed), "0 5"),
  ("aligned", do return shown (← sample.aligned), "0 1617"),
  ("unnamed_align", do return shown (← sample.unnamed_align), "0 2"),
  ("pragma_pack", do return shown (← sample.pragma_pack), "missing"),
  ("late_constant", do return shown (← sample.late_constant), "0 2"),
  ("placed", do return shown (← sample.placed), "0 9"),
  ("object_first", do return shown (← sample.object_first), "0 12"),
  ("right_first", do return shown (← sample.right_first), "0 12"),
  ("surrogates", do return shown (← sample.surrogates), "0 1"),
  ("condition_ends", do return shown (← sample.condition_ends), "0 3"),
  ("abs_zero", do return shown (← sample.abs_zero), "0 1"),
  ("delete_second", do return shown (← sample.delete_second through), "0 110"),
  ("own_move", do return shown (← sample.own_move), "0 22"),
  ("other_name", do return shown (← sample.other_name through), "0 2"),
  ("atomic_store", do return shown (← sample.atomic_store), "0 7"),
  ("control 4", do return shown (← sample.control (4 : Int32)), "0 9")]

/-- spec 021 FR25: each call gives what the program gives that clang makes of the file. -/
def are_as_compiled : Bool := calls.all fun (_, call, wanted) => given variables begin call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.Read1Test
