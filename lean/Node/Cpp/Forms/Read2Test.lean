import Node.Cpp.Std.All

/-! `crates/node-source/tests/forms/read-2.cc`, as `cargo run -p node-source -- forms` makes it: change that file or its calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.Read2Test

open Node.Cpp

local instance : Surroundings := alone

/-- How many bytes a `sample::F` has. -/
@[simp] abbrev size_of_sample_F : Nat := 1

/-- The place of `sample::F::a`. -/
@[simp] abbrev at_sample_F_a : Nat := 0

/-- The place of `sample::F::b`. -/
@[simp] abbrev at_sample_F_b : Nat := 0

/-- How many bytes a `sample::Hole` has. -/
@[simp] abbrev size_of_sample_Hole : Nat := 4

/-- The place of `sample::Hole::a`. -/
@[simp] abbrev at_sample_Hole_a : Nat := 0

/-- The place of `sample::Hole::b`. -/
@[simp] abbrev at_sample_Hole_b : Nat := 1

/-- The place of `sample::Hole::c`. -/
@[simp] abbrev at_sample_Hole_c : Nat := 2

/-- How many bytes a `sample::Q` has. -/
@[simp] abbrev size_of_sample_Q : Nat := 32

/-- The place of `sample::Q::b`. -/
@[simp] abbrev at_sample_Q_b : Nat := 16

/-- The place of `sample::Q::c`. -/
@[simp] abbrev at_sample_Q_c : Nat := 17

/-- How many bytes a `sample::O` has. -/
@[simp] abbrev size_of_sample_O : Nat := 4

/-- The place of `sample::O::v`. -/
@[simp] abbrev at_sample_O_v : Nat := 0

/-- How many bytes a `sample::Z` has. -/
@[simp] abbrev size_of_sample_Z : Nat := 4

/-- The place of `sample::Z::n`. -/
@[simp] abbrev at_sample_Z_n : Nat := 0

/-- How many bytes a `sample::S` has. -/
@[simp] abbrev size_of_sample_S : Nat := 8

/-- The place of `sample::S::a`. -/
@[simp] abbrev at_sample_S_a : Nat := 0

/-- The place of `sample::S::b`. -/
@[simp] abbrev at_sample_S_b : Nat := 4

/-- How many bytes a `sample::H` has. -/
@[simp] abbrev size_of_sample_H : Nat := 4

/-- The place of `sample::H::a`. -/
@[simp] abbrev at_sample_H_a : Nat := 0

/-- How many bytes a `sample::P1` has. -/
@[simp] abbrev size_of_sample_P1 : Nat := 8

/-- The place of `sample::P1::x`. -/
@[simp] abbrev at_sample_P1_x : Nat := 0

/-- How many bytes a `sample::P2` has. -/
@[simp] abbrev size_of_sample_P2 : Nat := 8

/-- The place of `sample::P2::y`. -/
@[simp] abbrev at_sample_P2_y : Nat := 0

/-- How many bytes a `sample::M` has. -/
@[simp] abbrev size_of_sample_M : Nat := 16

/-- The place of `sample::M::p`. -/
@[simp] abbrev at_sample_M_p : Nat := 8

/-- How many bytes a `sample::N` has. -/
@[simp] abbrev size_of_sample_N : Nat := 32

/-- The place of `sample::N::c`. -/
@[simp] abbrev at_sample_N_c : Nat := 16

/-- How many bytes a `sample::lambda_constant::` has. -/
@[simp] abbrev size_of_sample_lambda_constant : Nat := 4

/-- How many bytes a `sample::G` has. -/
@[simp] abbrev size_of_sample_G : Nat := 4

/-- The place of `sample::G::v`. -/
@[simp] abbrev at_sample_G_v : Nat := 0

/-- How many bytes a `sample::De` has. -/
@[simp] abbrev size_of_sample_De : Nat := 8

/-- How many bytes a `sample::Two` has. -/
@[simp] abbrev size_of_sample_Two : Nat := 16

/-- The place of `sample::Two::m`. -/
@[simp] abbrev at_sample_Two_m : Nat := 0

/-- How many bytes a `sample::Un` has. -/
@[simp] abbrev size_of_sample_Un : Nat := 4

/-- The place of `sample::Un::n`. -/
@[simp] abbrev at_sample_Un_n : Nat := 0

/-- The place of `sample::Un::b`. -/
@[simp] abbrev at_sample_Un_b : Nat := 0

/-- The variables of the program, and its texts. -/
def variables : Store := #[
  Node.Cpp.zeros 4,
  Node.Cpp.zeros 4,
  Node.Cpp.zeros 4,
  Node.Cpp.zeros 4,
  Node.Cpp.numbers 21 1 [57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 0],
  Node.Cpp.numbers 4 1 [97, 98, 120, 0],
  Node.Cpp.zeros 4,
  Node.Cpp.zeros 4,
  Node.Cpp.zeros 64,
  Node.Cpp.numbers 4 4 [5]
]

/-- `sample::F0`, forms/read-2.cc:20 -/
@[simp] abbrev sample.F0 : Int32 := (0 : Int32)

/-- `sample::F1`, forms/read-2.cc:20 -/
@[simp] abbrev sample.F1 : Int32 := (1 : Int32)

/-- `sample::F2`, forms/read-2.cc:20 -/
@[simp] abbrev sample.F2 : Int32 := (2 : Int32)

/-- The calls that a pointer or an object decides. -/
structure Through where
  virtual_f_1428 : Ptr → M Int32
  virtual_make_1151 : Ptr → M Ptr

/-- `sample::widest`, forms/read-2.cc:53 -/
def sample.widest : M Int32 := do
  let t1 : Int32 ← negate (2147483647 : Int32) -- :53
  let t2 : Int32 ← sub t1 (1 : Int32)
  let mut n : Int32 := t2
  let t3 : Int64 ← negate (cast Int64 n)
  let mut m : Int64 := t3
  return (cast Int32 (m == (2147483648 : Int64)))

/-- `sample::through`, forms/read-2.cc:51 -/
def sample.through : M Int32 := do
  let u : Ptr ← alloc size_of_sample_Un -- :51
  let t1 : UInt32 := (cast UInt32 (16909060 : Int32))
  store (u +ₚ at_sample_Un_n) t1
  let t2 : Ptr ← forward (u +ₚ at_sample_Un_b) (toInt (0 : Int32)) 1
  let t3 : UInt8 := (cast UInt8 (9 : Int32))
  store t2 t3
  let t4 : UInt32 ← load UInt32 (u +ₚ at_sample_Un_n)
  return (cast Int32 (t4 &&& (cast UInt32 (65535 : Int32))))

/-- `sample::Two::Two`, forms/read-2.cc:49 -/
def sample.Two.Two_49 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Ptr ← forward (unnamed' +ₚ at_sample_Two_m) (toInt (UInt64.ofNat 0)) 8
  let t2 : Ptr ← forward t1 (toInt (UInt64.ofNat 0)) 4
  let t3 : Int32 ← load Int32 t2
  store (this +ₚ at_sample_Two_m) t3
  let t4 : Ptr ← forward t1 (toInt (UInt64.ofNat 1)) 4
  let t5 : Int32 ← load Int32 t4
  store ((this +ₚ at_sample_Two_m) +ₚ 4) t5
  let t6 : Ptr ← forward (unnamed' +ₚ at_sample_Two_m) (toInt (UInt64.ofNat 1)) 8
  let t7 : Ptr ← forward t6 (toInt (UInt64.ofNat 0)) 4
  let t8 : Int32 ← load Int32 t7
  store ((this +ₚ at_sample_Two_m) +ₚ 8) t8
  let t9 : Ptr ← forward t6 (toInt (UInt64.ofNat 1)) 4
  let t10 : Int32 ← load Int32 t9
  store (((this +ₚ at_sample_Two_m) +ₚ 8) +ₚ 4) t10

/-- `sample::arrays`, forms/read-2.cc:49 -/
def sample.arrays : M Int32 := do
  let t' : Ptr ← alloc size_of_sample_Two -- :49
  store (t' +ₚ at_sample_Two_m) (1 : Int32)
  store ((t' +ₚ at_sample_Two_m) +ₚ 4) (2 : Int32)
  store ((t' +ₚ at_sample_Two_m) +ₚ 8) (3 : Int32)
  store (((t' +ₚ at_sample_Two_m) +ₚ 8) +ₚ 4) (4 : Int32)
  let u : Ptr ← alloc size_of_sample_Two
  sample.Two.Two_49 u t'
  let t1 : Ptr ← forward (u +ₚ at_sample_Two_m) (toInt (1 : Int32)) 8
  let t2 : Ptr ← forward t1 (toInt (0 : Int32)) 4
  let t3 : Int32 := (9 : Int32)
  store t2 t3
  let t4 : Ptr ← forward (t' +ₚ at_sample_Two_m) (toInt (1 : Int32)) 8
  let t5 : Ptr ← forward t4 (toInt (0 : Int32)) 4
  let t6 : Int32 ← load Int32 t5
  let t7 : Int32 ← mul t6 (10 : Int32)
  let t8 : Ptr ← forward (u +ₚ at_sample_Two_m) (toInt (1 : Int32)) 8
  let t9 : Ptr ← forward t8 (toInt (0 : Int32)) 4
  let t10 : Int32 ← load Int32 t9
  let t11 : Int32 ← add t7 t10
  return t11

/-- `sample::next`, forms/read-2.cc:34 -/
def sample.next : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 0 0) -- :34
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 0 0) t3
  return t3

/-- `sample::twice`, forms/read-2.cc:47 -/
def sample.twice : M Int32 := do
  let t1 : Int32 := (0 : Int32) -- :47
  store (Ptr.to 0 0) t1
  let t2 : Int32 ← sample.next
  if (isTrue t2) then
    let t3 : Int32 ← sample.next
  let mut r : Int32 := (5 : Int32)
  let t4 : Int32 ← mul r (10 : Int32)
  let t5 : Int32 ← load Int32 (Ptr.to 0 0)
  let t6 : Int32 ← add t4 t5
  return t6

/-- `sample::Ba::f`, forms/read-2.cc:45 -/
def sample.Ba.f (this : Ptr) : M Int32 := do
  return (1 : Int32) -- :45

/-- `sample::Ba::Ba`, forms/read-2.cc:45 -/
def sample.Ba.Ba_45 (this : Ptr) : M Unit := do
  store this (Ptr.code 1)

/-- `sample::De::De`, forms/read-2.cc:45 -/
def sample.De.De_45 (this : Ptr) : M Unit := do
  sample.Ba.Ba_45 this
  store this (Ptr.code 0)

/-- `sample::by_name`, forms/read-2.cc:45 -/
def sample.by_name (through : Through) : M Int32 := do
  let d : Ptr ← alloc size_of_sample_De -- :45
  sample.De.De_45 d
  let mut b : Ptr := d
  let t1 : Int32 ← through.virtual_f_1428 b
  let t2 : Int32 ← mul t1 (100 : Int32)
  let t3 : Int32 ← sample.Ba.f b
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::G::~G`, forms/read-2.cc:43 -/
def sample.G.end_G (this : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (Ptr.to 1 0) -- :43
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← load Int32 (this +ₚ at_sample_G_v)
  let t4 : Int32 ← add t2 t3
  let t5 : Int32 := t4
  store (Ptr.to 1 0) t5

/-- `sample::delete_many`, forms/read-2.cc:43 -/
def sample.delete_many : M Int32 := do
  let t1 : Int32 := (0 : Int32) -- :43
  store (Ptr.to 1 0) t1
  let t2 : Nat := (toInt (cast UInt64 (3 : Int32))).toNat
  let t3 : Ptr ← alloc (t2 * size_of_sample_G)
  store (t3 +ₚ at_sample_G_v) (1 : Int32)
  store ((t3 +ₚ 4) +ₚ at_sample_G_v) (2 : Int32)
  store ((t3 +ₚ 8) +ₚ at_sample_G_v) (3 : Int32)
  let mut g : Ptr := t3
  let t4 : Ptr := g
  if t4 != Ptr.null then
    let t6 : Nat ← countOf t4 4
    let mut t5' : Nat := 0
    for _ in Rounds.mk do
      if t5' ≥ t6 then
        break
      let t5 : Nat := t5'
      let t7 : Ptr ← forward t4 (t6 - 1 - t5 : Nat) 4
      sample.G.end_G t7
      t5' := t5' + 1
    free t4
  let mut none_ : Ptr := Ptr.null
  let t8 : Ptr := none_
  if t8 != Ptr.null then
    let t10 : Nat ← countOf t8 4
    let mut t9' : Nat := 0
    for _ in Rounds.mk do
      if t9' ≥ t10 then
        break
      let t9 : Nat := t9'
      let t11 : Ptr ← forward t8 (t10 - 1 - t9 : Nat) 4
      sample.G.end_G t11
      t9' := t9' + 1
    free t8
  let t12 : Int32 ← load Int32 (Ptr.to 1 0)
  return t12

/-- `sample::place_of_two`, forms/read-2.cc:41 -/
def sample.place_of_two (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let a : Ptr ← alloc 4 -- :41
  store a (1 : Int32)
  let b : Ptr ← alloc 4
  store b (2 : Int32)
  let t2 : Int32 := (9 : Int32)
  store (if (isTrue n') then a else b) t2
  let t3 : Int32 ← load Int32 a
  let t4 : Int32 ← mul t3 (10 : Int32)
  let t5 : Int32 ← load Int32 b
  let t6 : Int32 ← add t4 t5
  return t6

/-- `sample::less_or_same`, forms/read-2.cc:39 -/
def sample.less_or_same (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut z : Double := (if (n' == (0 : Int32)) then (Double.neg (Double.ofFraction (0 * 10 ^ 0) 1)) else (Double.ofFraction (0 * 10 ^ 0) 1)) -- :39
  let t2 : Int32 ← mul (cast Int32 (Double.eq z (Double.ofFraction (0 * 10 ^ 0) 1))) (10 : Int32)
  let t3 : Int32 ← add t2 (cast Int32 (Double.lt (Double.div (Double.ofWhole (1 : Int32)) z) (Double.ofWhole (0 : Int32))))
  return t3

/-- `sample::class_constant`, forms/read-2.cc:37 -/
def sample.class_constant : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 2 0) -- :37
  let t2 : Int32 ← load Int32 (Ptr.to 2 0)
  let t3 : Int32 ← sub t1 t2
  return t3

/-- `sample::lambda_constant::::operator()`, forms/read-2.cc:35 -/
def sample.lambda_constant.operatorCall (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 this -- :35
  let t2 : Int32 ← load Int32 this
  let t3 : Int32 ← add t1 t2
  return t3

/-- `sample::lambda_constant`, forms/read-2.cc:35 -/
def sample.lambda_constant : M Int32 := do
  let t1 : Int32 := (0 : Int32) -- :35
  store (Ptr.to 0 0) t1
  let t2 : Int32 ← sample.next
  let mut k' : Int32 := t2
  let f : Ptr ← alloc size_of_sample_lambda_constant
  store f k'
  let t3 : Int32 ← sample.lambda_constant.operatorCall f
  let t4 : Int32 ← mul t3 (10 : Int32)
  let t5 : Int32 ← load Int32 (Ptr.to 0 0)
  let t6 : Int32 ← add t4 t5
  return t6

/-- `sample::local_constant`, forms/read-2.cc:34 :34 -/
def sample.local_constant.loop_34 (k' : Int32) (s₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut s : Int32 := s₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :34
    if !(decide (i < (3 : Int32))) then
      break
    let t3 : Int32 ← add s k'
    let t4 : Int32 := t3
    s := t4
    let t5 : Int32 := i
    let t6 : Int32 ← add t5 (1 : Int32)
    let t7 : Int32 := t6
    i := t7
  return (s, i)

/-- `sample::local_constant`, forms/read-2.cc:34 -/
def sample.local_constant : M Int32 := do
  let t1 : Int32 := (0 : Int32) -- :34
  store (Ptr.to 0 0) t1
  let t2 : Int32 ← sample.next
  let mut k' : Int32 := t2
  let mut s : Int32 := (0 : Int32)
  let mut i : Int32 := (0 : Int32)
  let loop_34 : (Int32 × Int32) ← sample.local_constant.loop_34 k' s i -- :34
  s := loop_34.1
  i := loop_34.2
  let t8 : Int32 ← mul s (10 : Int32)
  let t9 : Int32 ← load Int32 (Ptr.to 0 0)
  let t10 : Int32 ← add t8 t9
  return t10

/-- `sample::P1::P1`, forms/read-2.cc:32 -/
def sample.P1.P1_32 (this : Ptr) : M Unit := do
  store (this +ₚ at_sample_P1_x) (cast Int64 (1 : Int32))

/-- `sample::P2::P2`, forms/read-2.cc:32 -/
def sample.P2.P2_32 (this : Ptr) : M Unit := do
  store (this +ₚ at_sample_P2_y) (cast Int64 (2 : Int32))

/-- `sample::C::C`, forms/read-2.cc:32 -/
def sample.C.C_32 (this : Ptr) : M Unit := do
  sample.P1.P1_32 this
  sample.P2.P2_32 (this +ₚ 8)

/-- `sample::M::M`, forms/read-2.cc:32 -/
def sample.M_.M__32 (this : Ptr) : M Unit := do
  store this (Ptr.code 3)
  sample.P2.P2_32 (this +ₚ at_sample_M_p)

/-- `sample::N::N`, forms/read-2.cc:32 -/
def sample.N.N_32 (this : Ptr) : M Unit := do
  sample.M_.M__32 this
  store this (Ptr.code 2)
  sample.C.C_32 (this +ₚ at_sample_N_c)

/-- `sample::other_class`, forms/read-2.cc:32 -/
def sample.other_class (through : Through) : M Int32 := do
  let n : Ptr ← alloc size_of_sample_N -- :32
  sample.N.N_32 n
  let mut m : Ptr := n
  let t1 : Ptr ← through.virtual_make_1151 m
  let t2 : Int64 ← load Int64 (t1 +ₚ at_sample_P2_y)
  return (cast Int32 t2)

/-- `sample::M::make`, forms/read-2.cc:32 -/
def sample.M_.make (this : Ptr) : M Ptr := do
  return (this +ₚ at_sample_M_p) -- :32

/-- `sample::begin_order`, forms/read-2.cc:30 -/
def sample.begin_order : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 3 0) -- :30
  return t1

/-- `sample::H::H`, forms/read-2.cc:27 -/
def sample.H.H_27 (this : Ptr) : M Unit := do
  store (this +ₚ at_sample_H_a) (100 : Int32)

/-- `sample::H::g`, forms/read-2.cc:27 -/
def sample.H.g (this : Ptr) : M Int32 := do
  let s : Ptr ← alloc size_of_sample_S -- :27
  store (s +ₚ at_sample_S_a) (3 : Int32)
  let t1 : Int32 ← load Int32 (s +ₚ at_sample_S_a)
  let t2 : Int32 ← add t1 (1 : Int32)
  store (s +ₚ at_sample_S_b) t2
  let t3 : Int32 ← load Int32 (s +ₚ at_sample_S_b)
  return t3

/-- `sample::own_this`, forms/read-2.cc:27 -/
def sample.own_this : M Int32 := do
  let h : Ptr ← alloc size_of_sample_H -- :27
  sample.H.H_27 h
  let t1 : Int32 ← sample.H.g h
  return t1

/-- `sample::too_many`, forms/read-2.cc:25 -/
def sample.too_many : M Int32 := do
  let t1 : Ptr ← Library.calloc (cast UInt64 (4294967296 : Int64)) (cast UInt64 (4294967297 : Int64)) -- :25
  return (cast Int32 (t1 == Ptr.null))

/-- `sample::too_large`, forms/read-2.cc:24 -/
def sample.too_large : M Int32 := do
  let t1 : Int64 ← Library.strtol (Ptr.to 4 0) Ptr.null (10 : Int32) -- :24
  return (cast Int32 (t1 == (9223372036854775807 : Int64)))

/-- `sample::found_early`, forms/read-2.cc:23 -/
def sample.found_early : M Int32 := do
  let s : Ptr ← alloc 3 -- :23
  store s (97 : Int8)
  store (s +ₚ 1) (98 : Int8)
  store (s +ₚ 2) (99 : Int8)
  let t1 : Ptr ← Library.memchr s (cast Int32 (98 : Int8)) (cast UInt64 (100 : Int32))
  let t2 : Int ← Node.Cpp.distance t1 s 1
  return (cast Int32 (ofInt t2 : Int64))

/-- `sample::no_end`, forms/read-2.cc:22 -/
def sample.no_end : M Int32 := do
  let s : Ptr ← alloc 3 -- :22
  store s (97 : Int8)
  store (s +ₚ 1) (98 : Int8)
  store (s +ₚ 2) (99 : Int8)
  let t1 : Int32 ← Library.strncmp s (Ptr.to 5 0) (cast UInt64 (10 : Int32))
  return (cast Int32 (decide (t1 < (0 : Int32))))

/-- `sample::operator|=`, forms/read-2.cc:20 -/
def sample.operatorOrIs (a : Ptr) (b : Int32) : M Ptr := do
  let mut b' : Int32 := b
  let t1 : Int32 ← load Int32 a -- :20
  let t2 : Int32 := (t1 ||| b')
  store a t2
  return a

/-- `sample::nonmember_order`, forms/read-2.cc:20 -/
def sample.nonmember_order : M Int32 := do
  let f : Ptr ← alloc 12 -- :20
  store f sample.F0
  store (f +ₚ 4) sample.F1
  store (f +ₚ 8) sample.F2
  let mut p : Ptr := f
  let t1 : Ptr ← forward p (toInt (1 : Int32)) 4
  let t2 : Int32 ← load Int32 t1
  let t3 : Ptr := p
  let t4 : Ptr ← forward t3 1 4
  let t5 : Ptr := t4
  p := t5
  let t6 : Ptr ← sample.operatorOrIs t3 t2
  let t7 : Ptr ← forward f (toInt (0 : Int32)) 4
  let t8 : Int32 ← load Int32 t7
  let t9 : Int32 ← mul t8 (10 : Int32)
  let t10 : Int ← Node.Cpp.distance p f 4
  let t11 : Int32 ← add t9 (cast Int32 (ofInt t10 : Int64))
  return t11

/-- `sample::Z::Z`, forms/read-2.cc:18 -/
def sample.Z.Z_18 (this : Ptr) (k' : Int32) : M Unit := do
  let mut k'2 : Int32 := k'
  store (this +ₚ at_sample_Z_n) k'2

/-- `sample::Z::~Z`, forms/read-2.cc:18 -/
def sample.Z.end_Z (this : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (Ptr.to 6 0) -- :18
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← add t2 (1 : Int32)
  let t4 : Int32 := t3
  store (Ptr.to 6 0) t4

/-- `sample::Z::operator bool`, forms/read-2.cc:18 -/
def sample.Z.operator_bool (this : Ptr) : M Bool := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Z_n) -- :18
  return (decide (t1 > (0 : Int32)))

/-- `sample::for_order`, forms/read-2.cc:18 :18 -/
def sample.for_order.loop_18 (k'₀ : Int32) : M Int32 := do
  let mut k' : Int32 := k'₀
  for _ in Rounds.mk do -- :18
    let z : Ptr ← alloc size_of_sample_Z
    sample.Z.Z_18 z k'
    let t2 : Bool ← sample.Z.operator_bool z
    if !t2 then
      sample.Z.end_Z z
      break
    let t3 : Int32 := k'
    let t4 : Int32 ← sub t3 (1 : Int32)
    let t5 : Int32 := t4
    k' := t5
    let t6 : Int32 ← load Int32 (Ptr.to 6 0)
    let t7 : Int32 ← mul t6 (10 : Int32)
    let t8 : Int32 ← add t7 (2 : Int32)
    let t9 : Int32 := t8
    store (Ptr.to 6 0) t9
    sample.Z.end_Z z
  return k'

/-- `sample::for_order`, forms/read-2.cc:18 -/
def sample.for_order : M Int32 := do
  let t1 : Int32 := (0 : Int32) -- :18
  store (Ptr.to 6 0) t1
  let mut k' : Int32 := (1 : Int32)
  let loop_18 : Int32 ← sample.for_order.loop_18 k' -- :18
  k' := loop_18
  let t10 : Int32 ← load Int32 (Ptr.to 6 0)
  return t10

/-- `sample::size_of_it`, forms/read-2.cc:16 -/
def sample.size_of_it : M Int32 := do
  return (cast Int32 (1 : UInt64)) -- :16

/-- `sample::size_of_reference`, forms/read-2.cc:16 -/
def sample.size_of_reference : M Int32 := do
  let t1 : Int32 ← sample.size_of_it -- :16
  return t1

/-- `sample::O::operator delete`, forms/read-2.cc:12 -/
def sample.O.operator_delete (unnamed' : Ptr) : M Unit := do
  let mut unnamed'2 : Ptr := unnamed'
  let t1 : Int32 ← load Int32 (Ptr.to 7 0) -- :12
  let t2 : Int32 ← add t1 (10 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 7 0) t3

/-- `sample::O::operator new`, forms/read-2.cc:12 -/
def sample.O.operator_new (unnamed' : UInt64) : M Ptr := do
  let mut unnamed'2 : UInt64 := unnamed'
  let t1 : Int32 ← load Int32 (Ptr.to 7 0) -- :12
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 7 0) t3
  return (Ptr.to 8 0)

/-- `sample::own_new`, forms/read-2.cc:12 -/
def sample.own_new : M Int32 := do
  let t1 : Int32 := (0 : Int32) -- :12
  store (Ptr.to 7 0) t1
  let t2 : Ptr ← sample.O.operator_new (UInt64.ofNat size_of_sample_O)
  let mut o : Ptr := t2
  let t3 : Int32 := (1 : Int32)
  store (o +ₚ at_sample_O_v) t3
  let t4 : Ptr ← forward (Ptr.to 8 0) (toInt (0 : Int32)) 1
  let t5 : Int8 ← load Int8 t4
  let mut r : Int32 := (cast Int32 t5)
  let t6 : Ptr := o
  if t6 != Ptr.null then
    sample.O.operator_delete t6
  let t7 : Int32 ← mul r (100 : Int32)
  let t8 : Int32 ← load Int32 (Ptr.to 7 0)
  let t9 : Int32 ← add t7 t8
  return t9

/-- `sample::align_place`, forms/read-2.cc:10 -/
def sample.align_place : M Int32 := do
  let q : Ptr ← alloc size_of_sample_Q -- :10
  let t1 : Int ← Node.Cpp.distance (q +ₚ at_sample_Q_b) q 1
  let t2 : Int64 ← mul (ofInt t1 : Int64) (cast Int64 (100 : Int32))
  let t3 : Int ← Node.Cpp.distance (q +ₚ at_sample_Q_c) q 1
  let t4 : Int64 ← add t2 (ofInt t3 : Int64)
  return (cast Int32 t4)

/-- `sample::hole`, forms/read-2.cc:8 -/
def sample.hole (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut k' : UInt32 := (cast UInt32 n') -- :8
  let h : Ptr ← alloc size_of_sample_Hole
  storeBits 0 3 (h +ₚ at_sample_Hole_a) (k' &&& (cast UInt32 (7 : Int32)))
  storeBits 0 8 (h +ₚ at_sample_Hole_b) (cast UInt32 (2 : Int32))
  storeBits 0 8 (h +ₚ at_sample_Hole_c) (cast UInt32 (3 : Int32))
  let t1 : UInt32 ← loadBits UInt32 0 3 (h +ₚ at_sample_Hole_a)
  let t2 : Int32 ← mul (cast Int32 t1) (100 : Int32)
  let t3 : UInt32 ← loadBits UInt32 0 8 (h +ₚ at_sample_Hole_b)
  let t4 : Int32 ← mul (cast Int32 t3) (10 : Int32)
  let t5 : Int32 ← add t2 t4
  let t6 : UInt32 ← loadBits UInt32 0 8 (h +ₚ at_sample_Hole_c)
  let t7 : Int32 ← add t5 (cast Int32 t6)
  return t7

/-- `sample::bool_bits`, forms/read-2.cc:6 -/
def sample.bool_bits : M Int32 := do
  let f : Ptr ← alloc size_of_sample_F -- :6
  let t1 : Bool := (inBits 1 false)
  storeBits 0 1 (f +ₚ at_sample_F_a) t1
  let t2 : Bool := (inBits 1 true)
  storeBits 1 1 (f +ₚ at_sample_F_b) t2
  let t3 : Bool ← loadBits Bool 0 1 (f +ₚ at_sample_F_a)
  let t4 : Int32 ← mul (cast Int32 t3) (10 : Int32)
  let t5 : Bool ← loadBits Bool 1 1 (f +ₚ at_sample_F_b)
  let t6 : Int32 ← add t4 (cast Int32 t5)
  return t6

/-- `sample::N::make`, forms/read-2.cc:32 -/
def sample.N.make (this : Ptr) : M Ptr := do
  return (this +ₚ at_sample_N_c) -- :32

/-- `sample::De::f`, forms/read-2.cc:45 -/
def sample.De.f (this : Ptr) : M Int32 := do
  let t1 : Int32 ← sample.Ba.f this -- :45
  let t2 : Int32 ← add t1 (10 : Int32)
  return t2

/-- `k`, made here -/
def begin_k : M Unit := do
  let t1 : Int32 ← sample.next
  let t2 : Int32 ← add t1 (40 : Int32)
  store (Ptr.to 2 0) t2

/-- `early`, made here -/
def begin_early : M Unit := do
  let t1 : Int32 ← load Int32 (Ptr.to 9 0)
  let t2 : Int32 ← add t1 (1 : Int32)
  store (Ptr.to 3 0) t2

/-- `a virtual call`, made here -/
def called.virtual_f_1428 (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 0 then
    return (← sample.De.f object)
  if t0 == Ptr.code 1 then
    return (← sample.Ba.f object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call`, made here -/
def called.virtual_make_1151 (object : Ptr) : M Ptr := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 2 then
    let given : Ptr ← sample.N.make object
    return (if given == Ptr.null then Ptr.null else (given +ₚ 8))
  if t0 == Ptr.code 3 then
    return (← sample.M_.make object)
  undefined "a virtual function of an object that has none"

/-- One that is too deep never ends. -/
def never : Through where
  virtual_f_1428 _ := stop .forever
  virtual_make_1151 _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (through : Thunk Through) : Through where
  virtual_f_1428 a0 := called.virtual_f_1428 a0
  virtual_make_1151 a0 := called.virtual_make_1151 a0

/-- The calls with so many of them one in the other. -/
def deep : Nat → Thunk Through
  | 0 => Thunk.pure never
  | n + 1 => Thunk.mk fun _ => decided (deep n)

def through : Through := (deep 1099511627776).get

/-- What is done before `main`. -/
def begin : M Unit := do
  begin_early
  begin_k
  pure ()

/-- The calls, each with what the compiled program gives. -/
def calls : List (String × M String × String) := [
  ("bool_bits", do return shown (← sample.bool_bits), "0 1"),
  ("hole 13", do return shown (← sample.hole (13 : Int32)), "0 523"),
  ("align_place", do return shown (← sample.align_place), "0 1617"),
  ("own_new", do return shown (← sample.own_new), "0 111"),
  ("size_of_reference", do return shown (← sample.size_of_reference), "0 1"),
  ("for_order", do return shown (← sample.for_order), "0 211"),
  ("nonmember_order", do return shown (← sample.nonmember_order), "0 11"),
  ("no_end", do return shown (← sample.no_end), "0 1"),
  ("found_early", do return shown (← sample.found_early), "0 1"),
  ("too_large", do return shown (← sample.too_large), "0 1"),
  ("too_many", do return shown (← sample.too_many), "0 1"),
  ("own_this", do return shown (← sample.own_this), "0 4"),
  ("begin_order", do return shown (← sample.begin_order), "0 6"),
  ("other_class", do return shown (← sample.other_class through), "0 2"),
  ("local_constant", do return shown (← sample.local_constant), "0 31"),
  ("lambda_constant", do return shown (← sample.lambda_constant), "0 21"),
  ("class_constant", do return shown (← sample.class_constant), "0 0"),
  ("less_or_same 0", do return shown (← sample.less_or_same (0 : Int32)), "0 11"),
  ("less_or_same 1", do return shown (← sample.less_or_same (1 : Int32)), "0 10"),
  ("place_of_two 0", do return shown (← sample.place_of_two (0 : Int32)), "0 19"),
  ("place_of_two 1", do return shown (← sample.place_of_two (1 : Int32)), "0 92"),
  ("delete_many", do return shown (← sample.delete_many), "0 321"),
  ("by_name", do return shown (← sample.by_name through), "0 1101"),
  ("twice", do return shown (← sample.twice), "0 52"),
  ("arrays", do return shown (← sample.arrays), "0 39"),
  ("through", do return shown (← sample.through), "0 777"),
  ("widest", do return shown (← sample.widest), "0 1")]

/-- spec 021 FR25: each call gives what the program gives that clang makes of the file. -/
def are_as_compiled : Bool := calls.all fun (_, call, wanted) => given variables begin call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.Read2Test
