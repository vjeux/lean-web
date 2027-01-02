import Node.Cpp.Std.All

/-! `crates/node-source/tests/joined/circles`, two files as one program, as `cargo run -p node-source -- forms` makes it: change these files or the calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.JoinedCirclesTest

open Node.Cpp

local instance : Surroundings := alone

/-- The place of `sample::local::L::k`. -/
@[simp] abbrev at_local__L_k : Nat := 8

/-- The place of `sample::Base1::a`. -/
@[simp] abbrev at_sample_Base1_a : Nat := 8

/-- The place of `sample::Base2::b`. -/
@[simp] abbrev at_sample_Base2_b : Nat := 8

/-- The place of `sample::Big::a`. -/
@[simp] abbrev at_sample_Big_a : Nat := 0

/-- The place of `sample::Calc::k`. -/
@[simp] abbrev at_sample_Calc_k : Nat := 8

/-- The place of `sample::Derived::c`. -/
@[simp] abbrev at_sample_Derived_c : Nat := 28

/-- The place of `sample::Entry::name`. -/
@[simp] abbrev at_sample_Entry_name : Nat := 0

/-- The place of `sample::Holder::t` of <int>. -/
@[simp] abbrev at_sample_Holder_int_t : Nat := 8

/-- The place of `sample::Holder::t` of <long>. -/
@[simp] abbrev at_sample_Holder_long_t : Nat := 8

/-- The place of `sample::Node::next`. -/
@[simp] abbrev at_sample_Node_next : Nat := 8

/-- The place of `sample::Node::v`. -/
@[simp] abbrev at_sample_Node_v : Nat := 16

/-- How many bytes a `sample::Base1` has. -/
@[simp] abbrev size_of_sample_Base1 : Nat := 16

/-- How many bytes a `sample::Base2` has. -/
@[simp] abbrev size_of_sample_Base2 : Nat := 16

/-- How many bytes a `sample::Big` has. -/
@[simp] abbrev size_of_sample_Big : Nat := 20

/-- How many bytes a `sample::Calc` has. -/
@[simp] abbrev size_of_sample_Calc : Nat := 16

/-- How many bytes a `sample::Calc2` has. -/
@[simp] abbrev size_of_sample_Calc2 : Nat := 16

/-- How many bytes a `sample::Counted` has. -/
@[simp] abbrev size_of_sample_Counted : Nat := 1

/-- How many bytes a `sample::Derived` has. -/
@[simp] abbrev size_of_sample_Derived : Nat := 32

/-- How many bytes a `sample::Doubled<long>` has. -/
@[simp] abbrev size_of_sample_Doubled_long : Nat := 16

/-- How many bytes a `sample::Entry` has. -/
@[simp] abbrev size_of_sample_Entry : Nat := 24

/-- How many bytes a `sample::Holder<int>` has. -/
@[simp] abbrev size_of_sample_Holder_int : Nat := 16

/-- How many bytes a `sample::Holder<long>` has. -/
@[simp] abbrev size_of_sample_Holder_long : Nat := 16

/-- How many bytes a `sample::Loud` has. -/
@[simp] abbrev size_of_sample_Loud : Nat := 24

/-- How many bytes a `sample::Node` has. -/
@[simp] abbrev size_of_sample_Node : Nat := 24

/-- How many bytes a `sample::helper::` has. -/
@[simp] abbrev size_of_sample_helper : Nat := 1

/-- How many bytes a `sample::local::L` has. -/
@[simp] abbrev size_of_sample_local__L : Nat := 16

/-- The place of `sample::local::L::m`. -/
@[simp] abbrev at_local__L_m : Nat := 12

/-- The place of `sample::Entry::f`. -/
@[simp] abbrev at_sample_Entry_f : Nat := 8

/-- The place of `sample::Entry::plain`. -/
@[simp] abbrev at_sample_Entry_plain : Nat := 16

/-- `sample::Color::Blue`, joined/circles/shared.h:42 -/
@[simp] abbrev sample.Color.Blue : UInt8 := (200 : UInt8)

/-- `sample::Color::Red`, joined/circles/shared.h:42 -/
@[simp] abbrev sample.Color.Red : UInt8 := (1 : UInt8)

/-- How many bytes a `sample::Doubled<int>` has. -/
@[simp] abbrev size_of_sample_Doubled_int : Nat := 16

/-- What is called here and stands elsewhere, of `given`. -/
structure OutsideGiven where
  /-- `a function that others gave` -/
  byPointer_Int32_Int32 : Ptr → Int32 → M Int32
  /-- `a function that others gave` -/
  byPointer_Int32_Int32_Int32 : Ptr → Int32 → Int32 → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Int32_Int32 : Ptr → Ptr → Int32 → M Int32

/-- What is called here and stands elsewhere, by whose it is. -/
structure Outside where
  given : OutsideGiven

/-- The calls that a pointer or an object decides. -/
structure Through where
  byPointer_Int32_Int32 : Ptr → Int32 → M Int32
  byPointer_Int32_Int32_Int32 : Ptr → Int32 → Int32 → M Int32
  byPointer_Ptr_Int32_Int32 : Ptr → Ptr → Int32 → M Int32
  virtual_ZN6sample4Calc4lateEi : Ptr → Int32 → M Int32
  virtual_ZN6sample4NodeD1Ev : Ptr → M Unit
  virtual_ZN6sample5Base14selfEv : Ptr → M Ptr
  virtual_ZN6sample5Base15whichEv : Ptr → M Int32
  virtual_ZN6sample5Base24kindEv : Ptr → M Int32
  virtual_ZN6sample5Base25otherEv : Ptr → M Ptr
  virtual_ZN6sample6HolderIiED1Ev : Ptr → M Unit
  virtual_ZN6sample7Derived5otherEv : Ptr → M Ptr
  virtual_ZNK6sample4Node3sumEi : Ptr → Int32 → M Int32
  virtual_ZNK6sample6HolderIiE3getEv : Ptr → M Int32
  virtual_ZNK6sample6HolderIlE3getEv : Ptr → M Int64
  virtual_ZNK6sample7DoubledIlE3getEv : Ptr → M Int64
  virtual_ZZN6sampleL5localEiEN1L1gEv_one_cc : Ptr → M Int32
  virtual_ZZN6sampleL5localEiEN1L1gEv_two_cc : Ptr → M Int32

/-- `entries`, joined/circles/one.cc:9 -/
def data_3 : Object := Node.Cpp.made (3 * size_of_sample_Entry) [(0, Node.Cpp.bytesOf (Ptr.to 10 0)), (8, Node.Cpp.bytesOf (Ptr.code 3)), (16, Node.Cpp.bytesOf (Ptr.code 4)), (24, Node.Cpp.bytesOf (Ptr.to 11 0)), (48, Node.Cpp.bytesOf (Ptr.to 12 0)), (56, Node.Cpp.bytesOf (Ptr.code 2)), (64, Node.Cpp.bytesOf (Ptr.code 5))]

/-- The places from 0 on. -/
def cells_0 : List Object := [
  Node.Cpp.zeros 4,
  Node.Cpp.zeros 4,
  Node.Cpp.numbers 1 1 [1],
  data_3,
  Node.Cpp.zeros 4,
  Node.Cpp.numbers 4 4 [3],
  Node.Cpp.zeros 4,
  Node.Cpp.zeros 4,
  Node.Cpp.text 1 "a",
  Node.Cpp.zeros 4,
  Node.Cpp.text 1 "add",
  Node.Cpp.text 1 "none",
  Node.Cpp.text 1 "count",
  Node.Cpp.numbers 4 4 [40],
  Node.Cpp.numbers 4 4 [6],
  Node.Cpp.zeros 4]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0]).toArray

/-- `sample::helper::::operator()`, joined/circles/two.cc:9 -/
def sample.helper.operatorCall_2 (this : Ptr) (k' : Int32) : M Int32 := do
  let mut k'2 : Int32 := k'
  let t1 : Int32 ← mul k'2 (2 : Int32) -- :9
  return t1

/-- `sample::through_table`, joined/circles/two.cc:8 -/
def sample.through_table (through : Through) (i : Int32) (n : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let mut n' : Int32 := n
  let t1 : Ptr ← (pure (Ptr.to 3 0)) -- :8
  let t2 : Ptr ← forward t1 (toInt i') 24
  let e : Ptr := t2
  let t3 : Ptr ← load Ptr (e +ₚ at_sample_Entry_f)
  let mut t4 : Int32 := (default : Int32)
  if (t3 != Ptr.null) then
    let t5 : Ptr ← load Ptr (e +ₚ at_sample_Entry_f)
    let t6 : Int32 ← through.byPointer_Int32_Int32_Int32 t5 n' (2 : Int32)
    let t7 : Int32 ← mul t6 (10 : Int32)
    let t8 : Ptr ← load Ptr (e +ₚ at_sample_Entry_plain)
    let t9 : Int32 ← through.byPointer_Int32_Int32 t8 n'
    let t10 : Int32 ← add t7 t9
    t4 := t10
  else
    let t11 : Int32 ← negate (1 : Int32)
    t4 := t11
  let t12 : Int32 := t4
  return t12

/-- `sample::Calc2::late`, joined/circles/two.cc:21 -/
def sample.Calc2.late (this : Ptr) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← mul n' (100 : Int32) -- :21
  let t2 : Int32 ← load Int32 (this +ₚ at_sample_Calc_k)
  let t3 : Int32 ← add t1 t2
  return t3

/-- `sample::Derived::which`, joined/circles/two.cc:17 -/
def sample.Derived.which (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Derived_c) -- :17
  let t2 : Int32 ← add (10 : Int32) t1
  return t2

/-- `sample::Derived::other`, joined/circles/two.cc:16 -/
def sample.Derived.other (this : Ptr) : M Ptr := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Derived_c) -- :16
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (this +ₚ at_sample_Derived_c) t3
  return this

/-- `sample::local::L::g`, joined/circles/two.cc:11 -/
def local_.L.g_2 (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 (this +ₚ at_local__L_k) -- :11
  let t2 : Int32 ← load Int32 (this +ₚ at_local__L_m)
  let t3 : Int32 ← add t1 t2
  return t3

/-- `sample::Loud::sum`, joined/circles/two.cc:6 -/
def sample.Loud.sum (through : Through) (this : Ptr) (depth : Int32) : M Int32 := do
  let mut depth' : Int32 := depth
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Node_v) -- :6
  let t2 : Int32 ← mul t1 (100 : Int32)
  let t3 : Int32 ← mul t2 depth'
  let t4 : Ptr ← load Ptr (this +ₚ at_sample_Node_next)
  let mut t5 : Int32 := (default : Int32)
  if (t4 != Ptr.null) then
    let t6 : Ptr ← load Ptr (this +ₚ at_sample_Node_next)
    let t7 : Int32 ← add depth' (1 : Int32)
    let t8 : Int32 ← through.virtual_ZNK6sample4Node3sumEi t6 t7
    t5 := t8
  else
    t5 := (0 : Int32)
  let t9 : Int32 := t5
  let t10 : Int32 ← add t3 t9
  return t10

/-- `shared_flag`, joined/circles/one.cc:48 -/
def shared_flag : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 0 0) -- :48
  return t1

/-- `names_in_table`, joined/circles/one.cc:47 :47 -/
def names_in_table.loop_47 (r₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut r : Int32 := r₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :47
    if !(decide (i < (3 : Int32))) then
      break
    let t1 : Int32 ← mul r (100 : Int32)
    let t2 : Ptr ← forward (Ptr.to 3 0) (toInt i) 24
    let t3 : Ptr ← load Ptr (t2 +ₚ at_sample_Entry_name)
    let t4 : Ptr ← forward t3 (toInt (0 : Int32)) 1
    let t5 : Int8 ← load Int8 t4
    let t6 : Int32 ← add t1 (cast Int32 t5)
    let t7 : Int32 := t6
    r := t7
    let t8 : Int32 := i
    let t9 : Int32 ← add t8 (1 : Int32)
    let t10 : Int32 := t9
    i := t10
  return (r, i)

/-- `names_in_table`, joined/circles/one.cc:47 -/
def names_in_table : M Int32 := do
  let mut r : Int32 := (0 : Int32) -- :47
  let mut i : Int32 := (0 : Int32)
  let loop_47 : (Int32 × Int32) ← names_in_table.loop_47 r i -- :47
  r := loop_47.1
  i := loop_47.2
  return r

/-- `sample::counted_by_value_there`, joined/circles/one.cc:24 -/
def sample.counted_by_value_there (c : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 7 0) -- :24
  return t1

/-- `unset_and_constant`, joined/circles/one.cc:45 -/
def unset_and_constant : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 6 0) -- :45
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Ptr ← (pure (Ptr.to 14 0))
  let t4 : Int32 ← load Int32 t3
  let t5 : Int32 ← add t2 t4
  return t5

/-- `sample::several`, joined/circles/one.cc:21 -/
def sample.several (a : Ptr) : M Int32 := do
  let mut a' : Ptr := a
  let t1 : Ptr ← forward a' (toInt (0 : Int32)) 1 -- :21
  let t2 : Int8 ← load Int8 t1
  return (cast Int32 t2)

/-- `sample::several`, joined/circles/one.cc:20 -/
def sample.several_2 (a : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let t1 : Int32 ← add a' (1 : Int32) -- :20
  return t1

/-- `begun_once`, joined/circles/one.cc:35 -/
def begun_once : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 4 0) -- :35
  return t1

/-- `sample::plain_c`, joined/circles/one.cc:19 -/
def sample.plain_c (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Ptr ← (pure (Ptr.to 13 0)) -- :19
  let t2 : Int32 ← load Int32 t1
  let t3 : Int32 ← add n' t2
  return t3

/-- `names_of_c`, joined/circles/one.cc:34 -/
def names_of_c (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.plain_c n' -- :34
  return t1

/-- `sample::local::L::L`, joined/circles/one.cc:14 -/
def local_.L.L_14 (this : Ptr) : M Unit := do
  store this (Ptr.code 7)

/-- `sample::local`, joined/circles/one.cc:14 -/
def sample.local_ (through : Through) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let l : Ptr ← alloc size_of_sample_local__L -- :14
  local_.L.L_14 l
  let t1 : Int32 := n'
  store (l +ₚ at_local__L_k) t1
  let t2 : Int32 ← through.virtual_ZZN6sampleL5localEiEN1L1gEv_one_cc l
  return t2

/-- `sample::helper::::operator()`, joined/circles/one.cc:13 -/
def sample.helper.operatorCall (this : Ptr) (k' : Int32) : M Int32 := do
  let mut k'2 : Int32 := k'
  let t1 : Int32 ← add k'2 (1 : Int32) -- :13
  return t1

/-- `tables`, joined/circles/one.cc:30 -/
def tables (through : Through) (i : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let t1 : Int32 ← sample.through_table through i' (6 : Int32) -- :30
  return t1

/-- `sample::down`, joined/circles/one.cc:10 -/
def sample.down (through : Through) (f : Ptr) (n : Int32) : M Int32 := do
  let mut f' : Ptr := f
  let mut n' : Int32 := n
  let t1 : Int32 ← through.byPointer_Int32_Int32_Int32 f' n' (1 : Int32) -- :10
  return t1

/-- `circle_of_pointers`, joined/circles/one.cc:29 -/
def circle_of_pointers (through : Through) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.down through (Ptr.code 2) n' -- :29
  return t1

mutual
/-- `sample::even`, joined/circles/one.cc:4 -/
def sample.even (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut t1 : Int32 := (default : Int32) -- :4
  if (n' == (0 : Int32)) then
    t1 := (1 : Int32)
  else
    let t2 : Int32 ← sub n' (1 : Int32)
    let t3 : Int32 ← sample.odd t2
    t1 := t3
  let t4 : Int32 := t1
  return t4
partial_fixpoint

/-- `sample::odd`, joined/circles/two.cc:5 -/
def sample.odd (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut t1 : Int32 := (default : Int32) -- :5
  if (n' == (0 : Int32)) then
    t1 := (0 : Int32)
  else
    let t2 : Int32 ← sub n' (1 : Int32)
    let t3 : Int32 ← sample.even t2
    t1 := t3
  let t4 : Int32 := t1
  return t4
partial_fixpoint

end

/-- `circle`, joined/circles/one.cc:27 -/
def circle (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.even n' -- :27
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← sample.odd n'
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::Calc::times`, joined/circles/one.cc:17 -/
def sample.Calc.times (this : Ptr) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Calc_k) -- :17
  let t2 : Int32 ← mul n' t1
  return t2

/-- `sample::Derived::kind`, joined/circles/one.cc:16 -/
def sample.Derived.kind (this : Ptr) : M Int32 := do
  return (22 : Int32) -- :16

/-- `sample::Derived::self`, joined/circles/one.cc:15 -/
def sample.Derived.self (this : Ptr) : M Ptr := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Derived_c) -- :15
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (this +ₚ at_sample_Derived_c) t3
  return this

/-- `sample::local::L::g`, joined/circles/one.cc:14 -/
def local_.L.g (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 (this +ₚ at_local__L_k) -- :14
  let t2 : Int32 ← add t1 (100 : Int32)
  return t2

/-- `sample::begun`, joined/circles/one.cc:12 -/
def sample.begun (by_ : Int32) : M Int32 := do
  let mut by_' : Int32 := by_
  let t1 : Int32 ← load Int32 (Ptr.to 4 0) -- :12
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← add t2 by_'
  let t4 : Int32 := t3
  store (Ptr.to 4 0) t4
  let t5 : Int32 ← load Int32 (Ptr.to 4 0)
  return t5

/-- `sample::same`, joined/circles/one.cc:8 -/
def sample.same (a : Int32) : M Int32 := do
  let mut a' : Int32 := a
  return a' -- :8

/-- `sample::add`, joined/circles/one.cc:7 -/
def sample.add_ (a : Int32) (b : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut b' : Int32 := b
  let t1 : Int32 ← add a' b' -- :7
  return t1

/-- `sample::Node::~Node`, joined/circles/one.cc:6 -/
def sample.Node.end_Node (through : Through) (this : Ptr) : M Unit := do
  store this (Ptr.code 8)
  let t1 : Ptr ← load Ptr (this +ₚ at_sample_Node_next) -- :6
  let t2 : Ptr := t1
  if t2 != Ptr.null then
    let t3 : Ptr ← beginning t2
    through.virtual_ZN6sample4NodeD1Ev t2
    free t3

/-- `sample::Node::sum`, joined/circles/one.cc:5 -/
def sample.Node.sum (through : Through) (this : Ptr) (depth : Int32) : M Int32 := do
  let mut depth' : Int32 := depth
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Node_v) -- :5
  let t2 : Ptr ← load Ptr (this +ₚ at_sample_Node_next)
  let mut t3 : Int32 := (default : Int32)
  if (t2 != Ptr.null) then
    let t4 : Ptr ← load Ptr (this +ₚ at_sample_Node_next)
    let t5 : Int32 ← add depth' (1 : Int32)
    let t6 : Int32 ← through.virtual_ZNK6sample4Node3sumEi t4 t5
    t3 := t6
  else
    t3 := (0 : Int32)
  let t7 : Int32 := t3
  let t8 : Int32 ← add t1 t7
  return t8

/-- `sample::Counted::Counted`, joined/circles/shared.h:53 -/
def sample.Counted.Counted_53 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (Ptr.to 7 0) -- :53
  let t2 : Int32 ← add t1 (10 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 7 0) t3

/-- `sample::Counted::~Counted`, joined/circles/shared.h:53 -/
def sample.Counted.end_Counted (this : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (Ptr.to 7 0) -- :53
  let t2 : Int32 ← sub t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 7 0) t3

/-- `sample::Counted::Counted`, joined/circles/shared.h:53 -/
def sample.Counted.Counted_53_2 (this : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (Ptr.to 7 0) -- :53
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 7 0) t3

/-- `sample::Big::Big`, joined/circles/shared.h:44 -/
def sample.Big.Big_44 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Ptr ← forward (unnamed' +ₚ at_sample_Big_a) (toInt (UInt64.ofNat 0)) 4
  let t2 : Int32 ← load Int32 t1
  store (this +ₚ at_sample_Big_a) t2
  let t3 : Ptr ← forward (unnamed' +ₚ at_sample_Big_a) (toInt (UInt64.ofNat 1)) 4
  let t4 : Int32 ← load Int32 t3
  store ((this +ₚ at_sample_Big_a) +ₚ 4) t4
  let t5 : Ptr ← forward (unnamed' +ₚ at_sample_Big_a) (toInt (UInt64.ofNat 2)) 4
  let t6 : Int32 ← load Int32 t5
  store ((this +ₚ at_sample_Big_a) +ₚ 8) t6
  let t7 : Ptr ← forward (unnamed' +ₚ at_sample_Big_a) (toInt (UInt64.ofNat 3)) 4
  let t8 : Int32 ← load Int32 t7
  store ((this +ₚ at_sample_Big_a) +ₚ 12) t8
  let t9 : Ptr ← forward (unnamed' +ₚ at_sample_Big_a) (toInt (UInt64.ofNat 4)) 4
  let t10 : Int32 ← load Int32 t9
  store ((this +ₚ at_sample_Big_a) +ₚ 16) t10

/-- `sample::Big::Big`, joined/circles/shared.h:44 :44 -/
def sample.Big.Big_44_2.loop_44 (this : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :44
    if !(decide (i < (5 : Int32))) then
      break
    let t1 : Ptr ← forward (this +ₚ at_sample_Big_a) (toInt i) 4
    let t2 : Int32 := i
    store t1 t2
    let t3 : Int32 := i
    let t4 : Int32 ← add t3 (1 : Int32)
    let t5 : Int32 := t4
    i := t5
  return i

/-- `sample::Big::Big`, joined/circles/shared.h:44 -/
def sample.Big.Big_44_2 (this : Ptr) : M Unit := do
  let mut i : Int32 := (0 : Int32) -- :44
  let loop_44 : Int32 ← sample.Big.Big_44_2.loop_44 this i -- :44
  i := loop_44

/-- `sample::Calc::Calc`, joined/circles/shared.h:37 -/
def sample.Calc.Calc_37 (this : Ptr) : M Unit := do
  store this (Ptr.code 10)

/-- `sample::Calc2::Calc2`, joined/circles/shared.h:39 -/
def sample.Calc2.Calc2_39 (this : Ptr) : M Unit := do
  sample.Calc.Calc_37 this
  store this (Ptr.code 9)

/-- `sample::Base1::Base1`, joined/circles/shared.h:31 -/
def sample.Base1.Base1_31 (this : Ptr) : M Unit := do
  store this (Ptr.code 14)
  store (this +ₚ at_sample_Base1_a) (1 : Int32)

/-- `sample::Base2::Base2`, joined/circles/shared.h:32 -/
def sample.Base2.Base2_32 (this : Ptr) : M Unit := do
  store this (Ptr.code 13)
  store (this +ₚ at_sample_Base2_b) (2 : Int32)

/-- `sample::Derived::Derived`, joined/circles/shared.h:33 -/
def sample.Derived.Derived_33 (this : Ptr) : M Unit := do
  sample.Base1.Base1_31 this
  sample.Base2.Base2_32 (this +ₚ 16)
  store this (Ptr.code 11)
  store (this +ₚ 16) (Ptr.code 12)
  store (this +ₚ at_sample_Derived_c) (3 : Int32)

/-- `sample::Base1::~Base1`, joined/circles/shared.h:31 -/
def sample.Base1.end_Base1 (this : Ptr) : M Unit := do
  store this (Ptr.code 14)

/-- `sample::Base2::~Base2`, joined/circles/shared.h:32 -/
def sample.Base2.end_Base2 (this : Ptr) : M Unit := do
  store this (Ptr.code 13)

/-- `sample::Derived::~Derived`, joined/circles/shared.h:33 -/
def sample.Derived.end_Derived (this : Ptr) : M Unit := do
  store this (Ptr.code 11)
  store (this +ₚ 16) (Ptr.code 12)
  sample.Base2.end_Base2 (this +ₚ 16) -- :33
  sample.Base1.end_Base1 this

/-- `sample::Traits::width`, joined/circles/shared.h:27 -/
def sample.Traits.width : M Int32 := do
  return (cast Int32 (4 : UInt64))

/-- `sample::Traits::width`, joined/circles/shared.h:27 -/
def sample.Traits.width_2 : M Int32 := do
  return (cast Int32 (1 : UInt64))

/-- `sample::Holder::Holder`, joined/circles/shared.h:17 -/
def sample.Holder_long.Holder_17 (this : Ptr) : M Unit := do
  store this (Ptr.code 16)

/-- `sample::Doubled::Doubled`, joined/circles/shared.h:18 -/
def sample.Doubled_long.Doubled_18 (this : Ptr) : M Unit := do
  sample.Holder_long.Holder_17 this
  store this (Ptr.code 15)

/-- `sample::Holder::~Holder`, joined/circles/shared.h:17 -/
def sample.Holder_long.end_Holder (this : Ptr) : M Unit := do
  store this (Ptr.code 16)

/-- `sample::Doubled::~Doubled`, joined/circles/shared.h:18 -/
def sample.Doubled_long.end_Doubled (this : Ptr) : M Unit := do
  store this (Ptr.code 15)
  sample.Holder_long.end_Holder this -- :18

/-- `sample::Holder::Holder`, joined/circles/shared.h:17 -/
def sample.Holder_int.Holder_17 (this : Ptr) : M Unit := do
  store this (Ptr.code 17)

/-- `sample::Doubled::Doubled`, joined/circles/shared.h:18 -/
def sample.Doubled_int.Doubled_18 (this : Ptr) : M Unit := do
  sample.Holder_int.Holder_17 this
  store this (Ptr.code 20)

/-- `sample::apply`, joined/circles/shared.h:14 -/
def sample.apply_2 (f : Ptr) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← load Int32 (Ptr.to 15 0) -- :14
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 15 0) t3
  let t4 : Int32 ← sample.helper.operatorCall_2 f n'
  let t5 : Int32 ← mul t4 (10 : Int32)
  let t6 : Int32 ← load Int32 (Ptr.to 15 0)
  let t7 : Int32 ← add t5 t6
  return t7

/-- `sample::Node::Node`, joined/circles/shared.h:5 -/
def sample.Node.Node_5 (this : Ptr) (v : Int32) (n : Ptr) : M Unit := do
  let mut v' : Int32 := v
  let mut n' : Ptr := n
  store this (Ptr.code 8)
  store (this +ₚ at_sample_Node_next) n'
  store (this +ₚ at_sample_Node_v) v'

/-- `sample::Loud::Node`, joined/circles/shared.h:6 -/
def sample.Loud.Node (this : Ptr) (unnamed' : Int32) (unnamed'3 : Ptr) : M Unit := do
  let mut unnamed'2 : Int32 := unnamed'
  let mut unnamed'4 : Ptr := unnamed'3
  sample.Node.Node_5 this unnamed' unnamed'3
  store this (Ptr.code 18)

/-- `sample::Calc::late`, joined/circles/shared.h:37 -/
def sample.Calc.late (this : Ptr) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Calc_k) -- :37
  let t2 : Int32 ← sub n' t1
  return t2

/-- `sample::Calc::plus`, joined/circles/shared.h:37 -/
def sample.Calc.plus (this : Ptr) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Calc_k) -- :37
  let t2 : Int32 ← add n' t1
  return t2

/-- `sample::Base2::kind`, joined/circles/shared.h:32 -/
def sample.Base2.kind (this : Ptr) : M Int32 := do
  return (2 : Int32) -- :32

/-- `sample::Base2::other`, joined/circles/shared.h:32 -/
def sample.Base2.other (this : Ptr) : M Ptr := do
  return this -- :32

/-- `sample::Base1::which`, joined/circles/shared.h:31 -/
def sample.Base1.which (this : Ptr) : M Int32 := do
  return (1 : Int32) -- :31

/-- `sample::Base1::self`, joined/circles/shared.h:31 -/
def sample.Base1.self (this : Ptr) : M Ptr := do
  return this -- :31

/-- `sample::Doubled::get`, joined/circles/shared.h:18 -/
def sample.Doubled_long.get (this : Ptr) : M Int64 := do
  let t1 : Int64 ← load Int64 (this +ₚ at_sample_Holder_long_t) -- :18
  let t2 : Int64 ← mul t1 (cast Int64 (2 : Int32))
  return t2

/-- `sample::Holder::get`, joined/circles/shared.h:17 -/
def sample.Holder_long.get (this : Ptr) : M Int64 := do
  let t1 : Int64 ← load Int64 (this +ₚ at_sample_Holder_long_t) -- :17
  return t1

/-- `sample::Holder::~Holder`, joined/circles/shared.h:17 -/
def sample.Holder_int.end_Holder (this : Ptr) : M Unit := do
  store this (Ptr.code 17)

/-- `sample::Holder::get`, joined/circles/shared.h:17 -/
def sample.Holder_int.get (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Holder_int_t) -- :17
  return t1

/-- `sample::Big::Big`, joined/circles/shared.h:44 -/
def sample.Big.Big_44_3 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Ptr ← forward (unnamed' +ₚ at_sample_Big_a) (toInt (UInt64.ofNat 0)) 4
  let t2 : Int32 ← load Int32 t1
  store (this +ₚ at_sample_Big_a) t2
  let t3 : Ptr ← forward (unnamed' +ₚ at_sample_Big_a) (toInt (UInt64.ofNat 1)) 4
  let t4 : Int32 ← load Int32 t3
  store ((this +ₚ at_sample_Big_a) +ₚ 4) t4
  let t5 : Ptr ← forward (unnamed' +ₚ at_sample_Big_a) (toInt (UInt64.ofNat 2)) 4
  let t6 : Int32 ← load Int32 t5
  store ((this +ₚ at_sample_Big_a) +ₚ 8) t6
  let t7 : Ptr ← forward (unnamed' +ₚ at_sample_Big_a) (toInt (UInt64.ofNat 3)) 4
  let t8 : Int32 ← load Int32 t7
  store ((this +ₚ at_sample_Big_a) +ₚ 12) t8
  let t9 : Ptr ← forward (unnamed' +ₚ at_sample_Big_a) (toInt (UInt64.ofNat 4)) 4
  let t10 : Int32 ← load Int32 t9
  store ((this +ₚ at_sample_Big_a) +ₚ 16) t10

/-- `sample::Doubled::~Doubled`, joined/circles/shared.h:18 -/
def sample.Doubled_int.end_Doubled (this : Ptr) : M Unit := do
  store this (Ptr.code 20)
  sample.Holder_int.end_Holder this -- :18

/-- `sample::Doubled::get`, joined/circles/shared.h:18 -/
def sample.Doubled_int.get (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Holder_int_t) -- :18
  let t2 : Int32 ← mul t1 (2 : Int32)
  return t2

/-- `asks for _ZN6sample4Calc4lateEi`, made here -/
def asks_for_late (through : Through) (this : Ptr) (a0 : Int32) : M Int32 := do
  return (← through.virtual_ZN6sample4Calc4lateEi this a0)

/-- `a virtual call of `sample::Derived::other``, made here -/
def called.virtual_ZN6sample7Derived5otherEv (object : Ptr) : M Ptr := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 11 then
    return (← sample.Derived.other object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::local::L::g``, made here -/
def called.virtual_ZZN6sampleL5localEiEN1L1gEv_two_cc (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 19 then
    return (← local_.L.g_2 object)
  undefined "a virtual function of an object that has none"

/-- `sample::counted_there`, joined/circles/two.cc:29 -/
def sample.counted_there (result : Ptr) : M Unit := do
  sample.Counted.Counted_53_2 result -- :29
  return ()

/-- `sample::several`, joined/circles/two.cc:27 -/
def sample.several_3 (a : Int64) : M Int32 := do
  let mut a' : Int64 := a
  let t1 : Int32 ← add (cast Int32 a') (5 : Int32) -- :27
  return t1

/-- `sample::default_there`, joined/circles/two.cc:26 -/
def sample.default_there (a : Int32) (b : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut b' : Int32 := b
  let t1 : Int32 ← mul a' (10 : Int32) -- :26
  let t2 : Int32 ← add t1 b'
  return t2

/-- `sample::big_there`, joined/circles/two.cc:24 -/
def sample.big_there (result : Ptr) (n : Int32) : M Unit := do
  let mut n' : Int32 := n
  sample.Big.Big_44_2 result -- :24
  let t1 : Ptr ← forward (result +ₚ at_sample_Big_a) (toInt (4 : Int32)) 4
  let t2 : Int32 := n'
  store t1 t2
  return ()

/-- `sample::take_big_there`, joined/circles/two.cc:25 :25 -/
def sample.take_big_there.loop_25 (s₀ : Int32) (begin1₀ : Ptr) (end1 : Ptr) : M (Int32 × Ptr) := do
  let mut s : Int32 := s₀
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :25
    if !(begin1 != end1) then
      break
    let t4 : Int32 ← load Int32 begin1
    let mut x : Int32 := t4
    let t5 : Int32 ← add s x
    let t6 : Int32 := t5
    s := t6
    let t7 : Ptr := begin1
    let t8 : Ptr ← forward t7 1 4
    let t9 : Ptr := t8
    begin1 := t9
  return (s, begin1)

/-- `sample::take_big_there`, joined/circles/two.cc:25 -/
def sample.take_big_there (b : Ptr) : M Int32 := do
  let t1 : Ptr ← forward (b +ₚ at_sample_Big_a) (toInt (0 : Int32)) 4 -- :25
  let t2 : Int32 := (50 : Int32)
  store t1 t2
  let mut s : Int32 := (0 : Int32)
  let range1 : Ptr := (b +ₚ at_sample_Big_a)
  let mut begin1 : Ptr := range1
  let t3 : Ptr ← forward range1 (toInt (5 : Int64)) 4
  let mut end1 : Ptr := t3
  let loop_25 : (Int32 × Ptr) ← sample.take_big_there.loop_25 s begin1 end1 -- :25
  s := loop_25.1
  begin1 := loop_25.2
  return s

/-- `sample::color_there`, joined/circles/two.cc:23 -/
def sample.color_there (n : Int32) : M UInt8 := do
  let mut n' : Int32 := n
  return (if (isTrue n') then sample.Color.Blue else sample.Color.Red) -- :23

/-- `sample::member_there`, joined/circles/two.cc:20 -/
def sample.member_there (result : Ptr) (which : Int32) : M Unit := do
  let mut which' : Int32 := which
  let t1 : Int32 := which' -- :20
  if t1 == (0 : Int32) then
    store result (Ptr.code 0)
    store (result +ₚ 8) (0 : Int64)
    return ()
  else if t1 == (1 : Int32) then
    store result (Ptr.code 6)
    store (result +ₚ 8) (0 : Int64)
    return ()
  else
    store result (Ptr.code 1)
    store (result +ₚ 8) (0 : Int64)
    return ()

/-- `sample::call_member_there`, joined/circles/two.cc:22 -/
def sample.call_member_there (through : Through) (c : Ptr) (m : Ptr) (n : Int32) : M Int32 := do
  let mut c' : Ptr := c
  let mut n' : Int32 := n
  let t1 : Ptr ← alloc 16 -- :22
  copy 16 t1 m
  let t2 : Ptr ← load Ptr t1
  let t3 : Int64 ← load Int64 (t1 +ₚ 8)
  let t4 : Ptr ← forward c' (toInt t3) 1
  let t5 : Int32 ← through.byPointer_Ptr_Int32_Int32 t2 t4 n'
  return t5

/-- `sample::base2_there`, joined/circles/two.cc:18 -/
def sample.base2_there (through : Through) (d : Ptr) : M Ptr := do
  let mut d' : Ptr := d
  let t1 : Ptr ← through.virtual_ZN6sample7Derived5otherEv d' -- :18
  return (if t1 == Ptr.null then Ptr.null else (t1 +ₚ 16))

/-- `sample::through_base2_there`, joined/circles/two.cc:19 -/
def sample.through_base2_there (through : Through) (b : Ptr) : M Int32 := do
  let mut b' : Ptr := b
  let t1 : Int32 ← load Int32 (b' +ₚ at_sample_Base2_b) -- :19
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← through.virtual_ZN6sample5Base24kindEv b'
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::traits_there`, joined/circles/two.cc:15 -/
def sample.traits_there : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 1 0) -- :15
  let t2 : Int32 ← sample.Traits.width_2
  let t3 : Int32 ← mul t2 (100 : Int32)
  let t4 : Int32 ← add t1 t3
  return t4

/-- `sample::holder_there`, joined/circles/two.cc:13 -/
def sample.holder_there (v : Int32) : M Ptr := do
  let mut v' : Int32 := v
  let t1 : Ptr ← alloc size_of_sample_Doubled_int -- :13
  sample.Doubled_int.Doubled_18 t1
  let mut d : Ptr := t1
  let t2 : Int32 := v'
  store (d +ₚ at_sample_Holder_int_t) t2
  return d

/-- `sample::long_holder_there`, joined/circles/two.cc:14 -/
def sample.long_holder_there (through : Through) (v : Int64) : M Int64 := do
  let mut v' : Int64 := v
  let h : Ptr ← alloc size_of_sample_Holder_long -- :14
  sample.Holder_long.Holder_17 h
  let t1 : Int64 := v'
  store (h +ₚ at_sample_Holder_long_t) t1
  let mut p : Ptr := h
  let t2 : Int64 ← through.virtual_ZNK6sample6HolderIlE3getEv p
  let t3 : Int64 := t2
  sample.Holder_long.end_Holder h
  return t3

/-- `sample::local::L::L`, joined/circles/two.cc:11 -/
def local_.L.L_11 (this : Ptr) : M Unit := do
  store this (Ptr.code 19)

/-- `sample::local`, joined/circles/two.cc:11 -/
def sample.local__2 (through : Through) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let l : Ptr ← alloc size_of_sample_local__L -- :11
  local_.L.L_11 l
  let t1 : Int32 := n'
  store (l +ₚ at_local__L_k) t1
  let t2 : Int32 := (200 : Int32)
  store (l +ₚ at_local__L_m) t2
  let t3 : Int32 ← through.virtual_ZZN6sampleL5localEiEN1L1gEv_two_cc l
  return t3

/-- `sample::local_class_there`, joined/circles/two.cc:12 -/
def sample.local_class_there (through : Through) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.local__2 through n' -- :12
  return t1

/-- `sample::helper`, joined/circles/two.cc:9 -/
def sample.helper_2 (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Ptr ← alloc size_of_sample_helper -- :9
  let t2 : Int32 ← sample.apply_2 t1 n'
  return t2

/-- `sample::lambda_there`, joined/circles/two.cc:10 -/
def sample.lambda_there (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.helper_2 n' -- :10
  return t1

/-- `sample::count_down`, joined/circles/two.cc:7 -/
def sample.count_down (through : Through) (n : Int32) (by_ : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut by_' : Int32 := by_
  if (decide (n' ≤ (0 : Int32))) then -- :7
    return (0 : Int32)
  let t1 : Int32 ← remainder n' (2 : Int32)
  let t3 : Int32 ← sub n' by_'
  let t4 : Int32 ← sample.down through (if (isTrue t1) then (Ptr.code 2) else (Ptr.code 2)) t3
  let t5 : Int32 ← add (1 : Int32) t4
  return t5

/-- `sample::apply`, joined/circles/shared.h:14 -/
def sample.apply (f : Ptr) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← load Int32 (Ptr.to 9 0) -- :14
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 9 0) t3
  let t4 : Int32 ← sample.helper.operatorCall f n'
  let t5 : Int32 ← mul t4 (10 : Int32)
  let t6 : Int32 ← load Int32 (Ptr.to 9 0)
  let t7 : Int32 ← add t5 t6
  return t7

/-- `sample::Loud::~Loud`, joined/circles/shared.h:6 -/
def sample.Loud.end_Loud (through : Through) (this : Ptr) : M Unit := do
  store this (Ptr.code 18)
  sample.Node.end_Node through this -- :6

/-- `inline_variable`, made here -/
def begin_inline_variable : M Unit := do
  let t1 : Int32 ← sample.begun (5 : Int32)
  store (Ptr.to 0 0) t1

/-- `seen`, made here -/
def begin_seen : M Unit := do
  let t1 : Int32 ← sample.begun (1 : Int32)
  store (Ptr.to 1 0) t1

/-- `a virtual call of `sample::Calc::late``, made here -/
def called.virtual_ZN6sample4Calc4lateEi (object : Ptr) (a0 : Int32) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 9 then
    return (← sample.Calc2.late object a0)
  if t0 == Ptr.code 10 then
    return (← sample.Calc.late object a0)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Base1::self``, made here -/
def called.virtual_ZN6sample5Base14selfEv (object : Ptr) : M Ptr := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 11 then
    let given : Ptr ← sample.Derived.self object
    return (if given == Ptr.null then Ptr.null else given)
  if t0 == Ptr.code 14 then
    return (← sample.Base1.self object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Base1::which``, made here -/
def called.virtual_ZN6sample5Base15whichEv (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 11 then
    return (← sample.Derived.which object)
  if t0 == Ptr.code 14 then
    return (← sample.Base1.which object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Base2::kind``, made here -/
def called.virtual_ZN6sample5Base24kindEv (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 12 then
    return (← sample.Derived.kind (object -ₚ 16))
  if t0 == Ptr.code 13 then
    return (← sample.Base2.kind object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Base2::other``, made here -/
def called.virtual_ZN6sample5Base25otherEv (object : Ptr) : M Ptr := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 12 then
    let given : Ptr ← sample.Derived.other (object -ₚ 16)
    return (if given == Ptr.null then Ptr.null else (given +ₚ 16))
  if t0 == Ptr.code 13 then
    return (← sample.Base2.other object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Holder::~Holder``, made here -/
def called.virtual_ZN6sample6HolderIiED1Ev (object : Ptr) : M Unit := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 17 then
    return (← sample.Holder_int.end_Holder object)
  if t0 == Ptr.code 20 then
    return (← sample.Doubled_int.end_Doubled object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Node::sum``, made here -/
def called.virtual_ZNK6sample4Node3sumEi (through : Through) (object : Ptr) (a0 : Int32) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 8 then
    return (← sample.Node.sum through object a0)
  if t0 == Ptr.code 18 then
    return (← sample.Loud.sum through object a0)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Holder::get``, made here -/
def called.virtual_ZNK6sample6HolderIiE3getEv (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 17 then
    return (← sample.Holder_int.get object)
  if t0 == Ptr.code 20 then
    return (← sample.Doubled_int.get object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Holder::get``, made here -/
def called.virtual_ZNK6sample6HolderIlE3getEv (object : Ptr) : M Int64 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 15 then
    return (← sample.Doubled_long.get object)
  if t0 == Ptr.code 16 then
    return (← sample.Holder_long.get object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Doubled::get``, made here -/
def called.virtual_ZNK6sample7DoubledIlE3getEv (object : Ptr) : M Int64 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 15 then
    return (← sample.Doubled_long.get object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::local::L::g``, made here -/
def called.virtual_ZZN6sampleL5localEiEN1L1gEv_one_cc (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 7 then
    return (← local_.L.g object)
  undefined "a virtual function of an object that has none"

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32 (outside : Outside) (f : Ptr) (a0 : Int32) : M Int32 := do
  if f == Ptr.code 4 then
    return (← sample.same a0)
  if f == Ptr.code 5 then
    return (← sample.even a0)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Int32_Int32 f a0)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32_Int32 (outside : Outside) (through : Through) (f : Ptr) (a0 : Ptr) (a1 : Int32) : M Int32 := do
  if f == Ptr.code 0 then
    return (← sample.Calc.plus a0 a1)
  if f == Ptr.code 1 then
    return (← asks_for_late through a0 a1)
  if f == Ptr.code 6 then
    return (← sample.Calc.times a0 a1)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32_Int32 f a0 a1)

/-- `counted`, joined/circles/one.cc:46 -/
def counted : M Int32 := do
  let a : Ptr ← alloc size_of_sample_Counted -- :46
  sample.counted_there a
  let t1 : Ptr ← alloc size_of_sample_Counted
  sample.Counted.Counted_53 t1 a
  let t2 : Int32 ← sample.counted_by_value_there t1
  sample.Counted.end_Counted t1
  let b : Ptr ← alloc size_of_sample_Counted
  sample.Counted.Counted_53 b a
  sample.Counted.end_Counted b
  sample.Counted.end_Counted a
  let t3 : Int32 ← load Int32 (Ptr.to 7 0)
  let mut r : Int32 := t3
  let t4 : Int32 := (0 : Int32)
  store (Ptr.to 7 0) t4
  return r

/-- `overloads`, joined/circles/one.cc:44 -/
def overloads : M Int32 := do
  let t1 : Int32 ← sample.several_2 (1 : Int32) -- :44
  let t2 : Int32 ← mul t1 (10000 : Int32)
  let t3 : Int32 ← sample.several_3 (2 : Int64)
  let t4 : Int32 ← mul t3 (100 : Int32)
  let t5 : Int32 ← add t2 t4
  let t6 : Int32 ← sample.several (Ptr.to 8 0)
  let t7 : Int32 ← add t5 t6
  return t7

/-- `defaults`, joined/circles/one.cc:43 -/
def defaults : M Int32 := do
  let t1 : Int32 ← sample.default_there (1 : Int32) (7 : Int32) -- :43
  let t2 : Int32 ← mul t1 (100 : Int32)
  let t3 : Int32 ← sample.default_there (1 : Int32) (2 : Int32)
  let t4 : Int32 ← add t2 t3
  return t4

/-- `bigs`, joined/circles/one.cc:42 -/
def bigs (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let b : Ptr ← alloc size_of_sample_Big -- :42
  sample.big_there b n'
  let t1 : Ptr ← forward (b +ₚ at_sample_Big_a) (toInt (4 : Int32)) 4
  let t2 : Int32 ← load Int32 t1
  let t3 : Int32 ← mul t2 (100 : Int32)
  let t4 : Ptr ← alloc size_of_sample_Big
  sample.Big.Big_44 t4 b
  let t5 : Int32 ← sample.take_big_there t4
  let t6 : Int32 ← add t3 t5
  let t7 : Ptr ← forward (b +ₚ at_sample_Big_a) (toInt (0 : Int32)) 4
  let t8 : Int32 ← load Int32 t7
  let t9 : Int32 ← add t6 t8
  return t9

/-- `colors`, joined/circles/one.cc:41 -/
def colors (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : UInt8 ← sample.color_there n' -- :41
  return (cast Int32 t1)

/-- `members_equal`, joined/circles/one.cc:40 -/
def members_equal : M Int32 := do
  let t1 : Ptr ← alloc 16 -- :40
  sample.member_there t1 (0 : Int32)
  let t2 : Ptr ← load Ptr t1
  let t3 : Int64 ← load Int64 (t1 +ₚ 8)
  let t4 : Ptr ← alloc 16
  store t4 (Ptr.code 0)
  store (t4 +ₚ 8) (0 : Int64)
  let t5 : Ptr ← load Ptr t4
  let t6 : Int64 ← load Int64 (t4 +ₚ 8)
  let t7 : Int32 ← mul (cast Int32 (t2 == t5 && (t2 == Ptr.null || t3 == t6))) (10 : Int32)
  let t8 : Ptr ← alloc 16
  sample.member_there t8 (1 : Int32)
  let t9 : Ptr ← load Ptr t8
  let t10 : Int64 ← load Int64 (t8 +ₚ 8)
  let t11 : Ptr ← alloc 16
  store t11 (Ptr.code 0)
  store (t11 +ₚ 8) (0 : Int64)
  let t12 : Ptr ← load Ptr t11
  let t13 : Int64 ← load Int64 (t11 +ₚ 8)
  let t14 : Int32 ← add t7 (cast Int32 (t9 == t12 && (t9 == Ptr.null || t10 == t13)))
  return t14

/-- `members`, joined/circles/one.cc:39 -/
def members (through : Through) (which : Int32) : M Int32 := do
  let mut which' : Int32 := which
  let c : Ptr ← alloc size_of_sample_Calc -- :39
  sample.Calc.Calc_37 c
  let t1 : Int32 := (4 : Int32)
  store (c +ₚ at_sample_Calc_k) t1
  let d : Ptr ← alloc size_of_sample_Calc2
  sample.Calc2.Calc2_39 d
  let t2 : Int32 := (5 : Int32)
  store (d +ₚ at_sample_Calc_k) t2
  let t3 : Ptr ← alloc 16
  sample.member_there t3 which'
  let t4 : Ptr ← load Ptr t3
  let t5 : Int64 ← load Int64 (t3 +ₚ 8)
  let t6 : Ptr ← forward c (toInt t5) 1
  let t7 : Int32 ← through.byPointer_Ptr_Int32_Int32 t4 t6 (10 : Int32)
  let t8 : Int32 ← mul t7 (1000 : Int32)
  let t9 : Ptr ← alloc 16
  store t9 (Ptr.code 1)
  store (t9 +ₚ 8) (0 : Int64)
  let t10 : Int32 ← sample.call_member_there through d t9 (10 : Int32)
  let t11 : Int32 ← add t8 t10
  return t11

/-- `results_there`, joined/circles/one.cc:38 -/
def results_there (through : Through) : M Int32 := do
  let d : Ptr ← alloc size_of_sample_Derived -- :38
  sample.Derived.Derived_33 d
  let mut o : Ptr := (d +ₚ 16)
  let t1 : Ptr ← through.virtual_ZN6sample5Base25otherEv o
  let mut p : Ptr := t1
  let t2 : Int32 ← mul (cast Int32 (p == o)) (1000 : Int32)
  let t3 : Int32 ← through.virtual_ZN6sample5Base24kindEv p
  let t4 : Int32 ← add t2 t3
  let t5 : Int32 := t4
  sample.Derived.end_Derived d
  return t5

/-- `results`, joined/circles/one.cc:37 -/
def results (through : Through) : M Int32 := do
  let d : Ptr ← alloc size_of_sample_Derived -- :37
  sample.Derived.Derived_33 d
  let mut b : Ptr := d
  let t1 : Ptr ← through.virtual_ZN6sample5Base14selfEv b
  let mut s : Ptr := t1
  let t2 : Ptr ← sample.base2_there through d
  let mut o : Ptr := t2
  let t3 : Int32 ← mul (cast Int32 (s == b)) (10000 : Int32)
  let t4 : Int32 ← through.virtual_ZN6sample5Base15whichEv s
  let t5 : Int32 ← mul t4 (100 : Int32)
  let t6 : Int32 ← add t3 t5
  let t7 : Int32 ← sample.through_base2_there through o
  let t8 : Int32 ← add t6 t7
  let t9 : Int32 := t8
  sample.Derived.end_Derived d
  return t9

/-- `traits`, joined/circles/one.cc:36 -/
def traits : M Int32 := do
  let t1 : Int32 ← sample.Traits.width -- :36
  let t2 : Int32 ← mul t1 (1000 : Int32)
  let t3 : Int32 ← load Int32 (Ptr.to 1 0)
  let t4 : Int32 ← add t2 t3
  let t5 : Int32 ← sample.traits_there
  let t6 : Int32 ← add t4 t5
  return t6

/-- `holders`, joined/circles/one.cc:33 -/
def holders (through : Through) : M Int32 := do
  let t1 : Ptr ← sample.holder_there (21 : Int32) -- :33
  let mut h : Ptr := t1
  let t2 : Int32 ← through.virtual_ZNK6sample6HolderIiE3getEv h
  let mut r : Int32 := t2
  let t3 : Ptr := h
  if t3 != Ptr.null then
    let t4 : Ptr ← beginning t3
    through.virtual_ZN6sample6HolderIiED1Ev t3
    free t4
  let d : Ptr ← alloc size_of_sample_Doubled_long
  sample.Doubled_long.Doubled_18 d
  let t5 : Int64 := (cast Int64 (4 : Int32))
  store (d +ₚ at_sample_Holder_long_t) t5
  let t6 : Int32 ← mul r (100 : Int32)
  let t7 : Int64 ← through.virtual_ZNK6sample7DoubledIlE3getEv d
  let t8 : Int32 ← add t6 (cast Int32 t7)
  let t9 : Int64 ← sample.long_holder_there through (cast Int64 (5 : Int32))
  let t10 : Int32 ← mul (cast Int32 t9) (10000 : Int32)
  let t11 : Int32 ← add t8 t10
  let t12 : Int32 := t11
  sample.Doubled_long.end_Doubled d
  return t12

/-- `local_classes`, joined/circles/one.cc:32 -/
def local_classes (through : Through) : M Int32 := do
  let t1 : Int32 ← sample.local_ through (1 : Int32) -- :32
  let t2 : Int32 ← mul t1 (1000 : Int32)
  let t3 : Int32 ← sample.local_class_there through (1 : Int32)
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::helper`, joined/circles/one.cc:13 -/
def sample.helper (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Ptr ← alloc size_of_sample_helper -- :13
  let t2 : Int32 ← sample.apply t1 n'
  return t2

/-- `lambdas`, joined/circles/one.cc:31 -/
def lambdas : M Int32 := do
  let t1 : Int32 ← sample.helper (3 : Int32) -- :31
  let mut a : Int32 := t1
  let t2 : Int32 ← sample.lambda_there (3 : Int32)
  let mut b : Int32 := t2
  let t3 : Int32 ← sample.helper (4 : Int32)
  let mut c : Int32 := t3
  let t4 : Int32 ← mul a (10000 : Int32)
  let t5 : Int32 ← mul b (100 : Int32)
  let t6 : Int32 ← add t4 t5
  let t7 : Int32 ← add t6 c
  return t7

/-- `circle_of_objects`, joined/circles/one.cc:28 -/
def circle_of_objects (through : Through) : M Int32 := do
  let t1 : Ptr ← alloc size_of_sample_Node -- :28
  let t2 : Ptr ← alloc size_of_sample_Loud
  let t3 : Ptr ← alloc size_of_sample_Node
  let t4 : Ptr ← alloc size_of_sample_Loud
  sample.Loud.Node t4 (4 : Int32) Ptr.null
  sample.Node.Node_5 t3 (3 : Int32) t4
  sample.Loud.Node t2 (2 : Int32) t3
  sample.Node.Node_5 t1 (1 : Int32) t2
  let mut n : Ptr := t1
  let t5 : Int32 ← through.virtual_ZNK6sample4Node3sumEi n (0 : Int32)
  let mut r : Int32 := t5
  let t6 : Ptr := n
  if t6 != Ptr.null then
    let t7 : Ptr ← beginning t6
    through.virtual_ZN6sample4NodeD1Ev t6
    free t7
  return r

/-- `a virtual call of `sample::Node::~Node``, made here -/
def called.virtual_ZN6sample4NodeD1Ev (through : Through) (object : Ptr) : M Unit := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 8 then
    return (← sample.Node.end_Node through object)
  if t0 == Ptr.code 18 then
    return (← sample.Loud.end_Loud through object)
  undefined "a virtual function of an object that has none"

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32_Int32 (outside : Outside) (through : Through) (f : Ptr) (a0 : Int32) (a1 : Int32) : M Int32 := do
  if f == Ptr.code 2 then
    return (← sample.count_down through a0 a1)
  if f == Ptr.code 3 then
    return (← sample.add_ a0 a1)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Int32_Int32_Int32 f a0 a1)

/-- One that is too deep never ends. -/
def never : Through where
  byPointer_Int32_Int32 _ _ := stop .forever
  byPointer_Int32_Int32_Int32 _ _ _ := stop .forever
  byPointer_Ptr_Int32_Int32 _ _ _ := stop .forever
  virtual_ZN6sample4Calc4lateEi _ _ := stop .forever
  virtual_ZN6sample4NodeD1Ev _ := stop .forever
  virtual_ZN6sample5Base14selfEv _ := stop .forever
  virtual_ZN6sample5Base15whichEv _ := stop .forever
  virtual_ZN6sample5Base24kindEv _ := stop .forever
  virtual_ZN6sample5Base25otherEv _ := stop .forever
  virtual_ZN6sample6HolderIiED1Ev _ := stop .forever
  virtual_ZN6sample7Derived5otherEv _ := stop .forever
  virtual_ZNK6sample4Node3sumEi _ _ := stop .forever
  virtual_ZNK6sample6HolderIiE3getEv _ := stop .forever
  virtual_ZNK6sample6HolderIlE3getEv _ := stop .forever
  virtual_ZNK6sample7DoubledIlE3getEv _ := stop .forever
  virtual_ZZN6sampleL5localEiEN1L1gEv_one_cc _ := stop .forever
  virtual_ZZN6sampleL5localEiEN1L1gEv_two_cc _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (outside : Outside) (through : Thunk Through) : Through where
  byPointer_Int32_Int32 a0 a1 := called.byPointer_Int32_Int32 outside a0 a1
  byPointer_Int32_Int32_Int32 a0 a1 a2 := called.byPointer_Int32_Int32_Int32 outside through.get a0 a1 a2
  byPointer_Ptr_Int32_Int32 a0 a1 a2 := called.byPointer_Ptr_Int32_Int32 outside through.get a0 a1 a2
  virtual_ZN6sample4Calc4lateEi a0 a1 := called.virtual_ZN6sample4Calc4lateEi a0 a1
  virtual_ZN6sample4NodeD1Ev a0 := called.virtual_ZN6sample4NodeD1Ev through.get a0
  virtual_ZN6sample5Base14selfEv a0 := called.virtual_ZN6sample5Base14selfEv a0
  virtual_ZN6sample5Base15whichEv a0 := called.virtual_ZN6sample5Base15whichEv a0
  virtual_ZN6sample5Base24kindEv a0 := called.virtual_ZN6sample5Base24kindEv a0
  virtual_ZN6sample5Base25otherEv a0 := called.virtual_ZN6sample5Base25otherEv a0
  virtual_ZN6sample6HolderIiED1Ev a0 := called.virtual_ZN6sample6HolderIiED1Ev a0
  virtual_ZN6sample7Derived5otherEv a0 := called.virtual_ZN6sample7Derived5otherEv a0
  virtual_ZNK6sample4Node3sumEi a0 a1 := called.virtual_ZNK6sample4Node3sumEi through.get a0 a1
  virtual_ZNK6sample6HolderIiE3getEv a0 := called.virtual_ZNK6sample6HolderIiE3getEv a0
  virtual_ZNK6sample6HolderIlE3getEv a0 := called.virtual_ZNK6sample6HolderIlE3getEv a0
  virtual_ZNK6sample7DoubledIlE3getEv a0 := called.virtual_ZNK6sample7DoubledIlE3getEv a0
  virtual_ZZN6sampleL5localEiEN1L1gEv_one_cc a0 := called.virtual_ZZN6sampleL5localEiEN1L1gEv_one_cc a0
  virtual_ZZN6sampleL5localEiEN1L1gEv_two_cc a0 := called.virtual_ZZN6sampleL5localEiEN1L1gEv_two_cc a0

/-- The calls with so many of them one in the other. -/
def deep (outside : Outside) : Nat → Thunk Through
  | 0 => Thunk.pure never
  | n + 1 => Thunk.mk fun _ => decided outside (deep outside n)

def through (outside : Outside) : Through := (deep outside 1099511627776).get

/-- What is done before `main`. -/
def begin_ (outside : Outside) : M Unit := do
  let through := through outside
  begin_inline_variable
  begin_seen
  pure ()

/-- The calls, each with what the compiled program gives. -/
def calls (outside : Outside) : List (String × M String × String) := let through := through outside; [
  ("circle 0", do return shown (← circle (0 : Int32)), "0 10")
  , ("circle 7", do return shown (← circle (7 : Int32)), "0 1")
  , ("circle 10", do return shown (← circle (10 : Int32)), "0 10")
  , ("circle_of_objects", do return shown (← circle_of_objects through), "0 1404")
  , ("circle_of_pointers 5", do return shown (← circle_of_pointers through (5 : Int32)), "0 5")
  , ("tables 0", do return shown (← tables through (0 : Int32)), "0 86")
  , ("tables 1", do return shown (← tables through (1 : Int32)), "0 -1")
  , ("tables 2", do return shown (← tables through (2 : Int32)), "0 51")
  , ("lambdas", do return shown (← lambdas), "0 416152")
  , ("local_classes", do return shown (← local_classes through), "0 101201")
  , ("holders", do return shown (← holders through), "0 54208")
  , ("names_of_c 2", do return shown (← names_of_c (2 : Int32)), "0 42")
  , ("begun_once", do return shown (← begun_once), "0 51")
  , ("traits", do return shown (← traits), "0 4202")
  , ("results", do return shown (← results through), "0 11542")
  , ("results_there", do return shown (← results_there through), "0 1022")
  , ("members 0", do return shown (← members through (0 : Int32)), "0 15005")
  , ("members 1", do return shown (← members through (1 : Int32)), "0 41005")
  , ("members 2", do return shown (← members through (2 : Int32)), "0 7005")
  , ("members_equal", do return shown (← members_equal), "0 10")
  , ("colors 0", do return shown (← colors (0 : Int32)), "0 1")
  , ("colors 1", do return shown (← colors (1 : Int32)), "0 200")
  , ("bigs 9", do return shown (← bigs (9 : Int32)), "0 965")
  , ("defaults", do return shown (← defaults), "0 1712")
  , ("overloads", do return shown (← overloads), "0 20797")
  , ("unset_and_constant", do return shown (← unset_and_constant), "0 6")
  , ("counted", do return shown (← counted), "0 18")
  , ("names_in_table", do return shown (← names_in_table), "0 981099")
  , ("shared_flag", do return shown (← shared_flag), "0 5")
]

/-- What a call through a pointer does that leads to none of the program's own functions. -/
def others : Outside := { given := { byPointer_Int32_Int32 := fun _ _ => missing "a function of others", byPointer_Int32_Int32_Int32 := fun _ _ _ => missing "a function of others", byPointer_Ptr_Int32_Int32 := fun _ _ _ => missing "a function of others" } }

/-- spec 021 FR25: each call gives what the program gives that g++ makes of the two files. -/
def are_as_compiled : Bool := (calls others).all fun (_, call, wanted) => given variables (begin_ others) call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.JoinedCirclesTest
