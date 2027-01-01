import Node.Cpp.Std.All

/-! `crates/node-source/tests/forms/read-3.cc`, as `cargo run -p node-source -- forms` makes it: change that file or its calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.Read3Test

open Node.Cpp

local instance : Surroundings := alone

/-- How many bytes a `sample::Sg` has. -/
@[simp] abbrev size_of_sample_Sg : Nat := 4

/-- The place of `sample::Sg::a`. -/
@[simp] abbrev at_sample_Sg_a : Nat := 0

/-- The place of `sample::Sg::b`. -/
@[simp] abbrev at_sample_Sg_b : Nat := 0

/-- How many bytes a `sample::S` has. -/
@[simp] abbrev size_of_sample_S : Nat := 8

/-- The place of `sample::S::a`. -/
@[simp] abbrev at_sample_S_a : Nat := 0

/-- The place of `sample::S::b`. -/
@[simp] abbrev at_sample_S_b : Nat := 4

/-- How many bytes a `sample::Bt` has. -/
@[simp] abbrev size_of_sample_Bt : Nat := 4

/-- The place of `sample::Bt::on`. -/
@[simp] abbrev at_sample_Bt_on : Nat := 0

/-- The place of `sample::Bt::n`. -/
@[simp] abbrev at_sample_Bt_n : Nat := 0

/-- How many bytes a `sample::Bc` has. -/
@[simp] abbrev size_of_sample_Bc : Nat := 1

/-- The place of `sample::Bc::kind`. -/
@[simp] abbrev at_sample_Bc_kind : Nat := 0

/-- The place of `sample::Bc::flag`. -/
@[simp] abbrev at_sample_Bc_flag : Nat := 0

/-- The place of `sample::Bc::last`. -/
@[simp] abbrev at_sample_Bc_last : Nat := 0

/-- How many bytes a `sample::step_compound::` has. -/
@[simp] abbrev size_of_sample_step_compound : Nat := 4

/-- The place of `sample::step_compound::::a`. -/
@[simp] abbrev at_sample_step_compound_a : Nat := 0

/-- How many bytes a `sample::Vd` has. -/
@[simp] abbrev size_of_sample_Vd : Nat := 8

/-- How many bytes a `sample::T3` has. -/
@[simp] abbrev size_of_sample_T3 : Nat := 4

/-- The place of `sample::T3::v`. -/
@[simp] abbrev at_sample_T3_v : Nat := 0

/-- How many bytes a `sample::Bz` has. -/
@[simp] abbrev size_of_sample_Bz : Nat := 8

/-- The place of `sample::Bz::a`. -/
@[simp] abbrev at_sample_Bz_a : Nat := 0

/-- The place of `sample::Bz::b`. -/
@[simp] abbrev at_sample_Bz_b : Nat := 4

/-- How many bytes a `sample::Le` has. -/
@[simp] abbrev size_of_sample_Le : Nat := 8

/-- The place of `sample::Le::l`. -/
@[simp] abbrev at_sample_Le_l : Nat := 0

/-- How many bytes a `sample::Ri` has. -/
@[simp] abbrev size_of_sample_Ri : Nat := 8

/-- The place of `sample::Ri::r`. -/
@[simp] abbrev at_sample_Ri_r : Nat := 0

/-- How many bytes a `sample::Bo` has. -/
@[simp] abbrev size_of_sample_Bo : Nat := 16

/-- The variables of the program, and its texts. -/
def variables : Store := #[
]

/-- The calls that a pointer or an object decides. -/
structure Through where
  virtual_f_8030 : Ptr → Int32 → M Int32
  virtual_f_8055 : Ptr → Int32 → M Int32

/-- `sample::Le::Le`, forms/read-3.cc:26 -/
def sample.Le.Le_26 (this : Ptr) : M Unit := do
  store (this +ₚ at_sample_Le_l) (cast Int64 (5 : Int32))

/-- `sample::Ri::Ri`, forms/read-3.cc:26 -/
def sample.Ri.Ri_26 (this : Ptr) : M Unit := do
  store (this +ₚ at_sample_Ri_r) (cast Int64 (6 : Int32))

/-- `sample::Bo::Bo`, forms/read-3.cc:26 -/
def sample.Bo.Bo_26 (this : Ptr) : M Unit := do
  sample.Le.Le_26 this
  sample.Ri.Ri_26 (this +ₚ 8)

/-- `sample::ref_null_base`, forms/read-3.cc:27 -/
def sample.ref_null_base (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let o : Ptr ← alloc size_of_sample_Bo -- :27
  sample.Bo.Bo_26 o
  let mut p : Ptr := (if (isTrue n') then o else Ptr.null)
  let mut r : Ptr := (if p == Ptr.null then Ptr.null else (p +ₚ 8))
  let mut t2 : Int32 := (default : Int32)
  if (r != Ptr.null) then
    let t3 : Int64 ← load Int64 (r +ₚ at_sample_Ri_r)
    t2 := (cast Int32 t3)
  else
    t2 := (0 : Int32)
  let t4 : Int32 := t2
  return t4

/-- `sample::down_second_null`, forms/read-3.cc:26 -/
def sample.down_second_null : M Int32 := do
  let mut r : Ptr := Ptr.null -- :26
  let mut b : Ptr := (if r == Ptr.null then Ptr.null else (r -ₚ 8))
  return (cast Int32 (b == Ptr.null))

/-- `sample::down_null`, forms/read-3.cc:25 -/
def sample.down_null : M Int32 := do
  let mut h : Ptr := Ptr.null -- :25
  let mut x : Ptr := h
  return (cast Int32 (x == Ptr.null))

/-- `sample::zeroed`, forms/read-3.cc:24 -/
def sample.zeroed : M Int32 := do
  let t1 : Ptr ← alloc size_of_sample_Bz -- :24
  zero size_of_sample_Bz t1
  let mut z : Ptr := t1
  let t2 : Int32 ← load Int32 (z +ₚ at_sample_Bz_a)
  let t3 : Int32 ← load Int32 (z +ₚ at_sample_Bz_b)
  let t4 : Int32 ← add t2 t3
  let mut r : Int32 := t4
  let t5 : Ptr := z
  if t5 != Ptr.null then
    free t5
  return r

/-- `sample::short_circuit`, forms/read-3.cc:23 -/
def sample.short_circuit (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut k' : Int32 := (0 : Int32) -- :23
  let mut t4 : Bool := (decide (n' > (1 : Int32)))
  if t4 then
    let t1 : Int32 := k'
    let t2 : Int32 ← add t1 (1 : Int32)
    let t3 : Int32 := t2
    k' := t3
    t4 := (decide (t3 > (0 : Int32)))
  let t5 : Bool := t4
  let mut t8 : Bool := t5
  if !t8 then
    let t6 : Int32 ← add k' (10 : Int32)
    let t7 : Int32 := t6
    k' := t7
    t8 := (decide (t7 > (100 : Int32)))
  let t9 : Bool := t8
  let mut b : Bool := t9
  let t10 : Int32 ← mul k' (10 : Int32)
  let t11 : Int32 ← add t10 (cast Int32 b)
  return t11

/-- `sample::T3::T3`, forms/read-3.cc:22 -/
def sample.T3.T3_22 (this : Ptr) (n : Int32) : M Unit := do
  let mut n' : Int32 := n
  store (this +ₚ at_sample_T3_v) n'

/-- `sample::T3::~T3`, forms/read-3.cc:22 -/
def sample.T3.end_T3 (this : Ptr) : M Unit := do
  pure ()

/-- `sample::cond_class`, forms/read-3.cc:22 -/
def sample.cond_class (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t' : Ptr ← alloc size_of_sample_T3 -- :22
  if (isTrue n') then
    sample.T3.T3_22 t' (1 : Int32)
  else
    sample.T3.T3_22 t' (2 : Int32)
  let t1 : Int32 ← load Int32 (t' +ₚ at_sample_T3_v)
  let t2 : Int32 := t1
  sample.T3.end_T3 t'
  return t2

/-- `sample::comma_order`, forms/read-3.cc:21 -/
def sample.comma_order : M Int32 := do
  let mut x : Int32 := (1 : Int32) -- :21
  let t1 : Int32 := (2 : Int32)
  x := t1
  let t2 : Int32 ← add x x
  let mut y : Int32 := t2
  return y

/-- `sample::conversions`, forms/read-3.cc:20 -/
def sample.conversions (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut c : Int8 := (cast Int8 n') -- :20
  let mut u : UInt8 := (cast UInt8 n')
  let t1 : Int32 ← add (cast Int32 c) (cast Int32 u)
  return t1

/-- `sample::Vb::g`, forms/read-3.cc:19 -/
def sample.Vb.g (through : Through) (this : Ptr) : M Int32 := do
  let t1 : Int32 ← through.virtual_f_8030 this (1 : Int32) -- :19
  return t1

/-- `sample::Vb::Vb`, forms/read-3.cc:19 -/
def sample.Vb.Vb_19 (this : Ptr) : M Unit := do
  store this (Ptr.code 1)

/-- `sample::Vd::Vd`, forms/read-3.cc:19 -/
def sample.Vd.Vd_19 (this : Ptr) : M Unit := do
  sample.Vb.Vb_19 this
  store this (Ptr.code 0)

/-- `sample::through_base`, forms/read-3.cc:19 -/
def sample.through_base (through : Through) : M Int32 := do
  let d : Ptr ← alloc size_of_sample_Vd -- :19
  sample.Vd.Vd_19 d
  let t1 : Int32 ← sample.Vb.g through d
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← through.virtual_f_8055 d (1 : Int32)
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::Vd::f`, forms/read-3.cc:19 -/
def sample.Vd.f (this : Ptr) (unnamed' : Int32) : M Int32 := do
  let mut unnamed'2 : Int32 := unnamed'
  return (2 : Int32) -- :19

/-- `sample::Vb::f`, forms/read-3.cc:19 -/
def sample.Vb.f (this : Ptr) (unnamed' : Int32) : M Int32 := do
  let mut unnamed'2 : Int32 := unnamed'
  return (1 : Int32) -- :19

/-- `sample::step_compound`, forms/read-3.cc:18 -/
def sample.step_compound : M Int32 := do
  let x : Ptr ← alloc size_of_sample_step_compound -- :18
  storeBits 0 3 (x +ₚ at_sample_step_compound_a) (cast UInt32 (7 : Int32))
  let t1 : UInt32 ← loadBits UInt32 0 3 (x +ₚ at_sample_step_compound_a)
  let t2 : Int32 ← add (cast Int32 t1) (2 : Int32)
  let t3 : UInt32 := (inBits 3 (cast UInt32 t2))
  storeBits 0 3 (x +ₚ at_sample_step_compound_a) t3
  let t4 : Int32 ← mul (cast Int32 t3) (10 : Int32)
  let t5 : UInt32 ← loadBits UInt32 0 3 (x +ₚ at_sample_step_compound_a)
  let t6 : UInt32 := (inBits 3 (t5 + (1 : UInt32)))
  storeBits 0 3 (x +ₚ at_sample_step_compound_a) t6
  return (cast Int32 ((cast UInt32 t4) + t5))

/-- `sample::three_bits`, forms/read-3.cc:17 -/
def sample.three_bits : M Int32 := do
  let b : Ptr ← alloc size_of_sample_Bc -- :17
  storeBits 0 4 (b +ₚ at_sample_Bc_kind) (cast UInt8 (3 : Int32))
  storeBits 4 1 (b +ₚ at_sample_Bc_flag) (cast UInt8 (0 : Int32))
  storeBits 5 1 (b +ₚ at_sample_Bc_last) true
  let t1 : UInt8 ← loadBits UInt8 0 4 (b +ₚ at_sample_Bc_kind)
  let t2 : Int32 ← mul (cast Int32 t1) (100 : Int32)
  let t3 : UInt8 ← loadBits UInt8 4 1 (b +ₚ at_sample_Bc_flag)
  let t4 : Int32 ← mul (cast Int32 t3) (10 : Int32)
  let t5 : Int32 ← add t2 t4
  let t6 : Bool ← loadBits Bool 5 1 (b +ₚ at_sample_Bc_last)
  let t7 : Int32 ← add t5 (cast Int32 t6)
  return t7

/-- `sample::bool_flag`, forms/read-3.cc:16 -/
def sample.bool_flag : M Int32 := do
  let b : Ptr ← alloc size_of_sample_Bt -- :16
  storeBits 0 1 (b +ₚ at_sample_Bt_on) false
  storeBits 1 7 (b +ₚ at_sample_Bt_n) (0 : UInt32)
  let t1 : UInt32 := (inBits 7 (cast UInt32 (5 : Int32)))
  storeBits 1 7 (b +ₚ at_sample_Bt_n) t1
  let t2 : Bool ← loadBits Bool 0 1 (b +ₚ at_sample_Bt_on)
  return (cast Int32 t2)

/-- `sample::no_this`, forms/read-3.cc:15 -/
def sample.no_this : M Int32 := do
  let s : Ptr ← alloc size_of_sample_S -- :15
  store (s +ₚ at_sample_S_a) (3 : Int32)
  let t1 : Int32 ← load Int32 (s +ₚ at_sample_S_a)
  let t2 : Int32 ← add t1 (1 : Int32)
  store (s +ₚ at_sample_S_b) t2
  let t3 : Int32 ← load Int32 (s +ₚ at_sample_S_b)
  return t3

/-- `sample::atomic_exchange`, forms/read-3.cc:14 -/
def sample.atomic_exchange : M Int32 := do
  let a : Ptr ← alloc 8 -- :14
  store a (cast Int64 (1 : Int32))
  let b : Ptr ← alloc 8
  store b (cast Int64 (2 : Int32))
  let c : Ptr ← alloc 8
  store c (cast Int64 (0 : Int32))
  let t1 : Int64 ← load Int64 a
  let t2 : Int64 ← load Int64 b
  store a t2
  store c t1
  let t3 : Int64 ← load Int64 a
  let t4 : Int64 ← mul t3 (cast Int64 (10 : Int32))
  let t5 : Int64 ← load Int64 c
  let t6 : Int64 ← add t4 t5
  return (cast Int32 t6)

/-- `sample::atomic_pointer`, forms/read-3.cc:13 -/
def sample.atomic_pointer : M Int32 := do
  let a : Ptr ← alloc 4 -- :13
  store a (1 : Int32)
  let b : Ptr ← alloc 4
  store b (2 : Int32)
  let p : Ptr ← alloc 8
  store p a
  let q : Ptr ← alloc 8
  store q b
  let t1 : Ptr ← load Ptr q
  store p t1
  let t2 : Ptr ← load Ptr p
  return (cast Int32 (t2 == b))

/-- `sample::signed_bits`, forms/read-3.cc:12 -/
def sample.signed_bits (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let s : Ptr ← alloc size_of_sample_Sg -- :12
  let t1 : Int32 := (inBits 3 n')
  storeBits 0 3 (s +ₚ at_sample_Sg_a) t1
  let t2 : Int32 ← negate n'
  let t3 : Int32 := (inBits 5 t2)
  storeBits 3 5 (s +ₚ at_sample_Sg_b) t3
  let t4 : Int32 ← loadBits Int32 0 3 (s +ₚ at_sample_Sg_a)
  let t5 : Int32 ← mul t4 (100 : Int32)
  let t6 : Int32 ← loadBits Int32 3 5 (s +ₚ at_sample_Sg_b)
  let t7 : Int32 ← add t5 t6
  return t7

/-- `sample::own_name`, forms/read-3.cc:11 -/
def sample.own_name (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  missing "`Pool::abs`" -- :11

/-- `sample::switch_init`, forms/read-3.cc:10 -/
def sample.switch_init (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut x : Int32 := (default : Int32) -- :10
  let t1 : Int32 ← add n' (1 : Int32)
  let t2 : Int32 := t1
  x := t2
  let t3 : Int32 := x
  if t3 == (2 : Int32) then
    return (20 : Int32)
  else if t3 == (3 : Int32) then
    return (30 : Int32)
  return (0 : Int32)

/-- `sample::list_new`, forms/read-3.cc:9 -/
def sample.list_new (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Nat := (toInt (cast UInt64 n')).toNat -- :9
  let t2 : Ptr ← alloc (t1 * 4)
  store t2 (1 : Int32)
  store (t2 +ₚ 4) (2 : Int32)
  let mut t3' : Nat := 0
  for _ in Rounds.mk do
    if t3' ≥ (t1 - 2) then
      break
    let t3 : Nat := t3'
    let t4 : Ptr ← forward t2 (t3 + 2 : Nat) 4
    store t4 (0 : Int32)
    t3' := t3' + 1
  let mut p : Ptr := t2
  let t5 : Ptr ← forward p (toInt (0 : Int32)) 4
  let t6 : Int32 ← load Int32 t5
  let t7 : Int32 ← mul t6 (100 : Int32)
  let t8 : Ptr ← forward p (toInt (1 : Int32)) 4
  let t9 : Int32 ← load Int32 t8
  let t10 : Int32 ← mul t9 (10 : Int32)
  let t11 : Int32 ← add t7 t10
  let t12 : Int32 ← sub n' (1 : Int32)
  let t13 : Ptr ← forward p (toInt t12) 4
  let t14 : Int32 ← load Int32 t13
  let t15 : Int32 ← add t11 t14
  let mut r : Int32 := t15
  let t16 : Ptr := p
  if t16 != Ptr.null then
    free t16
  return r

/-- `sample::case_variable`, forms/read-3.cc:8 :8 -/
def sample.case_variable.loop_8 (t1 : Int32) (y₀ : Int32) (on₀ : Bool) : M (Option Int32 × Int32 × Bool) := do
  let mut y : Int32 := y₀
  let mut on : Bool := on₀
  let mut back : Option Int32 := none
  for _ in Rounds.mk do -- :8
    if on || t1 == (1 : Int32) then
      on := true
      let t2 : Int32 := (5 : Int32)
      y := t2
      back := some y
      break
    if on || t1 == (2 : Int32) then
      on := true
      let t3 : Int32 := (7 : Int32)
      y := t3
      back := some y
      break
    break
  return (back, y, on)

/-- `sample::case_variable`, forms/read-3.cc:8 -/
def sample.case_variable (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 := n' -- :8
  let mut y : Int32 := (default : Int32)
  let mut on : Bool := false
  let loop_8 : (Option Int32 × Int32 × Bool) ← sample.case_variable.loop_8 t1 y on -- :8
  y := loop_8.2.1
  on := loop_8.2.2
  if let some answer := loop_8.1 then
    return answer
  return (0 : Int32)

/-- `sample::nothrow_new`, forms/read-3.cc:7 -/
def sample.nothrow_new : M Int32 := do
  let t1 : Ptr ← alloc 4 -- :7
  store t1 (5 : Int32)
  let mut p : Ptr := t1
  let t2 : Int32 ← load Int32 p
  let mut r : Int32 := t2
  let t3 : Ptr := p
  if t3 != Ptr.null then
    free t3
  return r

/-- `a virtual call`, made here -/
def called.virtual_f_8030 (object : Ptr) (a0 : Int32) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 0 then
    return (← sample.Vd.f object a0)
  if t0 == Ptr.code 1 then
    return (← sample.Vb.f object a0)
  undefined "a virtual function of an object that has none"

/-- `a virtual call`, made here -/
def called.virtual_f_8055 (object : Ptr) (a0 : Int32) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 0 then
    return (← sample.Vd.f object a0)
  undefined "a virtual function of an object that has none"

/-- One that is too deep never ends. -/
def never : Through where
  virtual_f_8030 _ _ := stop .forever
  virtual_f_8055 _ _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (through : Thunk Through) : Through where
  virtual_f_8030 a0 a1 := called.virtual_f_8030 a0 a1
  virtual_f_8055 a0 a1 := called.virtual_f_8055 a0 a1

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
  ("nothrow_new", do return shown (← sample.nothrow_new), "0 5"),
  ("case_variable 1", do return shown (← sample.case_variable (1 : Int32)), "0 5"),
  ("case_variable 2", do return shown (← sample.case_variable (2 : Int32)), "0 7"),
  ("list_new 5", do return shown (← sample.list_new (5 : Int32)), "0 120"),
  ("switch_init 1", do return shown (← sample.switch_init (1 : Int32)), "0 20"),
  ("switch_init 2", do return shown (← sample.switch_init (2 : Int32)), "0 30"),
  ("own_name 3", do return shown (← sample.own_name (3 : Int32)), "missing"),
  ("signed_bits 5", do return shown (← sample.signed_bits (5 : Int32)), "0 -305"),
  ("atomic_pointer", do return shown (← sample.atomic_pointer), "0 1"),
  ("atomic_exchange", do return shown (← sample.atomic_exchange), "0 21"),
  ("no_this", do return shown (← sample.no_this), "0 4"),
  ("bool_flag", do return shown (← sample.bool_flag), "0 0"),
  ("three_bits", do return shown (← sample.three_bits), "0 301"),
  ("step_compound", do return shown (← sample.step_compound), "0 11"),
  ("through_base", do return shown (← sample.through_base through), "0 22"),
  ("conversions 200", do return shown (← sample.conversions (200 : Int32)), "0 144"),
  ("comma_order", do return shown (← sample.comma_order), "0 4"),
  ("cond_class 1", do return shown (← sample.cond_class (1 : Int32)), "0 1"),
  ("cond_class 0", do return shown (← sample.cond_class (0 : Int32)), "0 2"),
  ("short_circuit 0", do return shown (← sample.short_circuit (0 : Int32)), "0 100"),
  ("short_circuit 5", do return shown (← sample.short_circuit (5 : Int32)), "0 11"),
  ("zeroed", do return shown (← sample.zeroed), "0 0"),
  ("down_null", do return shown (← sample.down_null), "0 1"),
  ("down_second_null", do return shown (← sample.down_second_null), "0 1"),
  ("ref_null_base 0", do return shown (← sample.ref_null_base (0 : Int32)), "0 0"),
  ("ref_null_base 1", do return shown (← sample.ref_null_base (1 : Int32)), "0 6")]

/-- spec 021 FR25: each call gives what the program gives that clang makes of the file. -/
def are_as_compiled : Bool := calls.all fun (_, call, wanted) => given variables begin call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.Read3Test
