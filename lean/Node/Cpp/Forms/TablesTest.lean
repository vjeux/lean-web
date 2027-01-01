import Node.Cpp.Std.All

/-! `crates/node-source/tests/forms/tables.cc`, as `cargo run -p node-source -- forms` makes it: change that file or its calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.TablesTest

open Node.Cpp

local instance : Surroundings := alone

/-- How many bytes a `std::array` has. -/
@[simp] abbrev size_of_std_array_int_4 : Nat := 16

/-- The place of `std::array::__elems_`. -/
@[simp] abbrev at_std_array_int_4___elems : Nat := 0

/-- How many bytes a `std::array` has. -/
@[simp] abbrev size_of_std_array_unsigned_char_16 : Nat := 16

/-- The place of `std::array::__elems_`. -/
@[simp] abbrev at_std_array_unsigned_char_16___elems : Nat := 0

/-- How many bytes a `std::array` has. -/
@[simp] abbrev size_of_std_array_char_4 : Nat := 4

/-- The place of `std::array::__elems_`. -/
@[simp] abbrev at_std_array_char_4___elems : Nat := 0

/-- How many bytes a `std::array` has. -/
@[simp] abbrev size_of_std_array_array_3 : Nat := 12

/-- The place of `std::array::__elems_`. -/
@[simp] abbrev at_std_array_array_3___elems : Nat := 0

/-- How many bytes a `std::array` has. -/
@[simp] abbrev size_of_std_array_int_3 : Nat := 12

/-- The place of `std::array::__elems_`. -/
@[simp] abbrev at_std_array_int_3___elems : Nat := 0

/-- How many bytes a `std::array` has. -/
@[simp] abbrev size_of_std_array_int_2 : Nat := 8

/-- The place of `std::array::__elems_`. -/
@[simp] abbrev at_std_array_int_2___elems : Nat := 0

/-- How many bytes a `` has. -/
@[simp] abbrev size_of_ : Nat := 1

/-- How many bytes a `sample::` has. -/
@[simp] abbrev size_of_sample_3 : Nat := 1

/-- How many bytes a `sample::` has. -/
@[simp] abbrev size_of_sample_2 : Nat := 1

/-- How many bytes a `sample::inner::` has. -/
@[simp] abbrev size_of_sample_inner : Nat := 1

/-- How many bytes a `sample::inner::` has. -/
@[simp] abbrev size_of_sample_inner_2 : Nat := 1

/-- How many bytes a `sample::(anonymous namespace)::` has. -/
@[simp] abbrev size_of_sample_unnamed : Nat := 1

/-- How many bytes a `sample::Holder::` has. -/
@[simp] abbrev size_of_sample_Holder : Nat := 1

/-- How many bytes a `sample::Holder::` has. -/
@[simp] abbrev size_of_sample_Holder_2 : Nat := 1

/-- How many bytes a `sample::` has. -/
@[simp] abbrev size_of_sample : Nat := 1

/-- How many bytes a `sample::by_local_lambda::` has. -/
@[simp] abbrev size_of_sample_by_local_lambda : Nat := 1

/-- How many bytes a `sample::by_static_of_a_function::` has. -/
@[simp] abbrev size_of_sample_by_static_of_a_function : Nat := 1

/-- The variables of the program, and its texts. -/
def variables : Store := #[
  Node.Cpp.zeros size_of_std_array_int_3,
  Node.Cpp.zeros 4,
  Node.Cpp.zeros size_of_std_array_int_2,
  Node.Cpp.zeros 4,
  Node.Cpp.zeros size_of_std_array_int_3,
  Node.Cpp.zeros size_of_std_array_int_3,
  Node.Cpp.zeros size_of_std_array_array_3,
  Node.Cpp.zeros size_of_std_array_unsigned_char_16,
  Node.Cpp.zeros size_of_std_array_int_4
]

/-- `std::array::operator[]`, array:272 -/
def std.array_int_3.operatorAt_272 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := Std.Element.plain 4 "Int32") (N := 3) this a0)

/-- `std::array::operator[]`, array:272 -/
def std.array_int_2.operatorAt_272 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := Std.Element.plain 4 "Int32") (N := 2) this a0)

/-- `std::array::operator[]`, array:272 -/
def std.array_char_4.operatorAt_272 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := Std.Element.plain 1 "Int8") (N := 4) this a0)

/-- `std::array::operator[]`, array:272 -/
def std.array_unsigned_char_16.operatorAt_272 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := Std.Element.plain 1 "UInt8") (N := 16) this a0)

/-- `std::array::operator[]`, array:272 -/
def std.array_int_4.operatorAt_272 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := Std.Element.plain 4 "Int32") (N := 4) this a0)

/-- `std::array::operator[]`, array:268 -/
def std.array_int_3.operatorAt_268 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := Std.Element.plain 4 "Int32") (N := 3) this a0)

/-- `std::array::operator=`, array:175 -/
def std.array_char_4.operatorIs_175 (this : Ptr) (unnamed' : Ptr) : M Ptr := do
  let t1 : Ptr ← Library.memcpy (this +ₚ at_std_array_char_4___elems) (unnamed' +ₚ at_std_array_char_4___elems) (4 : UInt64) -- :175
  return this

/-- `std::array::operator[]`, array:268 -/
def std.array_unsigned_char_16.operatorAt_268 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := Std.Element.plain 1 "UInt8") (N := 16) this a0)

/-- `std::array::operator[]`, array:268 -/
def std.array_int_4.operatorAt_268 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := Std.Element.plain 4 "Int32") (N := 4) this a0)

/-- `std::array`, as an element -/
def element_std_array_char_4 : Std.Element :=
  Std.Element.mk size_of_std_array_char_4 true (fun p => zero size_of_std_array_char_4 p) (fun p q => copy size_of_std_array_char_4 p q) (fun p q => copy size_of_std_array_char_4 p q) (fun p q => copy size_of_std_array_char_4 p q) (fun p q => copy size_of_std_array_char_4 p q) (fun _ => pure ())

/-- `std::array::operator[]`, array:272 -/
def std.array_array_3.operatorAt_272 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := element_std_array_char_4) (N := 3) this a0)

/-- `std::array::operator[]`, array:268 -/
def std.array_array_3.operatorAt_268 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := element_std_array_char_4) (N := 3) this a0)

/-- `sample::by_static_of_a_function`, forms/tables.cc:66 -/
def sample.by_static_of_a_function (i : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let t1 : Ptr ← std.array_int_3.operatorAt_272 (Ptr.to 0 0) (cast UInt64 i') -- :72
  let t2 : Int32 ← load Int32 t1
  return t2

/-- `sample::by_local_lambda::::operator()`, forms/tables.cc:63 -/
def sample.by_local_lambda.operatorCall (this : Ptr) (k' : Int32) : M Int32 := do
  let mut k'2 : Int32 := k'
  let t1 : Int32 ← add k'2 (1 : Int32) -- :63
  return t1

/-- `sample::by_local_lambda`, forms/tables.cc:62 -/
def sample.by_local_lambda (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let f : Ptr ← alloc size_of_sample_by_local_lambda -- :63
  let t1 : Int32 ← sample.by_local_lambda.operatorCall f n' -- :64
  let t2 : Int32 ← sample.by_local_lambda.operatorCall f (2 : Int32)
  let t3 : Int32 ← add t1 t2
  return t3

/-- `sample::by_function`, forms/tables.cc:61 -/
def sample.by_function : M Int32 := do
  let t1 : Int32 ← add (49 : Int32) (9 : Int32) -- :61
  return t1

/-- `sample::needs_another`, forms/tables.cc:60 -/
def sample.needs_another : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 1 0) -- :60
  return t1

/-- `sample::of_a_class`, forms/tables.cc:59 -/
def sample.of_a_class (i : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let t1 : Ptr ← std.array_int_2.operatorAt_272 (Ptr.to 2 0) (cast UInt64 i') -- :59
  let t2 : Int32 ← load Int32 t1
  let t3 : Int32 ← load Int32 (Ptr.to 3 0)
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::(anonymous namespace)::::operator()`, forms/tables.cc:41 :41 -/
def sample.unnamed.operatorCall.loop_41 (n₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut n : Int32 := n₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :41
    if !(decide (i < (6 : Int32))) then
      break
    let t1 : Int32 ← mul n i
    let t2 : Int32 := t1
    n := t2
    let t3 : Int32 := i
    let t4 : Int32 ← add t3 (1 : Int32)
    let t5 : Int32 := t4
    i := t5
  return (n, i)

/-- `sample::(anonymous namespace)::::operator()`, forms/tables.cc:41 -/
def sample.unnamed.operatorCall (this : Ptr) : M Int32 := do
  let mut n : Int32 := (1 : Int32) -- :41
  let mut i : Int32 := (1 : Int32)
  let loop_41 : (Int32 × Int32) ← sample.unnamed.operatorCall.loop_41 n i -- :41
  n := loop_41.1
  i := loop_41.2
  return n

/-- `sample::alone`, forms/tables.cc:41 -/
def sample.alone : M Int32 := do
  let t1 : Ptr ← alloc size_of_sample_unnamed
  let t2 : Int32 ← sample.unnamed.operatorCall t1
  return t2

/-- `sample::number_alone`, forms/tables.cc:58 -/
def sample.number_alone : M Int32 := do
  let t1 : Int32 ← sample.alone -- :58
  return t1

/-- `sample::two_on_a_line`, forms/tables.cc:57 -/
def sample.two_on_a_line (i : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let t1 : Ptr ← std.array_int_3.operatorAt_272 (Ptr.to 4 0) (cast UInt64 i') -- :57
  let t2 : Int32 ← load Int32 t1
  let t3 : Int32 ← mul t2 (10 : Int32)
  let t4 : Ptr ← std.array_int_3.operatorAt_272 (Ptr.to 5 0) (cast UInt64 i')
  let t5 : Int32 ← load Int32 t4
  let t6 : Int32 ← add t3 t5
  return t6

/-- `sample::second`, forms/tables.cc:56 -/
def sample.second (i : Int32) (k' : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let mut k'2 : Int32 := k'
  let t1 : Ptr ← std.array_array_3.operatorAt_272 (Ptr.to 6 0) (cast UInt64 i') -- :56
  let t2 : Ptr ← std.array_char_4.operatorAt_272 t1 (cast UInt64 k'2)
  let t3 : Int8 ← load Int8 t2
  return (cast Int32 t3)

/-- `sample::table`, forms/tables.cc:55 -/
def sample.table (i : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let t1 : Ptr ← std.array_unsigned_char_16.operatorAt_272 (Ptr.to 7 0) (cast UInt64 i') -- :55
  let t2 : UInt8 ← load UInt8 t1
  return (cast Int32 t2)

/-- `sample::outside_table`, forms/tables.cc:54 -/
def sample.outside_table (i : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let t1 : Ptr ← std.array_int_4.operatorAt_272 (Ptr.to 8 0) (cast UInt64 i') -- :54
  let t2 : Int32 ← load Int32 t1
  return t2

/-- `sample::by_static_of_a_function::::operator()`, forms/tables.cc:67 :69 -/
def sample.by_static_of_a_function.operatorCall.loop_69 (result : Ptr) (k'₀ : Int32) : M Int32 := do
  let mut k' : Int32 := k'₀
  for _ in Rounds.mk do -- :69
    if !(decide (k' < (3 : Int32))) then
      break
    let t1 : Int32 ← add (100 : Int32) k'
    let t2 : Ptr ← std.array_int_3.operatorAt_268 result (cast UInt64 k')
    let t3 : Int32 := t1
    store t2 t3
    let t4 : Int32 := k'
    let t5 : Int32 ← add t4 (1 : Int32)
    let t6 : Int32 := t5
    k' := t6
  return k'

/-- `sample::by_static_of_a_function::::operator()`, forms/tables.cc:67 -/
def sample.by_static_of_a_function.operatorCall (result : Ptr) (this : Ptr) : M Unit := do
  zero 12 (result +ₚ at_std_array_int_3___elems) -- :68
  let mut k' : Int32 := (0 : Int32) -- :69
  let loop_69 : Int32 ← sample.by_static_of_a_function.operatorCall.loop_69 result k' -- :69
  k' := loop_69
  return () -- :70

/-- `sample::::operator()`, forms/tables.cc:50 -/
def sample.operatorCall (this : Ptr) : M Int32 := do
  let t1 : Ptr ← std.array_unsigned_char_16.operatorAt_272 (Ptr.to 7 0) (cast UInt64 (4 : Int32)) -- :50
  let t2 : UInt8 ← load UInt8 t1
  let t3 : Ptr ← std.array_int_3.operatorAt_272 (Ptr.to 5 0) (cast UInt64 (1 : Int32))
  let t4 : Int32 ← load Int32 t3
  let t5 : Int32 ← add (cast Int32 t2) t4
  return t5

/-- `sample::Holder::::operator()`, forms/tables.cc:45 -/
def sample.Holder.operatorCall (result : Ptr) (this : Ptr) : M Unit := do
  store (result +ₚ at_std_array_int_2___elems) (11 : Int32) -- :45
  store ((result +ₚ at_std_array_int_2___elems) +ₚ 4) (12 : Int32)
  return ()

/-- `sample::Holder::::operator()`, forms/tables.cc:46 :46 -/
def sample.Holder.operatorCall_2.loop_46 (n₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut n : Int32 := n₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :46
    if !(decide (i < (5 : Int32))) then
      break
    let t1 : Int32 ← add n i
    let t2 : Int32 := t1
    n := t2
    let t3 : Int32 := i
    let t4 : Int32 ← add t3 (1 : Int32)
    let t5 : Int32 := t4
    i := t5
  return (n, i)

/-- `sample::Holder::::operator()`, forms/tables.cc:46 -/
def sample.Holder.operatorCall_2 (this : Ptr) : M Int32 := do
  let mut n : Int32 := (0 : Int32) -- :46
  let mut i : Int32 := (0 : Int32)
  let loop_46 : (Int32 × Int32) ← sample.Holder.operatorCall_2.loop_46 n i -- :46
  n := loop_46.1
  i := loop_46.2
  return n

/-- `sample::inner::::operator()`, forms/tables.cc:37 -/
def sample.inner.operatorCall (result : Ptr) (this : Ptr) : M Unit := do
  store (result +ₚ at_std_array_int_3___elems) (4 : Int32) -- :37
  store ((result +ₚ at_std_array_int_3___elems) +ₚ 4) (5 : Int32)
  store ((result +ₚ at_std_array_int_3___elems) +ₚ 8) (6 : Int32)
  return ()

/-- `sample::inner::::operator()`, forms/tables.cc:37 -/
def sample.inner.operatorCall_2 (result : Ptr) (this : Ptr) : M Unit := do
  store (result +ₚ at_std_array_int_3___elems) (7 : Int32) -- :37
  store ((result +ₚ at_std_array_int_3___elems) +ₚ 4) (8 : Int32)
  store ((result +ₚ at_std_array_int_3___elems) +ₚ 8) (9 : Int32)
  return ()

/-- `sample::::operator()`, forms/tables.cc:21 :23 -/
def sample.operatorCall_2.loop_23 (result : Ptr) (i₀ : UInt8) : M UInt8 := do
  let mut i : UInt8 := i₀
  for _ in Rounds.mk do -- :23
    if !(decide ((cast Int32 i) < (3 : Int32))) then
      break
    let t1 : Int32 := (cast Int32 i) -- :24
    if t1 == (1 : Int32) then
      let t2 : Ptr ← alloc size_of_std_array_char_4 -- :26
      store (t2 +ₚ at_std_array_char_4___elems) (37 : Int8)
      store ((t2 +ₚ at_std_array_char_4___elems) +ₚ 1) (50 : Int8)
      store ((t2 +ₚ at_std_array_char_4___elems) +ₚ 2) (48 : Int8)
      store ((t2 +ₚ at_std_array_char_4___elems) +ₚ 3) (cast Int8 (0 : Int32))
      let t3 : Ptr ← std.array_array_3.operatorAt_268 result (cast UInt64 i)
      let t4 : Ptr ← std.array_char_4.operatorIs_175 t3 t2
    else
      let t5 : Ptr ← alloc size_of_std_array_char_4 -- :29
      let t6 : Int32 ← add (cast Int32 (97 : Int8)) (cast Int32 i)
      store (t5 +ₚ at_std_array_char_4___elems) (cast Int8 t6)
      store ((t5 +ₚ at_std_array_char_4___elems) +ₚ 1) (cast Int8 (0 : Int32))
      store ((t5 +ₚ at_std_array_char_4___elems) +ₚ 2) (cast Int8 (0 : Int32))
      store ((t5 +ₚ at_std_array_char_4___elems) +ₚ 3) (cast Int8 (0 : Int32))
      let t7 : Ptr ← std.array_array_3.operatorAt_268 result (cast UInt64 i)
      let t8 : Ptr ← std.array_char_4.operatorIs_175 t7 t5
    let t9 : UInt8 := i
    let t10 : Int32 ← add (cast Int32 t9) (1 : Int32)
    let t11 : UInt8 := (cast UInt8 t10)
    i := t11
  return i

/-- `sample::::operator()`, forms/tables.cc:21 -/
def sample.operatorCall_2 (result : Ptr) (this : Ptr) : M Unit := do
  zero 4 ((result +ₚ at_std_array_array_3___elems) +ₚ at_std_array_char_4___elems) -- :22
  zero 4 (((result +ₚ at_std_array_array_3___elems) +ₚ 4) +ₚ at_std_array_char_4___elems)
  zero 4 (((result +ₚ at_std_array_array_3___elems) +ₚ 8) +ₚ at_std_array_char_4___elems)
  let mut i : UInt8 := (cast UInt8 (0 : Int32)) -- :23
  let loop_23 : UInt8 ← sample.operatorCall_2.loop_23 result i -- :23
  i := loop_23
  return () -- :33

/-- `sample::::operator()`, forms/tables.cc:14 :16 -/
def sample.operatorCall_3.loop_16 (result : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :16
    if !(decide (i < (16 : Int32))) then
      break
    let t1 : Ptr ← std.array_unsigned_char_16.operatorAt_268 result (cast UInt64 i)
    let t2 : UInt8 := (cast UInt8 (255 : Int32))
    store t1 t2
    let t3 : Int32 := i
    let t4 : Int32 ← add t3 (1 : Int32)
    let t5 : Int32 := t4
    i := t5
  return i

/-- `sample::::operator()`, forms/tables.cc:14 :17 -/
def sample.operatorCall_3.loop_17 (result : Ptr) (i'₀ : Int32) : M Int32 := do
  let mut i' : Int32 := i'₀
  for _ in Rounds.mk do -- :17
    if !(decide (i' ≤ (5 : Int32))) then
      break
    let t6 : Int32 ← mul i' (2 : Int32)
    let t7 : Ptr ← std.array_unsigned_char_16.operatorAt_268 result (cast UInt64 i')
    let t8 : UInt8 := (cast UInt8 t6)
    store t7 t8
    let t9 : Int32 := i'
    let t10 : Int32 ← add t9 (1 : Int32)
    let t11 : Int32 := t10
    i' := t11
  return i'

/-- `sample::::operator()`, forms/tables.cc:14 -/
def sample.operatorCall_3 (result : Ptr) (this : Ptr) : M Unit := do
  zero 16 (result +ₚ at_std_array_unsigned_char_16___elems) -- :15
  let mut i : Int32 := (0 : Int32) -- :16
  let loop_16 : Int32 ← sample.operatorCall_3.loop_16 result i -- :16
  i := loop_16
  let mut i' : Int32 := (3 : Int32) -- :17
  let loop_17 : Int32 ← sample.operatorCall_3.loop_17 result i' -- :17
  i' := loop_17
  return () -- :18

/-- `operator()`, forms/tables.cc:6 :8 -/
def operatorCall.loop_8 (result : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :8
    if !(decide (i < (4 : Int32))) then
      break
    let t1 : Int32 ← mul i i
    let t2 : Int32 ← add t1 (1 : Int32)
    let t3 : Ptr ← std.array_int_4.operatorAt_268 result (cast UInt64 i)
    let t4 : Int32 := t2
    store t3 t4
    let t5 : Int32 := i
    let t6 : Int32 ← add t5 (1 : Int32)
    let t7 : Int32 := t6
    i := t7
  return i

/-- `operator()`, forms/tables.cc:6 -/
def operatorCall (result : Ptr) (this : Ptr) : M Unit := do
  zero 16 (result +ₚ at_std_array_int_4___elems) -- :7
  let mut i : Int32 := (0 : Int32) -- :8
  let loop_8 : Int32 ← operatorCall.loop_8 result i -- :8
  i := loop_8
  return () -- :9

/-- `own`, made here -/
def begin_own : M Unit := do
  let t1 : Ptr ← alloc size_of_sample_by_static_of_a_function
  sample.by_static_of_a_function.operatorCall (Ptr.to 0 0) t1

/-- `from_table`, made here -/
def begin_from_table : M Unit := do
  let t1 : Ptr ← alloc size_of_sample
  let t2 : Int32 ← sample.operatorCall t1
  store (Ptr.to 1 0) t2

/-- `own`, made here -/
def begin_own_2 : M Unit := do
  let t1 : Ptr ← alloc size_of_sample_Holder
  sample.Holder.operatorCall (Ptr.to 2 0) t1

/-- `counted`, made here -/
def begin_counted : M Unit := do
  let t1 : Ptr ← alloc size_of_sample_Holder_2
  let t2 : Int32 ← sample.Holder.operatorCall_2 t1
  store (Ptr.to 3 0) t2

/-- `beside`, made here -/
def begin_beside : M Unit := do
  let t1 : Ptr ← alloc size_of_sample_inner
  sample.inner.operatorCall (Ptr.to 4 0) t1

/-- `after`, made here -/
def begin_after : M Unit := do
  let t1 : Ptr ← alloc size_of_sample_inner_2
  sample.inner.operatorCall_2 (Ptr.to 5 0) t1

/-- `of_two`, made here -/
def begin_of_two : M Unit := do
  let t1 : Ptr ← alloc size_of_sample_2
  sample.operatorCall_2 (Ptr.to 6 0) t1

/-- `kTable`, made here -/
def begin_kTable : M Unit := do
  let t1 : Ptr ← alloc size_of_sample_3
  sample.operatorCall_3 (Ptr.to 7 0) t1

/-- `outside_of_all`, made here -/
def begin_outside_of_all : M Unit := do
  let t1 : Ptr ← alloc size_of_
  operatorCall (Ptr.to 8 0) t1

/-- What is done before `main`. -/
def begin : M Unit := do
  begin_outside_of_all
  begin_kTable
  begin_of_two
  begin_beside
  begin_after
  begin_own_2
  begin_counted
  begin_from_table
  begin_own
  pure ()

/-- The calls, each with what the compiled program gives. -/
def calls : List (String × M String × String) := [
  ("outside_table 0", do return shown (← sample.outside_table (0 : Int32)), "0 1"),
  ("outside_table 3", do return shown (← sample.outside_table (3 : Int32)), "0 10"),
  ("table 0", do return shown (← sample.table (0 : Int32)), "0 255"),
  ("table 3", do return shown (← sample.table (3 : Int32)), "0 6"),
  ("table 5", do return shown (← sample.table (5 : Int32)), "0 10"),
  ("table 15", do return shown (← sample.table (15 : Int32)), "0 255"),
  ("second 0 0", do return shown (← sample.second (0 : Int32) (0 : Int32)), "0 97"),
  ("second 1 0", do return shown (← sample.second (1 : Int32) (0 : Int32)), "0 37"),
  ("second 1 2", do return shown (← sample.second (1 : Int32) (2 : Int32)), "0 48"),
  ("second 2 0", do return shown (← sample.second (2 : Int32) (0 : Int32)), "0 99"),
  ("second 2 3", do return shown (← sample.second (2 : Int32) (3 : Int32)), "0 0"),
  ("two_on_a_line 0", do return shown (← sample.two_on_a_line (0 : Int32)), "0 47"),
  ("two_on_a_line 2", do return shown (← sample.two_on_a_line (2 : Int32)), "0 69"),
  ("number_alone", do return shown (← sample.number_alone), "0 120"),
  ("of_a_class 0", do return shown (← sample.of_a_class (0 : Int32)), "0 21"),
  ("of_a_class 1", do return shown (← sample.of_a_class (1 : Int32)), "0 22"),
  ("needs_another", do return shown (← sample.needs_another), "0 16"),
  ("by_function", do return shown (← sample.by_function), "0 58"),
  ("by_local_lambda 4", do return shown (← sample.by_local_lambda (4 : Int32)), "0 8"),
  ("by_static_of_a_function 0", do return shown (← sample.by_static_of_a_function (0 : Int32)), "0 100"),
  ("by_static_of_a_function 2", do return shown (← sample.by_static_of_a_function (2 : Int32)), "0 102")]

/-- spec 021 FR25: each call gives what the program gives that clang makes of the file. -/
def are_as_compiled : Bool := calls.all fun (_, call, wanted) => given variables begin call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.TablesTest
