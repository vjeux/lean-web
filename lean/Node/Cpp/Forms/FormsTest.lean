import Node.Cpp.Std.All

/-! `crates/node-source/tests/forms/forms.cc`, as `cargo run -p node-source -- forms` makes it: change that file or its calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.FormsTest

open Node.Cpp

local instance : Surroundings := alone

/-- How many bytes a `std::_CmpUnspecifiedParam` has. -/
@[simp] abbrev size_of_std_CmpUnspecifiedParam : Nat := 1

/-- How many bytes a `std::strong_ordering` has. -/
@[simp] abbrev size_of_std_strong_ordering : Nat := 1

/-- How many bytes a `sample::local_struct::P` has. -/
@[simp] abbrev size_of_sample_local_struct_P : Nat := 8

/-- The place of `sample::local_struct::P::a`. -/
@[simp] abbrev at_local_struct_P_a : Nat := 0

/-- The place of `sample::local_struct::P::b`. -/
@[simp] abbrev at_local_struct_P_b : Nat := 4

/-- How many bytes a `sample::Holder` has. -/
@[simp] abbrev size_of_sample_Holder : Nat := 4

/-- The place of `sample::Holder::n`. -/
@[simp] abbrev at_sample_Holder_n : Nat := 0

/-- How many bytes a `sample::Holder::copy::` has. -/
@[simp] abbrev size_of_sample_Holder_copy_ : Nat := 4

/-- How many bytes a `sample::Holder::same::` has. -/
@[simp] abbrev size_of_sample_Holder_same : Nat := 8

/-- How many bytes a `sample::lambda_keeps::` has. -/
@[simp] abbrev size_of_sample_lambda_keeps : Nat := 4

/-- How many bytes a `sample::lambda_by_reference::` has. -/
@[simp] abbrev size_of_sample_lambda_by_reference : Nat := 8

/-- How many bytes a `sample::lambda_value_at_capture::` has. -/
@[simp] abbrev size_of_sample_lambda_value_at_capture : Nat := 4

/-- How many bytes a `sample::Held` has. -/
@[simp] abbrev size_of_sample_Held_2 : Nat := 16

/-- The place of `sample::Held::f`. -/
@[simp] abbrev at_sample_Held_f_2 : Nat := 0

/-- The place of `sample::Held::n`. -/
@[simp] abbrev at_sample_Held_n_2 : Nat := 8

/-- How many bytes a `sample::Held` has. -/
@[simp] abbrev size_of_sample_Held : Nat := 24

/-- The place of `sample::Held::f`. -/
@[simp] abbrev at_sample_Held_f : Nat := 0

/-- The place of `sample::Held::n`. -/
@[simp] abbrev at_sample_Held_n : Nat := 16

/-- How many bytes a `sample::Keeper` has. -/
@[simp] abbrev size_of_sample_Keeper : Nat := 16

/-- The place of `sample::Keeper::a`. -/
@[simp] abbrev at_sample_Keeper_a : Nat := 0

/-- The place of `sample::Keeper::other`. -/
@[simp] abbrev at_sample_Keeper_other : Nat := 8

/-- How many bytes a `sample::Keeper::held_this::` has. -/
@[simp] abbrev size_of_sample_Keeper_held_this : Nat := 8

/-- How many bytes a `sample::lambda_moved_with_a_reference::` has. -/
@[simp] abbrev size_of_sample_lambda_moved_with_a_reference : Nat := 16

/-- How many bytes a `sample::lambda_copied_with_a_reference::` has. -/
@[simp] abbrev size_of_sample_lambda_copied_with_a_reference : Nat := 8

/-- How many bytes a `sample::lambda_as_pointer::` has. -/
@[simp] abbrev size_of_sample_lambda_as_pointer : Nat := 1

/-- How many bytes a `sample::lambda_handed_over::` has. -/
@[simp] abbrev size_of_sample_lambda_handed_over : Nat := 1

/-- How many bytes a `sample::Two` has. -/
@[simp] abbrev size_of_sample_Two : Nat := 8

/-- The place of `sample::Two::a`. -/
@[simp] abbrev at_sample_Two_a : Nat := 0

/-- The place of `sample::Two::b`. -/
@[simp] abbrev at_sample_Two_b : Nat := 4

/-- How many bytes a `sample::lambda_gives_an_object::` has. -/
@[simp] abbrev size_of_sample_lambda_gives_an_object : Nat := 1

/-- How many bytes a `sample::lambda_of_any_type::` has. -/
@[simp] abbrev size_of_sample_lambda_of_any_type : Nat := 1

/-- How many bytes a `sample::lambda_of_any_type::` has. -/
@[simp] abbrev size_of_sample_lambda_of_any_type_2 : Nat := 1

/-- The variables of the program, and its texts. -/
def variables : Store := #[
  Node.Cpp.numbers 1 1 [0],
  Node.Cpp.numbers 3 1 [65, 56, 0],
  Node.Cpp.numbers 3 1 [92, 110, 0],
  Node.Cpp.numbers 6 2 [97, 8364, 0]
]

/-- `sample::kPlum`, forms/forms.cc:98 -/
@[simp] abbrev sample.kPlum : UInt8 := (254 : UInt8)

/-- `sample::local_enum::kB`, forms/forms.cc:21 -/
@[simp] abbrev sample.local_enum.kB : UInt32 := (5 : UInt32)

/-- The calls that a pointer or an object decides. -/
structure Through where
  byPointer_Int32_Int32 : Ptr → Int32 → M Int32
  byPointer_Int32_Int32_Int32 : Ptr → Int32 → Int32 → M Int32
  byPointer_Int64_Int64 : Ptr → Int64 → M Int64
  byPointer_Ptr_Ptr_Int32_Unit : Ptr → Ptr → Ptr → Int32 → M Unit
  byPointer_Ptr_Unit : Ptr → Ptr → M Unit

/-- `sample::aligned_size`, forms/forms.cc:103 -/
def sample.aligned_size : M Int32 := do
  return (cast Int32 (16 : UInt64)) -- :103

/-- `sample::union_size`, forms/forms.cc:102 -/
def sample.union_size : M Int32 := do
  return (cast Int32 (8 : UInt64)) -- :102

/-- `sample::class_size`, forms/forms.cc:101 -/
def sample.class_size : M Int32 := do
  return (cast Int32 ((((1 : UInt64) * (cast UInt64 (100 : Int32))) + ((2 : UInt64) * (cast UInt64 (10 : Int32)))) + (4 : UInt64))) -- :101

/-- `sample::offset`, forms/forms.cc:100 -/
def sample.offset : M Int32 := do
  missing "offsetof `o`" -- :100

/-- `sample::kSome`, forms/forms.cc:97 -/
def sample.kSome : M Int32 := do
  let t1 : Int32 ← mul (3 : Int32) (4 : Int32)
  let t2 : Int32 ← add t1 (1 : Int32)
  return t2

/-- `sample::constants`, forms/forms.cc:99 -/
def sample.constants : M Int32 := do
  let t1 : Int32 ← sample.kSome -- :99
  let t2 : Int32 ← mul t1 (1000 : Int32)
  let t3 : Int32 ← add t2 (cast Int32 sample.kPlum)
  return t3

/-- `sample::overloaded`, forms/forms.cc:90 -/
def sample.overloaded (unnamed' : Int32) : M Int32 := do
  let mut unnamed'2 : Int32 := unnamed'
  return (1 : Int32) -- :90

/-- `sample::overloaded`, forms/forms.cc:91 -/
def sample.overloaded_2 (unnamed' : Double) : M Int32 := do
  let mut unnamed'2 : Double := unnamed'
  return (2 : Int32) -- :91

/-- `sample::overloaded`, forms/forms.cc:92 -/
def sample.overloaded_3 (unnamed' : Ptr) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  return (3 : Int32) -- :92

/-- `sample::overloaded`, forms/forms.cc:93 -/
def sample.overloaded_4 (unnamed' : Bool) : M Int32 := do
  let mut unnamed'2 : Bool := unnamed'
  return (4 : Int32) -- :93

/-- `sample::overloaded`, forms/forms.cc:94 -/
def sample.overloaded_5 (unnamed' : UInt32) : M Int32 := do
  let mut unnamed'2 : UInt32 := unnamed'
  return (5 : Int32) -- :94

/-- `sample::overloaded`, forms/forms.cc:95 -/
def sample.overloaded_6 (unnamed' : Int64) : M Int32 := do
  let mut unnamed'2 : Int64 := unnamed'
  return (6 : Int32) -- :95

/-- `sample::overloads`, forms/forms.cc:96 -/
def sample.overloads : M Int32 := do
  let mut s : Int16 := (cast Int16 (1 : Int32)) -- :96
  let t1 : Int32 ← sample.overloaded (1 : Int32)
  let t2 : Int32 ← mul t1 (100000 : Int32)
  let t3 : Int32 ← sample.overloaded_2 (Single.double (Single.ofFraction 15 (10 ^ 1)))
  let t4 : Int32 ← mul t3 (10000 : Int32)
  let t5 : Int32 ← add t2 t4
  let t6 : Int32 ← sample.overloaded_3 (Ptr.to 0 0)
  let t7 : Int32 ← mul t6 (1000 : Int32)
  let t8 : Int32 ← add t5 t7
  let t9 : Int32 ← sample.overloaded_4 true
  let t10 : Int32 ← mul t9 (100 : Int32)
  let t11 : Int32 ← add t8 t10
  let t12 : Int32 ← sample.overloaded_5 (1 : UInt32)
  let t13 : Int32 ← mul t12 (10 : Int32)
  let t14 : Int32 ← add t11 t13
  let t15 : Int32 ← sample.overloaded (cast Int32 s)
  let t16 : Int32 ← add t14 t15
  let t17 : Int32 ← sample.overloaded (cast Int32 (97 : Int8))
  let t18 : Int32 ← add t16 t17
  let t19 : Int32 ← sample.overloaded_6 (1 : Int64)
  let t20 : Int32 ← add t18 t19
  return t20

/-- `sample::default_argument`, forms/forms.cc:88 -/
def sample.default_argument (a : Int32) (b : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut b' : Int32 := b
  let t1 : Int32 ← mul a' b' -- :88
  return t1

/-- `sample::uses_default`, forms/forms.cc:89 -/
def sample.uses_default : M Int32 := do
  let t1 : Int32 ← sample.default_argument (2 : Int32) (7 : Int32) -- :89
  let t2 : Int32 ← sample.default_argument (2 : Int32) (1 : Int32)
  let t3 : Int32 ← add t1 t2
  return t3

/-- `sample::function_pointer`, forms/forms.cc:87 -/
def sample.function_pointer (through : Through) (a : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut f : Ptr := (Ptr.code 0) -- :87
  let t1 : Int32 ← through.byPointer_Int32_Int32 f a'
  let t2 : Int32 ← through.byPointer_Int32_Int32 f a'
  let t3 : Int32 ← add t1 t2
  return t3

/-- `sample::array_size`, forms/forms.cc:86 -/
def sample.array_size : M Int32 := do
  let a : Ptr ← alloc 24 -- :86
  let t1 : UInt64 ← quotient (24 : UInt64) (12 : UInt64)
  let t2 : UInt64 ← quotient (12 : UInt64) (4 : UInt64)
  return (cast Int32 ((t1 * (cast UInt64 (10 : Int32))) + t2))

/-- `sample::array_of_arrays`, forms/forms.cc:85 -/
def sample.array_of_arrays : M Int32 := do
  let a : Ptr ← alloc 24 -- :85
  store a (1 : Int32)
  store (a +ₚ 4) (2 : Int32)
  store (a +ₚ 8) (3 : Int32)
  store (a +ₚ 12) (4 : Int32)
  store ((a +ₚ 12) +ₚ 4) (5 : Int32)
  store ((a +ₚ 12) +ₚ 8) (6 : Int32)
  let t1 : Ptr ← forward a (toInt (1 : Int32)) 12
  let t2 : Ptr ← forward t1 (toInt (0 : Int32)) 4
  let t3 : Int32 ← load Int32 t2
  let t4 : Int32 ← mul t3 (10 : Int32)
  let t5 : Ptr ← forward a (toInt (0 : Int32)) 12
  let t6 : Ptr ← forward t5 (toInt (2 : Int32)) 4
  let t7 : Int32 ← load Int32 t6
  let t8 : Int32 ← add t4 t7
  return t8

/-- `sample::empty_for`, forms/forms.cc:84 :84 -/
def sample.empty_for.loop_84 (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :84
    if !(decide (i < (5 : Int32))) then
      break
    let t1 : Int32 := i
    let t2 : Int32 ← add t1 (1 : Int32)
    let t3 : Int32 := t2
    i := t3
  return i

/-- `sample::empty_for`, forms/forms.cc:84 -/
def sample.empty_for : M Int32 := do
  let mut i : Int32 := (0 : Int32) -- :84
  let loop_84 : Int32 ← sample.empty_for.loop_84 i -- :84
  i := loop_84
  return i

/-- `sample::dangling_else`, forms/forms.cc:83 -/
def sample.dangling_else (a : Int32) (b : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut b' : Int32 := b
  let mut r : Int32 := (0 : Int32) -- :83
  if (isTrue a') then
    if (isTrue b') then
      let t1 : Int32 := (1 : Int32)
      r := t1
    else
      let t2 : Int32 := (2 : Int32)
      r := t2
  return r

/-- `sample::nested_ternary_assign`, forms/forms.cc:82 -/
def sample.nested_ternary_assign (a : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let x : Ptr ← alloc 4 -- :82
  store x (0 : Int32)
  let y : Ptr ← alloc 4
  store y (0 : Int32)
  let t2 : Int32 := (5 : Int32)
  store (if (isTrue a') then x else y) t2
  let t3 : Int32 ← load Int32 x
  let t4 : Int32 ← mul t3 (10 : Int32)
  let t5 : Int32 ← load Int32 y
  let t6 : Int32 ← add t4 t5
  return t6

/-- `sample::comma_in_for`, forms/forms.cc:81 :81 -/
def sample.comma_in_for.loop_81 (s₀ : Int32) (i₀ : Int32) (j₀ : Int32) : M (Int32 × Int32 × Int32) := do
  let mut s : Int32 := s₀
  let mut i : Int32 := i₀
  let mut j : Int32 := j₀
  for _ in Rounds.mk do -- :81
    if !(decide (i < j)) then
      break
    let t1 : Int32 ← sub j i
    let t2 : Int32 ← add s t1
    let t3 : Int32 := t2
    s := t3
    let t4 : Int32 := i
    let t5 : Int32 ← add t4 (1 : Int32)
    let t6 : Int32 := t5
    i := t6
    let t7 : Int32 := j
    let t8 : Int32 ← sub t7 (1 : Int32)
    let t9 : Int32 := t8
    j := t9
  return (s, i, j)

/-- `sample::comma_in_for`, forms/forms.cc:81 -/
def sample.comma_in_for : M Int32 := do
  let mut s : Int32 := (0 : Int32) -- :81
  let mut i : Int32 := (0 : Int32)
  let mut j : Int32 := (10 : Int32)
  let loop_81 : (Int32 × Int32 × Int32) ← sample.comma_in_for.loop_81 s i j -- :81
  s := loop_81.1
  i := loop_81.2.1
  j := loop_81.2.2
  return s

/-- `sample::pointer_cast`, forms/forms.cc:80 -/
def sample.pointer_cast (a : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let b : Ptr ← alloc 4 -- :80
  store b a'
  let t1 : Int32 ← load Int32 b
  let t2 : Int32 ← mul t1 (2 : Int32)
  return t2

/-- `sample::sizeof_binds`, forms/forms.cc:79 -/
def sample.sizeof_binds (a : Int32) : M Int32 := do
  let mut a' : Int32 := a
  return (cast Int32 ((4 : UInt64) + (cast UInt64 a'))) -- :79

/-- `sample::cast_binds`, forms/forms.cc:78 -/
def sample.cast_binds (a : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let t1 : Int32 ← add (cast Int32 (cast UInt8 a')) (1 : Int32) -- :78
  return t1

/-- `sample::unary_chain`, forms/forms.cc:77 -/
def sample.unary_chain (a : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let t1 : Int32 ← negate a' -- :77
  let t2 : Int32 ← negate t1
  let t3 : Int32 ← add t2 (cast Int32 (!(!(isTrue a'))))
  return t3

/-- `sample::precedence_shift`, forms/forms.cc:76 -/
def sample.precedence_shift (a : Int32) (b : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut b' : Int32 := b
  let t1 : Int32 ← add (1 : Int32) b' -- :76
  let t2 : Int32 ← shiftLeft a' t1
  return t2

/-- `sample::precedence`, forms/forms.cc:75 -/
def sample.precedence (a : Int32) (b : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut b' : Int32 := b
  return (a' &&& (cast Int32 (b' == b'))) -- :75

/-- `sample::ternary_chain`, forms/forms.cc:74 -/
def sample.ternary_chain (a : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut t1 : Int32 := (default : Int32) -- :74
  if (decide (a' < (0 : Int32))) then
    let t2 : Int32 ← negate (1 : Int32)
    t1 := t2
  else
    t1 := (if (decide (a' > (0 : Int32))) then (1 : Int32) else (0 : Int32))
  let t4 : Int32 := t1
  return t4

/-- `sample::width_in_if`, forms/forms.cc:70 -/
def sample.width_in_if : M Int32 := do
  return (1 : Int32) -- :70

/-- `sample::sign_in_if`, forms/forms.cc:65 -/
def sample.sign_in_if : M Int32 := do
  return (1 : Int32) -- :65

/-- `sample::condition`, forms/forms.cc:60 -/
def sample.condition : M Int32 := do
  return (1 : Int32) -- :60

/-- `sample::macro_args`, forms/forms.cc:58 -/
def sample.macro_args : M Int32 := do
  return (cast Int32 (7 : UInt64)) -- :58

/-- `sample::macro_text`, forms/forms.cc:57 -/
def sample.macro_text : M Int32 := do
  return (cast Int32 (10 : UInt64)) -- :57

/-- `sample::macro_join`, forms/forms.cc:56 -/
def sample.macro_join : M Int32 := do
  let mut xy : Int32 := (3 : Int32) -- :56
  return xy

/-- `sample::macro_twice`, forms/forms.cc:55 -/
def sample.macro_twice (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 := n' -- :55
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  n' := t3
  let t4 : Int32 := n'
  let t5 : Int32 ← add t4 (1 : Int32)
  let t6 : Int32 := t5
  n' := t6
  let t7 : Int32 ← add t1 t4
  return t7

/-- `sample::long_double_sum`, forms/forms.cc:50 -/
def sample.long_double_sum : M Double := do
  missing "an object from a FloatingLiteral" -- :50

/-- `sample::long_double_size`, forms/forms.cc:49 -/
def sample.long_double_size : M Int32 := do
  return (cast Int32 (16 : UInt64)) -- :49

/-- `sample::octal_escape`, forms/forms.cc:48 -/
def sample.octal_escape : M Int32 := do
  let mut s : Ptr := (Ptr.to 1 0) -- :48
  let t1 : Ptr ← forward s (toInt (0 : Int32)) 1
  let t2 : Int8 ← load Int8 t1
  let t3 : Int32 ← mul (cast Int32 t2) (100 : Int32)
  let t4 : Ptr ← forward s (toInt (1 : Int32)) 1
  let t5 : Int8 ← load Int8 t4
  let t6 : Int32 ← add t3 (cast Int32 t5)
  return t6

/-- `sample::raw_unit`, forms/forms.cc:47 -/
def sample.raw_unit : M Int32 := do
  let mut s : Ptr := (Ptr.to 2 0) -- :47
  let t1 : Ptr ← forward s (toInt (1 : Int32)) 1
  let t2 : Int8 ← load Int8 t1
  return (cast Int32 t2)

/-- `sample::raw_text`, forms/forms.cc:46 -/
def sample.raw_text : M Int32 := do
  return (cast Int32 (6 : UInt64)) -- :46

/-- `sample::wide_text`, forms/forms.cc:45 -/
def sample.wide_text : M Int32 := do
  let mut s : Ptr := (Ptr.to 3 0) -- :45
  let t1 : Ptr ← forward s (toInt (1 : Int32)) 2
  let t2 : UInt16 ← load UInt16 t1
  return (cast Int32 t2)

/-- `sample::adjacent_text`, forms/forms.cc:44 -/
def sample.adjacent_text : M Int32 := do
  return (cast Int32 (5 : UInt64)) -- :44

/-- `sample::separators`, forms/forms.cc:43 -/
def sample.separators : M Int32 := do
  let t1 : Int32 ← add (1000 : Int32) (10 : Int32) -- :43
  let t2 : Int32 ← add t1 (8 : Int32)
  return (cast Int32 ((cast UInt32 t2) + (255 : UInt32)))

/-- `sample::lambda_of_any_type::::operator auto (*)(int)`, forms/forms.cc:42 -/
def sample.lambda_of_any_type.operator_auto_CallStarCallint (this : Ptr) : M Ptr := do
  return (Ptr.code 2) -- :42

/-- `sample::lambda_of_any_type::::operator auto (*)(long)`, forms/forms.cc:42 -/
def sample.lambda_of_any_type.operator_auto_CallStarCalllong (this : Ptr) : M Ptr := do
  return (Ptr.code 1) -- :42

/-- `sample::lambda_of_any_type`, forms/forms.cc:42 -/
def sample.lambda_of_any_type (through : Through) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Ptr ← alloc size_of_sample_lambda_of_any_type -- :42
  let t2 : Ptr ← sample.lambda_of_any_type.operator_auto_CallStarCallint t1
  let mut f : Ptr := t2
  let t3 : Ptr ← alloc size_of_sample_lambda_of_any_type_2
  let t4 : Ptr ← sample.lambda_of_any_type.operator_auto_CallStarCalllong t3
  let mut g : Ptr := t4
  let t5 : Int32 ← through.byPointer_Int32_Int32 f n'
  let t6 : Int32 ← mul t5 (100 : Int32)
  let t7 : Int64 ← through.byPointer_Int64_Int64 g (cast Int64 n')
  let t8 : Int32 ← add t6 (cast Int32 t7)
  return t8

/-- `sample::lambda_of_any_type::::operator()`, forms/forms.cc:42 -/
def sample.lambda_of_any_type.operatorCall (this : Ptr) (k' : Int64) : M Int64 := do
  let mut k'2 : Int64 := k'
  let t1 : Int64 ← add (cast Int64 (8 : UInt64)) k'2 -- :42
  return t1

/-- `sample::lambda_of_any_type::::__invoke`, forms/forms.cc:42 -/
def sample.lambda_of_any_type.invoke (a0 : Int64) : M Int64 := do
  let t1 : Ptr ← alloc size_of_sample_lambda_of_any_type_2
  let t2 : Int64 ← sample.lambda_of_any_type.operatorCall t1 a0
  return t2

/-- `sample::lambda_of_any_type::::operator()`, forms/forms.cc:42 -/
def sample.lambda_of_any_type.operatorCall_2 (this : Ptr) (k' : Int32) : M Int32 := do
  let mut k'2 : Int32 := k'
  let t1 : Int32 ← add (cast Int32 (4 : UInt64)) k'2 -- :42
  return t1

/-- `sample::lambda_of_any_type::::__invoke`, forms/forms.cc:42 -/
def sample.lambda_of_any_type.invoke_2 (a0 : Int32) : M Int32 := do
  let t1 : Ptr ← alloc size_of_sample_lambda_of_any_type
  let t2 : Int32 ← sample.lambda_of_any_type.operatorCall_2 t1 a0
  return t2

/-- `sample::lambda_gives_an_object::::operator sample::Two (*)(sample::Two, int)`, forms/forms.cc:41 -/
def lambda_gives_an_object.operator_sample.Two_CallStarCallsample__Two__int (this : Ptr) : M Ptr := do
  return (Ptr.code 3) -- :41

/-- `sample::lambda_gives_an_object`, forms/forms.cc:41 -/
def sample.lambda_gives_an_object (through : Through) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Ptr ← alloc size_of_sample_lambda_gives_an_object -- :41
  let t2 : Ptr ← lambda_gives_an_object.operator_sample.Two_CallStarCallsample__Two__int t1
  let mut f : Ptr := t2
  let r : Ptr ← alloc size_of_sample_Two
  let t3 : Ptr ← alloc size_of_sample_Two
  store (t3 +ₚ at_sample_Two_a) (1 : Int32)
  store (t3 +ₚ at_sample_Two_b) (2 : Int32)
  through.byPointer_Ptr_Ptr_Int32_Unit f r t3 n'
  let t4 : Int32 ← load Int32 (r +ₚ at_sample_Two_a)
  let t5 : Int32 ← mul t4 (10 : Int32)
  let t6 : Int32 ← load Int32 (r +ₚ at_sample_Two_b)
  let t7 : Int32 ← add t5 t6
  return t7

/-- `sample::lambda_gives_an_object::::operator()`, forms/forms.cc:41 -/
def sample.lambda_gives_an_object.operatorCall (result : Ptr) (this : Ptr) (t' : Ptr) (k' : Int32) : M Unit := do
  let mut k'2 : Int32 := k'
  let t1 : Int32 ← load Int32 (t' +ₚ at_sample_Two_b) -- :41
  let t2 : Int32 ← add t1 k'2
  store (result +ₚ at_sample_Two_a) t2
  let t3 : Int32 ← load Int32 (t' +ₚ at_sample_Two_a)
  store (result +ₚ at_sample_Two_b) t3
  return ()

/-- `sample::lambda_gives_an_object::::__invoke`, forms/forms.cc:41 -/
def sample.lambda_gives_an_object.invoke (result : Ptr) (a0 : Ptr) (a1 : Int32) : M Unit := do
  let t1 : Ptr ← alloc size_of_sample_lambda_gives_an_object
  sample.lambda_gives_an_object.operatorCall result t1 a0 a1

/-- `sample::lambda_handed_over::::operator void (*)(int *)`, forms/forms.cc:39 -/
def sample.lambda_handed_over.operator_void_CallStarCallint_Star (this : Ptr) : M Ptr := do
  return (Ptr.code 4) -- :39

/-- `sample::lambda_sets`, forms/forms.cc:38 -/
def sample.lambda_sets (through : Through) (p : Ptr) (f : Ptr) : M Unit := do
  let mut p' : Ptr := p
  let mut f' : Ptr := f
  through.byPointer_Ptr_Unit f' p' -- :38

/-- `sample::lambda_handed_over`, forms/forms.cc:39 -/
def sample.lambda_handed_over (through : Through) : M Int32 := do
  let n : Ptr ← alloc 4 -- :39
  store n (5 : Int32)
  let t1 : Ptr ← alloc size_of_sample_lambda_handed_over
  let t2 : Ptr ← sample.lambda_handed_over.operator_void_CallStarCallint_Star t1
  sample.lambda_sets through n t2
  let t3 : Int32 ← load Int32 n
  return t3

/-- `sample::lambda_handed_over::::operator()`, forms/forms.cc:39 -/
def sample.lambda_handed_over.operatorCall (this : Ptr) (p : Ptr) : M Unit := do
  let mut p' : Ptr := p
  let t1 : Int32 ← load Int32 p' -- :39
  let t2 : Int32 ← add t1 (2 : Int32)
  let t3 : Int32 := t2
  store p' t3

/-- `sample::lambda_handed_over::::__invoke`, forms/forms.cc:39 -/
def sample.lambda_handed_over.invoke (a0 : Ptr) : M Unit := do
  let t1 : Ptr ← alloc size_of_sample_lambda_handed_over
  sample.lambda_handed_over.operatorCall t1 a0

/-- `sample::lambda_as_pointer::::operator int (*)(int, int)`, forms/forms.cc:37 -/
def sample.lambda_as_pointer.operator_int_CallStarCallint__int (this : Ptr) : M Ptr := do
  return (Ptr.code 5) -- :37

/-- `sample::lambda_as_pointer`, forms/forms.cc:37 -/
def sample.lambda_as_pointer (through : Through) (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Ptr ← alloc size_of_sample_lambda_as_pointer -- :37
  let t2 : Ptr ← sample.lambda_as_pointer.operator_int_CallStarCallint__int t1
  let mut f : Ptr := t2
  let t3 : Int32 ← through.byPointer_Int32_Int32_Int32 f n' (2 : Int32)
  return t3

/-- `sample::lambda_as_pointer::::operator()`, forms/forms.cc:37 -/
def sample.lambda_as_pointer.operatorCall (this : Ptr) (a : Int32) (b : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut b' : Int32 := b
  let t1 : Int32 ← mul a' (10 : Int32) -- :37
  let t2 : Int32 ← add t1 b'
  return t2

/-- `sample::lambda_as_pointer::::__invoke`, forms/forms.cc:37 -/
def sample.lambda_as_pointer.invoke (a0 : Int32) (a1 : Int32) : M Int32 := do
  let t1 : Ptr ← alloc size_of_sample_lambda_as_pointer
  let t2 : Int32 ← sample.lambda_as_pointer.operatorCall t1 a0 a1
  return t2

/-- `sample::lambda_copied_with_a_reference::::(lambda at crates/node-source/tests/forms/forms.cc:36:60)`, forms/forms.cc:36 -/
def sample.lambda_copied_with_a_reference.lambda_36 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Ptr ← load Ptr unnamed'
  store this t1

/-- `sample::lambda_copied_with_a_reference::::operator()`, forms/forms.cc:36 -/
def sample.lambda_copied_with_a_reference.operatorCall (this : Ptr) (k' : Int32) : M Int32 := do
  let mut k'2 : Int32 := k'
  let t1 : Ptr ← load Ptr this
  let t2 : Int32 ← load Int32 t1 -- :36
  let t3 : Int32 ← add t2 k'2
  let t4 : Int32 := t3
  store t1 t4
  return t4

/-- `sample::lambda_copied_with_a_reference`, forms/forms.cc:36 -/
def sample.lambda_copied_with_a_reference : M Int32 := do
  let n : Ptr ← alloc 4 -- :36
  store n (2 : Int32)
  let f : Ptr ← alloc size_of_sample_lambda_copied_with_a_reference
  store f n
  let g : Ptr ← alloc size_of_sample_lambda_copied_with_a_reference
  sample.lambda_copied_with_a_reference.lambda_36 g f
  let t1 : Int32 ← sample.lambda_copied_with_a_reference.operatorCall g (3 : Int32)
  let t2 : Int32 ← sample.lambda_copied_with_a_reference.operatorCall f (1 : Int32)
  let t3 : Int32 ← mul t2 (10 : Int32)
  let t4 : Int32 ← load Int32 n
  let t5 : Int32 ← add t3 t4
  return t5

/-- `sample::lambda_moved_with_a_reference::::(lambda at crates/node-source/tests/forms/forms.cc:35:70)`, forms/forms.cc:35 -/
def sample.lambda_moved_with_a_reference.lambda_35 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Ptr ← load Ptr unnamed'
  store this t1
  let t2 : Ptr ← load Ptr (unnamed' +ₚ 8)
  store (this +ₚ 8) t2

/-- `sample::Held::Held`, forms/forms.cc:32 -/
def sample.Held.Held_32 (this : Ptr) (g : Ptr) : M Unit := do
  sample.lambda_moved_with_a_reference.lambda_35 (this +ₚ at_sample_Held_f) g
  store (this +ₚ at_sample_Held_n) (1 : Int32)

/-- `sample::Held::Held`, forms/forms.cc:32 -/
def sample.Held.Held_32_2 (this : Ptr) (o : Ptr) : M Unit := do
  sample.lambda_moved_with_a_reference.lambda_35 (this +ₚ at_sample_Held_f) (o +ₚ at_sample_Held_f)
  let t1 : Int32 ← load Int32 (o +ₚ at_sample_Held_n)
  let t2 : Int32 ← add t1 (1 : Int32)
  store (this +ₚ at_sample_Held_n) t2

/-- `sample::lambda_moved_with_a_reference::::operator()`, forms/forms.cc:35 -/
def sample.lambda_moved_with_a_reference.operatorCall (this : Ptr) : M Int32 := do
  let t1 : Ptr ← load Ptr this
  let t2 : Ptr ← load Ptr (this +ₚ 8)
  let t3 : Ptr ← load Ptr t1 -- :35
  let t4 : Int32 ← load Int32 t3
  let t5 : Int32 ← load Int32 t2
  let t6 : Int32 ← add t4 t5
  return t6

/-- `sample::Held::run`, forms/forms.cc:32 -/
def sample.Held.run (this : Ptr) : M Int32 := do
  let t1 : Int32 ← sample.lambda_moved_with_a_reference.operatorCall (this +ₚ at_sample_Held_f) -- :32
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← load Int32 (this +ₚ at_sample_Held_n)
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::lambda_moved_with_a_reference`, forms/forms.cc:35 -/
def sample.lambda_moved_with_a_reference : M Int32 := do
  let n : Ptr ← alloc 4 -- :35
  store n (2 : Int32)
  let p : Ptr ← alloc 8
  store p n
  let h : Ptr ← alloc size_of_sample_Held
  let t1 : Ptr ← alloc size_of_sample_lambda_moved_with_a_reference
  store t1 p
  store (t1 +ₚ 8) n
  sample.Held.Held_32 h t1
  let g : Ptr ← alloc size_of_sample_Held
  sample.Held.Held_32_2 g h
  let t2 : Int32 := (4 : Int32)
  store n t2
  let t3 : Int32 ← sample.Held.run g
  return t3

/-- `sample::Keeper::Keeper`, forms/forms.cc:33 -/
def sample.Keeper.Keeper_33 (this : Ptr) : M Unit := do
  store (this +ₚ at_sample_Keeper_a) (7 : Int32)
  store (this +ₚ at_sample_Keeper_other) Ptr.null

/-- `sample::Keeper::held_this::::(lambda at crates/node-source/tests/forms/forms.cc:33:78)`, forms/forms.cc:33 -/
def Keeper.held_this.lambda_33 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Ptr ← load Ptr unnamed'
  store this t1

/-- `sample::Held::Held`, forms/forms.cc:32 -/
def sample.Held.Held_32_3 (this : Ptr) (g : Ptr) : M Unit := do
  Keeper.held_this.lambda_33 (this +ₚ at_sample_Held_f_2) g
  store (this +ₚ at_sample_Held_n_2) (1 : Int32)

/-- `sample::Held::Held`, forms/forms.cc:32 -/
def sample.Held.Held_32_4 (this : Ptr) (o : Ptr) : M Unit := do
  Keeper.held_this.lambda_33 (this +ₚ at_sample_Held_f_2) (o +ₚ at_sample_Held_f_2)
  let t1 : Int32 ← load Int32 (o +ₚ at_sample_Held_n_2)
  let t2 : Int32 ← add t1 (1 : Int32)
  store (this +ₚ at_sample_Held_n_2) t2

/-- `sample::Keeper::held_this::::operator()`, forms/forms.cc:33 -/
def Keeper.held_this.operatorCall (this : Ptr) : M Int32 := do
  let t1 : Ptr ← load Ptr this
  let t2 : Int32 ← load Int32 (t1 +ₚ at_sample_Keeper_a) -- :33
  return t2

/-- `sample::Held::run`, forms/forms.cc:32 -/
def sample.Held.run_2 (this : Ptr) : M Int32 := do
  let t1 : Int32 ← Keeper.held_this.operatorCall (this +ₚ at_sample_Held_f_2) -- :32
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← load Int32 (this +ₚ at_sample_Held_n_2)
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::Keeper::held_this`, forms/forms.cc:33 -/
def sample.Keeper.held_this (this : Ptr) : M Int32 := do
  let h : Ptr ← alloc size_of_sample_Held_2 -- :33
  let t1 : Ptr ← alloc size_of_sample_Keeper_held_this
  store t1 this
  sample.Held.Held_32_3 h t1
  let g : Ptr ← alloc size_of_sample_Held_2
  sample.Held.Held_32_4 g h
  let t2 : Int32 ← sample.Held.run_2 g
  return t2

/-- `sample::lambda_moved_with_this`, forms/forms.cc:34 -/
def sample.lambda_moved_with_this : M Int32 := do
  let k' : Ptr ← alloc size_of_sample_Keeper -- :34
  sample.Keeper.Keeper_33 k'
  let t1 : Int32 ← sample.Keeper.held_this k'
  return t1

/-- `sample::lambda_value_at_capture::::operator()`, forms/forms.cc:31 -/
def sample.lambda_value_at_capture.operatorCall (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 this -- :31
  return t1

/-- `sample::lambda_value_at_capture`, forms/forms.cc:31 -/
def sample.lambda_value_at_capture : M Int32 := do
  let mut n : Int32 := (1 : Int32) -- :31
  let f : Ptr ← alloc size_of_sample_lambda_value_at_capture
  store f n
  let t1 : Int32 := (7 : Int32)
  n := t1
  let t2 : Int32 ← sample.lambda_value_at_capture.operatorCall f
  return t2

/-- `sample::lambda_by_reference::::operator()`, forms/forms.cc:30 -/
def sample.lambda_by_reference.operatorCall (this : Ptr) : M Int32 := do
  let t1 : Ptr ← load Ptr this
  let t2 : Int32 ← load Int32 t1 -- :30
  let t3 : Int32 ← add t2 (1 : Int32)
  let t4 : Int32 := t3
  store t1 t4
  return t4

/-- `sample::lambda_by_reference`, forms/forms.cc:30 -/
def sample.lambda_by_reference : M Int32 := do
  let n : Ptr ← alloc 4 -- :30
  store n (1 : Int32)
  let f : Ptr ← alloc size_of_sample_lambda_by_reference
  store f n
  let t1 : Int32 ← sample.lambda_by_reference.operatorCall f
  let t2 : Int32 ← sample.lambda_by_reference.operatorCall f
  let t3 : Int32 ← mul t2 (10 : Int32)
  let t4 : Int32 ← load Int32 n
  let t5 : Int32 ← add t3 t4
  return t5

/-- `sample::lambda_keeps::::operator()`, forms/forms.cc:29 -/
def sample.lambda_keeps.operatorCall (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 this -- :29
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store this t3
  return t3

/-- `sample::lambda_keeps`, forms/forms.cc:29 -/
def sample.lambda_keeps : M Int32 := do
  let mut n : Int32 := (1 : Int32) -- :29
  let f : Ptr ← alloc size_of_sample_lambda_keeps
  store f n
  let t1 : Int32 ← sample.lambda_keeps.operatorCall f
  let t2 : Int32 ← sample.lambda_keeps.operatorCall f
  let t3 : Int32 ← mul t2 (10 : Int32)
  let t4 : Int32 ← add t3 n
  return t4

/-- `sample::Holder::Holder`, forms/forms.cc:26 -/
def sample.Holder.Holder_26 (this : Ptr) : M Unit := do
  store (this +ₚ at_sample_Holder_n) (1 : Int32)

/-- `sample::Holder::same::::operator()`, forms/forms.cc:26 -/
def Holder.same.operatorCall (this : Ptr) : M Int32 := do
  let t1 : Ptr ← load Ptr this
  let t2 : Int32 ← load Int32 (t1 +ₚ at_sample_Holder_n) -- :26
  return t2

/-- `sample::Holder::same`, forms/forms.cc:26 -/
def sample.Holder.same (this : Ptr) : M Int32 := do
  let f : Ptr ← alloc size_of_sample_Holder_same -- :26
  store f this
  let t1 : Int32 := (5 : Int32)
  store (this +ₚ at_sample_Holder_n) t1
  let t2 : Int32 ← Holder.same.operatorCall f
  return t2

/-- `sample::captures_this`, forms/forms.cc:28 -/
def sample.captures_this : M Int32 := do
  let h : Ptr ← alloc size_of_sample_Holder -- :28
  sample.Holder.Holder_26 h
  let t1 : Int32 ← sample.Holder.same h
  return t1

/-- `sample::Holder::copy::::operator()`, forms/forms.cc:26 -/
def Holder.copy_.operatorCall (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Holder_n) -- :26
  return t1

/-- `sample::Holder::Holder`, forms/forms.cc:26 -/
def sample.Holder.Holder_26_2 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (unnamed' +ₚ at_sample_Holder_n)
  store (this +ₚ at_sample_Holder_n) t1

/-- `sample::Holder::copy`, forms/forms.cc:26 -/
def sample.Holder.copy_ (this : Ptr) : M Int32 := do
  let f : Ptr ← alloc size_of_sample_Holder_copy_ -- :26
  sample.Holder.Holder_26_2 f this
  let t1 : Int32 := (5 : Int32)
  store (this +ₚ at_sample_Holder_n) t1
  let t2 : Int32 ← Holder.copy_.operatorCall f
  return t2

/-- `sample::captures_a_copy`, forms/forms.cc:27 -/
def sample.captures_a_copy : M Int32 := do
  let h : Ptr ← alloc size_of_sample_Holder -- :27
  sample.Holder.Holder_26 h
  let t1 : Int32 ← sample.Holder.copy_ h
  return t1

/-- `sample::left_fold`, forms/forms.cc:23 -/
def sample.left_fold (a : Int32) (a'2 : Int32) (a'4 : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut a'3 : Int32 := a'2
  let mut a'5 : Int32 := a'4
  let t1 : Int32 ← sub a' a'3 -- :23
  let t2 : Int32 ← sub t1 a'5
  return t2

/-- `sample::right_fold`, forms/forms.cc:24 -/
def sample.right_fold (a : Int32) (a'2 : Int32) (a'4 : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut a'3 : Int32 := a'2
  let mut a'5 : Int32 := a'4
  let t1 : Int32 ← sub a'3 a'5 -- :24
  let t2 : Int32 ← sub a' t1
  return t2

/-- `sample::folds`, forms/forms.cc:25 -/
def sample.folds : M Int32 := do
  let t1 : Int32 ← sample.left_fold (10 : Int32) (3 : Int32) (2 : Int32) -- :25
  let t2 : Int32 ← mul t1 (100 : Int32)
  let t3 : Int32 ← sample.right_fold (10 : Int32) (3 : Int32) (2 : Int32)
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::local_struct::P::P`, forms/forms.cc:22 -/
def local_struct.P.P_22 (this : Ptr) : M Unit := do
  store (this +ₚ at_local_struct_P_a) (3 : Int32)

/-- `sample::local_struct`, forms/forms.cc:22 -/
def sample.local_struct : M Int32 := do
  let p : Ptr ← alloc size_of_sample_local_struct_P -- :22
  local_struct.P.P_22 p
  let t1 : Int32 := (4 : Int32)
  store (p +ₚ at_local_struct_P_b) t1
  let t2 : Int32 ← load Int32 (p +ₚ at_local_struct_P_a)
  let t3 : Int32 ← load Int32 (p +ₚ at_local_struct_P_b)
  let t4 : Int32 ← mul t2 t3
  return t4

/-- `sample::local_enum`, forms/forms.cc:21 -/
def sample.local_enum : M Int32 := do
  return (cast Int32 sample.local_enum.kB) -- :21

/-- `sample::local_using`, forms/forms.cc:20 -/
def sample.local_using : M Int32 := do
  return (cast Int32 (cast UInt8 (300 : Int32))) -- :20

/-- `sample::local_typedef`, forms/forms.cc:19 -/
def sample.local_typedef : M Int32 := do
  return (cast Int32 (cast UInt8 (300 : Int32))) -- :19

/-- `sample::new_with_zeros`, forms/forms.cc:17 -/
def sample.new_with_zeros : M Int32 := do
  let t1 : Nat := (toInt (cast UInt64 (3 : Int32))).toNat -- :17
  let t2 : Ptr ← alloc (t1 * 4)
  let mut t3' : Nat := 0
  for _ in Rounds.mk do
    if t3' ≥ (t1 - 0) then
      break
    let t3 : Nat := t3'
    let t4 : Ptr ← forward t2 (t3 + 0 : Nat) 4
    store t4 (0 : Int32)
    t3' := t3' + 1
  let mut p : Ptr := t2
  let t5 : Ptr ← forward p (toInt (0 : Int32)) 4
  let t6 : Int32 ← load Int32 t5
  let t7 : Ptr ← forward p (toInt (1 : Int32)) 4
  let t8 : Int32 ← load Int32 t7
  let t9 : Int32 ← add t6 t8
  let t10 : Ptr ← forward p (toInt (2 : Int32)) 4
  let t11 : Int32 ← load Int32 t10
  let t12 : Int32 ← add t9 t11
  let mut s : Int32 := t12
  let t13 : Ptr := p
  if t13 != Ptr.null then
    free t13
  return s

/-- `sample::new_with_values`, forms/forms.cc:16 -/
def sample.new_with_values : M Int32 := do
  let t1 : Nat := (toInt (cast UInt64 (3 : Int32))).toNat -- :16
  let t2 : Ptr ← alloc (t1 * 4)
  store t2 (4 : Int32)
  store (t2 +ₚ 4) (5 : Int32)
  store (t2 +ₚ 8) (6 : Int32)
  let mut p : Ptr := t2
  let t3 : Ptr ← forward p (toInt (0 : Int32)) 4
  let t4 : Int32 ← load Int32 t3
  let t5 : Int32 ← mul t4 (100 : Int32)
  let t6 : Ptr ← forward p (toInt (1 : Int32)) 4
  let t7 : Int32 ← load Int32 t6
  let t8 : Int32 ← mul t7 (10 : Int32)
  let t9 : Int32 ← add t5 t8
  let t10 : Ptr ← forward p (toInt (2 : Int32)) 4
  let t11 : Int32 ← load Int32 t10
  let t12 : Int32 ← add t9 t11
  let mut s : Int32 := t12
  let t13 : Ptr := p
  if t13 != Ptr.null then
    free t13
  return s

/-- `sample::wide_unsigned`, forms/forms.cc:15 -/
def sample.wide_unsigned (a : UInt64) (b : UInt64) : M UInt64 := do
  let mut a' : UInt64 := a
  let mut b' : UInt64 := b
  let mut p : UInt128 := ((cast UInt128 a') * (cast UInt128 b')) -- :15
  let t1 : UInt128 ← shiftRight p (64 : Int32)
  return (cast UInt64 t1)

/-- `sample::wide_product`, forms/forms.cc:14 -/
def sample.wide_product (a : UInt64) (b : UInt64) : M UInt64 := do
  let mut a' : UInt64 := a
  let mut b' : UInt64 := b
  let mut p : UInt128 := ((cast UInt128 a') * (cast UInt128 b')) -- :14
  let t1 : UInt128 ← shiftRight p (64 : Int32)
  return (cast UInt64 t1)

/-- `sample::variable_with_a_types_name`, forms/forms.cc:11 -/
def sample.variable_with_a_types_name (count' : Int32) (b : Int32) : M Int32 := do
  let mut count'2 : Int32 := count'
  let mut b' : Int32 := b
  let t1 : Int32 ← sub count'2 b' -- :11
  return t1

/-- `std::_CmpUnspecifiedParam::_CmpUnspecifiedParam`, __compare/ordering.h:44 -/
def std.CmpUnspecifiedParam.CmpUnspecifiedParam_44 (this : Ptr) (a0 : Int32) : M Unit := do
  Std.Order.zeroOnly this a0

/-- `std::strong_ordering::operator<`, __compare/ordering.h:220 -/
def std.strong_ordering.operatorLess (a0 : Ptr) (a1 : Ptr) : M Bool := do
  return (← Std.Order.isLess a0 a1)

/-- `sample::three_way_bare`, forms/forms.cc:13 -/
def sample.three_way_bare (a : Int32) (b : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut b' : Int32 := b
  let t1 : Ptr ← alloc size_of_std_strong_ordering -- :13
  store t1 (if toInt a' < toInt b' then (-1 : Int8) else if toInt b' < toInt a' then 1 else 0)
  let t2 : Ptr ← alloc size_of_std_CmpUnspecifiedParam
  std.CmpUnspecifiedParam.CmpUnspecifiedParam_44 t2 (0 : Int32)
  let t3 : Bool ← std.strong_ordering.operatorLess t1 t2
  return (cast Int32 t3)

/-- `sample::three_way`, forms/forms.cc:12 -/
def sample.three_way (a : Int32) (b : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut b' : Int32 := b
  let t1 : Ptr ← alloc size_of_std_strong_ordering -- :12
  store t1 (if toInt a' < toInt b' then (-1 : Int8) else if toInt b' < toInt a' then 1 else 0)
  let t2 : Ptr ← alloc size_of_std_CmpUnspecifiedParam
  std.CmpUnspecifiedParam.CmpUnspecifiedParam_44 t2 (0 : Int32)
  let t3 : Bool ← std.strong_ordering.operatorLess t1 t2
  return (cast Int32 t3)

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32 (f : Ptr) (a0 : Int32) : M Int32 := do
  if f == Ptr.code 0 then
    return (← sample.unary_chain a0)
  if f == Ptr.code 2 then
    return (← sample.lambda_of_any_type.invoke_2 a0)
  undefined "a call through a pointer that leads to no such function"

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32_Int32 (f : Ptr) (a0 : Int32) (a1 : Int32) : M Int32 := do
  if f == Ptr.code 5 then
    return (← sample.lambda_as_pointer.invoke a0 a1)
  undefined "a call through a pointer that leads to no such function"

/-- `a call through a pointer`, made here -/
def called.byPointer_Int64_Int64 (f : Ptr) (a0 : Int64) : M Int64 := do
  if f == Ptr.code 1 then
    return (← sample.lambda_of_any_type.invoke a0)
  undefined "a call through a pointer that leads to no such function"

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Int32_Unit (f : Ptr) (a0 : Ptr) (a1 : Ptr) (a2 : Int32) : M Unit := do
  if f == Ptr.code 3 then
    return (← sample.lambda_gives_an_object.invoke a0 a1 a2)
  undefined "a call through a pointer that leads to no such function"

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Unit (f : Ptr) (a0 : Ptr) : M Unit := do
  if f == Ptr.code 4 then
    return (← sample.lambda_handed_over.invoke a0)
  undefined "a call through a pointer that leads to no such function"

/-- One that is too deep never ends. -/
def never : Through where
  byPointer_Int32_Int32 _ _ := stop .forever
  byPointer_Int32_Int32_Int32 _ _ _ := stop .forever
  byPointer_Int64_Int64 _ _ := stop .forever
  byPointer_Ptr_Ptr_Int32_Unit _ _ _ _ := stop .forever
  byPointer_Ptr_Unit _ _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (through : Thunk Through) : Through where
  byPointer_Int32_Int32 a0 a1 := called.byPointer_Int32_Int32 a0 a1
  byPointer_Int32_Int32_Int32 a0 a1 a2 := called.byPointer_Int32_Int32_Int32 a0 a1 a2
  byPointer_Int64_Int64 a0 a1 := called.byPointer_Int64_Int64 a0 a1
  byPointer_Ptr_Ptr_Int32_Unit a0 a1 a2 a3 := called.byPointer_Ptr_Ptr_Int32_Unit a0 a1 a2 a3
  byPointer_Ptr_Unit a0 a1 := called.byPointer_Ptr_Unit a0 a1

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
  ("variable_with_a_types_name 9 4", do return shown (← sample.variable_with_a_types_name (9 : Int32) (4 : Int32)), "0 5"),
  ("three_way 1 2", do return shown (← sample.three_way (1 : Int32) (2 : Int32)), "0 1"),
  ("three_way 2 1", do return shown (← sample.three_way (2 : Int32) (1 : Int32)), "0 0"),
  ("three_way_bare 1 2", do return shown (← sample.three_way_bare (1 : Int32) (2 : Int32)), "0 1"),
  ("three_way_bare 2 1", do return shown (← sample.three_way_bare (2 : Int32) (1 : Int32)), "0 0"),
  ("wide_product 18446744073709551615 18446744073709551615", do return shown (← sample.wide_product (18446744073709551615 : UInt64) (18446744073709551615 : UInt64)), "0 18446744073709551614"),
  ("wide_unsigned 18446744073709551615 18446744073709551615", do return shown (← sample.wide_unsigned (18446744073709551615 : UInt64) (18446744073709551615 : UInt64)), "0 18446744073709551614"),
  ("new_with_values", do return shown (← sample.new_with_values), "0 456"),
  ("new_with_zeros", do return shown (← sample.new_with_zeros), "0 0"),
  ("local_typedef", do return shown (← sample.local_typedef), "0 44"),
  ("local_using", do return shown (← sample.local_using), "0 44"),
  ("local_enum", do return shown (← sample.local_enum), "0 5"),
  ("local_struct", do return shown (← sample.local_struct), "0 12"),
  ("folds", do return shown (← sample.folds), "0 509"),
  ("captures_a_copy", do return shown (← sample.captures_a_copy), "0 1"),
  ("captures_this", do return shown (← sample.captures_this), "0 5"),
  ("lambda_keeps", do return shown (← sample.lambda_keeps), "0 31"),
  ("lambda_by_reference", do return shown (← sample.lambda_by_reference), "0 33"),
  ("lambda_value_at_capture", do return shown (← sample.lambda_value_at_capture), "0 1"),
  ("lambda_moved_with_this", do return shown (← sample.lambda_moved_with_this), "0 72"),
  ("lambda_moved_with_a_reference", do return shown (← sample.lambda_moved_with_a_reference), "0 82"),
  ("lambda_copied_with_a_reference", do return shown (← sample.lambda_copied_with_a_reference), "0 66"),
  ("lambda_as_pointer 4", do return shown (← sample.lambda_as_pointer through (4 : Int32)), "0 42"),
  ("lambda_handed_over", do return shown (← sample.lambda_handed_over through), "0 7"),
  ("lambda_gives_an_object 3", do return shown (← sample.lambda_gives_an_object through (3 : Int32)), "0 51"),
  ("lambda_of_any_type 1", do return shown (← sample.lambda_of_any_type through (1 : Int32)), "0 509"),
  ("separators", do return shown (← sample.separators), "0 1273"),
  ("adjacent_text", do return shown (← sample.adjacent_text), "0 5"),
  ("wide_text", do return shown (← sample.wide_text), "0 8364"),
  ("raw_text", do return shown (← sample.raw_text), "0 6"),
  ("raw_unit", do return shown (← sample.raw_unit), "0 110"),
  ("octal_escape", do return shown (← sample.octal_escape), "0 6556"),
  ("long_double_size", do return shown (← sample.long_double_size), "0 16"),
  ("long_double_sum", do return shownDouble (← sample.long_double_sum), "missing"),
  ("macro_twice 3", do return shown (← sample.macro_twice (3 : Int32)), "0 7"),
  ("macro_join", do return shown (← sample.macro_join), "0 3"),
  ("macro_text", do return shown (← sample.macro_text), "0 10"),
  ("macro_args", do return shown (← sample.macro_args), "0 7"),
  ("condition", do return shown (← sample.condition), "0 1"),
  ("sign_in_if", do return shown (← sample.sign_in_if), "0 1"),
  ("width_in_if", do return shown (← sample.width_in_if), "0 1"),
  ("ternary_chain -4", do return shown (← sample.ternary_chain (-4 : Int32)), "0 -1"),
  ("ternary_chain 4", do return shown (← sample.ternary_chain (4 : Int32)), "0 1"),
  ("ternary_chain 0", do return shown (← sample.ternary_chain (0 : Int32)), "0 0"),
  ("precedence 6 2", do return shown (← sample.precedence (6 : Int32) (2 : Int32)), "0 0"),
  ("precedence_shift 1 2", do return shown (← sample.precedence_shift (1 : Int32) (2 : Int32)), "0 8"),
  ("unary_chain 5", do return shown (← sample.unary_chain (5 : Int32)), "0 6"),
  ("cast_binds 511", do return shown (← sample.cast_binds (511 : Int32)), "0 256"),
  ("sizeof_binds 3", do return shown (← sample.sizeof_binds (3 : Int32)), "0 7"),
  ("pointer_cast 21", do return shown (← sample.pointer_cast (21 : Int32)), "0 42"),
  ("comma_in_for", do return shown (← sample.comma_in_for), "0 30"),
  ("nested_ternary_assign 0", do return shown (← sample.nested_ternary_assign (0 : Int32)), "0 5"),
  ("nested_ternary_assign 1", do return shown (← sample.nested_ternary_assign (1 : Int32)), "0 50"),
  ("dangling_else 1 0", do return shown (← sample.dangling_else (1 : Int32) (0 : Int32)), "0 2"),
  ("dangling_else 0 0", do return shown (← sample.dangling_else (0 : Int32) (0 : Int32)), "0 0"),
  ("empty_for", do return shown (← sample.empty_for), "0 5"),
  ("array_of_arrays", do return shown (← sample.array_of_arrays), "0 43"),
  ("array_size", do return shown (← sample.array_size), "0 23"),
  ("function_pointer 4", do return shown (← sample.function_pointer through (4 : Int32)), "0 10"),
  ("uses_default", do return shown (← sample.uses_default), "0 16"),
  ("overloads", do return shown (← sample.overloads), "0 123458"),
  ("constants", do return shown (← sample.constants), "0 13254"),
  ("offset", do return shown (← sample.offset), "missing"),
  ("class_size", do return shown (← sample.class_size), "0 124"),
  ("union_size", do return shown (← sample.union_size), "0 8"),
  ("aligned_size", do return shown (← sample.aligned_size), "0 16")]

/-- spec 021 FR25: each call gives what the program gives that clang makes of the file. -/
def are_as_compiled : Bool := calls.all fun (_, call, wanted) => given variables begin call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.FormsTest
