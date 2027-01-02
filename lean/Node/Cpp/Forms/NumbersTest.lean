import Node.Cpp.Std.All

/-! `crates/node-source/tests/forms/numbers.cc`, as `cargo run -p node-source -- forms` makes it: change that file or its calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.NumbersTest

open Node.Cpp

local instance : Surroundings := alone

/-- How many bytes a `sample::Bits` has. -/
@[simp] abbrev size_of_sample_Bits : Nat := 8

/-- The place of `sample::Bits::a`. -/
@[simp] abbrev at_sample_Bits_a : Nat := 0

/-- The place of `sample::Bits::b`. -/
@[simp] abbrev at_sample_Bits_b : Nat := 0

/-- The place of `sample::Bits::c`. -/
@[simp] abbrev at_sample_Bits_c : Nat := 4

/-- How many bytes a `sample::Both` has. -/
@[simp] abbrev size_of_sample_Both : Nat := 4

/-- The place of `sample::Both::n`. -/
@[simp] abbrev at_sample_Both_n : Nat := 0

/-- The place of `sample::Both::bytes`. -/
@[simp] abbrev at_sample_Both_bytes : Nat := 0

/-- How many bytes a `sample::Pair` has. -/
@[simp] abbrev size_of_sample_Pair : Nat := 8

/-- The place of `sample::Pair::a`. -/
@[simp] abbrev at_sample_Pair_a : Nat := 0

/-- The place of `sample::Pair::b`. -/
@[simp] abbrev at_sample_Pair_b : Nat := 4

/-- The variables of the program, and its texts. -/
def variables : Store := #[
  Node.Cpp.numbers 2 1 [254, 0],
  Node.Cpp.numbers 3 1 [255, 1, 0],
  Node.Cpp.numbers 3 1 [99, 100, 0],
  Node.Cpp.zeros 8,
  Node.Cpp.numbers 8 4 [3, 4],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 8 0))],
  Node.Cpp.numbers 3 1 [120, 121, 0],
  Node.Cpp.numbers 4 4 [3],
  Node.Cpp.numbers 3 1 [97, 98, 0]
]

/-- `PLAIN_ONE`, forms/numbers.cc:3 -/
@[simp] abbrev k.PLAIN_ONE : UInt32 := (1 : UInt32)

/-- `PLAIN_TWO`, forms/numbers.cc:3 -/
@[simp] abbrev k.PLAIN_TWO : UInt32 := (2 : UInt32)

/-- `sample::kHigh`, forms/numbers.cc:8 -/
@[simp] abbrev sample.kHigh : UInt32 := (2147483648 : UInt32)

/-- The calls that a pointer or an object decides. -/
structure Through where
  byPointer_Int32_Int32 : Ptr → Int32 → M Int32

/-- `sample::function_from_its_number`, forms/numbers.cc:76 -/
def sample.function_from_its_number (through : Through) (x : Int32) : M Int32 := do
  let mut x' : Int32 := x
  let t1 : UInt64 ← numberOf (Ptr.code 0) -- :76
  let mut n : UInt64 := t1
  let t2 : Int32 ← through.byPointer_Int32_Int32 (pointerOf n) x'
  return t2

/-- `sample::pointer_from_bytes`, forms/numbers.cc:75 :75 -/
def sample.pointer_from_bytes.loop_75 (p : Ptr) (q : Ptr) (k'₀ : Int32) : M Int32 := do
  let mut k' : Int32 := k'₀
  for _ in Rounds.mk do -- :75
    if !(decide (k' < (8 : Int32))) then
      break
    let t1 : Ptr ← forward p (toInt k') 1
    let t2 : UInt8 ← load UInt8 t1
    let t3 : Ptr ← forward q (toInt k') 1
    let t4 : UInt8 := t2
    store t3 t4
    let t5 : Int32 := k'
    let t6 : Int32 ← add t5 (1 : Int32)
    let t7 : Int32 := t6
    k' := t7
  return k'

/-- `sample::pointer_from_bytes`, forms/numbers.cc:75 -/
def sample.pointer_from_bytes : M Int32 := do
  let a : Ptr ← alloc size_of_sample_Pair -- :75
  store (a +ₚ at_sample_Pair_a) (1 : Int32)
  store (a +ₚ at_sample_Pair_b) (2 : Int32)
  let p : Ptr ← alloc 8
  store p a
  let q : Ptr ← alloc 8
  store q Ptr.null
  let mut k' : Int32 := (0 : Int32)
  let loop_75 : Int32 ← sample.pointer_from_bytes.loop_75 p q k' -- :75
  k' := loop_75
  let t8 : Ptr ← load Ptr q
  let t9 : Int32 ← load Int32 (t8 +ₚ at_sample_Pair_b)
  return t9

/-- `sample::number_in_bytes`, forms/numbers.cc:74 :74 -/
def sample.number_in_bytes.loop_74 (p : Ptr) (b : Ptr) (k'₀ : Int32) : M Int32 := do
  let mut k' : Int32 := k'₀
  for _ in Rounds.mk do -- :74
    if !(decide (k' < (8 : Int32))) then
      break
    let t1 : Ptr ← forward p (toInt k') 1
    let t2 : UInt8 ← load UInt8 t1
    let t3 : Ptr ← forward b (toInt k') 1
    let t4 : UInt8 := t2
    store t3 t4
    let t5 : Int32 := k'
    let t6 : Int32 ← add t5 (1 : Int32)
    let t7 : Int32 := t6
    k' := t7
  return k'

/-- `sample::number_in_bytes`, forms/numbers.cc:74 -/
def sample.number_in_bytes (i : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let a : Ptr ← alloc size_of_sample_Pair -- :74
  store (a +ₚ at_sample_Pair_a) (1 : Int32)
  store (a +ₚ at_sample_Pair_b) (2 : Int32)
  let p : Ptr ← alloc 8
  store p a
  let b : Ptr ← alloc 8
  let mut k' : Int32 := (0 : Int32)
  let loop_74 : Int32 ← sample.number_in_bytes.loop_74 p b k' -- :74
  k' := loop_74
  let t8 : Ptr ← forward b (toInt i') 1
  let t9 : UInt8 ← load UInt8 t8
  let t10 : UInt64 ← numberOf a
  let t11 : Int32 ← mul (8 : Int32) i'
  let t12 : UInt64 ← shiftRight t10 t11
  return (cast Int32 ((cast UInt64 t9) == (t12 &&& (cast UInt64 (255 : Int32)))))

/-- `sample::aligned_number`, forms/numbers.cc:73 -/
def sample.aligned_number : M Int32 := do
  let a : Ptr ← alloc 8 -- :73
  store a (cast Int64 (3 : Int32))
  let t1 : UInt64 ← numberOf a
  let t2 : UInt64 ← remainder t1 (cast UInt64 (8 : Int32))
  return (cast Int32 t2)

/-- `sample::number_of_a_place`, forms/numbers.cc:72 -/
def sample.number_of_a_place : M Int32 := do
  let a : Ptr ← alloc size_of_sample_Pair -- :72
  store (a +ₚ at_sample_Pair_a) (1 : Int32)
  store (a +ₚ at_sample_Pair_b) (2 : Int32)
  let t1 : UInt64 ← numberOf a
  let mut n : UInt64 := t1
  let t2 : UInt64 ← numberOf (a +ₚ at_sample_Pair_b)
  return (cast Int32 (t2 - n))

/-- `sample::from_its_number`, forms/numbers.cc:71 -/
def sample.from_its_number : M Int32 := do
  let a : Ptr ← alloc size_of_sample_Pair -- :71
  store (a +ₚ at_sample_Pair_a) (1 : Int32)
  store (a +ₚ at_sample_Pair_b) (2 : Int32)
  let t1 : UInt64 ← numberOf a
  let mut n : UInt64 := t1
  let t2 : Int32 ← load Int32 ((pointerOf n) +ₚ at_sample_Pair_b)
  return t2

/-- `sample::split_text`, forms/numbers.cc:97 -/
def sample.split_text : M Int32 := do
  return (cast Int32 (5 : UInt64)) -- :97

/-- `sample::text_unsigned`, forms/numbers.cc:96 -/
def sample.text_unsigned : M Int32 := do
  let mut s : Ptr := (Ptr.to 0 0) -- :96
  let t1 : Ptr ← forward s (toInt (0 : Int32)) 1
  let t2 : UInt8 ← load UInt8 t1
  return (cast Int32 t2)

/-- `sample::text_escape`, forms/numbers.cc:95 -/
def sample.text_escape : M Int32 := do
  return (cast Int32 (5 : UInt64)) -- :95

/-- `sample::text_sign`, forms/numbers.cc:94 -/
def sample.text_sign : M Int32 := do
  let mut s : Ptr := (Ptr.to 1 0) -- :94
  let t1 : Ptr ← forward s (toInt (0 : Int32)) 1
  let t2 : Int8 ← load Int8 t1
  return (cast Int32 t2)

/-- `sample::kStays`, forms/numbers.cc:91 -/
def sample.kStays : M Ptr := do
  return (Ptr.to 2 0)

/-- `sample::constant_pointer`, forms/numbers.cc:91 -/
def sample.constant_pointer : M Int32 := do
  let t1 : Ptr ← sample.kStays -- :91
  let t2 : Ptr ← forward t1 (toInt (1 : Int32)) 1
  let t3 : Int8 ← load Int8 t2
  return (cast Int32 t3)

/-- `sample::pointer_begins_null`, forms/numbers.cc:90 -/
def sample.pointer_begins_null (i : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let t1 : Ptr ← load Ptr (Ptr.to 3 0) -- :90
  let mut n : Int32 := (if (t1 == Ptr.null) then (1 : Int32) else (0 : Int32))
  let t3 : Ptr ← forward (Ptr.to 4 0) (toInt i') 4
  let t4 : Ptr := t3
  store (Ptr.to 3 0) t4
  let t5 : Int32 ← mul n (10 : Int32)
  let t6 : Ptr ← load Ptr (Ptr.to 3 0)
  let t7 : Int32 ← load Int32 t6
  let t8 : Int32 ← add t5 t7
  return t8

/-- `sample::pointer_to_constant`, forms/numbers.cc:89 -/
def sample.pointer_to_constant : M Int32 := do
  let t1 : Ptr ← load Ptr (Ptr.to 5 0) -- :89
  let t2 : Ptr ← forward t1 (toInt (0 : Int32)) 1
  let t3 : Int8 ← load Int8 t2
  let mut n : Int32 := (cast Int32 t3)
  let t4 : Ptr := (Ptr.to 6 0)
  store (Ptr.to 5 0) t4
  let t5 : Int32 ← mul n (1000 : Int32)
  let t6 : Ptr ← load Ptr (Ptr.to 5 0)
  let t7 : Ptr ← forward t6 (toInt (0 : Int32)) 1
  let t8 : Int8 ← load Int8 t7
  let t9 : Int32 ← add t5 (cast Int32 t8)
  return t9

/-- `sample::statics`, forms/numbers.cc:86 -/
def sample.statics : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 7 0) -- :86
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 7 0) t3
  let t4 : Int32 ← load Int32 (Ptr.to 7 0)
  return t4

/-- `sample::statics_twice`, forms/numbers.cc:87 -/
def sample.statics_twice : M Int32 := do
  let t1 : Int32 ← sample.statics -- :87
  let t2 : Int32 ← sample.statics
  return t2

/-- `sample::empty_case`, forms/numbers.cc:85 -/
def sample.empty_case (x : Int32) : M Int32 := do
  let mut x' : Int32 := x
  let mut s : Int32 := (0 : Int32) -- :85
  let t1 : Int32 := x'
  if t1 == (1 : Int32) || t1 == (2 : Int32) then
    let t2 : Int32 := (5 : Int32)
    s := t2
  return s

/-- `sample::default_first`, forms/numbers.cc:84 -/
def sample.default_first (x : Int32) : M Int32 := do
  let mut x' : Int32 := x
  let t1 : Int32 := x' -- :84
  if t1 == (4 : Int32) then
    return (2 : Int32)
  else
    return (1 : Int32)

/-- `sample::early`, forms/numbers.cc:83 :83 -/
def sample.early.loop_83 (x'₀ : Int32) : M (Option Int32 × Int32) := do
  let mut x' : Int32 := x'₀
  let mut back : Option Int32 := none
  for _ in Rounds.mk do -- :83
    if (decide (x' > (3 : Int32))) then
      back := some x'
      break
    let t1 : Int32 := x'
    let t2 : Int32 ← add t1 (1 : Int32)
    let t3 : Int32 := t2
    x' := t3
  return (back, x')

/-- `sample::early`, forms/numbers.cc:83 -/
def sample.early (x : Int32) : M Int32 := do
  let mut x' : Int32 := x
  let loop_83 : (Option Int32 × Int32) ← sample.early.loop_83 x' -- :83
  x' := loop_83.2
  if let some answer := loop_83.1 then
    return answer
  stop .forever

/-- `sample::nested`, forms/numbers.cc:82 :82 -/
def sample.nested.loop_82_2 (s₀ : Int32) (i : Int32) (j₀ : Int32) : M (Int32 × Int32) := do
  let mut s : Int32 := s₀
  let mut j : Int32 := j₀
  for _ in Rounds.mk do -- :82
    if !(decide (j < (3 : Int32))) then
      break
    if (j == (1 : Int32)) then
      break
    let t1 : Int32 ← mul i (3 : Int32)
    let t2 : Int32 ← add t1 j
    let t3 : Int32 ← add s t2
    let t4 : Int32 := t3
    s := t4
    let t5 : Int32 := j
    let t6 : Int32 ← add t5 (1 : Int32)
    let t7 : Int32 := t6
    j := t7
  return (s, j)

/-- `sample::nested`, forms/numbers.cc:82 :82 -/
def sample.nested.loop_82 (s₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut s : Int32 := s₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :82
    if !(decide (i < (3 : Int32))) then
      break
    let mut j : Int32 := (0 : Int32)
    let loop_82_2 : (Int32 × Int32) ← sample.nested.loop_82_2 s i j -- :82
    s := loop_82_2.1
    j := loop_82_2.2
    let t8 : Int32 := i
    let t9 : Int32 ← add t8 (1 : Int32)
    let t10 : Int32 := t9
    i := t10
  return (s, i)

/-- `sample::nested`, forms/numbers.cc:82 -/
def sample.nested : M Int32 := do
  let mut s : Int32 := (0 : Int32) -- :82
  let mut i : Int32 := (0 : Int32)
  let loop_82 : (Int32 × Int32) ← sample.nested.loop_82 s i -- :82
  s := loop_82.1
  i := loop_82.2
  return s

/-- `sample::go_in_behind`, forms/numbers.cc:81 :81 -/
def sample.go_in_behind.loop_81 (i'₀ : Int32) (n' : Int32) (s₀ : Int32) (k'₀ : Int32) (enters₀ : Bool) : M (Int32 × Int32 × Int32 × Bool) := do
  let mut i' : Int32 := i'₀
  let mut s : Int32 := s₀
  let mut k' : Int32 := k'₀
  let mut enters : Bool := enters₀
  for _ in Rounds.mk do -- :81
    if !enters then
      if !(decide (i' < n')) then
        break
      let t1 : Int32 ← mul i' (2 : Int32)
      let t2 : Int32 := t1
      k' := t2
      if (k' == (6 : Int32)) then
        let t3 : Int32 := i'
        let t4 : Int32 ← add t3 (1 : Int32)
        let t5 : Int32 := t4
        i' := t5
        continue
      if (decide (k' > (9 : Int32))) then
        break
    enters := false
    let t6 : Int32 ← mul s (10 : Int32)
    let t7 : Int32 ← add t6 k'
    let t8 : Int32 := t7
    s := t8
    let t9 : Int32 := i'
    let t10 : Int32 ← add t9 (1 : Int32)
    let t11 : Int32 := t10
    i' := t11
  return (i', s, k', enters)

/-- `sample::go_in_behind`, forms/numbers.cc:81 -/
def sample.go_in_behind (i : Int32) (n : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let mut n' : Int32 := n
  let mut s : Int32 := (0 : Int32) -- :81
  let mut k' : Int32 := (7 : Int32)
  let mut enters : Bool := true
  let loop_81 : (Int32 × Int32 × Int32 × Bool) ← sample.go_in_behind.loop_81 i' n' s k' enters -- :81
  i' := loop_81.1
  s := loop_81.2.1
  k' := loop_81.2.2.1
  enters := loop_81.2.2.2
  let t12 : Int32 ← mul s (100 : Int32)
  let t13 : Int32 ← add t12 i'
  return t13

/-- `sample::go_in_while`, forms/numbers.cc:80 :80 -/
def sample.go_in_while.loop_80 (n'₀ : Int32) (s₀ : Int32) (enters₀ : Bool) : M (Int32 × Int32 × Bool) := do
  let mut n' : Int32 := n'₀
  let mut s : Int32 := s₀
  let mut enters : Bool := enters₀
  for _ in Rounds.mk do -- :80
    if !enters then
      if !(decide (n' > (0 : Int32))) then
        break
    enters := false
    let t1 : Int32 ← mul s (10 : Int32)
    let t2 : Int32 ← add t1 n'
    let t3 : Int32 := t2
    s := t3
    if (n' == (7 : Int32)) then
      break
    let t4 : Int32 := n'
    let t5 : Int32 ← sub t4 (1 : Int32)
    let t6 : Int32 := t5
    n' := t6
  return (n', s, enters)

/-- `sample::go_in_while`, forms/numbers.cc:80 -/
def sample.go_in_while (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut s : Int32 := (0 : Int32) -- :80
  let mut enters : Bool := true
  let loop_80 : (Int32 × Int32 × Bool) ← sample.go_in_while.loop_80 n' s enters -- :80
  n' := loop_80.1
  s := loop_80.2.1
  enters := loop_80.2.2
  let t7 : Int32 ← mul s (100 : Int32)
  let t8 : Int32 ← add t7 n'
  return t8

/-- `sample::go_in`, forms/numbers.cc:79 :79 -/
def sample.go_in.loop_79 (i'₀ : Int32) (n' : Int32) (s₀ : Int32) (enters₀ : Bool) : M (Int32 × Int32 × Bool) := do
  let mut i' : Int32 := i'₀
  let mut s : Int32 := s₀
  let mut enters : Bool := enters₀
  for _ in Rounds.mk do -- :79
    if !enters then
      if !(decide (i' < n')) then
        break
    enters := false
    let t1 : Int32 ← mul s (10 : Int32)
    let t2 : Int32 ← add t1 i'
    let t3 : Int32 := t2
    s := t3
    if (i' == (4 : Int32)) then
      let t4 : Int32 := i'
      let t5 : Int32 ← add t4 (1 : Int32)
      let t6 : Int32 := t5
      i' := t6
      continue
    let t7 : Int32 ← add s (1 : Int32)
    let t8 : Int32 := t7
    s := t8
    let t9 : Int32 := i'
    let t10 : Int32 ← add t9 (1 : Int32)
    let t11 : Int32 := t10
    i' := t11
  return (i', s, enters)

/-- `sample::go_in`, forms/numbers.cc:79 -/
def sample.go_in (i : Int32) (n : Int32) : M Int32 := do
  let mut i' : Int32 := i
  let mut n' : Int32 := n
  let mut s : Int32 := (0 : Int32) -- :79
  let mut enters : Bool := true
  let loop_79 : (Int32 × Int32 × Bool) ← sample.go_in.loop_79 i' n' s enters -- :79
  i' := loop_79.1
  s := loop_79.2.1
  enters := loop_79.2.2
  return s

/-- `sample::beside_a_constant`, forms/numbers.cc:78 :78 -/
def sample.beside_a_constant.loop_78 (s₀ : Int32) (k'3₀ : UInt32) : M (Option Int32 × Int32 × UInt32) := do
  let mut s : Int32 := s₀
  let mut k'3 : UInt32 := k'3₀
  let mut back : Option Int32 := none
  for _ in Rounds.mk do -- :78
    if !(decide (k'3 < (cast UInt32 (3 : Int32)))) then
      break
    if (k'3 == (cast UInt32 (2 : Int32))) then
      let t1 : Int32 ← mul (cast Int32 k.PLAIN_ONE) (10 : Int32)
      let t2 : Int32 ← add s t1
      back := some t2
      break
    let t3 : Int32 := (cast Int32 ((cast UInt32 s) + k'3))
    s := t3
    let t4 : UInt32 := k'3
    let t5 : UInt32 := (t4 + (1 : UInt32))
    k'3 := t5
  return (back, s, k'3)

/-- `sample::beside_a_constant`, forms/numbers.cc:78 -/
def sample.beside_a_constant (k' : Int32) : M Int32 := do
  let mut k'2 : Int32 := k'
  let mut s : Int32 := (cast Int32 k.PLAIN_TWO) -- :78
  let mut k'3 : UInt32 := (cast UInt32 (1 : Int32))
  let loop_78 : (Option Int32 × Int32 × UInt32) ← sample.beside_a_constant.loop_78 s k'3 -- :78
  s := loop_78.2.1
  k'3 := loop_78.2.2
  if let some answer := loop_78.1 then
    return answer
  return k'2

/-- `sample::go_back`, forms/numbers.cc:77 :77 -/
def sample.go_back.loop_77 (i₀ : Int32) (go₀ : Nat) : M (Option Int32 × Int32 × Nat) := do
  let mut i : Int32 := i₀
  let mut go : Nat := go₀
  let mut back : Option Int32 := none
  for _ in Rounds.mk do -- :77
    if go ≤ 0 then
      i := (0 : Int32)
    if go ≤ 1 then
      let t1 : Int32 := i
      let t2 : Int32 ← add t1 (1 : Int32)
      let t3 : Int32 := t2
      i := t3
      if (decide (i < (5 : Int32))) then
        go := 1
        continue
      back := some i
      break
    break
  return (back, i, go)

/-- `sample::go_back`, forms/numbers.cc:77 -/
def sample.go_back : M Int32 := do
  let mut i : Int32 := (default : Int32) -- :77
  let mut go : Nat := 0
  let loop_77 : (Option Int32 × Int32 × Nat) ← sample.go_back.loop_77 i go -- :77
  i := loop_77.2.1
  go := loop_77.2.2
  if let some answer := loop_77.1 then
    return answer
  undefined "the end of a function that gives something"

/-- `sample::gone`, forms/numbers.cc:70 :70 -/
def sample.gone.loop_70 (x' : Int32) (s₀ : Int32) (go₀ : Nat) : M (Option Int32 × Int32 × Nat) := do
  let mut s : Int32 := s₀
  let mut go : Nat := go₀
  let mut back : Option Int32 := none
  for _ in Rounds.mk do -- :70
    if go ≤ 0 then
      s := (0 : Int32)
      if (isTrue x') then
        go := 1
        continue
      let t1 : Int32 := (1 : Int32)
      s := t1
    if go ≤ 1 then
      let t2 : Int32 ← add s (10 : Int32)
      let t3 : Int32 := t2
      s := t3
      back := some s
      break
    break
  return (back, s, go)

/-- `sample::gone`, forms/numbers.cc:70 -/
def sample.gone (x : Int32) : M Int32 := do
  let mut x' : Int32 := x
  let mut s : Int32 := (default : Int32) -- :70
  let mut go : Nat := 0
  let loop_70 : (Option Int32 × Int32 × Nat) ← sample.gone.loop_70 x' s go -- :70
  s := loop_70.2.1
  go := loop_70.2.2
  if let some answer := loop_70.1 then
    return answer
  undefined "the end of a function that gives something"

/-- `sample::switch_in_loop`, forms/numbers.cc:69 :69 -/
def sample.switch_in_loop.loop_69 (s₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut s : Int32 := s₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :69
    if !(decide (i < (4 : Int32))) then
      break
    let t1 : Int32 := i
    if t1 == (1 : Int32) then
      let t2 : Int32 := i
      let t3 : Int32 ← add t2 (1 : Int32)
      let t4 : Int32 := t3
      i := t4
      continue
    else if t1 == (3 : Int32) then
      let t5 : Int32 ← add s (100 : Int32)
      let t6 : Int32 := t5
      s := t6
    let t7 : Int32 ← add s i
    let t8 : Int32 := t7
    s := t8
    let t9 : Int32 := i
    let t10 : Int32 ← add t9 (1 : Int32)
    let t11 : Int32 := t10
    i := t11
  return (s, i)

/-- `sample::switch_in_loop`, forms/numbers.cc:69 -/
def sample.switch_in_loop : M Int32 := do
  let mut s : Int32 := (0 : Int32) -- :69
  let mut i : Int32 := (0 : Int32)
  let loop_69 : (Int32 × Int32) ← sample.switch_in_loop.loop_69 s i -- :69
  s := loop_69.1
  i := loop_69.2
  return s

/-- `sample::switched`, forms/numbers.cc:68 :68 -/
def sample.switched.loop_68 (s₀ : Int32) (t1 : Int32) (on₀ : Bool) : M (Int32 × Bool) := do
  let mut s : Int32 := s₀
  let mut on : Bool := on₀
  for _ in Rounds.mk do -- :68
    if on || t1 == (1 : Int32) then
      on := true
      let t2 : Int32 ← add s (1 : Int32)
      let t3 : Int32 := t2
      s := t3
    if on || t1 == (2 : Int32) then
      on := true
      let t4 : Int32 ← add s (2 : Int32)
      let t5 : Int32 := t4
      s := t5
      break
    if on || !(t1 == (1 : Int32) || t1 == (2 : Int32) || t1 == (3 : Int32)) then
      on := true
      let t6 : Int32 ← add s (100 : Int32)
      let t7 : Int32 := t6
      s := t7
    if on || t1 == (3 : Int32) then
      on := true
      let t8 : Int32 ← add s (3 : Int32)
      let t9 : Int32 := t8
      s := t9
    break
  return (s, on)

/-- `sample::switched`, forms/numbers.cc:68 -/
def sample.switched (x : Int32) : M Int32 := do
  let mut x' : Int32 := x
  let mut s : Int32 := (0 : Int32) -- :68
  let t1 : Int32 := x'
  let mut on : Bool := false
  let loop_68 : (Int32 × Bool) ← sample.switched.loop_68 s t1 on -- :68
  s := loop_68.1
  on := loop_68.2
  return s

/-- `sample::do_loop`, forms/numbers.cc:67 :67 -/
def sample.do_loop.loop_67 (i₀ : Int32) (s₀ : Int32) : M (Int32 × Int32) := do
  let mut i : Int32 := i₀
  let mut s : Int32 := s₀
  for _ in Rounds.mk do -- :67
    let t1 : Int32 := i
    let t2 : Int32 ← add t1 (1 : Int32)
    let t3 : Int32 := t2
    i := t3
    if (i == (2 : Int32)) then
      if !(decide (i < (4 : Int32))) then
        break
      continue
    let t4 : Int32 ← add s i
    let t5 : Int32 := t4
    s := t5
    if !(decide (i < (4 : Int32))) then
      break
  return (i, s)

/-- `sample::do_loop`, forms/numbers.cc:67 -/
def sample.do_loop : M Int32 := do
  let mut i : Int32 := (0 : Int32) -- :67
  let mut s : Int32 := (0 : Int32)
  let loop_67 : (Int32 × Int32) ← sample.do_loop.loop_67 i s -- :67
  i := loop_67.1
  s := loop_67.2
  return s

/-- `sample::loop`, forms/numbers.cc:66 :66 -/
def sample.loop.loop_66 (n' : Int32) (s₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut s : Int32 := s₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :66
    if !(decide (i < n')) then
      break
    if (i == (2 : Int32)) then
      let t1 : Int32 := i
      let t2 : Int32 ← add t1 (1 : Int32)
      let t3 : Int32 := t2
      i := t3
      continue
    if (i == (5 : Int32)) then
      break
    let t4 : Int32 ← add s i
    let t5 : Int32 := t4
    s := t5
    let t6 : Int32 := i
    let t7 : Int32 ← add t6 (1 : Int32)
    let t8 : Int32 := t7
    i := t8
  return (s, i)

/-- `sample::loop`, forms/numbers.cc:66 -/
def sample.loop (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let mut s : Int32 := (0 : Int32) -- :66
  let mut i : Int32 := (0 : Int32)
  let loop_66 : (Int32 × Int32) ← sample.loop.loop_66 n' s i -- :66
  s := loop_66.1
  i := loop_66.2
  return s

/-- `sample::array_part`, forms/numbers.cc:63 -/
def sample.array_part : M Int32 := do
  let a : Ptr ← alloc 16 -- :63
  store a (5 : Int32)
  store (a +ₚ 4) (0 : Int32)
  store (a +ₚ 8) (0 : Int32)
  store (a +ₚ 12) (0 : Int32)
  let t1 : Ptr ← forward a (toInt (0 : Int32)) 4
  let t2 : Int32 ← load Int32 t1
  let t3 : Int32 ← mul t2 (10 : Int32)
  let t4 : Ptr ← forward a (toInt (3 : Int32)) 4
  let t5 : Int32 ← load Int32 t4
  let t6 : Int32 ← add t3 t5
  return t6

/-- `sample::array_of_pairs`, forms/numbers.cc:62 -/
def sample.array_of_pairs : M Int32 := do
  let a : Ptr ← alloc (2 * size_of_sample_Pair) -- :62
  store (a +ₚ at_sample_Pair_a) (1 : Int32)
  store (a +ₚ at_sample_Pair_b) (2 : Int32)
  store ((a +ₚ 8) +ₚ at_sample_Pair_a) (3 : Int32)
  store ((a +ₚ 8) +ₚ at_sample_Pair_b) (4 : Int32)
  let mut p : Ptr := a
  let t1 : Ptr := p
  let t2 : Ptr ← forward t1 1 8
  let t3 : Ptr := t2
  p := t3
  let t4 : Int32 := (8 : Int32)
  store (p +ₚ at_sample_Pair_a) t4
  let t5 : Ptr ← forward a (toInt (1 : Int32)) 8
  let t6 : Int32 ← load Int32 (t5 +ₚ at_sample_Pair_a)
  return t6

/-- `sample::array_copy`, forms/numbers.cc:61 -/
def sample.array_copy : M Int32 := do
  let a : Ptr ← alloc 12 -- :61
  store a (1 : Int32)
  store (a +ₚ 4) (2 : Int32)
  store (a +ₚ 8) (3 : Int32)
  let mut p : Ptr := a
  let t1 : Ptr ← forward p (toInt (1 : Int32)) 4
  let t2 : Int32 := (7 : Int32)
  store t1 t2
  let t3 : Ptr ← forward a (toInt (1 : Int32)) 4
  let t4 : Int32 ← load Int32 t3
  return t4

/-- `sample::by_const_ref`, forms/numbers.cc:59 -/
def sample.by_const_ref (x : Ptr) (p : Ptr) : M Int32 := do
  let mut p' : Ptr := p
  let t1 : Int32 := (5 : Int32) -- :59
  store p' t1
  let t2 : Int32 ← load Int32 x
  return t2

/-- `sample::aliased`, forms/numbers.cc:60 -/
def sample.aliased : M Int32 := do
  let x : Ptr ← alloc 4 -- :60
  store x (1 : Int32)
  let t1 : Int32 ← sample.by_const_ref x x
  return t1

/-- `sample::by_reference`, forms/numbers.cc:58 -/
def sample.by_reference : M Int32 := do
  let a : Ptr ← alloc size_of_sample_Pair -- :58
  store (a +ₚ at_sample_Pair_a) (1 : Int32)
  store (a +ₚ at_sample_Pair_b) (2 : Int32)
  let b : Ptr := a
  let t1 : Int32 := (9 : Int32)
  store (b +ₚ at_sample_Pair_a) t1
  let t2 : Int32 ← load Int32 (a +ₚ at_sample_Pair_a)
  let t3 : Int32 ← mul t2 (10 : Int32)
  let t4 : Int32 ← load Int32 (b +ₚ at_sample_Pair_a)
  let t5 : Int32 ← add t3 t4
  return t5

/-- `sample::Pair::Pair`, forms/numbers.cc:11 -/
def sample.Pair.Pair_11 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (unnamed' +ₚ at_sample_Pair_a)
  store (this +ₚ at_sample_Pair_a) t1
  let t2 : Int32 ← load Int32 (unnamed' +ₚ at_sample_Pair_b)
  store (this +ₚ at_sample_Pair_b) t2

/-- `sample::copies`, forms/numbers.cc:57 -/
def sample.copies : M Int32 := do
  let a : Ptr ← alloc size_of_sample_Pair -- :57
  store (a +ₚ at_sample_Pair_a) (1 : Int32)
  store (a +ₚ at_sample_Pair_b) (2 : Int32)
  let b : Ptr ← alloc size_of_sample_Pair
  sample.Pair.Pair_11 b a
  let t1 : Int32 := (9 : Int32)
  store (b +ₚ at_sample_Pair_a) t1
  let t2 : Int32 ← load Int32 (a +ₚ at_sample_Pair_a)
  let t3 : Int32 ← mul t2 (10 : Int32)
  let t4 : Int32 ← load Int32 (b +ₚ at_sample_Pair_a)
  let t5 : Int32 ← add t3 t4
  return t5

/-- `sample::compound_left`, forms/numbers.cc:54 -/
def sample.compound_left (p : Ptr) : M Int32 := do
  let mut p' : Ptr := p
  let mut i : Int32 := (0 : Int32) -- :54
  let t1 : Int32 := i
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  i := t3
  let t4 : Ptr ← forward p' (toInt t1) 4
  let t5 : Int32 ← load Int32 t4
  let t6 : Int32 ← add t5 (5 : Int32)
  let t7 : Int32 := t6
  store t4 t7
  let t8 : Ptr ← forward p' (toInt (0 : Int32)) 4
  let t9 : Int32 ← load Int32 t8
  let t10 : Int32 ← mul t9 (10 : Int32)
  let t11 : Int32 ← add t10 i
  return t11

/-- `sample::c_compound_left`, forms/numbers.cc:108 -/
def sample.c_compound_left : M Int32 := do
  let p : Ptr ← alloc 12 -- :108
  store p (1 : Int32)
  store (p +ₚ 4) (2 : Int32)
  store (p +ₚ 8) (3 : Int32)
  let t1 : Int32 ← sample.compound_left p
  return t1

/-- `sample::post_in_index`, forms/numbers.cc:53 -/
def sample.post_in_index (p : Ptr) : M Int32 := do
  let mut p' : Ptr := p
  let mut i : Int32 := (0 : Int32) -- :53
  let t1 : Int32 := i
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  i := t3
  let t4 : Ptr ← forward p' (toInt t1) 4
  let t5 : Int32 := (7 : Int32)
  store t4 t5
  let t6 : Int32 := i
  let t7 : Int32 ← add t6 (1 : Int32)
  let t8 : Int32 := t7
  i := t8
  let t9 : Ptr ← forward p' (toInt t6) 4
  let t10 : Int32 := (8 : Int32)
  store t9 t10
  let t11 : Ptr ← forward p' (toInt (0 : Int32)) 4
  let t12 : Int32 ← load Int32 t11
  let t13 : Int32 ← mul t12 (100 : Int32)
  let t14 : Ptr ← forward p' (toInt (1 : Int32)) 4
  let t15 : Int32 ← load Int32 t14
  let t16 : Int32 ← mul t15 (10 : Int32)
  let t17 : Int32 ← add t13 t16
  let t18 : Int32 ← add t17 i
  return t18

/-- `sample::c_post_in_index`, forms/numbers.cc:107 -/
def sample.c_post_in_index : M Int32 := do
  let p : Ptr ← alloc 12 -- :107
  store p (1 : Int32)
  store (p +ₚ 4) (2 : Int32)
  store (p +ₚ 8) (3 : Int32)
  let t1 : Int32 ← sample.post_in_index p
  return t1

/-- `sample::bump`, forms/numbers.cc:49 -/
def sample.bump (n : Ptr) : M Int32 := do
  let mut n' : Ptr := n
  let t1 : Int32 ← load Int32 n' -- :49
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store n' t3
  let t4 : Int32 ← load Int32 n'
  return t4

/-- `sample::and_then`, forms/numbers.cc:52 -/
def sample.and_then (n : Ptr) : M Int32 := do
  let mut n' : Ptr := n
  let t1 : Int32 ← sample.bump n' -- :52
  let mut t3 : Bool := (decide (t1 > (100 : Int32)))
  if t3 then
    let t2 : Int32 ← sample.bump n'
    t3 := (decide (t2 > (0 : Int32)))
  let t4 : Bool := t3
  let mut t5 : Int32 := (default : Int32)
  if t4 then
    let t6 : Int32 ← load Int32 n'
    t5 := t6
  else
    let t7 : Int32 ← load Int32 n'
    let t8 : Int32 ← mul t7 (10 : Int32)
    t5 := t8
  let t9 : Int32 := t5
  return t9

/-- `sample::c_and_then`, forms/numbers.cc:106 -/
def sample.c_and_then : M Int32 := do
  let n : Ptr ← alloc 4 -- :106
  store n (1 : Int32)
  let t1 : Int32 ← sample.and_then n
  return t1

/-- `sample::comma`, forms/numbers.cc:51 -/
def sample.comma (n : Ptr) : M Int32 := do
  let mut n' : Ptr := n
  let t1 : Int32 ← sample.bump n' -- :51
  let t2 : Int32 ← sample.bump n'
  return t2

/-- `sample::c_comma`, forms/numbers.cc:105 -/
def sample.c_comma : M Int32 := do
  let n : Ptr ← alloc 4 -- :105
  store n (1 : Int32)
  let t1 : Int32 ← sample.comma n
  return t1

/-- `sample::args_order`, forms/numbers.cc:50 -/
def sample.args_order (n : Ptr) : M Int32 := do
  let mut n' : Ptr := n
  let t1 : Int32 ← sample.bump n' -- :50
  let mut a : Int32 := t1
  let t2 : Int32 ← mul a (10 : Int32)
  let t3 : Int32 ← sample.bump n'
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::c_args_order`, forms/numbers.cc:104 -/
def sample.c_args_order : M Int32 := do
  let n : Ptr ← alloc 4 -- :104
  store n (1 : Int32)
  let t1 : Int32 ← sample.args_order n
  return t1

/-- `sample::assign_order`, forms/numbers.cc:48 -/
def sample.assign_order (p : Ptr) : M Int32 := do
  let mut p' : Ptr := p
  let mut i : Int32 := (0 : Int32) -- :48
  let t1 : Int32 := (2 : Int32)
  i := t1
  let t2 : Ptr ← forward p' (toInt i) 4
  let t3 : Int32 := t1
  store t2 t3
  let t4 : Ptr ← forward p' (toInt (0 : Int32)) 4
  let t5 : Int32 ← load Int32 t4
  let t6 : Int32 ← mul t5 (10 : Int32)
  let t7 : Ptr ← forward p' (toInt (2 : Int32)) 4
  let t8 : Int32 ← load Int32 t7
  let t9 : Int32 ← add t6 t8
  return t9

/-- `sample::c_assign_order`, forms/numbers.cc:103 -/
def sample.c_assign_order : M Int32 := do
  let p : Ptr ← alloc 16 -- :103
  store p (5 : Int32)
  store (p +ₚ 4) (6 : Int32)
  store (p +ₚ 8) (7 : Int32)
  store (p +ₚ 12) (8 : Int32)
  let t1 : Int32 ← sample.assign_order p
  return t1

/-- `sample::to_int`, forms/numbers.cc:43 -/
def sample.to_int (d : Double) : M Int32 := do
  let mut d' : Double := d
  let t1 : Int32 ← (Double.toWhole d' : M Int32) -- :43
  return t1

/-- `sample::float_div`, forms/numbers.cc:45 -/
def sample.float_div (a : Single) (b : Single) : M Double := do
  let mut a' : Single := a
  let mut b' : Single := b
  let mut c : Single := (Single.div a' b') -- :45
  return (Single.double c)

/-- `sample::float_eq`, forms/numbers.cc:44 -/
def sample.float_eq (a : Single) : M Int32 := do
  let mut a' : Single := a
  return (cast Int32 (Double.eq (Single.double a') (Double.ofFraction 10000000000000001 (10 ^ 17)))) -- :44

/-- `sample::float_of_int`, forms/numbers.cc:42 -/
def sample.float_of_int (n : Int32) : M Double := do
  let mut n' : Int32 := n
  return (Single.double (Single.ofWhole n')) -- :42

/-- `sample::float_lit`, forms/numbers.cc:41 -/
def sample.float_lit : M Double := do
  return (Single.double (Single.ofFraction 100000001 (10 ^ 9))) -- :41

/-- `sample::float_mul`, forms/numbers.cc:40 -/
def sample.float_mul (a : Single) (b : Single) (c : Single) : M Double := do
  let mut a' : Single := a
  let mut b' : Single := b
  let mut c' : Single := c
  return (Single.double (Single.add (Single.mul a' b') c')) -- :40

/-- `sample::tern_sign`, forms/numbers.cc:37 -/
def sample.tern_sign (c : Int32) (a : Int32) (b : UInt32) : M Int32 := do
  let mut c' : Int32 := c
  let mut a' : Int32 := a
  let mut b' : UInt32 := b
  return (cast Int32 (decide ((if (isTrue c') then (cast UInt32 a') else b') > (cast UInt32 (0 : Int32))))) -- :37

/-- `sample::not_not`, forms/numbers.cc:36 -/
def sample.not_not (a : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let t1 : Int32 ← add (cast Int32 (!(!(isTrue a')))) (~~~a') -- :36
  return t1

/-- `sample::bool_sum`, forms/numbers.cc:35 -/
def sample.bool_sum (a : Bool) (b : Bool) : M Int32 := do
  let mut a' : Bool := a
  let mut b' : Bool := b
  let t1 : Int32 ← add (cast Int32 a') (cast Int32 b') -- :35
  return t1

/-- `sample::plus_eq`, forms/numbers.cc:34 -/
def sample.plus_eq (a : UInt8) (b : Int32) : M UInt8 := do
  let mut a' : UInt8 := a
  let mut b' : Int32 := b
  let t1 : Int32 ← add (cast Int32 a') b' -- :34
  let t2 : UInt8 := (cast UInt8 t1)
  a' := t2
  return a'

/-- `sample::sum_of_shorts`, forms/numbers.cc:33 -/
def sample.sum_of_shorts (a : UInt16) (b : UInt16) : M Int64 := do
  let mut a' : UInt16 := a
  let mut b' : UInt16 := b
  let t1 : Int32 ← mul (cast Int32 a') (cast Int32 b') -- :33
  return (cast Int64 t1)

/-- `sample::minus_unsigned`, forms/numbers.cc:32 -/
def sample.minus_unsigned (a : UInt32) (b : UInt32) : M Int32 := do
  let mut a' : UInt32 := a
  let mut b' : UInt32 := b
  return (cast Int32 (decide ((a' - b') > (cast UInt32 (0 : Int32))))) -- :32

/-- `sample::mixed`, forms/numbers.cc:31 -/
def sample.mixed (a : Int32) (b : UInt32) : M Int64 := do
  let mut a' : Int32 := a
  let mut b' : UInt32 := b
  return (cast Int64 (decide ((cast UInt32 a') < b'))) -- :31

/-- `sample::neg_div`, forms/numbers.cc:30 -/
def sample.neg_div (a : Int32) (b : Int32) : M Int32 := do
  let mut a' : Int32 := a
  let mut b' : Int32 := b
  let t1 : Int32 ← quotient a' b' -- :30
  let t2 : Int32 ← mul t1 (1000 : Int32)
  let t3 : Int32 ← remainder a' b'
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::hex_float`, forms/numbers.cc:29 -/
def sample.hex_float : M Int32 := do
  return (cast Int32 (Double.eq (Double.ofFraction (16 * 10 ^ 0) 1) (Double.ofFraction (16 * 10 ^ 0) 1))) -- :29

/-- `sample::multi_char`, forms/numbers.cc:28 -/
def sample.multi_char : M Int32 := do
  return (24930 : Int32) -- :28

/-- `sample::char_escape`, forms/numbers.cc:27 -/
def sample.char_escape : M Int32 := do
  return (255 : Int32) -- :27

/-- `sample::char_sign`, forms/numbers.cc:26 -/
def sample.char_sign (c : Int8) : M Int32 := do
  let mut c' : Int8 := c
  return (cast Int32 c') -- :26

/-- `sample::max_plus`, forms/numbers.cc:25 -/
def sample.max_plus (x : UInt32) : M Int64 := do
  let mut x' : UInt32 := x
  return (cast Int64 (x' + (cast UInt32 (1 : Int32)))) -- :25

/-- `sample::literal_long`, forms/numbers.cc:24 -/
def sample.literal_long : M Int64 := do
  let t1 : Int64 ← add (cast Int64 (4294967295 : UInt32)) (1 : Int64) -- :24
  return t1

/-- `sample::literal_wraps`, forms/numbers.cc:23 -/
def sample.literal_wraps : M Int64 := do
  return (cast Int64 ((4294967295 : UInt32) + (cast UInt32 (1 : Int32)))) -- :23

/-- `sample::negated_in_long`, forms/numbers.cc:22 -/
def sample.negated_in_long : M Int64 := do
  return (cast Int64 (-(1 : UInt32))) -- :22

/-- `sample::negated_unsigned`, forms/numbers.cc:21 -/
def sample.negated_unsigned : M UInt32 := do
  return (-(1 : UInt32)) -- :21

/-- `sample::long_shift`, forms/numbers.cc:20 -/
def sample.long_shift : M Int32 := do
  let mut one : Int32 := (1 : Int32) -- :20
  let t1 : Int32 ← shiftLeft one (31 : Int32)
  return t1

/-- `sample::shift_in_sign`, forms/numbers.cc:19 -/
def sample.shift_in_sign (x : Int32) : M Int32 := do
  let mut x' : Int32 := x
  let t1 : Int32 ← shiftLeft x' (31 : Int32) -- :19
  return t1

/-- `sample::union_bytes`, forms/numbers.cc:18 -/
def sample.union_bytes (x : UInt32) : M Int32 := do
  let mut x' : UInt32 := x
  let b : Ptr ← alloc size_of_sample_Both -- :18
  let t1 : UInt32 := x'
  store (b +ₚ at_sample_Both_n) t1
  let t2 : Ptr ← forward (b +ₚ at_sample_Both_bytes) (toInt (1 : Int32)) 1
  let t3 : UInt8 ← load UInt8 t2
  return (cast Int32 t3)

/-- `sample::bit_field`, forms/numbers.cc:17 -/
def sample.bit_field (x : Int32) : M Int32 := do
  let mut x' : Int32 := x
  let b : Ptr ← alloc size_of_sample_Bits -- :17
  let t1 : UInt32 := (inBits 3 (cast UInt32 x'))
  storeBits 0 3 (b +ₚ at_sample_Bits_a) t1
  let t2 : UInt32 := (inBits 5 (cast UInt32 x'))
  storeBits 3 5 (b +ₚ at_sample_Bits_b) t2
  let t3 : Int32 := (0 : Int32)
  store (b +ₚ at_sample_Bits_c) t3
  let t4 : UInt32 ← loadBits UInt32 0 3 (b +ₚ at_sample_Bits_a)
  let t5 : Int32 ← mul (cast Int32 t4) (100 : Int32)
  let t6 : UInt32 ← loadBits UInt32 3 5 (b +ₚ at_sample_Bits_b)
  let t7 : Int32 ← add t5 (cast Int32 t6)
  return t7

/-- `sample::high_enum`, forms/numbers.cc:16 -/
def sample.high_enum : M Int64 := do
  let mut p : UInt32 := sample.kHigh -- :16
  return (cast Int64 p)

/-- `sample::enum_from_memory`, forms/numbers.cc:15 -/
def sample.enum_from_memory (p : Ptr) : M Int32 := do
  let mut p' : Ptr := p
  let mut s : Ptr := p' -- :15
  let t1 : UInt8 ← load UInt8 s
  return (cast Int32 t1)

/-- `sample::c_enum_from_memory`, forms/numbers.cc:102 -/
def sample.c_enum_from_memory : M Int32 := do
  let b : Ptr ← alloc 2 -- :102
  store b (cast UInt8 (200 : Int32))
  store (b +ₚ 1) (cast UInt8 (1 : Int32))
  let t1 : Int32 ← sample.enum_from_memory b
  return t1

/-- `sample::narrow_enum`, forms/numbers.cc:14 -/
def sample.narrow_enum (x : Int32) : M Int32 := do
  let mut x' : Int32 := x
  return (cast Int32 (cast UInt8 x')) -- :14

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32 (f : Ptr) (a0 : Int32) : M Int32 := do
  if f == Ptr.code 0 then
    return (← sample.narrow_enum a0)
  undefined "a call through a pointer that leads to no such function"

/-- One that is too deep never ends. -/
def never : Through where
  byPointer_Int32_Int32 _ _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (through : Thunk Through) : Through where
  byPointer_Int32_Int32 a0 a1 := called.byPointer_Int32_Int32 a0 a1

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
  ("narrow_enum 300", do return shown (← sample.narrow_enum (300 : Int32)), "0 44"),
  ("narrow_enum -1", do return shown (← sample.narrow_enum (-1 : Int32)), "0 255"),
  ("c_enum_from_memory", do return shown (← sample.c_enum_from_memory), "0 200"),
  ("high_enum", do return shown (← sample.high_enum), "0 2147483648"),
  ("bit_field 9", do return shown (← sample.bit_field (9 : Int32)), "0 109"),
  ("bit_field 77", do return shown (← sample.bit_field (77 : Int32)), "0 513"),
  ("union_bytes 305419896", do return shown (← sample.union_bytes (305419896 : UInt32)), "0 86"),
  ("shift_in_sign 1", do return shown (← sample.shift_in_sign (1 : Int32)), "0 -2147483648"),
  ("shift_in_sign 3", do return shown (← sample.shift_in_sign (3 : Int32)), "0 -2147483648"),
  ("long_shift", do return shown (← sample.long_shift), "0 -2147483648"),
  ("negated_unsigned", do return shown (← sample.negated_unsigned), "0 4294967295"),
  ("negated_in_long", do return shown (← sample.negated_in_long), "0 4294967295"),
  ("literal_wraps", do return shown (← sample.literal_wraps), "0 0"),
  ("literal_long", do return shown (← sample.literal_long), "0 4294967296"),
  ("max_plus 4294967295", do return shown (← sample.max_plus (4294967295 : UInt32)), "0 0"),
  ("char_sign 200", do return shown (← sample.char_sign (200 : Int8)), "0 -56"),
  ("char_sign -56", do return shown (← sample.char_sign (-56 : Int8)), "0 -56"),
  ("char_escape", do return shown (← sample.char_escape), "0 255"),
  ("multi_char", do return shown (← sample.multi_char), "0 24930"),
  ("hex_float", do return shown (← sample.hex_float), "0 1"),
  ("neg_div -7 2", do return shown (← sample.neg_div (-7 : Int32) (2 : Int32)), "0 -3001"),
  ("neg_div 7 -2", do return shown (← sample.neg_div (7 : Int32) (-2 : Int32)), "0 -2999"),
  ("neg_div -2147483648 3", do return shown (← sample.neg_div (-2147483648 : Int32) (3 : Int32)), "undefined"),
  ("mixed -1 1", do return shown (← sample.mixed (-1 : Int32) (1 : UInt32)), "0 0"),
  ("minus_unsigned 1 2", do return shown (← sample.minus_unsigned (1 : UInt32) (2 : UInt32)), "0 1"),
  ("sum_of_shorts 65535 3", do return shown (← sample.sum_of_shorts (65535 : UInt16) (3 : UInt16)), "0 196605"),
  ("plus_eq 250 10", do return shown (← sample.plus_eq (250 : UInt8) (10 : Int32)), "0 4"),
  ("bool_sum true true", do return shown (← sample.bool_sum true true), "0 2"),
  ("not_not 5", do return shown (← sample.not_not (5 : Int32)), "0 -5"),
  ("not_not 0", do return shown (← sample.not_not (0 : Int32)), "0 -1"),
  ("tern_sign 1 -1 5", do return shown (← sample.tern_sign (1 : Int32) (-1 : Int32) (5 : UInt32)), "0 1"),
  ("float_mul d1/10 d1/10 d1/10", do return shownDouble (← sample.float_mul (Single.ofBits 1036831949) (Single.ofBits 1036831949) (Single.ofBits 1036831949)), "1 4592590755964387328"),
  ("float_mul d16777216 d1 d1", do return shownDouble (← sample.float_mul (Single.ofBits 1266679808) (Single.ofBits 1065353216) (Single.ofBits 1065353216)), "1 4715268809856909312"),
  ("float_lit", do return shownDouble (← sample.float_lit), "1 4591870180174331904"),
  ("float_of_int 16777217", do return shownDouble (← sample.float_of_int (16777217 : Int32)), "1 4715268809856909312"),
  ("float_eq d1/10", do return shown (← sample.float_eq (Single.ofBits 1036831949)), "0 0"),
  ("float_div d1 d3", do return shownDouble (← sample.float_div (Single.ofBits 1065353216) (Single.ofBits 1077936128)), "1 4599676419600023552"),
  ("to_int d-5/2", do return shown (← sample.to_int (show Double from EcmaEngine.Binary64.ofBits 13836183955189006336)), "0 -2"),
  ("to_int d5/2", do return shown (← sample.to_int (show Double from EcmaEngine.Binary64.ofBits 4612811918334230528)), "0 2"),
  ("c_assign_order", do return shown (← sample.c_assign_order), "0 52"),
  ("c_args_order", do return shown (← sample.c_args_order), "0 23"),
  ("c_comma", do return shown (← sample.c_comma), "0 3"),
  ("c_and_then", do return shown (← sample.c_and_then), "0 20"),
  ("c_post_in_index", do return shown (← sample.c_post_in_index), "0 782"),
  ("c_compound_left", do return shown (← sample.c_compound_left), "0 61"),
  ("copies", do return shown (← sample.copies), "0 19"),
  ("by_reference", do return shown (← sample.by_reference), "0 99"),
  ("aliased", do return shown (← sample.aliased), "0 5"),
  ("array_copy", do return shown (← sample.array_copy), "0 7"),
  ("array_of_pairs", do return shown (← sample.array_of_pairs), "0 8"),
  ("array_part", do return shown (← sample.array_part), "0 50"),
  ("loop 10", do return shown (← sample.loop (10 : Int32)), "0 8"),
  ("loop 3", do return shown (← sample.loop (3 : Int32)), "0 1"),
  ("do_loop", do return shown (← sample.do_loop), "0 8"),
  ("switched 1", do return shown (← sample.switched (1 : Int32)), "0 3"),
  ("switched 2", do return shown (← sample.switched (2 : Int32)), "0 2"),
  ("switched 3", do return shown (← sample.switched (3 : Int32)), "0 3"),
  ("switched 9", do return shown (← sample.switched (9 : Int32)), "0 103"),
  ("switch_in_loop", do return shown (← sample.switch_in_loop), "0 105"),
  ("gone 0", do return shown (← sample.gone (0 : Int32)), "0 11"),
  ("gone 1", do return shown (← sample.gone (1 : Int32)), "0 10"),
  ("go_back", do return shown (← sample.go_back), "0 5"),
  ("beside_a_constant 9", do return shown (← sample.beside_a_constant (9 : Int32)), "0 13"),
  ("go_in 0 0", do return shown (← sample.go_in (0 : Int32) (0 : Int32)), "0 1"),
  ("go_in 9 0", do return shown (← sample.go_in (9 : Int32) (0 : Int32)), "0 10"),
  ("go_in 2 6", do return shown (← sample.go_in (2 : Int32) (6 : Int32)), "0 3446"),
  ("go_in_while 0", do return shown (← sample.go_in_while (0 : Int32)), "0 -1"),
  ("go_in_while 3", do return shown (← sample.go_in_while (3 : Int32)), "0 32100"),
  ("go_in_while 8", do return shown (← sample.go_in_while (8 : Int32)), "0 8707"),
  ("go_in_behind 0 0", do return shown (← sample.go_in_behind (0 : Int32) (0 : Int32)), "0 701"),
  ("go_in_behind 0 3", do return shown (← sample.go_in_behind (0 : Int32) (3 : Int32)), "0 72403"),
  ("go_in_behind 1 9", do return shown (← sample.go_in_behind (1 : Int32) (9 : Int32)), "0 74805"),
  ("nested", do return shown (← sample.nested), "0 9"),
  ("early 0", do return shown (← sample.early (0 : Int32)), "0 4"),
  ("default_first 4", do return shown (← sample.default_first (4 : Int32)), "0 2"),
  ("default_first 5", do return shown (← sample.default_first (5 : Int32)), "0 1"),
  ("empty_case 1", do return shown (← sample.empty_case (1 : Int32)), "0 5"),
  ("empty_case 2", do return shown (← sample.empty_case (2 : Int32)), "0 5"),
  ("empty_case 3", do return shown (← sample.empty_case (3 : Int32)), "0 0"),
  ("statics", do return shown (← sample.statics), "0 4"),
  ("statics_twice", do return shown (← sample.statics_twice), "0 5"),
  ("pointer_to_constant", do return shown (← sample.pointer_to_constant), "0 97120"),
  ("pointer_begins_null 1", do return shown (← sample.pointer_begins_null (1 : Int32)), "0 14"),
  ("constant_pointer", do return shown (← sample.constant_pointer), "0 100"),
  ("text_sign", do return shown (← sample.text_sign), "0 -1"),
  ("text_escape", do return shown (← sample.text_escape), "0 5"),
  ("text_unsigned", do return shown (← sample.text_unsigned), "0 254"),
  ("split_text", do return shown (← sample.split_text), "0 5"),
  ("from_its_number", do return shown (← sample.from_its_number), "0 2"),
  ("number_of_a_place", do return shown (← sample.number_of_a_place), "0 4"),
  ("aligned_number", do return shown (← sample.aligned_number), "0 0"),
  ("number_in_bytes 0", do return shown (← sample.number_in_bytes (0 : Int32)), "0 1"),
  ("number_in_bytes 3", do return shown (← sample.number_in_bytes (3 : Int32)), "0 1"),
  ("number_in_bytes 7", do return shown (← sample.number_in_bytes (7 : Int32)), "0 1"),
  ("pointer_from_bytes", do return shown (← sample.pointer_from_bytes), "0 2"),
  ("function_from_its_number 1", do return shown (← sample.function_from_its_number through (1 : Int32)), "0 1"),
  ("function_from_its_number 457", do return shown (← sample.function_from_its_number through (457 : Int32)), "0 201")]

/-- spec 021 FR25: each call gives what the program gives that clang makes of the file. -/
def are_as_compiled : Bool := calls.all fun (_, call, wanted) => given variables begin call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.NumbersTest
