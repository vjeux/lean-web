import Node.Cpp.Std.All

/-! `crates/node-source/tests/joined/shared`, two files as one program, as `cargo run -p node-source -- forms` makes it: change these files or the calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.JoinedSharedTest

open Node.Cpp

local instance : Surroundings := alone

/-- The place of `sample::Box::value` of <int>. -/
@[simp] abbrev at_sample_Box_int_value : Nat := 0

/-- The place of `sample::Noted::n`. -/
@[simp] abbrev at_sample_Noted_n : Nat := 0

/-- The place of `sample::Second::tag`. -/
@[simp] abbrev at_sample_Second_tag : Nat := 8

/-- The place of `sample::Shape::id`. -/
@[simp] abbrev at_sample_Shape_id : Nat := 8

/-- The place of `sample::Square::side`. -/
@[simp] abbrev at_sample_Square_side : Nat := 12

/-- The place of `sample::shared_static::Kept::v`. -/
@[simp] abbrev at_shared_static_Kept_v : Nat := 0

/-- How many bytes a `sample::Both` has. -/
@[simp] abbrev size_of_sample_Both : Nat := 32

/-- How many bytes a `sample::Box<int>` has. -/
@[simp] abbrev size_of_sample_Box_int : Nat := 4

/-- How many bytes a `sample::Noted` has. -/
@[simp] abbrev size_of_sample_Noted : Nat := 4

/-- How many bytes a `sample::Second` has. -/
@[simp] abbrev size_of_sample_Second : Nat := 16

/-- How many bytes a `sample::Shape` has. -/
@[simp] abbrev size_of_sample_Shape : Nat := 16

/-- How many bytes a `sample::Square` has. -/
@[simp] abbrev size_of_sample_Square : Nat := 16

/-- How many bytes a `sample::shared_static::Kept` has. -/
@[simp] abbrev size_of_sample_shared_static_Kept : Nat := 4

/-- How many bytes a `sample::(anonymous namespace)::Own` has. -/
@[simp] abbrev size_of_sample_unnamed_Own : Nat := 16

/-- The place of `sample::Line::length`. -/
@[simp] abbrev at_sample_Line_length : Nat := 12

/-- How many bytes a `sample::Line` has. -/
@[simp] abbrev size_of_sample_Line : Nat := 16

/-- What is called here and stands elsewhere, of `given`. -/
structure OutsideGiven where
  /-- `a function that others gave` -/
  byPointer_Int32_Int32 : Ptr → Int32 → M Int32

/-- What is called here and stands elsewhere, by whose it is. -/
structure Outside where
  given : OutsideGiven

/-- The calls that a pointer or an object decides. -/
structure Through where
  byPointer_Int32_Int32 : Ptr → Int32 → M Int32
  virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashone_cc : Ptr → M Int32
  virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashtwo_cc : Ptr → M Int32
  virtual_ZN6sample5ShapeD1Ev : Ptr → M Unit
  virtual_ZNK6sample5Shape4areaEv : Ptr → M Int32
  virtual_ZNK6sample5Shape4nameEv : Ptr → M Ptr
  virtual_ZNK6sample5Shape5sidesEv : Ptr → M Int32
  virtual_ZNK6sample6Second5otherEv : Ptr → M Int32

/-- The places from 0 on. -/
def cells_0 : List Object := [
  Node.Cpp.zeros 4,
  Node.Cpp.numbers 4 4 [5],
  Node.Cpp.zeros 4,
  Node.Cpp.numbers 4 4 [3],
  Node.Cpp.zeros 4,
  Node.Cpp.numbers 16 4 [1, 2, 3, 4],
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 "four",
  Node.Cpp.text 1 "shape",
  Node.Cpp.zeros size_of_sample_shared_static_Kept,
  Node.Cpp.zeros 1,
  Node.Cpp.numbers 4 4 [10],
  Node.Cpp.zeros 4,
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 16 0))],
  Node.Cpp.numbers 4 4 [1000],
  Node.Cpp.text 1 "square",
  Node.Cpp.text 1 "hello"]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0]).toArray

/-- `sample::note`, joined/shared/one.cc:5 -/
def sample.note (n : Int32) : M Unit := do
  let mut n' : Int32 := n
  let t1 : Int32 ← load Int32 (Ptr.to 2 0) -- :5
  let t2 : Int32 ← mul t1 (7 : Int32)
  let t3 : Int32 ← add t2 n'
  let t4 : Int32 := t3
  store (Ptr.to 2 0) t4

/-- `sample::Shape::Shape`, joined/shared/one.cc:11 -/
def sample.Shape.Shape_11 (this : Ptr) (i : Int32) : M Unit := do
  let mut i' : Int32 := i
  store this (Ptr.code 3)
  store (this +ₚ at_sample_Shape_id) i'

/-- `sample::Shape::~Shape`, joined/shared/one.cc:12 -/
def sample.Shape.end_Shape (this : Ptr) : M Unit := do
  store this (Ptr.code 3)
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Shape_id) -- :12
  sample.note t1

/-- `before_main`, joined/shared/one.cc:33 -/
def before_main : M Int32 := do
  let t1 : Ptr ← (pure (Ptr.to 12 0)) -- :33
  let t2 : Int32 ← load Int32 t1
  let t3 : Int32 ← mul t2 (100 : Int32)
  let t4 : Int32 ← load Int32 (Ptr.to 4 0)
  let t5 : Int32 ← add t3 t4
  return t5

/-- `text_bytes`, joined/shared/one.cc:32 -/
def text_bytes : M Int32 := do
  let t1 : Ptr ← (pure (Ptr.to 13 0)) -- :32
  let t2 : Ptr ← load Ptr t1
  let t3 : Ptr ← forward t2 (toInt (1 : Int32)) 1
  let t4 : Int8 ← load Int8 t3
  return (cast Int32 t4)

/-- `sample::bump`, joined/shared/one.cc:16 -/
def sample.bump : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 3 0) -- :16
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 3 0) t3
  let t4 : Int32 ← load Int32 (Ptr.to 3 0)
  let t5 : Int32 ← load Int32 (Ptr.to 1 0)
  let t6 : Int32 ← add t5 t4
  let t7 : Int32 := t6
  store (Ptr.to 1 0) t7
  let t8 : Int32 ← load Int32 (Ptr.to 1 0)
  return t8

/-- `variables`, joined/shared/one.cc:23 -/
def variables_2 : M Int32 := do
  let t1 : Int32 := (40 : Int32) -- :23
  store (Ptr.to 1 0) t1
  let t2 : Int32 ← sample.bump
  let mut a : Int32 := t2
  let t3 : Int32 ← load Int32 (Ptr.to 1 0)
  let t4 : Int32 ← add t3 (1 : Int32)
  let t5 : Int32 := t4
  store (Ptr.to 1 0) t5
  let t6 : Int32 ← mul a (1000 : Int32)
  let t7 : Int32 ← load Int32 (Ptr.to 1 0)
  let t8 : Int32 ← add t6 t7
  return t8

/-- `sample::(anonymous namespace)::Own::Own`, joined/shared/one.cc:10 -/
def unnamed.Own.Own_10 (this : Ptr) : M Unit := do
  store this (Ptr.code 4)

/-- `sample::own_name`, joined/shared/one.cc:7 -/
def sample.own_name : M Int32 := do
  return (1 : Int32) -- :7

/-- `sample::own_name_here`, joined/shared/one.cc:8 -/
def sample.own_name_here : M Int32 := do
  let t1 : Int32 ← sample.own_name -- :8
  return t1

/-- `sample::plus`, joined/shared/one.cc:15 -/
def sample.plus (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← load Int32 (Ptr.to 3 0) -- :15
  let t2 : Int32 ← add n' t1
  return t2

/-- `sample::Shape::name`, joined/shared/one.cc:13 -/
def sample.Shape.name (this : Ptr) : M Ptr := do
  return (Ptr.to 8 0) -- :13

/-- `sample::(anonymous namespace)::Own::f`, joined/shared/one.cc:10 -/
def unnamed.Own.f (this : Ptr) : M Int32 := do
  return (11 : Int32) -- :10

/-- `own_here`, joined/shared/one.cc:40 -/
def own_here (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← add n' (1 : Int32) -- :40
  return t1

/-- `variable_like_its_own`, joined/shared/one.cc:41 -/
def variable_like_its_own (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← own_here n' -- :41
  let mut r : Int32 := t1
  let t2 : Int32 ← mul r (2 : Int32)
  let mut own_here' : Int32 := t2
  let t3 : Int32 ← add own_here' (3 : Int32)
  let t4 : Int32 := t3
  r := t4
  let t5 : Int32 ← own_here (0 : Int32)
  let t6 : Int32 ← add r t5
  return t6

/-- `sample::log_of_ends`, joined/shared/one.cc:6 -/
def sample.log_of_ends : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 2 0) -- :6
  return t1

/-- `by_file`, joined/shared/two.cc:33 -/
def by_file (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← add n' (5 : Int32) -- :33
  return t1

/-- `twice`, joined/shared/two.cc:34 -/
def twice (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← by_file n' -- :34
  let t2 : Int32 ← mul t1 (2 : Int32)
  return t2

/-- `used_there`, joined/shared/two.cc:35 -/
def used_there (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← twice n' -- :35
  let t2 : Int32 ← by_file n'
  let t3 : Int32 ← add t1 t2
  return t3

/-- `sample::length_there`, joined/shared/two.cc:28 :28 -/
def sample.length_there.loop_28 (s' : Ptr) (n₀ : Int32) : M Int32 := do
  let mut n : Int32 := n₀
  for _ in Rounds.mk do -- :28
    let t1 : Ptr ← forward s' (toInt n) 1
    let t2 : Int8 ← load Int8 t1
    if !(isTrue t2) then
      break
    let t3 : Int32 := n
    let t4 : Int32 ← add t3 (1 : Int32)
    let t5 : Int32 := t4
    n := t5
  return n

/-- `sample::length_there`, joined/shared/two.cc:28 -/
def sample.length_there (s : Ptr) : M Int32 := do
  let mut s' : Ptr := s
  let mut n : Int32 := (0 : Int32) -- :28
  let loop_28 : Int32 ← sample.length_there.loop_28 s' n -- :28
  n := loop_28
  return n

/-- `sample::Square::Square`, joined/shared/two.cc:10 -/
def sample.Square.Square_10 (this : Ptr) (i : Int32) (s : Int32) : M Unit := do
  let mut i' : Int32 := i
  let mut s' : Int32 := s
  sample.Shape.Shape_11 this i'
  store this (Ptr.code 7)
  store (this +ₚ at_sample_Square_side) s'

/-- `sample::own_name`, joined/shared/two.cc:5 -/
def sample.own_name_2 : M Int32 := do
  return (2 : Int32) -- :5

/-- `sample::own_name_there`, joined/shared/two.cc:6 -/
def sample.own_name_there : M Int32 := do
  let t1 : Int32 ← sample.own_name_2 -- :6
  return t1

/-- `sample::step_of`, joined/shared/two.cc:25 -/
def sample.step_of (which : Int32) : M Ptr := do
  let mut which' : Int32 := which
  let t1 : Int32 := which' -- :25
  if t1 == (0 : Int32) then
    return (Ptr.code 1)
  else if t1 == (1 : Int32) then
    return (Ptr.code 2)
  else
    let t2 : Int32 ← sample.own_name_there
    return (if (decide (t2 > (5 : Int32))) then (Ptr.code 1) else (Ptr.code 2))

/-- `sample::run`, joined/shared/two.cc:26 -/
def sample.run (through : Through) (s : Ptr) (n : Int32) : M Int32 := do
  let mut s' : Ptr := s
  let mut n' : Int32 := n
  let t1 : Int32 ← through.byPointer_Int32_Int32 s' n' -- :26
  return t1

/-- `sample::Line::Line`, joined/shared/two.cc:16 -/
def sample.Line.Line_16 (this : Ptr) (l : Int32) : M Unit := do
  let mut l' : Int32 := l
  sample.Shape.Shape_11 this (3 : Int32)
  store this (Ptr.code 9)
  store (this +ₚ at_sample_Line_length) l'

/-- `sample::(anonymous namespace)::Own::Own`, joined/shared/two.cc:8 -/
def unnamed.Own.Own_8 (this : Ptr) : M Unit := do
  store this (Ptr.code 10)

/-- `sample::struct_of_own_there`, joined/shared/two.cc:9 -/
def sample.struct_of_own_there (through : Through) : M Int32 := do
  let o : Ptr ← alloc size_of_sample_unnamed_Own -- :9
  unnamed.Own.Own_8 o
  let mut p : Ptr := o
  let t1 : Int32 ← through.virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashtwo_cc p
  return t1

/-- `sample::text_there`, joined/shared/two.cc:29 -/
def sample.text_there : M Ptr := do
  return (Ptr.to 7 0) -- :29

/-- `sample::times`, joined/shared/two.cc:24 -/
def sample.times (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← mul n' (3 : Int32) -- :24
  return t1

/-- `sample::minus`, joined/shared/two.cc:23 -/
def sample.minus (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← load Int32 (Ptr.to 14 0) -- :23
  let t2 : Int32 ← sub n' t1
  return t2

/-- `sample::Line::~Line`, joined/shared/two.cc:16 -/
def sample.Line.end_Line (this : Ptr) : M Unit := do
  store this (Ptr.code 9)
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Line_length) -- :16
  sample.note t1
  sample.Shape.end_Shape this

/-- `sample::Line::sides`, joined/shared/two.cc:16 -/
def sample.Line.sides (this : Ptr) : M Int32 := do
  return (1 : Int32) -- :16

/-- `sample::Line::area`, joined/shared/two.cc:16 -/
def sample.Line.area (this : Ptr) : M Int32 := do
  return (0 : Int32) -- :16

/-- `sample::Square::area`, joined/shared/two.cc:11 -/
def sample.Square.area (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Square_side) -- :11
  let t2 : Int32 ← load Int32 (this +ₚ at_sample_Square_side)
  let t3 : Int32 ← mul t1 t2
  return t3

/-- `sample::Both::area`, joined/shared/two.cc:15 -/
def sample.Both.area (this : Ptr) : M Int32 := do
  let t1 : Int32 ← sample.Square.area (this +ₚ 16) -- :15
  let t2 : Int32 ← add t1 (1 : Int32)
  return t2

/-- `sample::Both::other`, joined/shared/two.cc:14 -/
def sample.Both.other (this : Ptr) : M Int32 := do
  return (71 : Int32) -- :14

/-- `sample::Square::name`, joined/shared/two.cc:12 -/
def sample.Square.name (this : Ptr) : M Ptr := do
  return (Ptr.to 15 0) -- :12

/-- `sample::(anonymous namespace)::Own::f`, joined/shared/two.cc:8 -/
def unnamed.Own.f_2 (this : Ptr) : M Int32 := do
  return (22 : Int32) -- :8

/-- `sample::shared_static::Kept::Kept`, joined/shared/shared.h:48 -/
def shared_static.Kept.Kept_48 (this : Ptr) (x : Int32) : M Unit := do
  let mut x' : Int32 := x
  store (this +ₚ at_shared_static_Kept_v) x'
  sample.note x' -- :48

/-- `sample::shared_static`, joined/shared/shared.h:48 -/
def sample.shared_static (by_ : Int32) : M Int32 := do
  let mut by_' : Int32 := by_
  let t1 : Bool ← load Bool (Ptr.to 10 0) -- :48
  if !t1 then
    shared_static.Kept.Kept_48 (Ptr.to 9 0) by_'
    store (Ptr.to 10 0) true
  let t2 : Int32 ← load Int32 ((Ptr.to 9 0) +ₚ at_shared_static_Kept_v)
  let t3 : Int32 ← add t2 (1 : Int32)
  let t4 : Int32 := t3
  store ((Ptr.to 9 0) +ₚ at_shared_static_Kept_v) t4
  let t5 : Int32 ← load Int32 ((Ptr.to 9 0) +ₚ at_shared_static_Kept_v)
  return t5

/-- `sample::Second::Second`, joined/shared/shared.h:13 -/
def sample.Second.Second_13 (this : Ptr) : M Unit := do
  store this (Ptr.code 8)
  store (this +ₚ at_sample_Second_tag) (cast Int64 (7 : Int32))

/-- `sample::Second::~Second`, joined/shared/shared.h:13 -/
def sample.Second.end_Second (this : Ptr) : M Unit := do
  store this (Ptr.code 8)

/-- `sample::Square::~Square`, joined/shared/shared.h:14 -/
def sample.Square.end_Square (this : Ptr) : M Unit := do
  store this (Ptr.code 7)
  sample.Shape.end_Shape this -- :14

/-- `sample::Both::~Both`, joined/shared/shared.h:21 -/
def sample.Both.end_Both (this : Ptr) : M Unit := do
  store this (Ptr.code 5)
  store (this +ₚ 16) (Ptr.code 6)
  sample.Square.end_Square (this +ₚ 16) -- :21
  sample.Second.end_Second this

/-- `sample::Shape::twice`, joined/shared/shared.h:11 -/
def sample.Shape.twice (through : Through) (this : Ptr) : M Int32 := do
  let t1 : Int32 ← through.virtual_ZNK6sample5Shape4areaEv this -- :11
  let t2 : Int32 ← mul (2 : Int32) t1
  return t2

/-- `sample::Noted::Noted`, joined/shared/shared.h:42 -/
def sample.Noted.Noted_42 (this : Ptr) (m : Int32) : M Unit := do
  let mut m' : Int32 := m
  store (this +ₚ at_sample_Noted_n) m'
  sample.note m' -- :42

/-- `sample::Noted::~Noted`, joined/shared/shared.h:42 -/
def sample.Noted.end_Noted (this : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Noted_n) -- :42
  let t2 : Int32 ← negate t1
  sample.note t2

/-- `sample::Box::Box`, joined/shared/shared.h:33 -/
def sample.Box_int.Box_33 (this : Ptr) (v : Int32) : M Unit := do
  let mut v' : Int32 := v
  store (this +ₚ at_sample_Box_int_value) v'
  let t1 : Int32 ← load Int32 (Ptr.to 0 0) -- :33
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 0 0) t3

/-- `sample::Box::get`, joined/shared/shared.h:33 -/
def sample.Box_int.get (this : Ptr) : M Int32 := do
  let t1 : Int32 ← load Int32 (this +ₚ at_sample_Box_int_value) -- :33
  return t1

/-- `sample::larger`, joined/shared/shared.h:35 -/
def sample.larger (a : Int32) (b : Int32) : M Int32 := do
  let at_a : Ptr ← alloc 4
  store at_a a
  let at_b : Ptr ← alloc 4
  store at_b b
  let t1 : Int32 ← load Int32 at_a -- :35
  let t2 : Int32 ← load Int32 at_b
  let t4 : Int32 ← load Int32 (if (decide (t1 < t2)) then at_b else at_a)
  return t4

/-- `sample::next_number`, joined/shared/shared.h:32 -/
def sample.next_number : M Int32 := do
  let t1 : Int32 ← load Int32 (Ptr.to 11 0) -- :32
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 11 0) t3
  return t3

/-- `sample::Square::sides`, joined/shared/shared.h:18 -/
def sample.Square.sides (this : Ptr) : M Int32 := do
  return (4 : Int32) -- :18

/-- `sample::Second::other`, joined/shared/shared.h:13 -/
def sample.Second.other (this : Ptr) : M Int32 := do
  return (70 : Int32) -- :13

/-- `sample::Shape::sides`, joined/shared/shared.h:9 -/
def sample.Shape.sides (this : Ptr) : M Int32 := do
  return (0 : Int32) -- :9

/-- `early`, made here -/
def begin_early : M Unit := do
  let t1 : Ptr ← (pure (Ptr.to 12 0))
  let t2 : Int32 ← load Int32 t1
  let t3 : Int32 ← add t2 (1 : Int32)
  store (Ptr.to 4 0) t3

/-- `started`, made here -/
def begin_started : M Unit := do
  let t1 : Ptr ← (pure (Ptr.to 1 0))
  let t2 : Int32 ← load Int32 t1
  let t3 : Int32 ← mul t2 (2 : Int32)
  store (Ptr.to 12 0) t3

/-- `a virtual call of `sample::(anonymous namespace)::Own::f``, made here -/
def called.virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashone_cc (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 4 then
    return (← unnamed.Own.f object)
  undefined "a virtual function of an object that has none"

/-- `variable_like_a_function`, joined/shared/one.cc:39 -/
def variable_like_a_function (by_file'' : Int32) : M Int32 := do
  let mut by_file' : Int32 := by_file''
  let t1 : Int32 ← mul by_file' (2 : Int32) -- :39
  let mut twice' : Int32 := t1
  let t2 : Int32 ← used_there (1 : Int32)
  let t3 : Int32 ← mul t2 (100 : Int32)
  let t4 : Int32 ← add twice' t3
  return t4

/-- `arrays`, joined/shared/one.cc:38 -/
def arrays : M Int32 := do
  let t1 : Ptr ← forward (Ptr.to 5 0) (toInt (2 : Int32)) 4 -- :38
  let t2 : Int32 ← load Int32 t1
  let t3 : Int32 ← add t2 (5 : Int32)
  let t4 : Int32 := t3
  store t1 t4
  let t5 : Ptr ← forward (Ptr.to 5 0) (toInt (2 : Int32)) 4
  let t6 : Int32 ← load Int32 t5
  let t7 : Int32 ← mul t6 (10 : Int32)
  let t8 : Int32 ← sample.length_there (Ptr.to 6 0)
  let t9 : Int32 ← add t7 t8
  let t10 : Ptr ← forward (Ptr.to 5 0) (toInt (3 : Int32)) 4
  let t11 : Int32 ← load Int32 t10
  let t12 : Int32 ← add t9 t11
  return t12

/-- `noted`, joined/shared/one.cc:34 -/
def noted : M Int32 := do
  let a : Ptr ← alloc size_of_sample_Noted -- :34
  sample.Noted.Noted_42 a (3 : Int32)
  let b : Ptr ← alloc size_of_sample_Noted
  sample.Noted.Noted_42 b (2 : Int32)
  sample.Noted.end_Noted b
  sample.Noted.end_Noted a
  let t1 : Int32 ← sample.log_of_ends
  return t1

/-- `texts`, joined/shared/one.cc:31 -/
def texts : M Int32 := do
  let t1 : Int32 ← sample.length_there (Ptr.to 7 0) -- :31
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Ptr ← (pure (Ptr.to 13 0))
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← sample.length_there t4
  let t6 : Int32 ← add t2 t5
  return t6

/-- `own_pointer`, joined/shared/one.cc:28 -/
def own_pointer (through : Through) : M Int32 := do
  let mut s : Ptr := (Ptr.code 0) -- :28
  let t1 : Int32 ← through.byPointer_Int32_Int32 s (4 : Int32)
  let t2 : Ptr ← sample.step_of (9 : Int32)
  let t3 : Int32 ← add t1 (cast Int32 (s == t2))
  return t3

/-- `pointers`, joined/shared/one.cc:27 -/
def pointers (through : Through) (which : Int32) : M Int32 := do
  let mut which' : Int32 := which
  let t1 : Ptr ← sample.step_of which' -- :27
  let t2 : Int32 ← sample.run through t1 (5 : Int32)
  let t3 : Int32 ← sample.run through (Ptr.code 0) (100 : Int32)
  let t4 : Int32 ← mul t3 (1000 : Int32)
  let t5 : Int32 ← add t2 t4
  return t5

/-- `own_classes`, joined/shared/one.cc:22 -/
def own_classes (through : Through) : M Int32 := do
  let o : Ptr ← alloc size_of_sample_unnamed_Own -- :22
  unnamed.Own.Own_10 o
  let t1 : Int32 ← through.virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashone_cc o
  let t2 : Int32 ← mul t1 (100 : Int32)
  let t3 : Int32 ← sample.struct_of_own_there through
  let t4 : Int32 ← add t2 t3
  return t4

/-- `own_names`, joined/shared/one.cc:21 -/
def own_names : M Int32 := do
  let t1 : Int32 ← sample.own_name_here -- :21
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← sample.own_name_there
  let t4 : Int32 ← add t2 t3
  return t4

/-- `functions_of_another`, joined/shared/one.cc:20 -/
def functions_of_another : M Int32 := do
  let t1 : Int32 ← sample.bump -- :20
  let t2 : Int32 ← sample.own_name_there
  let t3 : Int32 ← add t1 t2
  return t3

/-- `sample::shared_static_there`, joined/shared/two.cc:30 -/
def sample.shared_static_there (by_ : Int32) : M Int32 := do
  let mut by_' : Int32 := by_
  let t1 : Int32 ← sample.shared_static by_' -- :30
  return t1

/-- `sample::Both::Both`, joined/shared/two.cc:13 -/
def sample.Both.Both_13 (this : Ptr) (s : Int32) : M Unit := do
  let mut s' : Int32 := s
  sample.Second.Second_13 this
  sample.Square.Square_10 (this +ₚ 16) (9 : Int32) s'
  store this (Ptr.code 5)
  store (this +ₚ 16) (Ptr.code 6)

/-- `sample::ask`, joined/shared/two.cc:22 -/
def sample.ask (through : Through) (s : Ptr) : M Int32 := do
  let mut s' : Ptr := s
  let t1 : Int32 ← through.virtual_ZNK6sample5Shape4areaEv s' -- :22
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← through.virtual_ZNK6sample5Shape5sidesEv s'
  let t4 : Int32 ← add t2 t3
  let t5 : Int32 ← sample.Shape.twice through s'
  let t6 : Int32 ← add t4 t5
  return t6

/-- `sample::boxes_there`, joined/shared/two.cc:27 -/
def sample.boxes_there (v : Int32) : M Int32 := do
  let mut v' : Int32 := v
  let a : Ptr ← alloc size_of_sample_Box_int -- :27
  sample.Box_int.Box_33 a v'
  let b : Ptr ← alloc size_of_sample_Box_int
  sample.Box_int.Box_33 b v'
  let t1 : Int32 ← load Int32 (Ptr.to 0 0)
  let t2 : Int32 ← mul t1 (10 : Int32)
  let t3 : Int32 ← sample.Box_int.get a
  let t4 : Int32 ← sample.larger t3 (0 : Int32)
  let t5 : Int32 ← add t2 t4
  let t6 : Int32 ← sample.next_number
  let t7 : Int32 ← add t5 t6
  return t7

/-- `sample::make`, joined/shared/two.cc:17 -/
def sample.make (kind : Int32) (size : Int32) : M Ptr := do
  let mut kind' : Int32 := kind
  let mut size' : Int32 := size
  if (kind' == (0 : Int32)) then -- :18
    let t1 : Ptr ← alloc size_of_sample_Square
    sample.Square.Square_10 t1 (1 : Int32) size'
    return t1
  if (kind' == (1 : Int32)) then -- :19
    let t2 : Ptr ← alloc size_of_sample_Line
    sample.Line.Line_16 t2 size'
    return t2
  let t3 : Ptr ← alloc size_of_sample_Both -- :20
  sample.Both.Both_13 t3 size'
  return (t3 +ₚ 16)

/-- `a virtual call of `sample::(anonymous namespace)::Own::f``, made here -/
def called.virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashtwo_cc (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 10 then
    return (← unnamed.Own.f_2 object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Shape::~Shape``, made here -/
def called.virtual_ZN6sample5ShapeD1Ev (object : Ptr) : M Unit := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 3 then
    return (← sample.Shape.end_Shape object)
  if t0 == Ptr.code 6 then
    return (← sample.Both.end_Both (object -ₚ 16))
  if t0 == Ptr.code 7 then
    return (← sample.Square.end_Square object)
  if t0 == Ptr.code 9 then
    return (← sample.Line.end_Line object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Shape::area``, made here -/
def called.virtual_ZNK6sample5Shape4areaEv (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 6 then
    return (← sample.Both.area (object -ₚ 16))
  if t0 == Ptr.code 7 then
    return (← sample.Square.area object)
  if t0 == Ptr.code 9 then
    return (← sample.Line.area object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Shape::name``, made here -/
def called.virtual_ZNK6sample5Shape4nameEv (object : Ptr) : M Ptr := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 3 || t0 == Ptr.code 9 then
    return (← sample.Shape.name object)
  if t0 == Ptr.code 6 then
    return (← sample.Square.name ((object -ₚ 16) +ₚ 16))
  if t0 == Ptr.code 7 then
    return (← sample.Square.name object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Shape::sides``, made here -/
def called.virtual_ZNK6sample5Shape5sidesEv (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 3 then
    return (← sample.Shape.sides object)
  if t0 == Ptr.code 6 then
    return (← sample.Square.sides ((object -ₚ 16) +ₚ 16))
  if t0 == Ptr.code 7 then
    return (← sample.Square.sides object)
  if t0 == Ptr.code 9 then
    return (← sample.Line.sides object)
  undefined "a virtual function of an object that has none"

/-- `a virtual call of `sample::Second::other``, made here -/
def called.virtual_ZNK6sample6Second5otherEv (object : Ptr) : M Int32 := do
  let t0 : Ptr ← load Ptr object
  if t0 == Ptr.code 5 then
    return (← sample.Both.other object)
  if t0 == Ptr.code 8 then
    return (← sample.Second.other object)
  undefined "a virtual function of an object that has none"

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32 (outside : Outside) (f : Ptr) (a0 : Int32) : M Int32 := do
  if f == Ptr.code 0 then
    return (← sample.plus a0)
  if f == Ptr.code 1 then
    return (← sample.minus a0)
  if f == Ptr.code 2 then
    return (← sample.times a0)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Int32_Int32 f a0)

/-- `shared_statics`, joined/shared/one.cc:37 -/
def shared_statics : M Int32 := do
  let t1 : Int32 ← sample.shared_static (4 : Int32) -- :37
  let mut a : Int32 := t1
  let t2 : Int32 ← sample.shared_static_there (9 : Int32)
  let mut b : Int32 := t2
  let t3 : Int32 ← mul a (100 : Int32)
  let t4 : Int32 ← mul b (10 : Int32)
  let t5 : Int32 ← add t3 t4
  let t6 : Int32 ← sample.log_of_ends
  let t7 : Int32 ← add t5 t6
  return t7

/-- `second_base_there`, joined/shared/one.cc:36 -/
def second_base_there (through : Through) : M Int32 := do
  let b : Ptr ← alloc size_of_sample_Both -- :36
  sample.Both.Both_13 b (3 : Int32)
  let t1 : Int32 ← sample.ask through (b +ₚ 16)
  let t2 : Int32 := t1
  sample.Both.end_Both b
  return t2

/-- `second_base`, joined/shared/one.cc:35 -/
def second_base (through : Through) : M Int32 := do
  let b : Ptr ← alloc size_of_sample_Both -- :35
  sample.Both.Both_13 b (3 : Int32)
  let mut s : Ptr := b
  let mut p : Ptr := (b +ₚ 16)
  let t1 : Int32 ← through.virtual_ZNK6sample6Second5otherEv s
  let t2 : Int32 ← mul t1 (1000 : Int32)
  let t3 : Int32 ← sample.Shape.twice through p
  let t4 : Int32 ← add t2 t3
  let t5 : Int32 ← through.virtual_ZNK6sample5Shape5sidesEv p
  let t6 : Int32 ← add t4 t5
  let t7 : Int32 := t6
  sample.Both.end_Both b
  return t7

/-- `templates`, joined/shared/one.cc:30 -/
def templates : M Int32 := do
  let b : Ptr ← alloc size_of_sample_Box_int -- :30
  sample.Box_int.Box_33 b (3 : Int32)
  let t1 : Int32 ← sample.boxes_there (2 : Int32)
  let t2 : Int32 ← load Int32 (Ptr.to 0 0)
  let t3 : Int32 ← mul t2 (1000 : Int32)
  let t4 : Int32 ← sample.Box_int.get b
  let t5 : Int32 ← add t3 t4
  let t6 : Int32 ← sample.larger (4 : Int32) (9 : Int32)
  let t7 : Int32 ← add t5 t6
  return t7

/-- `inline_static`, joined/shared/one.cc:29 -/
def inline_static : M Int32 := do
  let t1 : Int32 ← sample.next_number -- :29
  let mut a : Int32 := t1
  let t2 : Int32 ← sample.boxes_there (1 : Int32)
  let mut b : Int32 := t2
  let t3 : Int32 ← mul a (1000 : Int32)
  let t4 : Int32 ← add t3 b
  let t5 : Int32 ← sample.next_number
  let t6 : Int32 ← add t4 t5
  return t6

/-- `ends`, joined/shared/one.cc:26 -/
def ends (through : Through) (kind : Int32) : M Int32 := do
  let mut kind' : Int32 := kind
  let t1 : Ptr ← sample.make kind' (2 : Int32) -- :26
  let mut s : Ptr := t1
  let t2 : Ptr := s
  if t2 != Ptr.null then
    let t3 : Ptr ← beginning t2
    through.virtual_ZN6sample5ShapeD1Ev t2
    free t3
  let t4 : Int32 ← sample.log_of_ends
  return t4

/-- `virtual_names`, joined/shared/one.cc:25 -/
def virtual_names (through : Through) (kind : Int32) : M Int32 := do
  let mut kind' : Int32 := kind
  let t1 : Ptr ← sample.make kind' (6 : Int32) -- :25
  let mut s : Ptr := t1
  let t2 : Ptr ← through.virtual_ZNK6sample5Shape4nameEv s
  let mut n : Ptr := t2
  let t3 : Ptr ← forward n (toInt (0 : Int32)) 1
  let t4 : Int8 ← load Int8 t3
  let t5 : Int32 ← mul (cast Int32 t4) (1000 : Int32)
  let t6 : Ptr ← forward n (toInt (1 : Int32)) 1
  let t7 : Int8 ← load Int8 t6
  let t8 : Int32 ← add t5 (cast Int32 t7)
  let mut r : Int32 := t8
  let t9 : Ptr := s
  if t9 != Ptr.null then
    let t10 : Ptr ← beginning t9
    through.virtual_ZN6sample5ShapeD1Ev t9
    free t10
  return r

/-- `virtual_calls`, joined/shared/one.cc:24 -/
def virtual_calls (through : Through) (kind : Int32) : M Int32 := do
  let mut kind' : Int32 := kind
  let t1 : Ptr ← sample.make kind' (6 : Int32) -- :24
  let mut s : Ptr := t1
  let t2 : Int32 ← sample.ask through s
  let t3 : Int32 ← through.virtual_ZNK6sample5Shape4areaEv s
  let t4 : Int32 ← mul t3 (1000 : Int32)
  let t5 : Int32 ← add t2 t4
  let mut r : Int32 := t5
  let t6 : Ptr := s
  if t6 != Ptr.null then
    let t7 : Ptr ← beginning t6
    through.virtual_ZN6sample5ShapeD1Ev t6
    free t7
  return r

/-- One that is too deep never ends. -/
def never : Through where
  byPointer_Int32_Int32 _ _ := stop .forever
  virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashone_cc _ := stop .forever
  virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashtwo_cc _ := stop .forever
  virtual_ZN6sample5ShapeD1Ev _ := stop .forever
  virtual_ZNK6sample5Shape4areaEv _ := stop .forever
  virtual_ZNK6sample5Shape4nameEv _ := stop .forever
  virtual_ZNK6sample5Shape5sidesEv _ := stop .forever
  virtual_ZNK6sample6Second5otherEv _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (outside : Outside) (through : Thunk Through) : Through where
  byPointer_Int32_Int32 a0 a1 := called.byPointer_Int32_Int32 outside a0 a1
  virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashone_cc a0 := called.virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashone_cc a0
  virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashtwo_cc a0 := called.virtual_ZN6sample12_GLOBAL__N_13Own1fEv_joinedSlashsharedSlashtwo_cc a0
  virtual_ZN6sample5ShapeD1Ev a0 := called.virtual_ZN6sample5ShapeD1Ev a0
  virtual_ZNK6sample5Shape4areaEv a0 := called.virtual_ZNK6sample5Shape4areaEv a0
  virtual_ZNK6sample5Shape4nameEv a0 := called.virtual_ZNK6sample5Shape4nameEv a0
  virtual_ZNK6sample5Shape5sidesEv a0 := called.virtual_ZNK6sample5Shape5sidesEv a0
  virtual_ZNK6sample6Second5otherEv a0 := called.virtual_ZNK6sample6Second5otherEv a0

/-- The calls with so many of them one in the other. -/
def deep (outside : Outside) : Nat → Thunk Through
  | 0 => Thunk.pure never
  | n + 1 => Thunk.mk fun _ => decided outside (deep outside n)

def through (outside : Outside) : Through := (deep outside 1099511627776).get

/-- What is done before `main`. -/
def begin_ (outside : Outside) : M Unit := do
  let through := through outside
  begin_early
  begin_started
  pure ()

/-- The calls, each with what the compiled program gives. -/
def calls (outside : Outside) : List (String × M String × String) := let through := through outside; [
  ("functions_of_another", do return shown (← functions_of_another), "0 11")
  , ("variable_like_a_function 4", do return shown (← variable_like_a_function (4 : Int32)), "0 1808")
  , ("variable_like_its_own 4", do return shown (← variable_like_its_own (4 : Int32)), "0 14")
  , ("own_names", do return shown (← own_names), "0 12")
  , ("own_classes", do return shown (← own_classes through), "0 1122")
  , ("variables", do return shown (← variables_2), "0 44045")
  , ("virtual_calls 0", do return shown (← virtual_calls through (0 : Int32)), "0 36436")
  , ("virtual_calls 1", do return shown (← virtual_calls through (1 : Int32)), "0 1")
  , ("virtual_calls 2", do return shown (← virtual_calls through (2 : Int32)), "0 37448")
  , ("virtual_names 0", do return shown (← virtual_names through (0 : Int32)), "0 115113")
  , ("virtual_names 1", do return shown (← virtual_names through (1 : Int32)), "0 115104")
  , ("virtual_names 2", do return shown (← virtual_names through (2 : Int32)), "0 115113")
  , ("ends 0", do return shown (← ends through (0 : Int32)), "0 1")
  , ("ends 1", do return shown (← ends through (1 : Int32)), "0 17")
  , ("ends 2", do return shown (← ends through (2 : Int32)), "0 9")
  , ("pointers 0", do return shown (← pointers through (0 : Int32)), "0 102005")
  , ("pointers 1", do return shown (← pointers through (1 : Int32)), "0 103015")
  , ("pointers 2", do return shown (← pointers through (2 : Int32)), "0 103015")
  , ("own_pointer", do return shown (← own_pointer through), "0 7")
  , ("inline_static", do return shown (← inline_static), "0 11046")
  , ("templates", do return shown (← templates), "0 3012")
  , ("texts", do return shown (← texts), "0 45")
  , ("text_bytes", do return shown (← text_bytes), "0 101")
  , ("before_main", do return shown (← before_main), "0 1001")
  , ("noted", do return shown (← noted), "0 1110")
  , ("second_base", do return shown (← second_base through), "0 71024")
  , ("second_base_there", do return shown (← second_base_there through), "0 124")
  , ("shared_statics", do return shown (← shared_statics), "0 564")
  , ("arrays", do return shown (← arrays), "0 84")
]

/-- What a call through a pointer does that leads to none of the program's own functions. -/
def others : Outside := { given := { byPointer_Int32_Int32 := fun _ _ => missing "a function of others" } }

/-- spec 021 FR25: each call gives what the program gives that g++ makes of the two files. -/
def are_as_compiled : Bool := (calls others).all fun (_, call, wanted) => given variables (begin_ others) call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.JoinedSharedTest
