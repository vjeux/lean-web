import Node.Cpp.Std.All

/-! `crates/node-source/tests/forms/printing.cc`, as `cargo run -p node-source -- forms` makes it: change that file or its calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.PrintingTest

open Node.Cpp

local instance : Surroundings := alone

/-- The variables of the program, and its texts. -/
def variables : Store := #[
  Node.Cpp.numbers 7 1 [37, 115, 45, 37, 108, 100, 0],
  Node.Cpp.numbers 2 1 [120, 0],
  Node.Cpp.numbers 4 1 [97, 98, 99, 0],
  Node.Cpp.numbers 6 1 [37, 115, 58, 37, 100, 0],
  Node.Cpp.numbers 5 1 [104, 111, 115, 116, 0],
  Node.Cpp.numbers 3 1 [37, 100, 0],
  Node.Cpp.numbers 10 1 [37, 46, 49, 102, 32, 37, 46, 48, 102, 0],
  Node.Cpp.numbers 10 1 [37, 46, 48, 102, 32, 37, 46, 50, 102, 0],
  Node.Cpp.numbers 38 1 [37, 46, 51, 102, 32, 37, 46, 49, 48, 102, 32, 37, 53, 46, 49, 102, 32, 37, 45, 55, 46, 50, 102, 124, 32, 37, 48, 55, 46, 50, 102, 32, 37, 43, 46, 49, 102, 0],
  Node.Cpp.numbers 28 1 [37, 102, 32, 37, 46, 50, 102, 32, 37, 46, 48, 102, 32, 37, 46, 48, 102, 32, 37, 46, 48, 102, 32, 37, 46, 49, 102, 0],
  Node.Cpp.numbers 9 1 [37, 115, 32, 37, 46, 51, 115, 124, 0],
  Node.Cpp.numbers 5 1 [37, 46, 51, 115, 0],
  Node.Cpp.numbers 26 1 [91, 37, 42, 100, 93, 32, 91, 37, 42, 100, 93, 32, 91, 37, 46, 42, 115, 93, 32, 91, 37, 46, 42, 115, 93, 0],
  Node.Cpp.numbers 31 1 [37, 115, 32, 91, 37, 54, 115, 93, 32, 91, 37, 45, 54, 115, 93, 32, 91, 37, 46, 50, 115, 93, 32, 91, 37, 54, 46, 50, 115, 93, 0],
  Node.Cpp.numbers 4 1 [111, 110, 101, 0],
  Node.Cpp.numbers 4 1 [116, 119, 111, 0],
  Node.Cpp.numbers 6 1 [116, 104, 114, 101, 101, 0],
  Node.Cpp.numbers 5 1 [102, 111, 117, 114, 0],
  Node.Cpp.numbers 5 1 [102, 105, 118, 101, 0],
  Node.Cpp.numbers 13 1 [37, 99, 37, 99, 37, 51, 99, 37, 45, 51, 99, 124, 0],
  Node.Cpp.numbers 31 1 [37, 104, 104, 100, 32, 37, 104, 100, 32, 37, 108, 100, 32, 37, 108, 108, 100, 32, 37, 122, 117, 32, 37, 104, 104, 117, 32, 37, 104, 117, 0],
  Node.Cpp.numbers 25 1 [37, 120, 32, 37, 88, 32, 37, 35, 120, 32, 37, 35, 120, 32, 37, 48, 52, 120, 32, 37, 48, 56, 108, 120, 0],
  Node.Cpp.numbers 40 1 [91, 37, 46, 51, 100, 93, 32, 91, 37, 56, 46, 51, 100, 93, 32, 91, 37, 45, 56, 46, 51, 100, 93, 32, 91, 37, 48, 56, 46, 51, 100, 93, 32, 91, 37, 46, 48, 100, 93, 0],
  Node.Cpp.numbers 32 1 [91, 37, 53, 100, 93, 32, 91, 37, 45, 53, 100, 93, 32, 91, 37, 48, 53, 100, 93, 32, 91, 37, 43, 100, 93, 32, 91, 37, 32, 100, 93, 0],
  Node.Cpp.numbers 6 1 [37, 100, 32, 37, 105, 0],
  Node.Cpp.numbers 11 1 [37, 100, 37, 37, 32, 111, 102, 32, 37, 117, 0],
  Node.Cpp.numbers 5 1 [100, 108, 102, 115, 0]
]

/-- `sample::hash`, forms/printing.cc:19 :19 -/
def sample.hash.loop_19 (p' : Ptr) (n' : Int32) (h₀ : UInt64) (i₀ : Int32) : M (UInt64 × Int32) := do
  let mut h : UInt64 := h₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :19
    if !(decide (i < n')) then
      break
    let t1 : Ptr ← forward p' (toInt i) 1
    let t2 : Int8 ← load Int8 t1
    let t3 : UInt64 := ((h * (cast UInt64 (33 : Int32))) + (cast UInt64 (cast UInt8 t2)))
    h := t3
    let t4 : Int32 := i
    let t5 : Int32 ← add t4 (1 : Int32)
    let t6 : Int32 := t5
    i := t6
  return (h, i)

/-- `sample::hash`, forms/printing.cc:19 -/
def sample.hash (p : Ptr) (n : Int32) : M UInt64 := do
  let mut p' : Ptr := p
  let mut n' : Int32 := n
  let mut h : UInt64 := (cast UInt64 (5381 : Int32)) -- :19
  let mut i : Int32 := (0 : Int32)
  let loop_19 : (UInt64 × Int32) ← sample.hash.loop_19 p' n' h i -- :19
  h := loop_19.1
  i := loop_19.2
  return h

/-- `sample::through`, forms/printing.cc:40 -/
def sample.through (b : Ptr) (n : UInt64) (form : Ptr) (rest : Ptr) : M Int32 := do
  let mut b' : Ptr := b
  let mut n' : UInt64 := n
  let at_form : Ptr ← alloc 8
  store at_form form
  let ap : Ptr ← alloc 24 -- :40
  Library.vaStart ap rest
  let t1 : Ptr ← load Ptr at_form
  let t2 : Int32 ← Library.vsnprintf b' n' t1 ap
  let mut r : Int32 := t2
  return r

/-- `sample::through_a_list`, forms/printing.cc:41 -/
def sample.through_a_list : M UInt64 := do
  let b : Ptr ← alloc 40 -- :41
  let t1 : Ptr ← alloc 16
  store t1 (Ptr.to 1 0)
  store (t1 +ₚ 8) (77 : Int64)
  let t2 : Int32 ← sample.through b (40 : UInt64) (Ptr.to 0 0) t1
  let mut n : Int32 := t2
  let t3 : Int32 ← add n (1 : Int32)
  let t4 : UInt64 ← sample.hash b t3
  return t4

/-- `sample::one_byte`, forms/printing.cc:39 -/
def sample.one_byte : M Int32 := do
  let b : Ptr ← alloc 2 -- :39
  store b (cast Int8 (9 : Int32))
  store (b +ₚ 1) (cast Int8 (9 : Int32))
  let t1 : Ptr ← alloc 0
  let t2 : Int32 ← Library.snprintf b (cast UInt64 (1 : Int32)) (Ptr.to 2 0) t1
  let mut n : Int32 := t2
  let t3 : Int32 ← mul n (100 : Int32)
  let t4 : Ptr ← forward b (toInt (0 : Int32)) 1
  let t5 : Int8 ← load Int8 t4
  let t6 : Int32 ← mul (cast Int32 t5) (10 : Int32)
  let t7 : Int32 ← add t3 t6
  let t8 : Ptr ← forward b (toInt (1 : Int32)) 1
  let t9 : Int8 ← load Int8 t8
  let t10 : Int32 ← add t7 (cast Int32 t9)
  return t10

/-- `sample::only_counted`, forms/printing.cc:38 -/
def sample.only_counted : M Int32 := do
  let t1 : Ptr ← alloc 16 -- :38
  store t1 (Ptr.to 4 0)
  store (t1 +ₚ 8) (8080 : Int32)
  let t2 : Int32 ← Library.snprintf Ptr.null (cast UInt64 (0 : Int32)) (Ptr.to 3 0) t1
  return t2

/-- `sample::cut_off`, forms/printing.cc:37 -/
def sample.cut_off : M Int32 := do
  let b : Ptr ← alloc 4 -- :37
  store b (cast Int8 (1 : Int32))
  store (b +ₚ 1) (cast Int8 (1 : Int32))
  store (b +ₚ 2) (cast Int8 (1 : Int32))
  store (b +ₚ 3) (cast Int8 (1 : Int32))
  let t1 : Ptr ← alloc 8
  store t1 (123456 : Int32)
  let t2 : Int32 ← Library.snprintf b (4 : UInt64) (Ptr.to 5 0) t1
  let mut n : Int32 := t2
  let t3 : Int32 ← mul n (1000 : Int32)
  let t4 : Ptr ← forward b (toInt (2 : Int32)) 1
  let t5 : Int8 ← load Int8 t4
  let t6 : Int32 ← mul (cast Int32 t5) (10 : Int32)
  let t7 : Int32 ← add t3 t6
  let t8 : Ptr ← forward b (toInt (3 : Int32)) 1
  let t9 : Int8 ← load Int8 t8
  let t10 : Int32 ← add t7 (cast Int32 t9)
  return t10

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown (form : Ptr) (a : Double) (a'2 : Double) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Double := a
  let mut a'3 : Double := a'2
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 16
  store t2 a'
  store (t2 +ₚ 8) a'3
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::negative_zero`, forms/printing.cc:36 -/
def sample.negative_zero : M UInt64 := do
  let t1 : UInt64 ← sample.shown (Ptr.to 6 0) (Double.neg (Double.ofFraction (0 * 10 ^ 0) 1)) (Double.neg (Double.ofFraction 40000000000000002 (10 ^ 17))) -- :36
  return t1

/-- `sample::large_fractions`, forms/printing.cc:35 -/
def sample.large_fractions : M UInt64 := do
  let t1 : UInt64 ← sample.shown (Ptr.to 7 0) (Double.ofFraction (10 * 10 ^ 21) 1) (Double.ofFraction (12345678901234568 * 10 ^ 1) 1) -- :35
  return t1

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_2 (form : Ptr) (a : Double) (a'2 : Double) (a'4 : Double) (a'6 : Double) (a'8 : Double) (a'10 : Double) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Double := a
  let mut a'3 : Double := a'2
  let mut a'5 : Double := a'4
  let mut a'7 : Double := a'6
  let mut a'9 : Double := a'8
  let mut a'11 : Double := a'10
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 48
  store t2 a'
  store (t2 +ₚ 8) a'3
  store (t2 +ₚ 16) a'5
  store (t2 +ₚ 24) a'7
  store (t2 +ₚ 32) a'9
  store (t2 +ₚ 40) a'11
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::small_fractions`, forms/printing.cc:34 -/
def sample.small_fractions : M UInt64 := do
  let t1 : UInt64 ← sample.shown_2 (Ptr.to 8 0) (Double.ofFraction 50000000000000001 (10 ^ 20)) (Double.ofFraction 99999999999999995 (10 ^ 24)) (Double.ofFraction 31415899999999999 (10 ^ 16)) (Double.neg (Double.ofFraction 25 (10 ^ 1))) (Double.neg (Double.ofFraction 25 (10 ^ 1))) (Double.ofFraction (0 * 10 ^ 0) 1) -- :34
  return t1

/-- `sample::fractions`, forms/printing.cc:33 -/
def sample.fractions : M UInt64 := do
  let t1 : UInt64 ← sample.shown_2 (Ptr.to 9 0) (Double.ofFraction 15 (10 ^ 1)) (Double.ofFraction 26749999999999998 (10 ^ 16)) (Double.ofFraction 5 (10 ^ 1)) (Double.ofFraction 15 (10 ^ 1)) (Double.ofFraction 25 (10 ^ 1)) (Double.ofFraction 25 (10 ^ 2)) -- :33
  return t1

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_3 (form : Ptr) (a : Ptr) (a'2 : Ptr) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Ptr := a
  let mut a'3 : Ptr := a'2
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 16
  store t2 a'
  store (t2 +ₚ 8) a'3
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::no_text`, forms/printing.cc:32 -/
def sample.no_text : M UInt64 := do
  let t1 : UInt64 ← sample.shown_3 (Ptr.to 10 0) Ptr.null Ptr.null -- :32
  return t1

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_4 (form : Ptr) (a : Ptr) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Ptr := a
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 8
  store t2 a'
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::not_ended`, forms/printing.cc:31 -/
def sample.not_ended : M UInt64 := do
  let a : Ptr ← alloc 3 -- :31
  store a (120 : Int8)
  store (a +ₚ 1) (121 : Int8)
  store (a +ₚ 2) (122 : Int8)
  let t1 : UInt64 ← sample.shown_4 (Ptr.to 11 0) a
  return t1

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_5 (form : Ptr) (a : Int32) (a'2 : Int32) (a'4 : Int32) (a'6 : Int32) (a'8 : Int32) (a'10 : Ptr) (a'12 : Int32) (a'14 : Ptr) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Int32 := a
  let mut a'3 : Int32 := a'2
  let mut a'5 : Int32 := a'4
  let mut a'7 : Int32 := a'6
  let mut a'9 : Int32 := a'8
  let mut a'11 : Ptr := a'10
  let mut a'13 : Int32 := a'12
  let mut a'15 : Ptr := a'14
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 64
  store t2 a'
  store (t2 +ₚ 8) a'3
  store (t2 +ₚ 16) a'5
  store (t2 +ₚ 24) a'7
  store (t2 +ₚ 32) a'9
  store (t2 +ₚ 40) a'11
  store (t2 +ₚ 48) a'13
  store (t2 +ₚ 56) a'15
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::stars`, forms/printing.cc:30 -/
def sample.stars : M UInt64 := do
  let t1 : Int32 ← negate (5 : Int32) -- :30
  let t2 : Int32 ← negate (1 : Int32)
  let t3 : UInt64 ← sample.shown_5 (Ptr.to 12 0) (5 : Int32) (42 : Int32) t1 (42 : Int32) (2 : Int32) (Ptr.to 2 0) t2 (Ptr.to 2 0)
  return t3

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_6 (form : Ptr) (a : Ptr) (a'2 : Ptr) (a'4 : Ptr) (a'6 : Ptr) (a'8 : Ptr) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Ptr := a
  let mut a'3 : Ptr := a'2
  let mut a'5 : Ptr := a'4
  let mut a'7 : Ptr := a'6
  let mut a'9 : Ptr := a'8
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 40
  store t2 a'
  store (t2 +ₚ 8) a'3
  store (t2 +ₚ 16) a'5
  store (t2 +ₚ 24) a'7
  store (t2 +ₚ 32) a'9
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::texts`, forms/printing.cc:29 -/
def sample.texts : M UInt64 := do
  let t1 : UInt64 ← sample.shown_6 (Ptr.to 13 0) (Ptr.to 14 0) (Ptr.to 15 0) (Ptr.to 16 0) (Ptr.to 17 0) (Ptr.to 18 0) -- :29
  return t1

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_7 (form : Ptr) (a : Int8) (a'2 : Int8) (a'4 : Int8) (a'6 : Int8) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Int8 := a
  let mut a'3 : Int8 := a'2
  let mut a'5 : Int8 := a'4
  let mut a'7 : Int8 := a'6
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 32
  store t2 (cast Int32 a')
  store (t2 +ₚ 8) (cast Int32 a'3)
  store (t2 +ₚ 16) (cast Int32 a'5)
  store (t2 +ₚ 24) (cast Int32 a'7)
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::letters`, forms/printing.cc:28 -/
def sample.letters : M UInt64 := do
  let t1 : UInt64 ← sample.shown_7 (Ptr.to 19 0) (97 : Int8) (98 : Int8) (99 : Int8) (100 : Int8) -- :28
  return t1

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_8 (form : Ptr) (a : Int32) (a'2 : Int32) (a'4 : Int64) (a'6 : Int64) (a'8 : UInt64) (a'10 : Int32) (a'12 : Int32) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Int32 := a
  let mut a'3 : Int32 := a'2
  let mut a'5 : Int64 := a'4
  let mut a'7 : Int64 := a'6
  let mut a'9 : UInt64 := a'8
  let mut a'11 : Int32 := a'10
  let mut a'13 : Int32 := a'12
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 56
  store t2 a'
  store (t2 +ₚ 8) a'3
  store (t2 +ₚ 16) a'5
  store (t2 +ₚ 24) a'7
  store (t2 +ₚ 32) a'9
  store (t2 +ₚ 40) a'11
  store (t2 +ₚ 48) a'13
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::sizes`, forms/printing.cc:27 -/
def sample.sizes : M UInt64 := do
  let t1 : Int64 ← negate (5000000000 : Int64) -- :27
  let t2 : UInt64 ← sample.shown_8 (Ptr.to 20 0) (300 : Int32) (70000 : Int32) t1 (5000000000 : Int64) (4 : UInt64) (300 : Int32) (70000 : Int32)
  return t2

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_9 (form : Ptr) (a : UInt32) (a'2 : UInt32) (a'4 : UInt32) (a'6 : UInt32) (a'8 : UInt32) (a'10 : UInt64) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : UInt32 := a
  let mut a'3 : UInt32 := a'2
  let mut a'5 : UInt32 := a'4
  let mut a'7 : UInt32 := a'6
  let mut a'9 : UInt32 := a'8
  let mut a'11 : UInt64 := a'10
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 48
  store t2 a'
  store (t2 +ₚ 8) a'3
  store (t2 +ₚ 16) a'5
  store (t2 +ₚ 24) a'7
  store (t2 +ₚ 32) a'9
  store (t2 +ₚ 40) a'11
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::hexadecimal`, forms/printing.cc:26 -/
def sample.hexadecimal : M UInt64 := do
  let t1 : UInt64 ← sample.shown_9 (Ptr.to 21 0) (2748 : UInt32) (2748 : UInt32) (2748 : UInt32) (0 : UInt32) (31 : UInt32) (3735928559 : UInt64) -- :26
  return t1

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_10 (form : Ptr) (a : Int32) (a'2 : Int32) (a'4 : Int32) (a'6 : Int32) (a'8 : Int32) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Int32 := a
  let mut a'3 : Int32 := a'2
  let mut a'5 : Int32 := a'4
  let mut a'7 : Int32 := a'6
  let mut a'9 : Int32 := a'8
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 40
  store t2 a'
  store (t2 +ₚ 8) a'3
  store (t2 +ₚ 16) a'5
  store (t2 +ₚ 24) a'7
  store (t2 +ₚ 32) a'9
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::exact_digits`, forms/printing.cc:25 -/
def sample.exact_digits : M UInt64 := do
  let t1 : UInt64 ← sample.shown_10 (Ptr.to 22 0) (7 : Int32) (7 : Int32) (7 : Int32) (7 : Int32) (0 : Int32) -- :25
  return t1

/-- `sample::wide`, forms/printing.cc:24 -/
def sample.wide : M UInt64 := do
  let t1 : Int32 ← negate (42 : Int32) -- :24
  let t2 : UInt64 ← sample.shown_10 (Ptr.to 23 0) (42 : Int32) (42 : Int32) t1 (42 : Int32) (42 : Int32)
  return t2

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_11 (form : Ptr) (a : Int32) (a'2 : Int32) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Int32 := a
  let mut a'3 : Int32 := a'2
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 16
  store t2 a'
  store (t2 +ₚ 8) a'3
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::negative`, forms/printing.cc:23 -/
def sample.negative : M UInt64 := do
  let t1 : Int32 ← negate (40 : Int32) -- :23
  let t2 : Int32 ← negate (2147483647 : Int32)
  let t3 : Int32 ← sub t2 (1 : Int32)
  let t4 : UInt64 ← sample.shown_11 (Ptr.to 24 0) t1 t3
  return t4

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_12 (form : Ptr) (a : Int32) (a'2 : UInt32) : M UInt64 := do
  let mut form' : Ptr := form
  let mut a' : Int32 := a
  let mut a'3 : UInt32 := a'2
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 16
  store t2 a'
  store (t2 +ₚ 8) a'3
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::percent`, forms/printing.cc:22 -/
def sample.percent : M UInt64 := do
  let t1 : UInt64 ← sample.shown_12 (Ptr.to 25 0) (40 : Int32) (7 : UInt32) -- :22
  return t1

/-- `sample::shown`, forms/printing.cc:20 -/
def sample.shown_13 (form : Ptr) : M UInt64 := do
  let mut form' : Ptr := form
  let b : Ptr ← alloc 80 -- :20
  let t1 : Ptr ← Library.memset b (1 : Int32) (80 : UInt64)
  let t2 : Ptr ← alloc 0
  let t3 : Int32 ← Library.snprintf b (80 : UInt64) form' t2
  let mut n : Int32 := t3
  let t4 : UInt64 ← sample.hash b (cast Int32 (80 : UInt64))
  return ((t4 * (cast UInt64 (1000 : Int32))) + (cast UInt64 n))

/-- `sample::plain`, forms/printing.cc:21 -/
def sample.plain : M UInt64 := do
  let t1 : UInt64 ← sample.shown_13 (Ptr.to 2 0) -- :21
  return t1

/-- `sample::twice`, forms/printing.cc:17 -/
def sample.twice (n : Int32) (rest : Ptr) : M Int32 := do
  let at_n : Ptr ← alloc 4
  store at_n n
  let a : Ptr ← alloc 24 -- :17
  let b : Ptr ← alloc 24
  Library.vaStart a rest
  copy 24 b a
  let t1 : Int32 ← Library.vaArg Int32 a
  let mut x : Int32 := t1
  let t2 : Int32 ← Library.vaArg Int32 b
  let mut y : Int32 := t2
  let t3 : Int32 ← mul x (10 : Int32)
  let t4 : Int32 ← add t3 y
  return t4

/-- `sample::copied_list`, forms/printing.cc:18 -/
def sample.copied_list : M Int32 := do
  let t1 : Ptr ← alloc 16 -- :18
  store t1 (7 : Int32)
  store (t1 +ₚ 8) (8 : Int32)
  let t2 : Int32 ← sample.twice (1 : Int32) t1
  return t2

/-- `sample::mixed`, forms/printing.cc:11 :13 -/
def sample.mixed.loop_13 (at_form : Ptr) (ap : Ptr) (r₀ : Double) : M Double := do
  let mut r : Double := r₀
  for _ in Rounds.mk do -- :13
    let t1 : Ptr ← load Ptr at_form
    let t2 : Int8 ← load Int8 t1
    if !(isTrue t2) then
      break
    let t3 : Ptr ← load Ptr at_form
    let t4 : Int8 ← load Int8 t3
    let t5 : Int32 := (cast Int32 t4)
    if t5 == (100 : Int32) then
      let t6 : Int32 ← Library.vaArg Int32 ap
      let t7 : Double := (Double.add r (Double.ofWhole t6))
      r := t7
    else if t5 == (108 : Int32) then
      let t8 : Int64 ← Library.vaArg Int64 ap
      let t9 : Double := (Double.add r (Double.ofWhole t8))
      r := t9
    else if t5 == (102 : Int32) then
      let t10 : Double ← Library.vaArg Double ap
      let t11 : Double := (Double.add r t10)
      r := t11
    else if t5 == (115 : Int32) then
      let t12 : Ptr ← Library.vaArg Ptr ap
      let t13 : UInt64 ← Library.strlen t12
      let t14 : Double := (Double.add r (Double.ofWhole t13))
      r := t14
    let t15 : Ptr ← load Ptr at_form
    let t16 : Ptr ← forward t15 1 1
    let t17 : Ptr := t16
    store at_form t17
  return r

/-- `sample::mixed`, forms/printing.cc:11 -/
def sample.mixed (form : Ptr) (rest : Ptr) : M Double := do
  let at_form : Ptr ← alloc 8
  store at_form form
  let ap : Ptr ← alloc 24 -- :12
  Library.vaStart ap rest
  let mut r : Double := (Double.ofWhole (0 : Int32))
  let loop_13 : Double ← sample.mixed.loop_13 at_form ap r -- :13
  r := loop_13
  return r -- :14

/-- `sample::all_kinds`, forms/printing.cc:16 -/
def sample.all_kinds : M Double := do
  let t1 : Ptr ← alloc 32 -- :16
  store t1 (1 : Int32)
  store (t1 +ₚ 8) (20 : Int64)
  store (t1 +ₚ 16) (Double.ofFraction 5 (10 ^ 1))
  store (t1 +ₚ 24) (Ptr.to 2 0)
  let t2 : Double ← sample.mixed (Ptr.to 26 0) t1
  return t2

/-- `sample::sum`, forms/printing.cc:8 :8 -/
def sample.sum.loop_8 (at_n : Ptr) (ap : Ptr) (r₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut r : Int32 := r₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :8
    let t1 : Int32 ← load Int32 at_n
    if !(decide (i < t1)) then
      break
    let t2 : Int32 ← mul r (10 : Int32)
    let t3 : Int32 ← Library.vaArg Int32 ap
    let t4 : Int32 ← add t2 t3
    let t5 : Int32 := t4
    r := t5
    let t6 : Int32 := i
    let t7 : Int32 ← add t6 (1 : Int32)
    let t8 : Int32 := t7
    i := t8
  return (r, i)

/-- `sample::sum`, forms/printing.cc:8 -/
def sample.sum (n : Int32) (rest : Ptr) : M Int32 := do
  let at_n : Ptr ← alloc 4
  store at_n n
  let ap : Ptr ← alloc 24 -- :8
  Library.vaStart ap rest
  let mut r : Int32 := (0 : Int32)
  let mut i : Int32 := (0 : Int32)
  let loop_8 : (Int32 × Int32) ← sample.sum.loop_8 at_n ap r i -- :8
  r := loop_8.1
  i := loop_8.2
  return r

/-- `sample::sum_of_none`, forms/printing.cc:10 -/
def sample.sum_of_none : M Int32 := do
  let t1 : Ptr ← alloc 0 -- :10
  let t2 : Int32 ← sample.sum (0 : Int32) t1
  return t2

/-- `sample::sum_of_three`, forms/printing.cc:9 -/
def sample.sum_of_three : M Int32 := do
  let t1 : Ptr ← alloc 24 -- :9
  store t1 (1 : Int32)
  store (t1 +ₚ 8) (2 : Int32)
  store (t1 +ₚ 16) (3 : Int32)
  let t2 : Int32 ← sample.sum (3 : Int32) t1
  return t2

/-- What is done before `main`. -/
def begin : M Unit := do
  pure ()

/-- The calls, each with what the compiled program gives. -/
def calls : List (String × M String × String) := [
  ("sum_of_three", do return shown (← sample.sum_of_three), "0 123"),
  ("sum_of_none", do return shown (← sample.sum_of_none), "0 0"),
  ("all_kinds", do return shownDouble (← sample.all_kinds), "1 4627589354611539968"),
  ("copied_list", do return shown (← sample.copied_list), "0 77"),
  ("plain", do return shown (← sample.plain), "0 5585824560801125595"),
  ("percent", do return shown (← sample.percent), "0 12024792545752668144"),
  ("negative", do return shown (← sample.negative), "0 5324962591768215903"),
  ("wide", do return shown (← sample.wide), "0 11997559390926701883"),
  ("exact_digits", do return shown (← sample.exact_digits), "0 2795805997040944193"),
  ("hexadecimal", do return shown (← sample.hexadecimal), "0 4477048587258435549"),
  ("sizes", do return shown (← sample.sizes), "0 4429123637612047904"),
  ("letters", do return shown (← sample.letters), "0 3685361801836987249"),
  ("texts", do return shown (← sample.texts), "0 436441568175211851"),
  ("stars", do return shown (← sample.stars), "0 16024423080994589874"),
  ("not_ended", do return shown (← sample.not_ended), "0 6959136537698488419"),
  ("no_text", do return shown (← sample.no_text), "0 16876762578468106536"),
  ("fractions", do return shown (← sample.fractions), "0 17340703710834831719"),
  ("small_fractions", do return shown (← sample.small_fractions), "0 2231658498673755974"),
  ("large_fractions", do return shown (← sample.large_fractions), "0 8643024090923047085"),
  ("negative_zero", do return shown (← sample.negative_zero), "0 14657834646542881423"),
  ("cut_off", do return shown (← sample.cut_off), "0 6510"),
  ("only_counted", do return shown (← sample.only_counted), "0 9"),
  ("one_byte", do return shown (← sample.one_byte), "0 309"),
  ("through_a_list", do return shown (← sample.through_a_list), "0 210731539128")]

/-- spec 021 FR25: each call gives what the program gives that clang makes of the file. -/
def are_as_compiled : Bool := calls.all fun (_, call, wanted) => given variables begin call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.PrintingTest
