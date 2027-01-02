import NodeHost.Printed

/-! `crates/node-source/tests/openssl/curves.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.CurvesTest

open Node.Cpp

section
variable [Surroundings]

/-- The place of `EC_builtin_curve::comment`. -/
@[simp] abbrev at_EC_builtin_curve_comment : Nat := 8

/-- The place of `EC_builtin_curve::nid`. -/
@[simp] abbrev at_EC_builtin_curve_nid : Nat := 0

/-- `POINT_CONVERSION_COMPRESSED`, node/openssl/ec.h:81 -/
@[simp] abbrev k.POINT_CONVERSION_COMPRESSED : UInt32 := (2 : UInt32)

/-- `POINT_CONVERSION_HYBRID`, node/openssl/ec.h:86 -/
@[simp] abbrev k.POINT_CONVERSION_HYBRID : UInt32 := (6 : UInt32)

/-- `POINT_CONVERSION_UNCOMPRESSED`, node/openssl/ec.h:83 -/
@[simp] abbrev k.POINT_CONVERSION_UNCOMPRESSED : UInt32 := (4 : UInt32)

/-- How many bytes a `EC_builtin_curve` has. -/
@[simp] abbrev size_of_EC_builtin_curve : Nat := 16

/-- How many bytes a `std::initializer_list<ec_group_st *>` has. -/
@[simp] abbrev size_of_std_initializer_list : Nat := 16

/-- How many bytes a `std::initializer_list<const char *>` has. -/
@[simp] abbrev size_of_std_initializer_list_2 : Nat := 16

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- What is called here and stands elsewhere, of `c`. -/
structure OutsideC where
  /-- `fflush` -/
  fflush : Ptr → M Int32
  /-- `stdout` -/
  place_of_stdout : M Ptr
  /-- `printf` -/
  printf : Ptr → Ptr → M Int32
  /-- `strstr` -/
  strstr : Ptr → Ptr → M Ptr

/-- What is called here and stands elsewhere, of `given`. -/
structure OutsideGiven where
  /-- `a function that others gave` -/
  byPointer_Int32_Int32_Ptr_Int32 : Ptr → Int32 → Int32 → Ptr → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Int32 : Ptr → Ptr → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Int32_Int32_Ptr_Int32 : Ptr → Ptr → Int32 → Int32 → Ptr → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Int32_Int64_Ptr_Int64 : Ptr → Ptr → Int32 → Int64 → Ptr → M Int64
  /-- `a function that others gave` -/
  byPointer_Ptr_Ptr_Int32 : Ptr → Ptr → Ptr → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Ptr_Int32_Int32 : Ptr → Ptr → Ptr → Int32 → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Ptr_Ptr_Ptr_Unit : Ptr → Ptr → Ptr → Ptr → Ptr → M Unit
  /-- `a function that others gave` -/
  byPointer_Ptr_Ptr_Unit : Ptr → Ptr → Ptr → M Unit
  /-- `a function that others gave` -/
  byPointer_Ptr_UInt64_Ptr_Int32 : Ptr → Ptr → UInt64 → Ptr → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Unit : Ptr → Ptr → M Unit
  /-- `a function that others gave` -/
  byPointer__Unit : Ptr → M Unit

/-- What is called here and stands elsewhere, of `openssl`. -/
structure OutsideOpenssl where
  /-- `BN_CTX_free` -/
  BN_CTX_free : Ptr → M Unit
  /-- `BN_CTX_new` -/
  BN_CTX_new : M Ptr
  /-- `BN_add_word` -/
  BN_add_word : Ptr → UInt64 → M Int32
  /-- `BN_bn2hex` -/
  BN_bn2hex : Ptr → M Ptr
  /-- `BN_free` -/
  BN_free : Ptr → M Unit
  /-- `BN_lshift` -/
  BN_lshift : Ptr → Ptr → Int32 → M Int32
  /-- `BN_new` -/
  BN_new : M Ptr
  /-- `BN_rshift1` -/
  BN_rshift1 : Ptr → Ptr → M Int32
  /-- `BN_set_word` -/
  BN_set_word : Ptr → UInt64 → M Int32
  /-- `BN_sub` -/
  BN_sub : Ptr → Ptr → Ptr → M Int32
  /-- `BN_sub_word` -/
  BN_sub_word : Ptr → UInt64 → M Int32
  /-- `BN_value_one` -/
  BN_value_one : M Ptr
  /-- `CRYPTO_free` -/
  CRYPTO_free : Ptr → Ptr → Int32 → M Unit
  /-- `ECDSA_SIG_free` -/
  ECDSA_SIG_free : Ptr → M Unit
  /-- `ECDSA_SIG_get0` -/
  ECDSA_SIG_get0 : Ptr → Ptr → Ptr → M Unit
  /-- `ECDSA_SIG_new` -/
  ECDSA_SIG_new : M Ptr
  /-- `ECDSA_SIG_set0` -/
  ECDSA_SIG_set0 : Ptr → Ptr → Ptr → M Int32
  /-- `EC_GROUP_dup` -/
  EC_GROUP_dup : Ptr → M Ptr
  /-- `EC_GROUP_free` -/
  EC_GROUP_free : Ptr → M Unit
  /-- `EC_GROUP_get_asn1_flag` -/
  EC_GROUP_get_asn1_flag : Ptr → M Int32
  /-- `EC_GROUP_get_curve_name` -/
  EC_GROUP_get_curve_name : Ptr → M Int32
  /-- `EC_GROUP_get_degree` -/
  EC_GROUP_get_degree : Ptr → M Int32
  /-- `EC_GROUP_get_order` -/
  EC_GROUP_get_order : Ptr → Ptr → Ptr → M Int32
  /-- `EC_GROUP_new_by_curve_name` -/
  EC_GROUP_new_by_curve_name : Int32 → M Ptr
  /-- `EC_GROUP_order_bits` -/
  EC_GROUP_order_bits : Ptr → M Int32
  /-- `EC_POINT_cmp` -/
  EC_POINT_cmp : Ptr → Ptr → Ptr → Ptr → M Int32
  /-- `EC_POINT_dup` -/
  EC_POINT_dup : Ptr → Ptr → M Ptr
  /-- `EC_POINT_free` -/
  EC_POINT_free : Ptr → M Unit
  /-- `EC_POINT_get_affine_coordinates` -/
  EC_POINT_get_affine_coordinates : Ptr → Ptr → Ptr → Ptr → Ptr → M Int32
  /-- `EC_POINT_is_on_curve` -/
  EC_POINT_is_on_curve : Ptr → Ptr → Ptr → M Int32
  /-- `EC_POINT_mul` -/
  EC_POINT_mul : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → M Int32
  /-- `EC_POINT_new` -/
  EC_POINT_new : Ptr → M Ptr
  /-- `EC_POINT_oct2point` -/
  EC_POINT_oct2point : Ptr → Ptr → Ptr → UInt64 → Ptr → M Int32
  /-- `EC_POINT_point2buf` -/
  EC_POINT_point2buf : Ptr → Ptr → UInt32 → Ptr → Ptr → M UInt64
  /-- `EC_POINT_point2oct` -/
  EC_POINT_point2oct : Ptr → Ptr → UInt32 → Ptr → UInt64 → Ptr → M UInt64
  /-- `EC_curve_nid2nist` -/
  EC_curve_nid2nist : Int32 → M Ptr
  /-- `EC_curve_nist2nid` -/
  EC_curve_nist2nid : Ptr → M Int32
  /-- `EC_get_builtin_curves` -/
  EC_get_builtin_curves : Ptr → UInt64 → M UInt64
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit

/-- What is called here and stands elsewhere, by whose it is. -/
structure Outside where
  c : OutsideC
  given : OutsideGiven
  openssl : OutsideOpenssl

/-- The calls that a pointer or an object decides. -/
structure Through where
  byPointer_Int32_Int32_Ptr_Int32 : Ptr → Int32 → Int32 → Ptr → M Int32
  byPointer_Ptr_Int32 : Ptr → Ptr → M Int32
  byPointer_Ptr_Int32_Int32_Ptr_Int32 : Ptr → Ptr → Int32 → Int32 → Ptr → M Int32
  byPointer_Ptr_Int32_Int64_Ptr_Int64 : Ptr → Ptr → Int32 → Int64 → Ptr → M Int64
  byPointer_Ptr_Ptr_Int32 : Ptr → Ptr → Ptr → M Int32
  byPointer_Ptr_Ptr_Int32_Int32 : Ptr → Ptr → Ptr → Int32 → M Int32
  byPointer_Ptr_Ptr_Ptr_Ptr_Unit : Ptr → Ptr → Ptr → Ptr → Ptr → M Unit
  byPointer_Ptr_Ptr_Unit : Ptr → Ptr → Ptr → M Unit
  byPointer_Ptr_UInt64_Ptr_Int32 : Ptr → Ptr → UInt64 → Ptr → M Int32
  byPointer_Ptr_Unit : Ptr → Ptr → M Unit
  byPointer__Unit : Ptr → M Unit

/-- The places from 0 on. -/
def cells_0 : List Object := [
  Node.Cpp.numbers 12 4 [2, 4, 6],
  Node.Cpp.text 1 "crates/node-source/tests/openssl/curves.cc",
  Node.Cpp.text 1 "P-256",
  Node.Cpp.text 1 "p-256",
  Node.Cpp.text 1 "P-521",
  Node.Cpp.text 1 "K-163",
  Node.Cpp.text 1 "B-571",
  Node.Cpp.text 1 "secp256k1",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 "\n",
  Node.Cpp.text 1 ":error:",
  Node.Cpp.text 1 " (%.8s",
  Node.Cpp.text 1 "%s%.*s)",
  Node.Cpp.text 1 " ",
  Node.Cpp.text 1 "%02x",
  Node.Cpp.text 1 " %s",
  Node.Cpp.text 1 "null",
  Node.Cpp.text 1 " %ld"]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0]).toArray

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 0) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 9 0) t1
  let t3 : Ptr ← outside.c.place_of_stdout -- :34
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← outside.c.fflush t4

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 17 0) t1

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 16 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 15 0) t2

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 :17 -/
def unnamed.Bytes.loop_17 (outside : Outside) (p' : Ptr) (n' : UInt64) (i₀ : UInt64) : M UInt64 := do
  let mut i : UInt64 := i₀
  for _ in Rounds.mk do -- :17
    if !(decide (i < n')) then
      break
    let t3 : Ptr ← forward p' (toInt i) 1
    let t4 : UInt8 ← load UInt8 t3
    let t5 : Ptr ← alloc 8
    store t5 (cast Int32 t4)
    let t6 : Int32 ← outside.c.printf (Ptr.to 14 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 13 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

/-- `(anonymous namespace)::Error`, openssl/said.h:21 :24 -/
def unnamed.Error.loop_24 (p₀ : Ptr) (colons₀ : Int32) : M (Ptr × Int32) := do
  let mut p : Ptr := p₀
  let mut colons : Int32 := colons₀
  for _ in Rounds.mk do -- :24
    if !(decide (colons < (6 : Int32))) then
      break
    let t5 : Int8 ← load Int8 p
    let t6 : Int32 ← add colons (cast Int32 ((cast Int32 t5) == (cast Int32 (58 : Int8))))
    let t7 : Int32 := t6
    colons := t7
    let t8 : Ptr := p
    let t9 : Ptr ← forward t8 1 1
    let t10 : Ptr := t9
    p := t10
  return (p, colons)

/-- `(anonymous namespace)::Error`, openssl/said.h:21 -/
def unnamed.Error (outside : Outside) (line : Ptr) (size : UInt64) (unnamed' : Ptr) : M Int32 := do
  let mut line' : Ptr := line
  let mut size' : UInt64 := size
  let mut unnamed'2 : Ptr := unnamed'
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 10 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 11 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 8 0) else (Ptr.to 13 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 12 0) t15
  return (1 : Int32) -- :27

/-- `std::initializer_list::begin`, initializer_list:83 -/
def std.initializer_list.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Ptr") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Int32) (a1 : Int32) (a2 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Int32_Int32_Ptr_Int32 f a0 a1 a2)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32 f a0)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32_Int32_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Int32) (a2 : Int32) (a3 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32_Int32_Ptr_Int32 f a0 a1 a2 a3)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32_Int64_Ptr_Int64 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Int32) (a2 : Int64) (a3 : Ptr) : M Int64 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32_Int64_Ptr_Int64 f a0 a1 a2 a3)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Int32 f a0 a1)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Int32_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) (a2 : Int32) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Int32_Int32 f a0 a1 a2)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Ptr_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) (a2 : Ptr) (a3 : Ptr) : M Unit := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Ptr_Ptr_Unit f a0 a1 a2 a3)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Unit f a0 a1)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) : M Unit := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Unit f a0)

/-- `a call through a pointer`, made here -/
def called.byPointer__Unit (outside : Outside) (f : Ptr) : M Unit := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer__Unit f)

/-- `(anonymous namespace)::Lists`, openssl/curves.cc:32 :97 -/
def unnamed.Lists.loop_97 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :97
    if !(begin1 != end1) then
      break
    let t69 : Ptr ← load Ptr begin1
    let mut name : Ptr := t69
    let t70 : Int32 ← outside.openssl.EC_curve_nist2nid name
    unnamed.N outside (cast Int64 t70)
    let t71 : Ptr := begin1
    let t72 : Ptr ← forward t71 1 8
    let t73 : Ptr := t72
    begin1 := t73
  return begin1

/-- `(anonymous namespace)::Lists`, openssl/curves.cc:32 :98 -/
def unnamed.Lists.loop_98 (outside : Outside) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :98
    if !(begin1' != end1') then
      break
    let t79 : Int32 ← load Int32 begin1'
    let mut number : Int32 := t79
    let t80 : Ptr ← outside.openssl.EC_GROUP_new_by_curve_name number -- :99
    let mut group' : Ptr := t80
    unnamed.N outside (cast Int64 (group' == Ptr.null)) -- :100
    outside.openssl.EC_GROUP_free group' -- :101
    let t81 : Ptr ← outside.openssl.EC_curve_nid2nist number -- :102
    unnamed.S outside t81
    let t82 : Ptr := begin1'
    let t83 : Ptr ← forward t82 1 4
    let t84 : Ptr := t83
    begin1' := t84
  return begin1'

/-- `(anonymous namespace)::Lists`, openssl/curves.cc:32 :97 -/
def unnamed.Lists.from_97 (outside : Outside) (context : Ptr) (n : Ptr) (m : Ptr) : M Unit := do
  let t65 : Ptr ← alloc size_of_std_initializer_list_2 -- :97
  let t66 : Ptr ← alloc 56
  store t66 (Ptr.to 2 0)
  store (t66 +ₚ 8) (Ptr.to 3 0)
  store (t66 +ₚ 16) (Ptr.to 4 0)
  store (t66 +ₚ 24) (Ptr.to 5 0)
  store (t66 +ₚ 32) (Ptr.to 6 0)
  store (t66 +ₚ 40) (Ptr.to 7 0)
  store (t66 +ₚ 48) (Ptr.to 8 0)
  store t65 t66
  store (t65 +ₚ 8) (7 : UInt64)
  let range1 : Ptr := t65
  let t67 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t67
  let t68 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t68
  let loop_97 : Ptr ← unnamed.Lists.loop_97 outside begin1 end1 -- :97
  begin1 := loop_97
  let t74 : Ptr ← alloc size_of_std_initializer_list_int -- :98
  let t75 : Ptr ← alloc 20
  store t75 (0 : Int32)
  store (t75 +ₚ 4) (1 : Int32)
  store (t75 +ₚ 8) (415 : Int32)
  let t76 : Int32 ← negate (1 : Int32)
  store (t75 +ₚ 12) t76
  store (t75 +ₚ 16) (100000 : Int32)
  store t74 t75
  store (t74 +ₚ 8) (5 : UInt64)
  let range1' : Ptr := t74
  let t77 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t77
  let t78 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t78
  let loop_98 : Ptr ← unnamed.Lists.loop_98 outside begin1' end1' -- :98
  begin1' := loop_98
  unnamed.End outside -- :104
  outside.openssl.BN_free n -- :105
  outside.openssl.BN_free m -- :106
  outside.openssl.BN_CTX_free context -- :107
  return ()

/-- `(anonymous namespace)::Number`, openssl/curves.cc:11 -/
def unnamed.Number (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Ptr ← outside.openssl.BN_bn2hex own' -- :12
  let mut digits : Ptr := t1
  unnamed.S outside digits -- :13
  outside.openssl.CRYPTO_free digits (Ptr.to 1 0) (14 : Int32) -- :14

/-- `(anonymous namespace)::Coordinates`, openssl/curves.cc:17 -/
def unnamed.Coordinates (outside : Outside) (group : Ptr) (point : Ptr) (context : Ptr) : M Unit := do
  let mut group' : Ptr := group
  let mut point' : Ptr := point
  let mut context' : Ptr := context
  let t1 : Ptr ← outside.openssl.BN_new -- :18
  let mut x : Ptr := t1
  let t2 : Ptr ← outside.openssl.BN_new -- :19
  let mut y : Ptr := t2
  let t3 : Int32 ← outside.openssl.EC_POINT_get_affine_coordinates group' point' x y context' -- :20
  let mut done : Int32 := t3
  unnamed.N outside (cast Int64 done) -- :21
  if (done == (1 : Int32)) then -- :22
    unnamed.Number outside x -- :23
    unnamed.Number outside y -- :24
  outside.openssl.BN_free x -- :26
  outside.openssl.BN_free y -- :27

/-- `(anonymous namespace)::Lists`, openssl/curves.cc:32 :86 -/
def unnamed.Lists.loop_86 (outside : Outside) (context : Ptr) (group : Ptr) (form : UInt32) (out' : Ptr) (size : UInt64) (back' : Ptr) (k'₀ : Int32) : M Int32 := do
  let mut k' : Int32 := k'₀
  for _ in Rounds.mk do -- :86
    if !(decide (k' < (4 : Int32))) then
      break
    let t55 : UInt64 ← quotient size (cast UInt64 (if ((cast Int32 form) == (cast Int32 k.POINT_CONVERSION_COMPRESSED)) then (1 : Int32) else (2 : Int32))) -- :87
    let t56 : Ptr ← forward out' (toInt (t55 - (cast UInt64 (1 : Int32)))) 1
    let t57 : UInt8 ← load UInt8 t56
    let t58 : UInt8 := (cast UInt8 ((cast Int32 t57) ^^^ (cast Int32 (cast UInt8 k'))))
    store t56 t58
    let t59 : Int32 ← outside.openssl.EC_POINT_oct2point group back' out' size context -- :88
    unnamed.N outside (cast Int64 t59)
    let t60 : Int32 := k'
    let t61 : Int32 ← add t60 (1 : Int32)
    let t62 : Int32 := t61
    k' := t62
  return k'

/-- `(anonymous namespace)::Lists`, openssl/curves.cc:32 :76 -/
def unnamed.Lists.from_76 (outside : Outside) (context : Ptr) (i₀ : UInt64) (group : Ptr) (one : Ptr) (other : Ptr) (form : UInt32) (out' : Ptr) (size : UInt64) : M UInt64 := do
  let mut i : UInt64 := i₀
  unnamed.Bytes outside out' size -- :76
  let t42 : Ptr ← outside.openssl.EC_POINT_new group -- :77
  let mut back' : Ptr := t42
  let t43 : Int32 ← outside.openssl.EC_POINT_oct2point group back' out' size context -- :78
  unnamed.N outside (cast Int64 t43)
  let t44 : Int32 ← outside.openssl.EC_POINT_cmp group back' other context -- :79
  unnamed.N outside (cast Int64 t44)
  let t45 : Ptr ← forward out' (toInt (0 : Int32)) 1 -- :81
  let t46 : UInt8 ← load UInt8 t45
  let t47 : UInt8 := (cast UInt8 ((cast Int32 t46) ^^^ (1 : Int32)))
  store t45 t47
  let t48 : Int32 ← outside.openssl.EC_POINT_oct2point group back' out' size context -- :82
  unnamed.N outside (cast Int64 t48)
  let t49 : Int32 ← outside.openssl.EC_POINT_cmp group back' other context -- :83
  unnamed.N outside (cast Int64 t49)
  let t50 : Ptr ← forward out' (toInt (0 : Int32)) 1 -- :84
  let t51 : UInt8 ← load UInt8 t50
  let t52 : UInt8 := (cast UInt8 ((cast Int32 t51) ^^^ (1 : Int32)))
  store t50 t52
  let t53 : Int32 ← outside.openssl.EC_POINT_oct2point group back' out' (size - (cast UInt64 (1 : Int32))) context -- :85
  unnamed.N outside (cast Int64 t53)
  let mut k' : Int32 := (1 : Int32) -- :86
  let loop_86 : Int32 ← unnamed.Lists.loop_86 outside context group form out' size back' k' -- :86
  k' := loop_86
  outside.openssl.EC_POINT_free back' -- :90
  unnamed.End outside -- :91
  outside.openssl.EC_POINT_free one -- :93
  outside.openssl.EC_POINT_free other -- :94
  outside.openssl.EC_GROUP_free group -- :95
  let t63 : UInt64 := i
  let t64 : UInt64 := (t63 + (1 : UInt64))
  i := t64
  return i

/-- `(anonymous namespace)::Lists`, openssl/curves.cc:32 :45 -/
def unnamed.Lists.loop_45 (outside : Outside) (all : UInt64) (curves : Ptr) (context : Ptr) (n : Ptr) (m : Ptr) (i₀ : UInt64) : M UInt64 := do
  let mut i : UInt64 := i₀
  for _ in Rounds.mk do -- :45
    if !(decide (i < all)) then
      break
    let t11 : Ptr ← forward curves (toInt i) 16 -- :46
    let t12 : Int32 ← load Int32 (t11 +ₚ at_EC_builtin_curve_nid)
    let t13 : Ptr ← outside.openssl.EC_GROUP_new_by_curve_name t12
    let mut group : Ptr := t13
    let t14 : Ptr ← forward curves (toInt i) 16 -- :47
    let t15 : Int32 ← load Int32 (t14 +ₚ at_EC_builtin_curve_nid)
    unnamed.N outside (cast Int64 t15)
    let t16 : Ptr ← forward curves (toInt i) 16 -- :48
    let t17 : Ptr ← load Ptr (t16 +ₚ at_EC_builtin_curve_comment)
    unnamed.S outside t17
    let t18 : Ptr ← forward curves (toInt i) 16 -- :49
    let t19 : Int32 ← load Int32 (t18 +ₚ at_EC_builtin_curve_nid)
    let t20 : Ptr ← outside.openssl.EC_curve_nid2nist t19
    unnamed.S outside t20
    let t21 : Int32 ← outside.openssl.EC_GROUP_get_curve_name group -- :50
    unnamed.N outside (cast Int64 t21)
    let t22 : Int32 ← outside.openssl.EC_GROUP_get_degree group -- :51
    unnamed.N outside (cast Int64 t22)
    let t23 : Int32 ← outside.openssl.EC_GROUP_order_bits group -- :52
    unnamed.N outside (cast Int64 t23)
    let t24 : Int32 ← outside.openssl.EC_GROUP_get_asn1_flag group -- :53
    unnamed.N outside (cast Int64 t24)
    let t25 : Int32 ← outside.openssl.EC_GROUP_get_order group n context -- :54
    unnamed.N outside (cast Int64 t25)
    unnamed.Number outside n -- :55
    unnamed.End outside -- :56
    let t26 : Ptr ← outside.openssl.EC_POINT_new group -- :58
    let mut one : Ptr := t26
    let t27 : Ptr ← outside.openssl.EC_POINT_new group -- :59
    let mut other : Ptr := t27
    let t28 : Int32 ← outside.openssl.EC_POINT_is_on_curve group one context -- :60
    unnamed.N outside (cast Int64 t28)
    let t29 : Int32 ← outside.openssl.BN_set_word n (cast UInt64 (1 : Int32)) -- :61
    unnamed.N outside (cast Int64 t29)
    let t30 : Int32 ← outside.openssl.EC_POINT_mul group one n Ptr.null Ptr.null context -- :62
    unnamed.N outside (cast Int64 t30)
    unnamed.Coordinates outside group one context -- :63
    let t31 : UInt64 ← remainder i (cast UInt64 (7 : Int32)) -- :64
    let t32 : Int32 ← outside.openssl.BN_set_word n ((cast UInt64 (2 : Int32)) + t31)
    unnamed.N outside (cast Int64 t32)
    let t33 : Int32 ← outside.openssl.BN_set_word m (cast UInt64 (3 : Int32)) -- :65
    unnamed.N outside (cast Int64 t33)
    let t34 : Int32 ← outside.openssl.EC_POINT_mul group other n one m context -- :66
    unnamed.N outside (cast Int64 t34)
    unnamed.Coordinates outside group other context -- :67
    let t35 : Int32 ← outside.openssl.EC_POINT_is_on_curve group other context -- :68
    unnamed.N outside (cast Int64 t35)
    let t36 : Int32 ← outside.openssl.EC_POINT_cmp group one other context -- :69
    unnamed.N outside (cast Int64 t36)
    unnamed.End outside -- :70
    let t37 : UInt64 ← remainder i (cast UInt64 (3 : Int32)) -- :72
    let t38 : Ptr ← forward (Ptr.to 0 0) (toInt t37) 4
    let t39 : UInt32 ← load UInt32 t38
    let mut form : UInt32 := t39
    let out' : Ptr ← alloc 200 -- :73
    let t40 : UInt64 ← outside.openssl.EC_POINT_point2oct group other form out' (200 : UInt64) context -- :74
    let mut size : UInt64 := t40
    let t41 : UInt64 ← outside.openssl.EC_POINT_point2oct group other form Ptr.null (cast UInt64 (0 : Int32)) context -- :75
    unnamed.N outside (cast Int64 (t41 == size))
    let from_76 : UInt64 ← unnamed.Lists.from_76 outside context i group one other form out' size -- :76
    i := from_76
  return i

/-- `(anonymous namespace)::Lists`, openssl/curves.cc:32 -/
def unnamed.Lists (outside : Outside) : M Unit := do
  let t1 : UInt64 ← outside.openssl.EC_get_builtin_curves Ptr.null (cast UInt64 (0 : Int32)) -- :33
  let mut all : UInt64 := t1
  unnamed.N outside (cast Int64 all) -- :34
  let curves : Ptr ← alloc (100 * size_of_EC_builtin_curve) -- :35
  let t2 : UInt64 ← outside.openssl.EC_get_builtin_curves curves (cast UInt64 (0 : Int32)) -- :36
  unnamed.N outside (cast Int64 t2)
  let t3 : UInt64 ← outside.openssl.EC_get_builtin_curves Ptr.null (cast UInt64 (5 : Int32)) -- :37
  unnamed.N outside (cast Int64 t3)
  let t4 : UInt64 ← outside.openssl.EC_get_builtin_curves curves (cast UInt64 (2 : Int32)) -- :38
  unnamed.N outside (cast Int64 t4)
  let t5 : Ptr ← forward curves (toInt (1 : Int32)) 16 -- :39
  let t6 : Int32 ← load Int32 (t5 +ₚ at_EC_builtin_curve_nid)
  unnamed.N outside (cast Int64 t6)
  let t7 : UInt64 ← outside.openssl.EC_get_builtin_curves curves (cast UInt64 (100 : Int32)) -- :40
  unnamed.N outside (cast Int64 t7)
  unnamed.End outside -- :41
  let t8 : Ptr ← outside.openssl.BN_CTX_new -- :42
  let mut context : Ptr := t8
  let t9 : Ptr ← outside.openssl.BN_new -- :43
  let mut n : Ptr := t9
  let t10 : Ptr ← outside.openssl.BN_new -- :44
  let mut m : Ptr := t10
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :45
  let loop_45 : UInt64 ← unnamed.Lists.loop_45 outside all curves context n m i -- :45
  i := loop_45
  let from_97 : Unit ← unnamed.Lists.from_97 outside context n m -- :97
  return from_97

/-- `(anonymous namespace)::Multiples`, openssl/curves.cc:111 :120 -/
def unnamed.Multiples.loop_120 (outside : Outside) (context : Ptr) (n : Ptr) (group : Ptr) (one : Ptr) (step₀ : Int32) : M Int32 := do
  let mut step : Int32 := step₀
  for _ in Rounds.mk do -- :120
    if !(decide (step < (7 : Int32))) then
      break
    let t13 : Int32 ← outside.openssl.EC_GROUP_get_order group n context -- :121
    unnamed.N outside (cast Int64 t13)
    if (step == (1 : Int32)) then -- :122
      let t14 : Int32 ← outside.openssl.BN_sub_word n (cast UInt64 (1 : Int32))
      unnamed.N outside (cast Int64 t14)
    if (step == (2 : Int32)) then -- :123
      let t15 : Int32 ← outside.openssl.BN_add_word n (cast UInt64 (5 : Int32))
      unnamed.N outside (cast Int64 t15)
    if (step == (3 : Int32)) then -- :124
      let t16 : Int32 ← outside.openssl.BN_rshift1 n n
      unnamed.N outside (cast Int64 t16)
    if (step == (4 : Int32)) then -- :125
      let t17 : Int32 ← outside.openssl.BN_lshift n n (3 : Int32)
      unnamed.N outside (cast Int64 t17)
    if (step == (4 : Int32)) then -- :126
      let t18 : Int32 ← outside.openssl.BN_sub_word n (cast UInt64 (3 : Int32))
      unnamed.N outside (cast Int64 t18)
    if (step == (5 : Int32)) then -- :127
      let t19 : Int32 ← outside.openssl.BN_set_word n (cast UInt64 (0 : Int32))
      unnamed.N outside (cast Int64 t19)
    if (step == (6 : Int32)) then -- :128
      let t20 : Int32 ← outside.openssl.BN_sub_word n (cast UInt64 (12345 : Int32))
      unnamed.N outside (cast Int64 t20)
    if (step == (6 : Int32)) then -- :129
      let t21 : Ptr ← outside.openssl.BN_value_one
      let t22 : Int32 ← outside.openssl.BN_sub n t21 n
      unnamed.N outside (cast Int64 t22)
    let t23 : Int32 ← outside.openssl.EC_POINT_mul group one n Ptr.null Ptr.null context -- :130
    unnamed.N outside (cast Int64 t23)
    unnamed.Coordinates outside group one context -- :131
    unnamed.End outside -- :132
    let t24 : Int32 := step
    let t25 : Int32 ← add t24 (1 : Int32)
    let t26 : Int32 := t25
    step := t26
  return step

/-- `(anonymous namespace)::Multiples`, openssl/curves.cc:111 :115 -/
def unnamed.Multiples.loop_115 (outside : Outside) (context : Ptr) (n : Ptr) (m : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :115
    if !(begin1 != end1) then
      break
    let t8 : Int32 ← load Int32 begin1
    let mut name : Int32 := t8
    let t9 : Ptr ← outside.openssl.EC_GROUP_new_by_curve_name name -- :116
    let mut group : Ptr := t9
    let t10 : Ptr ← outside.openssl.EC_POINT_new group -- :117
    let mut one : Ptr := t10
    let t11 : Ptr ← outside.openssl.EC_POINT_new group -- :118
    let mut other : Ptr := t11
    let t12 : Int32 ← outside.openssl.EC_GROUP_get_order group n context -- :119
    unnamed.N outside (cast Int64 t12)
    let mut step : Int32 := (0 : Int32) -- :120
    let loop_120 : Int32 ← unnamed.Multiples.loop_120 outside context n group one step -- :120
    step := loop_120
    let t27 : Int32 ← outside.openssl.BN_set_word n (cast UInt64 (5 : Int32)) -- :134
    unnamed.N outside (cast Int64 t27)
    let t28 : Int32 ← outside.openssl.BN_set_word m (cast UInt64 (3 : Int32)) -- :135
    unnamed.N outside (cast Int64 t28)
    let t29 : Int32 ← outside.openssl.EC_POINT_mul group one n Ptr.null Ptr.null context -- :136
    unnamed.N outside (cast Int64 t29)
    let t30 : Int32 ← outside.openssl.EC_POINT_mul group other Ptr.null one m context -- :137
    unnamed.N outside (cast Int64 t30)
    unnamed.Coordinates outside group other context -- :138
    let t31 : Int32 ← outside.openssl.EC_POINT_mul group other n one Ptr.null context -- :139
    unnamed.N outside (cast Int64 t31)
    let t32 : Int32 ← outside.openssl.EC_POINT_cmp group one other context -- :140
    unnamed.N outside (cast Int64 t32)
    let t33 : Int32 ← outside.openssl.EC_POINT_mul group other Ptr.null Ptr.null Ptr.null context -- :141
    unnamed.N outside (cast Int64 t33)
    unnamed.Coordinates outside group other context -- :142
    let t34 : Int32 ← outside.openssl.EC_POINT_cmp group one other context -- :143
    unnamed.N outside (cast Int64 t34)
    let t35 : Int32 ← outside.openssl.EC_POINT_cmp group other other context -- :144
    unnamed.N outside (cast Int64 t35)
    let t36 : Int32 ← outside.openssl.BN_sub_word n (cast UInt64 (6 : Int32)) -- :145
    unnamed.N outside (cast Int64 t36)
    let t37 : Ptr ← outside.openssl.BN_value_one -- :146
    let t38 : Int32 ← outside.openssl.EC_POINT_mul group other n one t37 context
    unnamed.N outside (cast Int64 t38)
    unnamed.Coordinates outside group other context -- :147
    let t39 : Ptr ← outside.openssl.EC_POINT_dup other group -- :148
    let mut copy_ : Ptr := t39
    let t40 : Int32 ← outside.openssl.EC_POINT_cmp group copy_ other context -- :149
    unnamed.N outside (cast Int64 t40)
    outside.openssl.EC_POINT_free copy_ -- :150
    unnamed.End outside -- :151
    outside.openssl.EC_POINT_free one -- :152
    outside.openssl.EC_POINT_free other -- :153
    outside.openssl.EC_GROUP_free group -- :154
    let t41 : Ptr := begin1
    let t42 : Ptr ← forward t41 1 4
    let t43 : Ptr := t42
    begin1 := t43
  return begin1

/-- `(anonymous namespace)::Multiples`, openssl/curves.cc:111 -/
def unnamed.Multiples (outside : Outside) : M Unit := do
  let t1 : Ptr ← outside.openssl.BN_CTX_new -- :112
  let mut context : Ptr := t1
  let t2 : Ptr ← outside.openssl.BN_new -- :113
  let mut n : Ptr := t2
  let t3 : Ptr ← outside.openssl.BN_new -- :114
  let mut m : Ptr := t3
  let t4 : Ptr ← alloc size_of_std_initializer_list_int -- :115
  let t5 : Ptr ← alloc 20
  store t5 (415 : Int32)
  store (t5 +ₚ 4) (713 : Int32)
  store (t5 +ₚ 8) (714 : Int32)
  store (t5 +ₚ 12) (721 : Int32)
  store (t5 +ₚ 16) (705 : Int32)
  store t4 t5
  store (t4 +ₚ 8) (5 : UInt64)
  let range1 : Ptr := t4
  let t6 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t6
  let t7 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t7
  let loop_115 : Ptr ← unnamed.Multiples.loop_115 outside context n m begin1 end1 -- :115
  begin1 := loop_115
  outside.openssl.BN_free n -- :156
  outside.openssl.BN_free m -- :157
  outside.openssl.BN_CTX_free context -- :158
  return ()

/-- `(anonymous namespace)::Wrong`, openssl/curves.cc:161 :235 -/
def unnamed.Wrong.from_235 (outside : Outside) (context : Ptr) (group : Ptr) (second : Ptr) (third : Ptr) (same : Ptr) (point : Ptr) (signature : Ptr) : M Unit := do
  let r : Ptr ← alloc 8 -- :235
  let t94 : Ptr ← outside.openssl.BN_value_one
  store r t94
  let s : Ptr ← alloc 8 -- :236
  let t95 : Ptr ← outside.openssl.BN_value_one
  store s t95
  outside.openssl.ECDSA_SIG_get0 signature r s -- :237
  let t96 : Ptr ← load Ptr r -- :238
  unnamed.N outside (cast Int64 (t96 == Ptr.null))
  let t97 : Ptr ← load Ptr s -- :239
  unnamed.N outside (cast Int64 (t97 == Ptr.null))
  let t98 : Ptr ← outside.openssl.BN_new -- :240
  let mut one : Ptr := t98
  let t99 : Ptr ← outside.openssl.BN_new -- :241
  let mut other : Ptr := t99
  let t100 : Int32 ← outside.openssl.ECDSA_SIG_set0 signature one Ptr.null -- :242
  unnamed.N outside (cast Int64 t100)
  let t101 : Int32 ← outside.openssl.ECDSA_SIG_set0 signature Ptr.null other -- :243
  unnamed.N outside (cast Int64 t101)
  let t102 : Int32 ← outside.openssl.ECDSA_SIG_set0 signature one other -- :244
  unnamed.N outside (cast Int64 t102)
  outside.openssl.ECDSA_SIG_get0 signature r Ptr.null -- :245
  outside.openssl.ECDSA_SIG_get0 signature Ptr.null s -- :246
  let t103 : Ptr ← load Ptr r -- :247
  unnamed.N outside (cast Int64 (t103 == one))
  let t104 : Ptr ← load Ptr s -- :248
  unnamed.N outside (cast Int64 (t104 == other))
  let t105 : Ptr ← outside.openssl.BN_new -- :249
  let t106 : Ptr ← outside.openssl.BN_new
  let t107 : Int32 ← outside.openssl.ECDSA_SIG_set0 signature t105 t106
  unnamed.N outside (cast Int64 t107)
  outside.openssl.ECDSA_SIG_free signature -- :250
  outside.openssl.ECDSA_SIG_free Ptr.null -- :251
  outside.openssl.EC_POINT_free point -- :252
  outside.openssl.EC_POINT_free Ptr.null -- :253
  outside.openssl.EC_GROUP_free group -- :254
  outside.openssl.EC_GROUP_free second -- :255
  outside.openssl.EC_GROUP_free third -- :256
  outside.openssl.EC_GROUP_free same -- :257
  outside.openssl.EC_GROUP_free Ptr.null -- :258
  outside.openssl.BN_CTX_free context -- :259
  unnamed.End outside -- :260
  return ()

/-- `(anonymous namespace)::Wrong`, openssl/curves.cc:161 :225 -/
def unnamed.Wrong.loop_225 (outside : Outside) (context : Ptr) (out : Ptr) (own : Ptr) (zero_ : Ptr) (length' : UInt64) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :225
    if !(begin2 != end2) then
      break
    let t81 : Int32 ← load Int32 begin2
    let mut first : Int32 := t81
    let t82 : Ptr ← Library.memset out (0 : Int32) (200 : UInt64) -- :226
    let t83 : Ptr ← forward out (toInt (0 : Int32)) 1 -- :227
    let t84 : UInt8 := (cast UInt8 first)
    store t83 t84
    let t86 : Int32 ← outside.openssl.EC_POINT_oct2point own zero_ out (if (decide (first > (3 : Int32))) then (((cast UInt64 (2 : Int32)) * length') - (cast UInt64 (1 : Int32))) else length') context -- :228
    unnamed.N outside (cast Int64 t86)
    unnamed.Coordinates outside own zero_ context -- :229
    let t87 : Ptr := begin2
    let t88 : Ptr ← forward t87 1 4
    let t89 : Ptr := t88
    begin2 := t89
  return begin2

/-- `(anonymous namespace)::Wrong`, openssl/curves.cc:161 :222 -/
def unnamed.Wrong.loop_222 (outside : Outside) (context : Ptr) (out : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :222
    if !(begin1 != end1) then
      break
    let t71 : Ptr ← load Ptr begin1
    let mut own : Ptr := t71
    let t72 : Ptr ← outside.openssl.EC_POINT_new own -- :223
    let mut zero_ : Ptr := t72
    let t73 : Int32 ← outside.openssl.EC_GROUP_get_degree own -- :224
    let t74 : Int32 ← add t73 (7 : Int32)
    let t75 : Int32 ← quotient t74 (8 : Int32)
    let t76 : Int32 ← add (1 : Int32) t75
    let mut length' : UInt64 := (cast UInt64 t76)
    let t77 : Ptr ← alloc size_of_std_initializer_list_int -- :225
    let t78 : Ptr ← alloc 16
    store t78 (2 : Int32)
    store (t78 +ₚ 4) (3 : Int32)
    store (t78 +ₚ 8) (6 : Int32)
    store (t78 +ₚ 12) (7 : Int32)
    store t77 t78
    store (t77 +ₚ 8) (4 : UInt64)
    let range2 : Ptr := t77
    let t79 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t79
    let t80 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t80
    let loop_225 : Ptr ← unnamed.Wrong.loop_225 outside context out own zero_ length' begin2 end2 -- :225
    begin2 := loop_225
    outside.openssl.EC_POINT_free zero_ -- :231
    unnamed.End outside -- :232
    let t90 : Ptr := begin1
    let t91 : Ptr ← forward t90 1 8
    let t92 : Ptr := t91
    begin1 := t92
  return begin1

/-- `(anonymous namespace)::Wrong`, openssl/curves.cc:161 :222 -/
def unnamed.Wrong.from_222 (outside : Outside) (context : Ptr) (group : Ptr) (second : Ptr) (third : Ptr) (same : Ptr) (point : Ptr) (out : Ptr) : M Unit := do
  let t67 : Ptr ← alloc size_of_std_initializer_list -- :222
  let t68 : Ptr ← alloc 24
  store t68 group
  store (t68 +ₚ 8) second
  store (t68 +ₚ 16) third
  store t67 t68
  store (t67 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t67
  let t69 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t69
  let t70 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t70
  let loop_222 : Ptr ← unnamed.Wrong.loop_222 outside context out begin1 end1 -- :222
  begin1 := loop_222
  let t93 : Ptr ← outside.openssl.ECDSA_SIG_new -- :234
  let mut signature : Ptr := t93
  let from_235 : Unit ← unnamed.Wrong.from_235 outside context group second third same point signature -- :235
  return from_235

/-- `(anonymous namespace)::Wrong`, openssl/curves.cc:161 :196 -/
def unnamed.Wrong.loop_196 (outside : Outside) (context : Ptr) (group : Ptr) (second : Ptr) (point : Ptr) (out : Ptr) (step₀ : Int32) : M Int32 := do
  let mut step : Int32 := step₀
  for _ in Rounds.mk do -- :196
    if !(decide (step < (14 : Int32))) then
      break
    let t32 : Ptr ← Library.memset out (0 : Int32) (200 : UInt64) -- :197
    let t33 : Ptr ← outside.openssl.BN_value_one -- :198
    let t34 : Int32 ← outside.openssl.EC_POINT_mul group point t33 Ptr.null Ptr.null context
    unnamed.N outside (cast Int64 t34)
    let t35 : UInt64 ← outside.openssl.EC_POINT_point2oct group point k.POINT_CONVERSION_UNCOMPRESSED out (cast UInt64 (65 : Int32)) context -- :199
    let mut length : UInt64 := t35
    if (step == (1 : Int32)) then -- :200
      let t36 : UInt64 := (cast UInt64 (0 : Int32))
      length := t36
    if (step == (2 : Int32)) then -- :201
      let t37 : Ptr ← forward out (toInt (0 : Int32)) 1
      let t38 : UInt8 := (cast UInt8 (5 : Int32))
      store t37 t38
    if (step == (3 : Int32)) then -- :202
      let t39 : Ptr ← forward out (toInt (0 : Int32)) 1
      let t40 : UInt8 := (cast UInt8 (1 : Int32))
      store t39 t40
    if (step == (4 : Int32)) then -- :203
      let t41 : Ptr ← forward out (toInt (0 : Int32)) 1
      let t42 : UInt8 := (cast UInt8 (0 : Int32))
      store t41 t42
    if (step == (5 : Int32)) then -- :204
      let t43 : Ptr ← forward out (toInt (0 : Int32)) 1
      let t44 : UInt8 := (cast UInt8 (8 : Int32))
      store t43 t44
    if (step == (6 : Int32)) then -- :205
      let t45 : Ptr ← forward out (toInt (1 : Int32)) 1
      let t46 : Ptr ← Library.memset t45 (255 : Int32) (cast UInt64 (32 : Int32))
    if (step == (7 : Int32)) then -- :206
      let t47 : Ptr ← forward out (toInt (33 : Int32)) 1
      let t48 : Ptr ← Library.memset t47 (255 : Int32) (cast UInt64 (32 : Int32))
    if (step == (8 : Int32)) then -- :207
      let t49 : Ptr ← forward out (toInt (64 : Int32)) 1
      let t50 : UInt8 ← load UInt8 t49
      let t51 : UInt8 := (cast UInt8 ((cast Int32 t50) ^^^ (1 : Int32)))
      store t49 t51
    if (step == (9 : Int32)) then -- :208
      let t52 : Ptr ← forward out (toInt (0 : Int32)) 1
      let t53 : UInt8 := (cast UInt8 (2 : Int32))
      store t52 t53
    if (step == (10 : Int32)) then -- :209
      let t54 : Ptr ← forward out (toInt (0 : Int32)) 1
      let t55 : UInt8 := (cast UInt8 (6 : Int32))
      store t54 t55
    if (step == (11 : Int32)) then -- :210
      let t56 : Ptr ← forward out (toInt (0 : Int32)) 1
      let t57 : UInt8 := (cast UInt8 (7 : Int32))
      store t56 t57
    if (step == (12 : Int32)) then -- :211
      let t58 : Ptr ← Library.memset out (0 : Int32) (cast UInt64 (1 : Int32))
    if (step == (12 : Int32)) then -- :212
      let t59 : UInt64 := (cast UInt64 (1 : Int32))
      length := t59
    if (step == (13 : Int32)) then -- :213
      let t60 : UInt64 := (cast UInt64 (66 : Int32))
      length := t60
    let t61 : Int32 ← outside.openssl.EC_POINT_oct2point group point out length context -- :214
    unnamed.N outside (cast Int64 t61)
    let t62 : Int32 ← outside.openssl.EC_POINT_is_on_curve group point context -- :216
    unnamed.N outside (cast Int64 t62)
    unnamed.Coordinates outside group point context -- :217
    let t63 : Int32 ← outside.openssl.EC_POINT_oct2point second point out length context -- :218
    unnamed.N outside (cast Int64 t63)
    unnamed.End outside -- :219
    let t64 : Int32 := step
    let t65 : Int32 ← add t64 (1 : Int32)
    let t66 : Int32 := t65
    step := t66
  return step

/-- `(anonymous namespace)::Wrong`, openssl/curves.cc:161 :193 -/
def unnamed.Wrong.from_193 (outside : Outside) (context : Ptr) (group : Ptr) (second : Ptr) (third : Ptr) (same : Ptr) (point : Ptr) (out : Ptr) (buffer : Ptr) : M Unit := do
  let t30 : Ptr ← load Ptr buffer -- :193
  outside.openssl.CRYPTO_free t30 (Ptr.to 1 0) (193 : Int32)
  let t31 : UInt64 ← outside.openssl.EC_POINT_point2buf second point k.POINT_CONVERSION_HYBRID buffer context -- :194
  unnamed.N outside (cast Int64 t31)
  unnamed.End outside -- :195
  let mut step : Int32 := (0 : Int32) -- :196
  let loop_196 : Int32 ← unnamed.Wrong.loop_196 outside context group second point out step -- :196
  step := loop_196
  let from_222 : Unit ← unnamed.Wrong.from_222 outside context group second third same point out -- :222
  return from_222

/-- `(anonymous namespace)::Wrong`, openssl/curves.cc:161 -/
def unnamed.Wrong (outside : Outside) : M Unit := do
  let t1 : Ptr ← outside.openssl.BN_CTX_new -- :162
  let mut context : Ptr := t1
  let t2 : Ptr ← outside.openssl.EC_GROUP_new_by_curve_name (415 : Int32) -- :163
  let mut group : Ptr := t2
  let t3 : Ptr ← outside.openssl.EC_GROUP_new_by_curve_name (714 : Int32) -- :164
  let mut second : Ptr := t3
  let t4 : Ptr ← outside.openssl.EC_GROUP_new_by_curve_name (721 : Int32) -- :165
  let mut third : Ptr := t4
  let t5 : Ptr ← outside.openssl.EC_GROUP_dup group -- :166
  let mut same : Ptr := t5
  let t6 : Ptr ← outside.openssl.EC_GROUP_dup Ptr.null -- :167
  unnamed.N outside (cast Int64 (t6 == Ptr.null))
  let t7 : Ptr ← outside.openssl.EC_POINT_new group -- :168
  let mut point : Ptr := t7
  let t8 : Ptr ← outside.openssl.EC_POINT_new Ptr.null -- :169
  unnamed.N outside (cast Int64 (t8 == Ptr.null))
  let t9 : Ptr ← outside.openssl.EC_POINT_dup Ptr.null group -- :170
  unnamed.N outside (cast Int64 (t9 == Ptr.null))
  let t10 : Ptr ← outside.openssl.EC_POINT_dup point second -- :171
  unnamed.N outside (cast Int64 (t10 == Ptr.null))
  let t11 : Int32 ← outside.openssl.EC_POINT_cmp second point point context -- :172
  unnamed.N outside (cast Int64 t11)
  let t12 : Int32 ← outside.openssl.EC_POINT_is_on_curve second point context -- :173
  unnamed.N outside (cast Int64 t12)
  let t13 : Int32 ← outside.openssl.EC_POINT_is_on_curve third point context -- :174
  unnamed.N outside (cast Int64 t13)
  let t14 : Int32 ← outside.openssl.EC_POINT_is_on_curve same point context -- :175
  unnamed.N outside (cast Int64 t14)
  let t15 : Ptr ← outside.openssl.BN_value_one -- :176
  let t16 : Int32 ← outside.openssl.EC_POINT_mul second point t15 Ptr.null Ptr.null context
  unnamed.N outside (cast Int64 t16)
  unnamed.Coordinates outside second point context -- :177
  unnamed.Coordinates outside group point context -- :178
  unnamed.End outside -- :179
  let out : Ptr ← alloc 200 -- :180
  let t17 : Ptr ← Library.memset out (0 : Int32) (200 : UInt64) -- :181
  let t18 : UInt64 ← outside.openssl.EC_POINT_point2oct group point k.POINT_CONVERSION_COMPRESSED out (cast UInt64 (0 : Int32)) context -- :182
  unnamed.N outside (cast Int64 t18)
  let t19 : UInt64 ← outside.openssl.EC_POINT_point2oct group point k.POINT_CONVERSION_COMPRESSED out (cast UInt64 (1 : Int32)) context -- :183
  unnamed.N outside (cast Int64 t19)
  let t20 : Ptr ← forward out (toInt (0 : Int32)) 1 -- :184
  let t21 : UInt8 ← load UInt8 t20
  unnamed.N outside (cast Int64 t21)
  let t22 : UInt64 ← outside.openssl.EC_POINT_point2oct group Ptr.null k.POINT_CONVERSION_COMPRESSED out (cast UInt64 (1 : Int32)) context -- :185
  unnamed.N outside (cast Int64 t22)
  let t23 : UInt64 ← outside.openssl.EC_POINT_point2oct group point (cast UInt32 (3 : Int32)) out (cast UInt64 (1 : Int32)) context -- :186
  unnamed.N outside (cast Int64 t23)
  let t24 : Ptr ← outside.openssl.BN_value_one -- :187
  let t25 : Int32 ← outside.openssl.EC_POINT_mul group point t24 Ptr.null Ptr.null context
  unnamed.N outside (cast Int64 t25)
  let t26 : UInt64 ← outside.openssl.EC_POINT_point2oct group point k.POINT_CONVERSION_COMPRESSED out (cast UInt64 (32 : Int32)) context -- :188
  unnamed.N outside (cast Int64 t26)
  let t27 : UInt64 ← outside.openssl.EC_POINT_point2oct group point k.POINT_CONVERSION_UNCOMPRESSED out (cast UInt64 (65 : Int32)) context -- :189
  unnamed.N outside (cast Int64 t27)
  let buffer : Ptr ← alloc 8 -- :190
  store buffer Ptr.null
  let t28 : UInt64 ← outside.openssl.EC_POINT_point2buf group point k.POINT_CONVERSION_HYBRID buffer context -- :191
  let mut size : UInt64 := t28
  let t29 : Ptr ← load Ptr buffer -- :192
  unnamed.Bytes outside t29 size
  let from_193 : Unit ← unnamed.Wrong.from_193 outside context group second third same point out buffer -- :193
  return from_193

/-- `calls`, openssl/curves.cc:265 -/
def calls_2 (outside : Outside) : M Unit := do
  unnamed.Lists outside -- :266
  unnamed.Multiples outside -- :267
  unnamed.Wrong outside -- :268

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_UInt64_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : UInt64) (a2 : Ptr) : M Int32 := do
  if f == Ptr.code 0 then
    return (← unnamed.Error outside a0 a1 a2)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_UInt64_Ptr_Int32 f a0 a1 a2)

/-- One that is too deep never ends. -/
def never : Through where
  byPointer_Int32_Int32_Ptr_Int32 _ _ _ _ := stop .forever
  byPointer_Ptr_Int32 _ _ := stop .forever
  byPointer_Ptr_Int32_Int32_Ptr_Int32 _ _ _ _ _ := stop .forever
  byPointer_Ptr_Int32_Int64_Ptr_Int64 _ _ _ _ _ := stop .forever
  byPointer_Ptr_Ptr_Int32 _ _ _ := stop .forever
  byPointer_Ptr_Ptr_Int32_Int32 _ _ _ _ := stop .forever
  byPointer_Ptr_Ptr_Ptr_Ptr_Unit _ _ _ _ _ := stop .forever
  byPointer_Ptr_Ptr_Unit _ _ _ := stop .forever
  byPointer_Ptr_UInt64_Ptr_Int32 _ _ _ _ := stop .forever
  byPointer_Ptr_Unit _ _ := stop .forever
  byPointer__Unit _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (outside : Outside) (through : Thunk Through) : Through where
  byPointer_Int32_Int32_Ptr_Int32 a0 a1 a2 a3 := called.byPointer_Int32_Int32_Ptr_Int32 outside a0 a1 a2 a3
  byPointer_Ptr_Int32 a0 a1 := called.byPointer_Ptr_Int32 outside a0 a1
  byPointer_Ptr_Int32_Int32_Ptr_Int32 a0 a1 a2 a3 a4 := called.byPointer_Ptr_Int32_Int32_Ptr_Int32 outside a0 a1 a2 a3 a4
  byPointer_Ptr_Int32_Int64_Ptr_Int64 a0 a1 a2 a3 a4 := called.byPointer_Ptr_Int32_Int64_Ptr_Int64 outside a0 a1 a2 a3 a4
  byPointer_Ptr_Ptr_Int32 a0 a1 a2 := called.byPointer_Ptr_Ptr_Int32 outside a0 a1 a2
  byPointer_Ptr_Ptr_Int32_Int32 a0 a1 a2 a3 := called.byPointer_Ptr_Ptr_Int32_Int32 outside a0 a1 a2 a3
  byPointer_Ptr_Ptr_Ptr_Ptr_Unit a0 a1 a2 a3 a4 := called.byPointer_Ptr_Ptr_Ptr_Ptr_Unit outside a0 a1 a2 a3 a4
  byPointer_Ptr_Ptr_Unit a0 a1 a2 := called.byPointer_Ptr_Ptr_Unit outside a0 a1 a2
  byPointer_Ptr_UInt64_Ptr_Int32 a0 a1 a2 a3 := called.byPointer_Ptr_UInt64_Ptr_Int32 outside a0 a1 a2 a3
  byPointer_Ptr_Unit a0 a1 := called.byPointer_Ptr_Unit outside a0 a1
  byPointer__Unit a0 := called.byPointer__Unit outside a0

/-- The calls with so many of them one in the other. -/
def deep (outside : Outside) : Nat → Thunk Through
  | 0 => Thunk.pure never
  | n + 1 => Thunk.mk fun _ => decided outside (deep outside n)

def through (outside : Outside) : Through := (deep outside 1099511627776).get

/-- What is done before `main`. -/
def begin_ (outside : Outside) : M Unit := do
  let through := through outside
  pure ()

/-- Whom it calls. -/
def others (c : NodeProgram.Gen.OutsideC) (openssl : NodeProgram.Gen.OutsideOpenssl) : Outside where
  c := {
    fflush := c.fflush
    place_of_stdout := c.place_of_stdout
    printf := c.printf
    strstr := c.strstr }
  openssl := {
    BN_CTX_free := openssl.BN_CTX_free
    BN_CTX_new := openssl.BN_CTX_new
    BN_add_word := openssl.BN_add_word
    BN_bn2hex := openssl.BN_bn2hex
    BN_free := openssl.BN_free
    BN_lshift := openssl.BN_lshift
    BN_new := openssl.BN_new
    BN_rshift1 := openssl.BN_rshift1
    BN_set_word := openssl.BN_set_word
    BN_sub := openssl.BN_sub
    BN_sub_word := openssl.BN_sub_word
    BN_value_one := openssl.BN_value_one
    CRYPTO_free := openssl.CRYPTO_free
    ECDSA_SIG_free := openssl.ECDSA_SIG_free
    ECDSA_SIG_get0 := openssl.ECDSA_SIG_get0
    ECDSA_SIG_new := openssl.ECDSA_SIG_new
    ECDSA_SIG_set0 := openssl.ECDSA_SIG_set0
    EC_GROUP_dup := openssl.EC_GROUP_dup
    EC_GROUP_free := openssl.EC_GROUP_free
    EC_GROUP_get_asn1_flag := openssl.EC_GROUP_get_asn1_flag
    EC_GROUP_get_curve_name := openssl.EC_GROUP_get_curve_name
    EC_GROUP_get_degree := openssl.EC_GROUP_get_degree
    EC_GROUP_get_order := openssl.EC_GROUP_get_order
    EC_GROUP_new_by_curve_name := openssl.EC_GROUP_new_by_curve_name
    EC_GROUP_order_bits := openssl.EC_GROUP_order_bits
    EC_POINT_cmp := openssl.EC_POINT_cmp
    EC_POINT_dup := openssl.EC_POINT_dup
    EC_POINT_free := openssl.EC_POINT_free
    EC_POINT_get_affine_coordinates := openssl.EC_POINT_get_affine_coordinates
    EC_POINT_is_on_curve := openssl.EC_POINT_is_on_curve
    EC_POINT_mul := openssl.EC_POINT_mul
    EC_POINT_new := openssl.EC_POINT_new
    EC_POINT_oct2point := openssl.EC_POINT_oct2point
    EC_POINT_point2buf := openssl.EC_POINT_point2buf
    EC_POINT_point2oct := openssl.EC_POINT_point2oct
    EC_curve_nid2nist := openssl.EC_curve_nid2nist
    EC_curve_nist2nid := openssl.EC_curve_nist2nid
    EC_get_builtin_curves := openssl.EC_get_builtin_curves
    ERR_print_errors_cb := openssl.ERR_print_errors_cb }
  given := {
    byPointer_Int32_Int32_Ptr_Int32 := fun _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Int32 := fun _ _ => missing "a function of others"
    byPointer_Ptr_Int32_Int32_Ptr_Int32 := fun _ _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Int32_Int64_Ptr_Int64 := fun _ _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Ptr_Int32 := fun _ _ _ => missing "a function of others"
    byPointer_Ptr_Ptr_Int32_Int32 := fun _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Ptr_Ptr_Ptr_Unit := fun _ _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Ptr_Unit := fun _ _ _ => missing "a function of others"
    byPointer_Ptr_UInt64_Ptr_Int32 := fun _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Unit := fun _ _ => missing "a function of others"
    byPointer__Unit := fun _ => missing "a function of others" }

end

/-- What of it is called back. -/
def back (c : NodeProgram.Gen.OutsideC) (openssl : NodeProgram.Gen.OutsideOpenssl) : Asked :=
  let through := through (others c openssl)
  { nobody with
    run := through.byPointer__Unit
    finish := through.byPointer_Ptr_Unit
    choose := through.byPointer_Ptr_Int32
    compare := through.byPointer_Ptr_Ptr_Int32
    each := through.byPointer_Ptr_Ptr_Unit
    eachByName := through.byPointer_Ptr_Ptr_Ptr_Ptr_Unit
    line := through.byPointer_Ptr_UInt64_Ptr_Int32
    bytes := through.byPointer_Ptr_Ptr_Int32_Int32
    control := through.byPointer_Ptr_Int32_Int64_Ptr_Int64
    password := through.byPointer_Ptr_Int32_Int32_Ptr_Int32
    progress := through.byPointer_Int32_Int32_Ptr_Int32 }

/-- What the release prints. -/
def wanted : List String := [
  " 82 82 82 82 705 82",
  " 704 SECG/WTLS curve over a 112 bit prime field null 704 112 112 1 1 DB7C2ABF62E35E7628DFAC6561C5",
  " 1 1 1 1 09487239995A5EE76B55F9C2F098 A89CE5AF8724C0A23E0E0FF77500 1 1 1 1 CA188CA33FDE3CE02A83F197547C AB5C59CB715E2DDC3E51AD252A5F 1 1",
  " 1 03ca188ca33fde3ce02a83f197547c 1 0 1 1 0 1 0 1 (08000066) (0800006E)",
  " 705 SECG curve over a 112 bit prime field null 705 112 110 1 1 36DF0AAFD8B8D7597CA10520D04B",
  " 1 1 1 1 4BA30AB5E892B4E1649DD0928643 ADCD46F5882E3747DEF36E956E97 1 1 1 1 8C57311FA974763903EE15783EFE 89D6C06364D8DBA2FF7B7CBBC9C6 1 1",
  " 1 048c57311fa974763903ee15783efe89d6c06364d8dba2ff7b7cbbc9c6 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 706 SECG curve over a 128 bit prime field null 706 128 128 1 1 FFFFFFFE0000000075A30D1B9038A115",
  " 1 1 1 1 161FF7528B899B2D0C28607CA52C5B86 CF5AC8395BAFEB13C02DA292DDED7A83 1 1 1 1 70416BB15D70A474DE75BD2340D215F2 E4361E1EEFB356C57CEE5C841A4687BE 1 1",
  " 1 0670416bb15d70a474de75bd2340d215f2e4361e1eefb356c57cee5c841a4687be 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 707 SECG curve over a 128 bit prime field null 707 128 126 1 1 3FFFFFFF7FFFFFFFBE0024720613B5A3",
  " 1 1 1 1 7B6AA5D85E572983E6FB32A7CDEBC140 27B6916A894D3AEE7106FE805FC34B44 1 1 1 1 94B4F0959D3BDC613451C96BE276238B E9FAFA2CDFDC4C41565D72860951F8F9 1 1",
  " 1 0394b4f0959d3bdc613451c96be276238b 1 0 1 1 0 1 1 1 (08000066)",
  " 708 SECG curve over a 160 bit prime field null 708 160 161 1 1 0100000000000000000001B8FA16DFAB9ACA16B6B3",
  " 1 1 1 1 3B4C382CE37AA192A4019E763036F4F5DD4D7EBB 938CF935318FDCED6BC28286531733C3F03C4FEE 1 1 1 1 C1C4F16E4F7EE19B36A86AF5EED8085D7BE07793 5C8B0A739ABDAFE3FC07F9C55BBA92D3FC74A233 1 1",
  " 1 04c1c4f16e4f7ee19b36a86af5eed8085d7be077935c8b0a739abdafe3fc07f9c55bba92d3fc74a233 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 709 SECG curve over a 160 bit prime field null 709 160 161 1 1 0100000000000000000001F4C8F927AED3CA752257",
  " 1 1 1 1 4A96B5688EF573284664698968C38BB913CBFC82 23A628553168947D59DCC912042351377AC5FB32 1 1 1 1 FFA7ACE32CCC8511279D2FD293BF92C47580D645 4B3A0B0C3311674D7F1E6AB523D9F1DE223BCAAF 1 1",
  " 1 07ffa7ace32ccc8511279d2fd293bf92c47580d6454b3a0b0c3311674d7f1e6ab523d9f1de223bcaaf 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 710 SECG/WTLS curve over a 160 bit prime field null 710 160 161 1 1 0100000000000000000000351EE786A818F3A1A16B",
  " 1 1 1 1 52DCB034293A117E1F4FF11B30F7199D3144CE6D FEAFFEF2E331F296E071FA0DF9982CFEA7D43F2E 1 1 1 1 47D1493DFA6B62EAC308DE7A35E37E94CE3C3943 17F254658F819F175635A9389AB9C5F8215F3162 1 1",
  " 1 0247d1493dfa6b62eac308de7a35e37e94ce3c3943 1 0 1 1 0 1 1 1 (08000066)",
  " 711 SECG curve over a 192 bit prime field null 711 192 192 1 1 FFFFFFFFFFFFFFFFFFFFFFFE26F2FC170F69466A74DEFD8D",
  " 1 1 1 1 DB4FF10EC057E9AE26B07D0280B7F4341DA5D1B1EAE06C7D 9B2F2F6D9C5628A7844163D015BE86344082AA88D95E2F9D 1 1 1 1 3CD61E370D02CA0687C0B5F7EBF6D0373F4DD0CCCCB7CC2D 2C4BEFD9B02F301EB4014504F0533AA7EB19E9EA56441F78 1 1",
  " 1 043cd61e370d02ca0687c0b5f7ebf6d0373f4dd0ccccb7cc2d2c4befd9b02f301eb4014504f0533aa7eb19e9ea56441f78 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 712 SECG curve over a 224 bit prime field null 712 224 225 1 1 010000000000000000000000000001DCE8D2EC6184CAF0A971769FB1F7",
  " 1 1 1 1 A1455B334DF099DF30FC28A169A467E9E47075A90F7E650EB6B7A45C 7E089FED7FBA344282CAFBD6F7E319F7C0B0BD59E2CA4BDB556D61A5 1 1 1 1 ECA9C439BB9C982765B09D6503BF04D30E41A811AF85B73158A20029 283F2763796A4E3E0C59FDDA80D4CE28CECE7CE065AAA048DA6B374A 1 1",
  " 1 06eca9c439bb9c982765b09d6503bf04d30e41a811af85b73158a20029283f2763796a4e3e0c59fdda80d4ce28cece7ce065aaa048da6b374a 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 713 NIST/SECG curve over a 224 bit prime field P-224 713 224 224 1 1 FFFFFFFFFFFFFFFFFFFFFFFFFFFF16A2E0B8F03E13DD29455C5C2A3D",
  " 1 1 1 1 B70E0CBD6BB4BF7F321390B94A03C1D356C21122343280D6115C1D21 BD376388B5F723FB4C22DFE6CD4375A05A07476444D5819985007E34 1 1 1 1 DB2F6BE630E246A5CF7D99B85194B123D487E2D466B94B24A03C3E28 0F3A30085497F2F611EE2517B163EF8C53B715D18BB4E4808D02B963 1 1",
  " 1 03db2f6be630e246a5cf7d99b85194b123d487e2d466b94b24a03c3e28 1 0 1 1 0 0 0 1 (08000066) (0800006E) (0800006E)",
  " 714 SECG curve over a 256 bit prime field null 714 256 256 1 1 FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141",
  " 1 1 1 1 79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798 483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8 1 1 1 1 2F01E5E15CCA351DAFF3843FB70F3C2F0A1BDD05E5AF888A67784EF3E10A2A01 5C4DA8A741539949293D082A132D13B4C2E213D6BA5B7617B5DA2CB76CBDE904 1 1",
  " 1 042f01e5e15cca351daff3843fb70f3c2f0a1bdd05e5af888a67784ef3e10a2a015c4da8a741539949293d082a132d13b4c2e213d6ba5b7617b5da2cb76cbde904 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 715 NIST/SECG curve over a 384 bit prime field P-384 715 384 384 1 1 FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973",
  " 1 1 1 1 AA87CA22BE8B05378EB1C71EF320AD746E1D3B628BA79B9859F741E082542A385502F25DBF55296C3A545E3872760AB7 3617DE4A96262C6F5D9E98BF9292DC29F8F41DBD289A147CE9DA3113B5F0B8C00A60B1CE1D7E819D7A431D7C90EA0E5F 1 1 1 1 8F0A39A4049BCB3EF1BF29B8B025B78F2216F7291E6FD3BAC6CB1EE285FB6E21C388528BFEE2B9535C55E4461079118B 62C77E1438B601D6452C4A5322C3A9799A9B3D7CA3C400C6B7678854AED9B3029E743EFEDFD51B68262DA4F9AC664AF8 1 1",
  " 1 068f0a39a4049bcb3ef1bf29b8b025b78f2216f7291e6fd3bac6cb1ee285fb6e21c388528bfee2b9535c55e4461079118b62c77e1438b601d6452c4a5322c3a9799a9b3d7ca3c400c6b7678854aed9b3029e743efedfd51b68262da4f9ac664af8 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 716 NIST/SECG curve over a 521 bit prime field P-521 716 521 521 1 1 01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409",
  " 1 1 1 1 C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66 011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650 1 1 1 1 0190EB8F22BDA61F281DFCFE7BB6721EC4CD901D879AC09AC7C34A9246B11ADA8910A2C7C178FCC263299DAA4DA9842093F37C2E411F1A8E819A87FF09A04F2F3320 01EB5D96B8491614BA9DBAEAB3B0CA2BA760C2EEB2144251B20BA97FD78A62EF62D2BF5349D44D9864BB536F6163DC57EBEFF3689639739FAA172954BC98135EC759 1 1",
  " 1 030190eb8f22bda61f281dfcfe7bb6721ec4cd901d879ac09ac7c34a9246b11ada8910a2c7c178fcc263299daa4da9842093f37c2e411f1a8e819a87ff09a04f2f3320 1 0 1 1 0 0 0 1 (08000066) (0800006E) (0800006E)",
  " 409 NIST/X9.62/SECG curve over a 192 bit prime field P-192 409 192 192 1 1 FFFFFFFFFFFFFFFFFFFFFFFF99DEF836146BC9B1B4D22831",
  " 1 1 1 1 188DA80EB03090F67CBF20EB43A18800F4FF0AFD82FF1012 07192B95FFC8DA78631011ED6B24CDD573F977A11E794811 1 1 1 1 1C995995EB76324F1844F7164D22B652280940370628A2AA EF1765CE37E9EB73029F556400FA77BDB34CB8611AAA9C04 1 1",
  " 1 041c995995eb76324f1844f7164d22b652280940370628a2aaef1765ce37e9eb73029f556400fa77bdb34cb8611aaa9c04 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 410 X9.62 curve over a 192 bit prime field null 410 192 192 1 1 FFFFFFFFFFFFFFFFFFFFFFFE5FB1A724DC80418648D8DD31",
  " 1 1 1 1 EEA2BAE7E1497842F2DE7769CFE9C989C072AD696F48034A 6574D11D69B6EC7A672BB82A083DF2F2B0847DE970B2DE15 1 1 1 1 E5AA3DCEB6D61B566AFA95B8A40D3D7342EFAEBB62A39485 9EDDC0C054375BB1FF8C7D88D2908AFA461340629964D90C 1 1",
  " 1 06e5aa3dceb6d61b566afa95b8a40d3d7342efaebb62a394859eddc0c054375bb1ff8c7d88d2908afa461340629964d90c 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 411 X9.62 curve over a 192 bit prime field null 411 192 192 1 1 FFFFFFFFFFFFFFFFFFFFFFFF7A62D031C83F4294F640EC13",
  " 1 1 1 1 7D29778100C65A1DA1783716588DCE2B8B4AEE8E228F1896 38A90F22637337334B49DCB66A6DC8F9978ACA7648A943B0 1 1 1 1 9D53FD6B9BA29DE3B8B96C715838C499AA2DF6297011CD83 7F1AA9EAF6BD45C402850E422E2AA2F025F77C0ACF63E6C8 1 1",
  " 1 029d53fd6b9ba29de3b8b96c715838c499aa2df6297011cd83 1 0 1 1 0 0 0 1 (08000066) (0800006E) (0800006E)",
  " 412 X9.62 curve over a 239 bit prime field null 412 239 239 1 1 7FFFFFFFFFFFFFFFFFFFFFFF7FFFFF9E5E9A9F5D9071FBD1522688909D0B",
  " 1 1 1 1 0FFA963CDCA8816CCC33B8642BEDF905C3D358573D3F27FBBD3B3CB9AAAF 7DEBE8E4E90A5DAE6E4054CA530BA04654B36818CE226B39FCCB7B02F1AE 1 1 1 1 78221FD4D8D0EF7C53ABD1CE2A66F2587F1FFBC2305ACE68BBAF030F5A02 73E72F45165E76A8F767C7851FCF0BDB8296BEBD87C1761816BC8D06EADD 1 1",
  " 1 0478221fd4d8d0ef7c53abd1ce2a66f2587f1ffbc2305ace68bbaf030f5a0273e72f45165e76a8f767c7851fcf0bdb8296bebd87c1761816bc8d06eadd 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 413 X9.62 curve over a 239 bit prime field null 413 239 239 1 1 7FFFFFFFFFFFFFFFFFFFFFFF800000CFA7E8594377D414C03821BC582063",
  " 1 1 1 1 38AF09D98727705120C921BB5E9E26296A3CDCF2F35757A0EAFD87B830E7 5B0125E4DBEA0EC7206DA0FC01D9B081329FB555DE6EF460237DFF8BE4BA 1 1 1 1 4053ED2DAA610DAD3290BE8C7439F2821C30E471DBC2D23584CECDEF7506 3C5A08FABF3FF063EC5B4A994383BA22C6B990E3ED439306F3CEAB539AE0 1 1",
  " 1 064053ed2daa610dad3290be8c7439f2821c30e471dbc2d23584cecdef75063c5a08fabf3ff063ec5b4a994383ba22c6b990e3ed439306f3ceab539ae0 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 414 X9.62 curve over a 239 bit prime field null 414 239 239 1 1 7FFFFFFFFFFFFFFFFFFFFFFF7FFFFF975DEB41B3A6057C3C432146526551",
  " 1 1 1 1 6768AE8E18BB92CFCF005C949AA2C6D94853D0E660BBF854B1C9505FE95A 1607E6898F390C06BC1D552BAD226F3B6FCFE48B6E818499AF18E3ED6CF3 1 1 1 1 3176D4A39A36DC622545ACF0883E4775AA7A1FF3E09FB9B6A638328E2E0F 62D2E714106185522B150FFA2080476F2694040B26E74D160362E112778E 1 1",
  " 1 023176d4a39a36dc622545acf0883e4775aa7a1ff3e09fb9b6a638328e2e0f 1 0 1 1 0 1 1 1 (08000066)",
  " 415 X9.62/SECG curve over a 256 bit prime field P-256 415 256 256 1 1 FFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551",
  " 1 1 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 1 1 1 1 CEF66D6B2A3A993E591214D1EA223FB545CA6C471C48306E4C36069404C5723F 878662A229AAAE906E123CDD9D3B4C10590DED29FE751EEECA34BBAA44AF0773 1 1",
  " 1 04cef66d6b2a3a993e591214d1ea223fb545ca6c471c48306e4c36069404c5723f878662a229aaae906e123cdd9d3b4c10590ded29fe751eeeca34bbaa44af0773 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 717 SECG curve over a 113 bit binary field null 717 113 113 1 1 0100000000000000D9CCEC8A39E56F",
  " 1 1 1 1 9D73616F35F4AB1407D73562C10F A52830277958EE84D1315ED31886 1 1 1 1 0F4579D6D760DE85A7D8E75475C9 19F08392069A1F14BD539D1210B8 1 1",
  " 1 06000f4579d6d760de85a7d8e75475c90019f08392069a1f14bd539d1210b8 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 718 SECG curve over a 113 bit binary field null 718 113 113 1 1 010000000000000108789B2496AF93",
  " 1 1 1 1 01A57A6A7B26CA5EF52FCDB8164797 B3ADC94ED1FE674C06E695BABA1D 1 1 1 1 16333841A0D2FBAC039E39958181 0181571CDF908D59CA6BF798A0F30F 1 1",
  " 1 020016333841a0d2fbac039e39958181 1 0 1 1 0 1 1 1 (08000066)",
  " 719 SECG/WTLS curve over a 131 bit binary field null 719 131 131 1 1 0400000000000000023123953A9464B54D",
  " 1 1 1 1 81BAF91FDF9833C40F9C181343638399 078C6E7EA38C001F73C8134B1B4EF9E150 1 1 1 1 01F8D29D3385E11DAAD6CF6FD385EF245A 025247F2BD2DFF207FBAD169A48CF73A51 1 1",
  " 1 0401f8d29d3385e11daad6cf6fd385ef245a025247f2bd2dff207fbad169a48cf73a51 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 720 SECG curve over a 131 bit binary field null 720 131 131 1 1 0400000000000000016954A233049BA98F",
  " 1 1 1 1 0356DCD8F2F95031AD652D23951BB366A8 0648F06D867940A5366D9E265DE9EB240F 1 1 1 1 034AD5EB871A3327C083640371DFECE2CD 07228C686E932AFCDA99FCC88A35631A29 1 1",
  " 1 07034ad5eb871a3327c083640371dfece2cd07228c686e932afcda99fcc88a35631a29 1 0 0 0 0 0 0 1 (08000066) (08000066) (08000066) (08000066)",
  " 721 NIST/SECG/WTLS curve over a 163 bit binary field K-163 721 163 163 1 1 04000000000000000000020108A2E0CC0D99F8A5EF",
  " 1 1 1 1 02FE13C0537BBC11ACAA07D793DE4E6D5E5C94EEE8 0289070FB05D38FF58321F2E800536D538CCDAA3D9 1 1 1 1 03A11E19CC4C0B15CD4C7D5A5CF2D5A8C383287DA8 0204041306C461A237C8E5D1644D0ACA7D738A1257 1 1",
  " 1 0303a11e19cc4c0b15cd4c7d5a5cf2d5a8c383287da8 1 0 1 1 0 1 1 1 (08000066)",
  " 722 SECG curve over a 163 bit binary field null 722 163 162 1 1 03FFFFFFFFFFFFFFFFFFFF48AAB689C29CA710279B",
  " 1 1 1 1 0369979697AB43897789566789567F787A7876A654 435EDB42EFAFB2989D51FEFCE3C80988F41FF883 1 1 1 1 044D1AE0F8133C091BD391C4E743E5F7C63A072B41 073B530065805996ED4A6F424909CAC3AF6DEEA3D7 1 1",
  " 1 04044d1ae0f8133c091bd391c4e743e5f7c63a072b41073b530065805996ed4a6f424909cac3af6deea3d7 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 723 NIST/SECG curve over a 163 bit binary field B-163 723 163 163 1 1 040000000000000000000292FE77E70C12A4234C33",
  " 1 1 1 1 03F0EBA16286A2D57EA0991168D4994637E8343E36 D51FBC6C71A0094FA2CDD545B11C5C0C797324F1 1 1 1 1 0507E541410F581B0D6914C2183C9313E7CAA10915 0303C6D2DE69D3EFDBD20961BB97E25F1B22748341 1 1",
  " 1 060507e541410f581b0d6914c2183c9313e7caa109150303c6d2de69d3efdbd20961bb97e25f1b22748341 1 0 0 0 0 0 0 1 (08000066) (08000066) (08000066) (0800006B)",
  " 724 SECG curve over a 193 bit binary field null 724 193 193 1 1 01000000000000000000000000C7F34A778F443ACC920EBA49",
  " 1 1 1 1 01F481BC5F0FF84A74AD6CDF6FDEF4BF6179625372D8C0C5E1 25E399F2903712CCF3EA9E3A1AD17FB0B3201B6AF7CE1B05 1 1 1 1 019AD1B71D9978018575D2C5EBF5F377AED54E832150063EBF 01A1FD18301F0D828E57A46DDE23FE810EE6261E164B91B241 1 1",
  " 1 03019ad1b71d9978018575d2c5ebf5f377aed54e832150063ebf 1 0 1 1 0 0 0 1 (08000066) (0800006E) (0800006E)",
  " 725 SECG curve over a 193 bit binary field null 725 193 193 1 1 010000000000000000000000015AAB561B005413CCD4EE99D5",
  " 1 1 1 1 D9B67D192E0367C803F39E1A7E82CA14A651350AAE617E8F 01CE94335607C304AC29E7DEFBD9CA01F596F927224CDECF6C 1 1 1 1 D18275C48B6DE15C906210FD180920698B7AE145B31D229B 7BA3C162C69A21037AC8AD6399F454429BAE4F2FA1A19DDE 1 1",
  " 1 0400d18275c48b6de15c906210fd180920698b7ae145b31d229b007ba3c162c69a21037ac8ad6399f454429bae4f2fa1a19dde 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 726 NIST/SECG/WTLS curve over a 233 bit binary field K-233 726 233 232 1 1 8000000000000000000000000000069D5BB915BCD46EFB1AD5F173ABDF",
  " 1 1 1 1 017232BA853A7E731AF129F22FF4149563A419C26BF50A4C9D6EEFAD6126 01DB537DECE819B7F70F555A67C427A8CD9BF18AEB9B56E0C11056FAE6A3 1 1 1 1 E15AE1D3E035C8D4653CE24CB569E01A62C9CDA208CC698C4EB3F3C87A 0160F13EC3651671F230B4F0BDAAEF51BFAC70D8E28BAC49D2CB0ED2B9A8 1 1",
  " 1 0600e15ae1d3e035c8d4653ce24cb569e01a62c9cda208cc698c4eb3f3c87a0160f13ec3651671f230b4f0bdaaef51bfac70d8e28bac49d2cb0ed2b9a8 1 0 0 0 0 0 0 1 (08000066) (08000066) (08000066) (08000066)",
  " 727 NIST/SECG/WTLS curve over a 233 bit binary field B-233 727 233 233 1 1 01000000000000000000000000000013E974E72F8A6922031D2603CFE0D7",
  " 1 1 1 1 FAC9DFCBAC8313BB2139F1BB755FEF65BC391F8B36F8F8EB7371FD558B 01006A08A41903350678E58528BEBF8A0BEFF867A7CA36716F7E01F81052 1 1 1 1 01F7D14C8236367ED87EB63873C754BD8B7EC794D966B02E26C932B29F9C 8F7C01DF764B179486CFC7B5658C1829BAF50AF0DD42E822556F72CEEA 1 1",
  " 1 0201f7d14c8236367ed87eb63873c754bd8b7ec794d966b02e26c932b29f9c 1 0 1 1 0 0 1 1 (08000066) (0800006E)",
  " 728 SECG curve over a 239 bit binary field null 728 239 238 1 1 2000000000000000000000000000005A79FEC67CB6E91F1C1DA800E478A5",
  " 1 1 1 1 29A0B6A887A983E9730988A68727A8B2D126C44CC2CC7B2A6555193035DC 76310804F12E549BDB011C103089E73510ACB275FC312A5DC6B76553F0CA 1 1 1 1 7E79435960C8DDAEB3B78F04327B88466DB20FE42490E95484F028C6AF0D 50E9654F80CC6FAE0FC9BE5C607A510DA402177C36A21CCA1959EEF1D0FB 1 1",
  " 1 047e79435960c8ddaeb3b78f04327b88466db20fe42490e95484f028c6af0d50e9654f80cc6fae0fc9be5c607a510da402177c36a21cca1959eef1d0fb 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 729 NIST/SECG curve over a 283 bit binary field K-283 729 283 281 1 1 01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE9AE2ED07577265DFF7F94451E061E163C61",
  " 1 1 1 1 0503213F78CA44883F1A3B8162F188E553CD265F23C1567A16876913B0C2AC2458492836 01CCDA380F1C9E318D90F95D07E5426FE87E45C0E8184698E45962364E34116177DD2259 1 1 1 1 018C2E3A736C15821EF55E388315456D96D0E33A42142A1272AC4C4CBC4158D78D2FF4A2 03131B758D00F0B5A682CD161B68B4F66F7BBEC3DC06930E2B8D14D7AFC9EE2836F48398 1 1",
  " 1 06018c2e3a736c15821ef55e388315456d96d0e33a42142a1272ac4c4cbc4158d78d2ff4a203131b758d00f0b5a682cd161b68b4f66f7bbec3dc06930e2b8d14d7afc9ee2836f48398 1 0 0 0 0 0 0 1 (08000066) (08000066) (08000066) (0800006B)",
  " 730 NIST/SECG curve over a 283 bit binary field B-283 730 283 282 1 1 03FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEF90399660FC938A90165B042A7CEFADB307",
  " 1 1 1 1 05F939258DB7DD90E1934F8C70B0DFEC2EED25B8557EAC9C80E2E198F8CDBECD86B12053 03676854FE24141CB98FE6D4B20D02B4516FF702350EDDB0826779C813F0DF45BE8112F4 1 1 1 1 02370154BA926F2E6C255D3066C46044E5956EBC061E5BB9568B59BBE2A1DD26848E8123 047F96B6AB3F248FBD7A5248EB81EB962C72A7342074AD2B87008E2418F2D49B1DD7FBCF 1 1",
  " 1 0302370154ba926f2e6c255d3066c46044e5956ebc061e5bb9568b59bbe2a1dd26848e8123 1 0 1 1 0 0 1 1 (08000066) (0800006E)",
  " 731 NIST/SECG curve over a 409 bit binary field K-409 731 409 407 1 1 7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE5F83B2D4EA20400EC4557D5ED3E3E7CA5B4B5C83B8E01E5FCF",
  " 1 1 1 1 60F05F658F49C1AD3AB1890F7184210EFD0987E307C84C27ACCFB8F9F67CC2C460189EB5AAAA62EE222EB1B35540CFE9023746 01E369050B7C4E42ACBA1DACBF04299C3460782F918EA427E6325165E9EA10E3DA5F6C42E9C55215AA9CA27A5863EC48D8E0286B 1 1 1 1 013D94C9C3C6773A595494C0B5D3515B42D06C17FECA2052A5EB78D6E264D2EE7AA174C3E8D9B4B1FDF20B0934CF47AEA5F44502 EAB63E92195036932F3799881355478D676B646FB3BB801E6426E7DFD6AD39346B2CF757A02CEBCE25932E33E2ADFF3E0AD7 1 1",
  " 1 04013d94c9c3c6773a595494c0b5d3515b42d06c17feca2052a5eb78d6e264d2ee7aa174c3e8d9b4b1fdf20b0934cf47aea5f445020000eab63e92195036932f3799881355478d676b646fb3bb801e6426e7dfd6ad39346b2cf757a02cebce25932e33e2adff3e0ad7 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 732 NIST/SECG curve over a 409 bit binary field B-409 732 409 409 1 1 010000000000000000000000000000000000000000000000000001E2AAD6A612F33307BE5FA47C3C9E052F838164CD37D9A21173",
  " 1 1 1 1 015D4860D088DDB3496B0C6064756260441CDE4AF1771D4DB01FFE5B34E59703DC255A868A1180515603AEAB60794E54BB7996A7 61B1CFAB6BE5F32BBFA78324ED106A7636B9C5A7BD198D0158AA4F5488D08F38514F1FDF4B4F40D2181B3681C364BA0273C706 1 1 1 1 04654FED823C1DD4869E734045CBE81C2B2490ECF7FDD4A5282DEB135B35340B9E607BB43552C3982B03ACE3DA8E257964A66D A2900F935DF4B06371EFC32572C40C3A85AABDFF94B7050E5C5223AD6A56413C2D5CE9C95832B1B68F59BA29FF878F571DAEE9 1 1",
  " 1 070004654fed823c1dd4869e734045cbe81c2b2490ecf7fdd4a5282deb135b35340b9e607bb43552c3982b03ace3da8e257964a66d00a2900f935df4b06371efc32572c40c3a85aabdff94b7050e5c5223ad6a56413c2d5ce9c95832b1b68f59ba29ff878f571daee9 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 733 NIST/SECG curve over a 571 bit binary field K-571 733 571 570 1 1 020000000000000000000000000000000000000000000000000000000000000000000000131850E1F19A63E4B391A8DB917F4138B630D84BE5D639381E91DEB45CFE778F637C1001",
  " 1 1 1 1 026EB7A859923FBC82189631F8103FE4AC9CA2970012D5D46024804801841CA44370958493B205E647DA304DB4CEB08CBBD1BA39494776FB988B47174DCA88C7E2945283A01C8972 0349DC807F4FBF374F4AEADE3BCA95314DD58CEC9F307A54FFC61EFC006D8A2C9D4979C0AC44AEA74FBEBBB9F772AEDCB620B01A7BA7AF1B320430C8591984F601CD4C143EF1C7A3 1 1 1 1 6E8AAEAA55AD0261CD73AB384BF9D32342BBBBA2A2617F2712291F21AA517AFB18F994B97FA4E22BE78DED410A49F3CEE2A0247A55EA8325971B9A1E0C697A45BBB818100D0541 04AFE420548ADBDBA0C81CCC2D89BBE416CF6A05E0DC8370BE8EDB7469DABA2020B22BD791E77A97C44CEFFFA72D5532BFA40EE264E45A14707FCD1A28FFFE52CDF83B9F884AC722 1 1",
  " 1 02006e8aaeaa55ad0261cd73ab384bf9d32342bbbba2a2617f2712291f21aa517afb18f994b97fa4e22be78ded410a49f3cee2a0247a55ea8325971b9a1e0c697a45bbb818100d0541 1 0 1 1 0 1 0 1 (08000066) (0800006E)",
  " 734 NIST/SECG curve over a 571 bit binary field B-571 734 571 570 1 1 03FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE661CE18FF55987308059B186823851EC7DD9CA1161DE93D5174D66E8382E9BB2FE84E47",
  " 1 1 1 1 0303001D34B856296C16C0D40D3CD7750A93D1D2955FA80AA5F40FC8DB7B2ABDBDE53950F4C0D293CDD711A35B67FB1499AE60038614F1394ABFA3B4C850D927E1E7769C8EEC2D19 037BF27342DA639B6DCCFFFEB73D69D78C6C27A6009CBBCA1980F8533921E8A684423E43BAB08A576291AF8F461BB2A8B3531D2F0485C19B16E2F1516E23DD3C1A4827AF1B8AC15B 1 1 1 1 055323D3EE8D3D62CC94055288C2D30DA13F2E74908678C1927A607A0B03AC847B909E3612E916601E3A9B00D69E6DD5FD2CB6A7987F7CC485C277ECCBD2C2EE345B0CDE067075E8 04E1A011452C7A543B3FD3969720C6B88E92FB1F2A71A8B8BB25B959B8CBD2106C20FAF7C847A038EBBA6BA145C24A4CA0FCF4DBEABB3CE744153F64FFCC2F8894B73EFC11A2A662 1 1",
  " 1 04055323d3ee8d3d62cc94055288c2d30da13f2e74908678c1927a607a0b03ac847b909e3612e916601e3a9b00d69e6dd5fd2cb6a7987f7cc485c277eccbd2c2ee345b0cde067075e804e1a011452c7a543b3fd3969720c6b88e92fb1f2a71a8b8bb25b959b8cbd2106c20faf7c847a038ebba6ba145c24a4ca0fcf4dbeabb3ce744153f64ffcc2f8894b73efc11a2a662 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 684 X9.62 curve over a 163 bit binary field null 684 163 163 1 1 0400000000000000000001E60FC8821CC74DAEAFC1",
  " 1 1 1 1 07AF69989546103D79329FCC3D74880F33BBE803CB 01EC23211B5966ADEA1D3F87F7EA5848AEF0B7CA9F 1 1 1 1 03579EE0504E1C2A9DB01EDE98942270A0D51FE032 CF3C29D483F5161DEB9E0C93DA21D325257B68EF 1 1",
  " 1 0603579ee0504e1c2a9db01ede98942270a0d51fe03200cf3c29d483f5161deb9e0c93da21d325257b68ef 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 685 X9.62 curve over a 163 bit binary field null 685 163 162 1 1 03FFFFFFFFFFFFFFFFFFFDF64DE1151ADBB78F10A7",
  " 1 1 1 1 24266E4EB5106D0A964D92C4860E2671DB9B6CC5 079F684DDF6684C5CD258B3890021B2386DFD19FC5 1 1 1 1 D68F6482D7286DBC18550CDE5609F4201B9BDE79 0294BB3C94AE46446A40EE5887373F582A5DA9672B 1 1",
  " 1 0200d68f6482d7286dbc18550cde5609f4201b9bde79 1 0 1 1 0 1 1 1 (08000066)",
  " 686 X9.62 curve over a 163 bit binary field null 686 163 162 1 1 03FFFFFFFFFFFFFFFFFFFE1AEE140F110AFF961309",
  " 1 1 1 1 02F9F87B7C574D0BDECF8A22E6524775F98CDEBDCB 05B935590C155E17EA48EB3FF3718B893DF59A05D0 1 1 1 1 043A32DC65F1DCB07AEFA28299BE58E8D41EB0208E 966F3F99583CC0C12789EC5B9054D1FADD709855 1 1",
  " 1 04043a32dc65f1dcb07aefa28299be58e8d41eb0208e00966f3f99583cc0c12789ec5b9054d1fadd709855 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 687 X9.62 curve over a 176 bit binary field null 687 176 161 1 1 010092537397ECA4F6145799D62B0A19CE06FE26AD",
  " 1 1 1 1 8D16C2866798B600F9F08BB4A8E860F3298CE04A5798 6FA4539C2DADDDD6BAB5167D61B436E1D92BB16A562C 1 1 1 1 9491B4441A0532C4B9919C5BB0E252BAFFB454FF614B BEF856C2657FCF72A890C2F11F2F865875D584946E52 1 1",
  " 1 069491b4441a0532c4b9919c5bb0e252baffb454ff614bbef856c2657fcf72a890c2f11f2f865875d584946e52 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (08000066)",
  " 688 X9.62 curve over a 191 bit binary field null 688 191 191 1 1 40000000000000000000000004A20E90C39067C893BBB9A5",
  " 1 1 1 1 36B3DAF8A23206F9C4F299D7B21A9C369137F2C84AE1AA0D 765BE73433B3F95E332932E70EA245CA2418EA0EF98018FB 1 1 1 1 3CAE4B7B2A25298D832D257D4E363EE13EE5D8D3B7DB23FF 6F0697D2C6A5D0AF5274B649885AC16815D2F8893CB78CF9 1 1",
  " 1 033cae4b7b2a25298d832d257d4e363ee13ee5d8d3b7db23ff 1 0 1 1 0 0 1 1 (08000066) (0800006E)",
  " 689 X9.62 curve over a 191 bit binary field null 689 191 190 1 1 20000000000000000000000050508CB89F652824E06B8173",
  " 1 1 1 1 3809B2B7CC1B28CC5A87926AAD83FD28789E81E2C9E3BF10 17434386626D14F3DBF01760D9213A3E1CF37AEC437D668A 1 1 1 1 64AFD4662774FA68724F73B6E3EA0A19FDC618494144BEEC 5C1663C0B089050E3543E5F3244552895211D2419CBDD33E 1 1",
  " 1 0464afd4662774fa68724f73b6e3ea0a19fdc618494144beec5c1663c0b089050e3543e5f3244552895211d2419cbdd33e 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 690 X9.62 curve over a 191 bit binary field null 690 191 189 1 1 155555555555555555555555610C0B196812BFB6288A3EA3",
  " 1 1 1 1 375D4CE24FDE434489DE8746E71786015009E66E38A926DD 545A39176196575D985999366E6AD34CE0A77CD7127B06BE 1 1 1 1 62D4FF6B28BCB0477A90E2C216A8114382A06837A132E361 05B820E1DE43BAD729120A47807123F123C9EAEAF4261519 1 1",
  " 1 0762d4ff6b28bcb0477a90e2c216a8114382a06837a132e36105b820e1de43bad729120a47807123f123c9eaeaf4261519 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (08000066)",
  " 693 X9.62 curve over a 208 bit binary field null 693 208 193 1 1 0101BAF95C9723C57B6C21DA2EFF2D5ED588BDD5717E212F9D",
  " 1 1 1 1 89FDFBE4ABE193DF9559ECF07AC0CE78554E2784EB8C1ED1A57A 0F55B51A06E78E9AC38A035FF520D8B01781BEB1A6BB08617DE3 1 1 1 1 2B781A75CCCCC9E5C1AB8037ACFF250600B37A4B791DF3FED393 DC7BA31767683036DB5AB9B13727720A8306FD226FC88D434A25 1 1",
  " 1 022b781a75ccccc9e5c1ab8037acff250600b37a4b791df3fed393 1 0 1 1 0 0 0 1 (08000066) (0800006E) (0800006E)",
  " 694 X9.62 curve over a 239 bit binary field null 694 239 238 1 1 2000000000000000000000000000000F4D42FFE1492A4993F1CAD666E447",
  " 1 1 1 1 57927098FA932E7C0A96D3FD5B706EF7E5F5C156E16B7E7C86038552E91D 61D8EE5077C33FECF6F1A16B268DE469C3C7744EA9A971649FC7A9616305 1 1 1 1 5657127390837338C124863B281DD26F6556D382D1AD75E80EB440D6528A 713291AA1D324225F5DA32FB42F9CD89AE4240E605830EEA7C73DB61AA40 1 1",
  " 1 045657127390837338c124863b281dd26f6556d382d1ad75e80eb440d6528a713291aa1d324225f5da32fb42f9cd89ae4240e605830eea7c73db61aa40 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 695 X9.62 curve over a 239 bit binary field null 695 239 237 1 1 1555555555555555555555555555553C6F2885259C31E3FCDF154624522D",
  " 1 1 1 1 28F9D04E900069C8DC47A08534FE76D2B900B7D7EF31F5709F200C4CA205 5667334C45AFF3B5A03BAD9DD75E2C71A99362567D5453F7FA6E227EC833 1 1 1 1 2CABCC0126EF0C83F628A5225D64C9B35219C65E763A866E4BCFFBFE257D 13280694F0026FFDA29EC6D004A59242EB84DD50C06EB16A4FFF50269909 1 1",
  " 1 062cabcc0126ef0c83f628a5225d64c9b35219c65e763a866e4bcffbfe257d13280694f0026ffda29ec6d004a59242eb84dd50c06eb16a4fff50269909 1 0 0 0 0 0 0 1 (08000066) (08000066) (08000066) (08000066)",
  " 696 X9.62 curve over a 239 bit binary field null 696 239 236 1 1 0CCCCCCCCCCCCCCCCCCCCCCCCCCCCCAC4912D2D9DF903EF9888B8A0E4CFF",
  " 1 1 1 1 70F6E9D04D289C4E89913CE3530BFDE903977D42B146D539BF1BDE4E9C92 2E5A0EAF6E5E1305B9004DCE5C0ED7FE59A35608F33837C816D80B79F461 1 1 1 1 0778EC81CF5030679DCBA96680C999BEA4D7467DFCD71D333A19172150CE 53874BA5603A3520C2BC6E46723DAA9F1CD163F62DE97CD8FF62224D9856 1 1",
  " 1 020778ec81cf5030679dcba96680c999bea4d7467dfcd71d333a19172150ce 1 0 1 1 0 0 0 1 (08000066) (0800006E) (0800006E)",
  " 699 X9.62 curve over a 272 bit binary field null 699 272 257 1 1 0100FAF51354E0E39E4892DF6E319C72C8161603FA45AA7B998A167B8F1E629521",
  " 1 1 1 1 6108BABB2CEEBCF787058A056CBE0CFE622D7723A289E08A07AE13EF0D10D171DD8D 10C7695716851EEF6BA7F6872E6142FBD241B830FF5EFCACECCAB05E02005DDE9D23 1 1 1 1 3232DB60A3F519744544E32467AABD9C15DEC0D29E2A3C14E3AC448235F2DFA315B2 364626CEC2B932752362E505A736826821359B28DC61F815862C002CE1C7A40FB21B 1 1",
  " 1 043232db60a3f519744544e32467aabd9c15dec0d29e2a3c14e3ac448235f2dfa315b2364626cec2b932752362e505a736826821359b28dc61f815862c002ce1c7a40fb21b 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 700 X9.62 curve over a 304 bit binary field null 700 304 289 1 1 0101D556572AABAC800101D556572AABAC8001022D5C91DD173F8FB561DA6899164443051D",
  " 1 1 1 1 197B07845E9BE2D96ADB0F5F3C7F2CFFBD7A3EB8B6FEC35C7FD67F26DDF6285A644F740A2614 E19FBEB76E0DA171517ECF401B50289BF014103288527A9B416A105E80260B549FDC1B92C03B 1 1 1 1 B00539F8ED410E3298C4771161E41BE69D3CB2877B06407919E1E6D2346231B3BCEED142650F 575C7352B9786A238B697D10828F733811ABB56EFCA62533019964FA5983C7A08E4530C00406 1 1",
  " 1 06b00539f8ed410e3298c4771161e41be69d3cb2877b06407919e1e6d2346231b3bceed142650f575c7352b9786a238b697d10828f733811abb56efca62533019964fa5983c7a08e4530c00406 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (08000066)",
  " 701 X9.62 curve over a 359 bit binary field null 701 359 353 1 1 01AF286BCA1AF286BCA1AF286BCA1AF286BCA1AF286BC9FB8F6B85C556892C20A7EB964FE7719E74F490758D3B",
  " 1 1 1 1 3C258EF3047767E7EDE0F1FDAA79DAEE3841366A132E163ACED4ED2401DF9C6BDCDE98E8E707C07A2239B1B097 53D7E08529547048121E9C95F3791DD804963948F34FAE7BF44EA82365DC7868FE57E4AE2DE211305A407104BD 1 1 1 1 1DA75DEB2B53CD325EE62D7769DCEDBD6F28B4FB63159A6085451395999BB1070A418989043CD236D582E5EA79 6ED97890C4A32339383093513270EA5A26B3F61A9E1D20E8475ECA9FE0D575F4F28B57596566DBE47233275A95 1 1",
  " 1 031da75deb2b53cd325ee62d7769dcedbd6f28b4fb63159a6085451395999bb1070a418989043cd236d582e5ea79 1 0 1 1 0 0 0 1 (08000066) (0800006E) (0800006E)",
  " 702 X9.62 curve over a 368 bit binary field null 702 368 353 1 1 010090512DA9AF72B08349D98A5DD4C7B0532ECA51CE03E2D10F3B7AC579BD87E909AE40A6F131E9CFCE5BD967",
  " 1 1 1 1 1085E2755381DCCCE3C1557AFA10C2F0C0C2825646C5B34A394CBCFA8BC16B22E7E789E927BE216F02E1FB136A5F 7B3EB1BDDCBA62D5D8B2059B525797FC73822C59059C623A45FF3843CEE8F87CD1855ADAA81E2A0750B80FDA2310 1 1 1 1 25198EC9D594243C38DAE786552C98F576A2875ED8D3CA683A90182F46474994EC9737E0074A0B46C243403FAF47 CDF0BA7A8353D8BEB4C9C57EC3FC06690708E3A4A0237AE992F257635F64DE3D330364ACEDDC62D2EBFADC18C8C2 1 1",
  " 1 0425198ec9d594243c38dae786552c98f576a2875ed8d3ca683a90182f46474994ec9737e0074a0b46c243403faf47cdf0ba7a8353d8beb4c9c57ec3fc06690708e3a4a0237ae992f257635f64de3d330364aceddc62d2ebfadc18c8c2 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 703 X9.62 curve over a 431 bit binary field null 703 431 418 1 1 0340340340340340340340340340340340340340340340340340340323C313FAB50589703B5EC68D3587FEC60D161CC149C1AD4A91",
  " 1 1 1 1 120FC05D3C67A99DE161D2F4092622FECA701BE4F50F4758714E8A87BBF2A658EF8C21E7C5EFE965361F6C2999C0C247B0DBD70CE6B7 20D0AF8903A96F8D5FA2C255745D3C451B302C9346D9B7E485E7BCE41F6B591F3E8F6ADDCBB0BC4C2F947A7DE1A89B625D6A598B3760 1 1 1 1 395130959E7B473F8854A9598A37FD560DA0E0ED087FE5F37DA1148C4802D2BDD67C97A29DECE02E6F3B00F95F9B3CFC2B896E93BA88 1172C33A5DE980D4711C68D98D3C6FCD4FDE53E1733728663CB2818FAEAD02A968B4CA4543DF06EB5B84155477836E07E71263E86AEB 1 1",
  " 1 07395130959e7b473f8854a9598a37fd560da0e0ed087fe5f37da1148c4802d2bdd67c97a29dece02e6f3b00f95f9b3cfc2b896e93ba881172c33a5de980d4711c68d98d3c6fcd4fde53e1733728663cb2818faead02a968b4ca4543df06eb5b84155477836e07e71263e86aeb 1 0 0 0 0 0 0 1 (08000066) (08000066) (08000066) (08000066)",
  " 735 WTLS curve over a 113 bit binary field null 735 113 112 1 1 FFFFFFFFFFFFFFFDBF91AF6DEA73",
  " 1 1 1 1 01667979A40BA497E5D5C270780617 F44B4AF1ECC2630E08785CEBCC15 1 1 1 1 44AB71C58530B5F7F487852D6373 038EE4950AC87B244A17758D2530 1 1",
  " 1 030044ab71c58530b5f7f487852d6373 1 0 1 1 0 0 1 1 (08000066) (0800006E)",
  " 736 NIST/SECG/WTLS curve over a 163 bit binary field null 736 163 163 1 1 04000000000000000000020108A2E0CC0D99F8A5EF",
  " 1 1 1 1 02FE13C0537BBC11ACAA07D793DE4E6D5E5C94EEE8 0289070FB05D38FF58321F2E800536D538CCDAA3D9 1 1 1 1 05E9FB531D228B4A54255735DC40CA04D2F7657C5E 029F47B64659C5DCDE8B925DF6C5D7C626B4F94C5D 1 1",
  " 1 0405e9fb531d228b4a54255735dc40ca04d2f7657c5e029f47b64659c5dcde8b925df6c5d7c626b4f94c5d 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 737 SECG curve over a 113 bit binary field null 737 113 113 1 1 0100000000000000D9CCEC8A39E56F",
  " 1 1 1 1 9D73616F35F4AB1407D73562C10F A52830277958EE84D1315ED31886 1 1 1 1 010D3ED70A6B3000C0475DE34A3E19 01CDF9B901EE9879878FE081C37E2C 1 1",
  " 1 06010d3ed70a6b3000c0475de34a3e1901cdf9b901ee9879878fe081c37e2c 1 0 0 0 0 0 0 1 (08000066) (08000066) (08000066) (08000066)",
  " 738 X9.62 curve over a 163 bit binary field null 738 163 163 1 1 0400000000000000000001E60FC8821CC74DAEAFC1",
  " 1 1 1 1 07AF69989546103D79329FCC3D74880F33BBE803CB 01EC23211B5966ADEA1D3F87F7EA5848AEF0B7CA9F 1 1 1 1 360603CFF8617654F8A55D234D1A9990D0D5B87D 048DB1ECB488C9BAD378FC77D9ED94616AC83A42E1 1 1",
  " 1 0300360603cff8617654f8a55d234d1a9990d0d5b87d 1 0 1 1 0 0 1 1 (08000066) (0800006E)",
  " 739 SECG/WTLS curve over a 112 bit prime field null 739 112 112 1 1 DB7C2ABF62E35E7628DFAC6561C5",
  " 1 1 1 1 09487239995A5EE76B55F9C2F098 A89CE5AF8724C0A23E0E0FF77500 1 1 1 1 B0E10FC47C14FC35B2CF498CC15F C9F73C24918F44444D04E77FE46A 1 1",
  " 1 04b0e10fc47c14fc35b2cf498cc15fc9f73c24918f44444d04e77fe46a 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 740 SECG/WTLS curve over a 160 bit prime field null 740 160 161 1 1 0100000000000000000000351EE786A818F3A1A16B",
  " 1 1 1 1 52DCB034293A117E1F4FF11B30F7199D3144CE6D FEAFFEF2E331F296E071FA0DF9982CFEA7D43F2E 1 1 1 1 ECD8E700177E0102B35FA0650FBA42E7D16B5266 BA50702973381C9EFC5DE94071F4CBD82939073C 1 1",
  " 1 06ecd8e700177e0102b35fa0650fba42e7d16b5266ba50702973381c9efc5de94071f4cbd82939073c 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 741 WTLS curve over a 112 bit prime field null 741 112 113 1 1 0100000000000001ECEA551AD837E9",
  " 1 1 1 1 01 02 1 1 1 1 7B56E455DB696202335A5102CEF5 BBC3B09FD1A0E99039854E8E233F 1 1",
  " 1 037b56e455db696202335a5102cef5 1 0 1 1 0 1 1 1 (08000066)",
  " 742 WTLS curve over a 160 bit prime field null 742 160 161 1 1 0100000000000000000001CDC98AE0E2DE574ABF33",
  " 1 1 1 1 01 02 1 1 1 1 E5063A57E5AE8AED3EF9ED3ADC852355AAB8FC7F C271C0AC9618E6CDF1B8B8E0ADA4AFF3FF8A2E1F 1 1",
  " 1 04e5063a57e5ae8aed3ef9ed3adc852355aab8fc7fc271c0ac9618e6cdf1b8b8e0ada4aff3ff8a2e1f 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 743 NIST/SECG/WTLS curve over a 233 bit binary field null 743 233 232 1 1 8000000000000000000000000000069D5BB915BCD46EFB1AD5F173ABDF",
  " 1 1 1 1 017232BA853A7E731AF129F22FF4149563A419C26BF50A4C9D6EEFAD6126 01DB537DECE819B7F70F555A67C427A8CD9BF18AEB9B56E0C11056FAE6A3 1 1 1 1 0FCB44858CDAC776F160DA456DF864773043F15FD4C451CE3D89B8AE9E 01247083BCDD8301F4468336368451C651AFAAB038F6A2CFAE21FA4044F9 1 1",
  " 1 07000fcb44858cdac776f160da456df864773043f15fd4c451ce3d89b8ae9e01247083bcdd8301f4468336368451c651afaab038f6a2cfae21fa4044f9 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (08000066)",
  " 744 NIST/SECG/WTLS curve over a 233 bit binary field null 744 233 233 1 1 01000000000000000000000000000013E974E72F8A6922031D2603CFE0D7",
  " 1 1 1 1 FAC9DFCBAC8313BB2139F1BB755FEF65BC391F8B36F8F8EB7371FD558B 01006A08A41903350678E58528BEBF8A0BEFF867A7CA36716F7E01F81052 1 1 1 1 0194ED0CA60C85E59E7C4B69F30C6304A9F485F45032B871C4A23FFEC8C1 A52F9459C2FAB39C214061E272E1E115E1E01A98E4F09CD5A85D2698C6 1 1",
  " 1 030194ed0ca60c85e59e7c4b69f30c6304a9f485f45032b871c4a23ffec8c1 1 0 1 1 0 0 1 1 (08000066) (0800006E)",
  " 745 WTLS curve over a 224 bit prime field null 745 224 224 1 1 FFFFFFFFFFFFFFFFFFFFFFFFFFFF16A2E0B8F03E13DD29455C5C2A3D",
  " 1 1 1 1 B70E0CBD6BB4BF7F321390B94A03C1D356C21122343280D6115C1D21 BD376388B5F723FB4C22DFE6CD4375A05A07476444D5819985007E34 1 1 1 1 1F2483F82572251FCA975FEA40DB821DF8AD82A3C002EE6C57112408 89FAF0CCB750D99B553C574FAD7ECFB0438586EB3952AF5B4B153C7E 1 1",
  " 1 041f2483f82572251fca975fea40db821df8ad82a3c002ee6c5711240889faf0ccb750d99b553c574fad7ecfb0438586eb3952af5b4b153c7e 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 749 ",
  "\tIPSec/IKE/Oakley curve #3 over a 155 bit binary field.",
  "\tNot suitable for ECDSA.",
  "\tQuestionable extension field! null 749 155 154 0 1 02AAAAAAAAAAAAAAAAAAC7F3C7881BD0868FA86C",
  " 1 1 1 1 7B 01C8 1 1 1 1 1D781F76CEB1BD4E1E8DF971F38DD232A38EBF 020DE977FD9C16103476C941FA67AF4AC87B311D 1 1",
  " 1 06001d781f76ceb1bd4e1e8df971f38dd232a38ebf020de977fd9c16103476c941fa67af4ac87b311d 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 750 ",
  "\tIPSec/IKE/Oakley curve #4 over a 185 bit binary field.",
  "\tNot suitable for ECDSA.",
  "\tQuestionable extension field! null 750 185 184 0 1 FFFFFFFFFFFFFFFFFFFFFFEDF97C44DB9F2420BAFCA75E",
  " 1 1 1 1 18 0D 1 1 1 1 01DE3DBECF364392C3C8058ED0FE79E81B00AE88253AFCCC 01E72CE141E183B516657409015B092A4BF41798A384EA3F 1 1",
  " 1 0301de3dbecf364392c3c8058ed0fe79e81b00ae88253afccc 1 0 1 1 0 1 0 1 (08000066) (0800006E)",
  " 921 RFC 5639 curve over a 160 bit prime field null 921 160 160 1 1 E95E4A5F737059DC60DF5991D45029409E60FC09",
  " 1 1 1 1 BED5AF16EA3F6A4F62938C4631EB5AF7BDBCDBC3 1667CB477A1A8EC338F94741669C976316DA6321 1 1 1 1 14AC16929EC1491D3F6987E514B0DE516914C5A6 D4E3B847DDB583CD8B4C9DE6010345E10CB048DE 1 1",
  " 1 0414ac16929ec1491d3f6987e514b0de516914c5a6d4e3b847ddb583cd8b4c9de6010345e10cb048de 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 922 RFC 5639 curve over a 160 bit prime field null 922 160 160 1 1 E95E4A5F737059DC60DF5991D45029409E60FC09",
  " 1 1 1 1 B199B13B9B34EFC1397E64BAEB05ACC265FF2378 ADD6718B7C7C1961F0991B842443772152C9E0AD 1 1 1 1 819BBA3FFE58F2FD4940FDD63FA7ADF65D99605D 31DAA7E2B67ACF61D21DAD55CA5EB4E9C325F25C 1 1",
  " 1 06819bba3ffe58f2fd4940fdd63fa7adf65d99605d31daa7e2b67acf61d21dad55ca5eb4e9c325f25c 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 923 RFC 5639 curve over a 192 bit prime field null 923 192 192 1 1 C302F41D932A36CDA7A3462F9E9E916B5BE8F1029AC4ACC1",
  " 1 1 1 1 C0A0647EAAB6A48753B033C56CB0F0900A2F5C4853375FD6 14B690866ABD5BB88B5F4828C1490002E6773FA2FA299B8F 1 1 1 1 312F8594F2085854495A26847D8B710A7CBE6F160F64BED6 09199B5BB967EA72A4503FA12BAD050CC1465D3FC2999BC8 1 1",
  " 1 02312f8594f2085854495a26847d8b710a7cbe6f160f64bed6 1 0 1 1 0 1 0 1 (08000066) (0800006E)",
  " 924 RFC 5639 curve over a 192 bit prime field null 924 192 192 1 1 C302F41D932A36CDA7A3462F9E9E916B5BE8F1029AC4ACC1",
  " 1 1 1 1 3AE9E58C82F63C30282E1FE7BBF43FA72C446AF6F4618129 097E2C5667C2223A902AB5CA449D0084B7E5B3DE7CCC01C9 1 1 1 1 34B601BC6E1B23EF14DB2F043574683CDB16531B372A8592 AF2F8A2C91A4395B9543131A7584A52819E800CD2DC2DEEB 1 1",
  " 1 0434b601bc6e1b23ef14db2f043574683cdb16531b372a8592af2f8a2c91a4395b9543131a7584a52819e800cd2dc2deeb 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 925 RFC 5639 curve over a 224 bit prime field null 925 224 224 1 1 D7C134AA264366862A18302575D0FB98D116BC4B6DDEBCA3A5A7939F",
  " 1 1 1 1 0D9029AD2C7E5CF4340823B2A87DC68C9E4CE3174C1E6EFDEE12C07D 58AA56F772C0726F24C6B89E4ECDAC24354B9E99CAA3F6D3761402CD 1 1 1 1 236FEC078437D684B22F92F3D0C527D2FA0825CED15CA2643A9E7BC4 813E14F284475F0BF751DE63CEA29A702D2B811E51BF2DEADD8B64B9 1 1",
  " 1 07236fec078437d684b22f92f3d0c527d2fa0825ced15ca2643a9e7bc4813e14f284475f0bf751de63cea29a702d2b811e51bf2deadd8b64b9 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 926 RFC 5639 curve over a 224 bit prime field null 926 224 224 1 1 D7C134AA264366862A18302575D0FB98D116BC4B6DDEBCA3A5A7939F",
  " 1 1 1 1 6AB1E344CE25FF3896424E7FFE14762ECB49F8928AC0C76029B4D580 0374E9F5143E568CD23F3F4D7C0D4B1E41C8CC0D1C6ABD5F1A46DB4C 1 1 1 1 1119C2CB454F16D1E20748934F1E8C6107CA435212A0745DBB83A911 4AF77F848898D58B2F47AC9C2F053711FC6234902586975430BED811 1 1",
  " 1 031119c2cb454f16d1e20748934f1e8c6107ca435212a0745dbb83a911 1 0 1 1 0 0 0 1 (08000066) (0800006E) (0800006E)",
  " 927 RFC 5639 curve over a 256 bit prime field null 927 256 256 1 1 A9FB57DBA1EEA9BC3E660A909D838D718C397AA3B561A6F7901E0E82974856A7",
  " 1 1 1 1 8BD2AEB9CB7E57CB2C4B482FFC81B7AFB9DE27E1E3BD23C23A4453BD9ACE3262 547EF835C3DAC4FD97F8461A14611DC9C27745132DED8E545C1D54C72F046997 1 1 1 1 545A6FAF6B031B267409483A38D1942C91DB2B4EB917D2BDDA994B4CB3985461 76F4942D7CA7B4143CBEDFC72C7A65194596BDA3D83213BBCFB32792456303FC 1 1",
  " 1 04545a6faf6b031b267409483a38d1942c91db2b4eb917d2bdda994b4cb398546176f4942d7ca7b4143cbedfc72c7a65194596bda3d83213bbcfb32792456303fc 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 928 RFC 5639 curve over a 256 bit prime field null 928 256 256 1 1 A9FB57DBA1EEA9BC3E660A909D838D718C397AA3B561A6F7901E0E82974856A7",
  " 1 1 1 1 A3E8EB3CC1CFE7B7732213B23A656149AFA142C47AAFBC2B79A191562E1305F4 2D996C823439C56D7F7B22E14644417E69BCB6DE39D027001DABE8F35B25C9BE 1 1 1 1 6BF1219838C00C721306D29AFB1044245332FC80EDFD3B1D614C4D5DDD73214E 9883D5A3AAFEBCA5D02F25D93BD0570A7A1963BAB3869580EA224D5E10F11DAC 1 1",
  " 1 066bf1219838c00c721306d29afb1044245332fc80edfd3b1d614c4d5ddd73214e9883d5a3aafebca5d02f25d93bd0570a7a1963bab3869580ea224d5e10f11dac 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 929 RFC 5639 curve over a 320 bit prime field null 929 320 320 1 1 D35E472036BC4FB7E13C785ED201E065F98FCFA5B68F12A32D482EC7EE8658E98691555B44C59311",
  " 1 1 1 1 43BD7E9AFB53D8B85289BCC48EE5BFE6F20137D10A087EB6E7871E2A10A599C710AF8D0D39E20611 14FDD05545EC1CC8AB4093247F77275E0743FFED117182EAA9C77877AAAC6AC7D35245D1692E8EE1 1 1 1 1 08127C30D2F172062795BF4B12DEF7EBBCC8639E9F412F3639DB2B2AC6C99CA0A5F463124D18DE55 6C8D992E4DBB8C77D831701D1DE3EFCCF2CB43F9A0AEAE98CA5FE1C90A5A7D7165D08B3551A7B3C2 1 1",
  " 1 0208127c30d2f172062795bf4b12def7ebbcc8639e9f412f3639db2b2ac6c99ca0a5f463124d18de55 1 0 1 1 0 1 0 1 (08000066) (0800006E)",
  " 930 RFC 5639 curve over a 320 bit prime field null 930 320 320 1 1 D35E472036BC4FB7E13C785ED201E065F98FCFA5B68F12A32D482EC7EE8658E98691555B44C59311",
  " 1 1 1 1 925BE9FB01AFC6FB4D3E7D4990010F813408AB106C4F09CB7EE07868CC136FFF3357F624A21BED52 63BA3A7A27483EBF6671DBEF7ABB30EBEE084E58A0B077AD42A5A0989D1EE71B1B9BC0455FB0D2C3 1 1 1 1 41579338184FEDA94B5489901BD5226DB4714B710CB5867527730828A29F6B24F9D43CF839B34BCE 458A81F47EB496014D1A33535AD8180FA09AE9867B3FA0E84BEDE410F918E147871FB71F8BD10A34 1 1",
  " 1 0441579338184feda94b5489901bd5226db4714b710cb5867527730828a29f6b24f9d43cf839b34bce458a81f47eb496014d1a33535ad8180fa09ae9867b3fa0e84bede410f918e147871fb71f8bd10a34 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 931 RFC 5639 curve over a 384 bit prime field null 931 384 384 1 1 8CB91E82A3386D280F5D6F7E50E641DF152F7109ED5456B31F166E6CAC0425A7CF3AB6AF6B7FC3103B883202E9046565",
  " 1 1 1 1 1D1C64F068CF45FFA2A63A81B7C13F6B8847A3E77EF14FE3DB7FCAFE0CBD10E8E826E03436D646AAEF87B2E247D4AF1E 8ABE1D7520F9C2A45CB1EB8E95CFD55262B70B29FEEC5864E19C054FF99129280E4646217791811142820341263C5315 1 1 1 1 0D3EC4DFCE2647725100DABEA7B5F59F465848A4B4FBB6080AC96DDF237F84F4FBC1247651C2770D2CEBAB9FD2412DFB 20168AC65E9BB101EBAA167FA90635F939F00D1D90ED0C6D97495C4579BB950CE059C219DFBBC32B3F9B162E47634690 1 1",
  " 1 060d3ec4dfce2647725100dabea7b5f59f465848a4b4fbb6080ac96ddf237f84f4fbc1247651c2770d2cebab9fd2412dfb20168ac65e9bb101ebaa167fa90635f939f00d1d90ed0c6d97495c4579bb950ce059c219dfbbc32b3f9b162e47634690 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 932 RFC 5639 curve over a 384 bit prime field null 932 384 384 1 1 8CB91E82A3386D280F5D6F7E50E641DF152F7109ED5456B31F166E6CAC0425A7CF3AB6AF6B7FC3103B883202E9046565",
  " 1 1 1 1 18DE98B02DB9A306F2AFCD7235F72A819B80AB12EBD653172476FECD462AABFFC4FF191B946A5F54D8D0AA2F418808CC 25AB056962D30651A114AFD2755AD336747F93475B7A1FCA3B88F2B6A208CCFE469408584DC2B2912675BF5B9E582928 1 1 1 1 25766F5B5D7F5AC9A6BA59CFFD2633C564BBEF62F77B587A57CCB9196EFB8A559428687F73FD8B368B06DDBE7E7B36C8 391B731B5766BC3BC5262EDEE960FB0BBFA0668FFFA40E951D0929B7BB86660F0FF776AD6AB05BB81B0700F8069B310B 1 1",
  " 1 0325766f5b5d7f5ac9a6ba59cffd2633c564bbef62f77b587a57ccb9196efb8a559428687f73fd8b368b06ddbe7e7b36c8 1 0 1 1 0 1 1 1 (08000066)",
  " 933 RFC 5639 curve over a 512 bit prime field null 933 512 512 1 1 AADD9DB8DBE9C48B3FD4E6AE33C9FC07CB308DB3B3C9D20ED6639CCA70330870553E5C414CA92619418661197FAC10471DB1D381085DDADDB58796829CA90069",
  " 1 1 1 1 81AEE4BDD82ED9645A21322E9C4C6A9385ED9F70B5D916C1B43B62EEF4D0098EFF3B1F78E2D0D48D50D1687B93B97D5F7C6D5047406A5E688B352209BCB9F822 7DDE385D566332ECC0EABFA9CF7822FDF209F70024A57B1AA000C55B881F8111B2DCDE494A5F485E5BCA4BD88A2763AED1CA2B2FA8F0540678CD1E0F3AD80892 1 1 1 1 74A4BBC7D1A22EA7783B62C3EF7F473C3BCB810DFD2826B540CE49B6A78FC1958EE59581616F83F9C1DF5CCD7685CF85B55B556C926F2A3DBECEDB316E1D30FA 73D3C07BA1BF290817495D11B106AE2BB7A2E873CE087973E68C55AF183E3430007DBC9E60FD30AFE9A929AEAD052089DBB183A1FFF72BDA1B031A2415C8761E 1 1",
  " 1 0474a4bbc7d1a22ea7783b62c3ef7f473c3bcb810dfd2826b540ce49b6a78fc1958ee59581616f83f9c1df5ccd7685cf85b55b556c926f2a3dbecedb316e1d30fa73d3c07ba1bf290817495d11b106ae2bb7a2e873ce087973e68c55af183e3430007dbc9e60fd30afe9a929aead052089dbb183a1fff72bda1b031a2415c8761e 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 934 RFC 5639 curve over a 512 bit prime field null 934 512 512 1 1 AADD9DB8DBE9C48B3FD4E6AE33C9FC07CB308DB3B3C9D20ED6639CCA70330870553E5C414CA92619418661197FAC10471DB1D381085DDADDB58796829CA90069",
  " 1 1 1 1 640ECE5C12788717B9C1BA06CBC2A6FEBA85842458C56DDE9DB1758D39C0313D82BA51735CDB3EA499AA77A7D6943A64F7A3F25FE26F06B51BAA2696FA9035DA 5B534BD595F5AF0FA2C892376C84ACE1BB4E3019B71634C01131159CAE03CEE9D9932184BEEF216BD71DF2DADF86A627306ECFF96DBB8BACE198B61E00F8B332 1 1 1 1 7307F0D59E4CBFB0581C40C3FA401466DDCF5183798B8E26D92770621416283F612326BB2C137894F77B37F90C0EBA359058B250FFAD9F738C26BC80C5DA620C 9A519BC15BB9DACC987A9B79D53E10B1C522357DAA348E8964B168BF61A49D306949138E1BF541990031DAA4B8799433EDBCCC27DD310C9DC8387EC2DD9CD046 1 1",
  " 1 067307f0d59e4cbfb0581c40c3fa401466ddcf5183798b8e26d92770621416283f612326bb2c137894f77b37f90c0eba359058b250ffad9f738c26bc80c5da620c9a519bc15bb9dacc987a9b79d53e10b1c522357daa348e8964b168bf61a49d306949138e1bf541990031daa4b8799433edbccc27dd310c9dc8387ec2dd9cd046 1 0 0 0 0 0 0 1 (08000066) (08000066) (0800006B) (0800006B)",
  " 1172 SM2 curve over a 256 bit prime field null 1172 256 256 1 1 FFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFF7203DF6B21C6052B53BBF40939D54123",
  " 1 1 1 1 32C4AE2C1F1981195F9904466A39C9948FE30BBFF2660BE1715A4589334C74C7 BC3736A2F4F6779C59BDCEE36B692153D0A9877CC62A474002DF32E52139F0A0 1 1 1 1 A27233F3A59595080B4A2444A46A74C5FE8D59CB43619E4F173472A58CCA247E 379E72F63722C924768F7689B210F45FC3A8433140D1EBCA85227940922C02E9 1 1",
  " 1 03a27233f3a59595080b4a2444a46a74c5fe8d59cb43619e4f173472a58cca247e 1 0 1 1 0 1 0 1 (08000066) (0800006E)",
  " 415 0 716 721 734 0 0 1 null 1 null 0 P-256 1 null 1 null (08000081 name=UNDEF) (08000081 name=rsadsi)",
  " 1 1 1 0 (08000081 name=<NULL>)",
  " 1 1 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 B01CBD1C01E58065711814B583F061E9D431CCA994CEA1313449BF97C840AE0A (08000081 name=<NULL>) (0800006A)",
  " 1 1 1 1 51590B7A515140D2D784C85608668FDFEF8C82FD1F5BE52421554A0DC3D033ED E0C17DA8904A727D8AE1BF36BF8A79260D012F00D4D80888D1D0BB44FDA16DA4",
  " 1 1 1 1 2AFA386B3F2BDCDB83F4D83F8FA3874D7B74DCB454BD644FDD6BF3D1F2DA8DB6 72184BE1CAA8563462B536F10852D665AE8A64FDF1EB8D4C946AD589796F729C",
  " 1 1 1 1 1 5ECBE4D1A6330A44C8F7EF951D4BF165E6C6B721EFADA985FB41661BC6E7FD6C 78CB9BF2B6670082C8B4F931E59B5D1327D54FCAC7B047C265864ED85D82AFCD",
  " 1 1 1 0 (0800006A)",
  " 1 1 1 1 1 487C5BDFD03D458AF64C9AE907D3D98805E3DCCD44459C8FBDBDCEB3B57BE884 06F6FDC166975DD2B35C0373C7C4901DBB6F970C65841C7AC3CDC44C719DB702",
  " 1 1 1 1 1 F0454DC6971ABAE7ADFB378999888265AE03AF92DE3A0EF163668C63E59B9D5F B5B93EE3592E2D1F4E6594E51F9643E62A3B21CE75B5FA3F47E59CDE0D034F36 1 0 1 0 1 0 1 1 1 E2534A3532D08FBBA02DDE659EE62BD0031FE2DB785596EF509302446B030852 E0F1575A4C633CC719DFEE5FDA862D764EFC96C3F30EE0055C42C23F184ED8C6 0 (0800006A)",
  " 1 1 1 0 (0800006A)",
  " 1 1 1 1 B70E0CBD6BB4BF7F321390B94A03C1D356C21122343280D6115C1D21 42C89C774A08DC04B3DD201932BC8A5EA5F8B89BBB2A7E667AFF81CD",
  " 1 1 1 1 31C49AE75BCE7807CDFF22055D94EE9021FEDBB5AB51C57526F011AA 27E8BFF1745635EC5BA0C9F1C2EDE15414C6507D29FFE37E790A079B",
  " 1 1 1 1 E7F240285C2D03A7EE519EFB8DA70F8FF7292C0DF5E20B89668CDDDA D8DDF2DBA3C1E4076BF19DC7F0DCA56BA5BA9A1EA7FCBA26CF993DEC",
  " 1 1 1 1 1 DF1B1D66A551D0D31EFF822558B9D2CC75C2180279FE0D08FD896D04 5C080FC3522F41BBB3F55A97CFECF21F882CE8CBB1E50CA6E67E56DC",
  " 1 1 1 0 (0800006A)",
  " 1 1 1 1 1 98121513AB68DB990A3D42737C2BFDA25A43EE24A9A2B7084C7B3EED 654E8F46CD5024132D2E1DDA0B39B773B2E73296D1907522FFE83C3E",
  " 1 1 1 1 1 BAA4D8635511A7D288AEBEEDD12CE529FF102C91F97F867E21916BF9 979A5F4759F80F4FB4EC2E34F5566D595680A11735E7B61046127989 1 0 1 0 1 0 1 1 1 AE99FEEBB5D26945B54892092A8AEE02912930FA41CD114E40447301 0482580A0EC5BC47E88BC8C378632CD196CB3FA058A7114EB03054C9 0 (0800006A)",
  " 1 1 1 0 (0800006A)",
  " 1 1 1 1 79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798 B7C52588D95C3B9AA25B0403F1EEF75702E84BB7597AABE663B82F6F04EF2777",
  " 1 1 1 1 2F8BDE4D1A07209355B4A7250A5C5128E88B84BDDC619AB7CBA8D569B240EFE4 D8AC222636E5E3D6D4DBA9DDA6C9C426F788271BAB0D6840DCA87D3AA6AC62D6",
  " 1 1 1 1 3B78CE563F89A0ED9414F5AA28AD0D96D6795F9C63 3F3979BF72AE8202983DC989AEC7F2FF2ED91BDD69CE02FC0700CA100E59DDF3",
  " 1 1 1 1 1 F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9 C77084F09CD217EBF01CC819D5C80CA99AFF5666CB3DDCE4934602897B4715BD",
  " 1 1 1 0 (0800006A)",
  " 1 1 1 1 1 89B6BD7A7C385383FF466DB721729E2F4AB4C650BB72E2DEDFAFD6FF61277A55 D41D649F1E83A1CCCF4CB4FD7A0AB817100F56604E2AB5E065807F8DF09001E7",
  " 1 1 1 1 1 D7924D4F7D43EA965A465AE3095FF41131E5946F3C85F79E44ADBCF8E27E080E 581E2872A86C72A683842EC228CC6DEFEA40AF2BD896D3A5C504DC9FF6A26B58 1 0 1 0 1 0 1 1 1 E493DBF1C10D80F3581E4904930B1404CC6C13900EE0758474FA94ABE8C4CD13 51ED993EA0D455B75642E2098EA51448D967AE33BFBDFE40CFE97BDC47739922 0 (0800006A)",
  " 1 1 1 0 (0800006A)",
  " 1 1 1 1 02FE13C0537BBC11ACAA07D793DE4E6D5E5C94EEE8 7714CFE32684EEF49818F913DB78B866904E4D31",
  " 1 1 1 1 03799F22E9423EDFF60294E8288884A04E107B6B6C 0682C9197F934512CE56E7D77CA4CC4B30D471EAD8",
  " 1 1 1 1 23E21D6019E1211F6BD47EC180256E97 01055096AB0CCE03FDB8BA9BF2D02E94A1205EEE5E",
  " 1 1 1 1 1 02ACFCFCC9A2AF8E3F2828024F820033DB20F69520 07DE60BB30B7155244643FDD5B678072D2DF1A4AC4",
  " 1 1 1 0 (0800006A)",
  " 1 1 1 1 1 07D44415C83979F6A989D8F7B21BB5351F60C9D8D9 230E1E9E0A659D94B13C70D2F66ABCE487A99C46",
  " 1 1 1 1 1 0661A293E9DF7FA7172DD2A57A7640142A14BAABB6 02309B696493E3F7A42BA36FA4D99CB69B31071153 1 0 1 0 1 0 1 1 1 BA8C7E6E2523EF94CBC1E56FACFEDE24F3F91578 0510F96CBC41CF3BDFA0157E9E8FEE2C605791DB0D 0 (0800006A)",
  " 1 1 1 0 (0800006A)",
  " 1 1 1 1 4BA30AB5E892B4E1649DD0928643 2DAEE3C9DAB5271EA1835017B1F4",
  " 1 1 1 1 9F4DB94FA5B416254A02E0745D8F D7A77A5BB384D65036FFB97D75FC",
  " 1 1 1 1 7BEDA5A3FA2430485F6AF7358119 C1B7D092091A505199B9B546C7D8",
  " 1 1 1 1 1 02460E4660D50E2991A2EB14B651 603C1274C48BB45B19F88FD18D0F",
  " 1 1 1 0 (0800006A)",
  " 1 1 1 1 1 147AB9358B8367447785CB245569 A89B75B78C0350165B6DB2B7939E",
  " 1 1 1 1 1 AF207766609443E916B5A2C63161 77E2E8CD01AA03DBC4BD38E60443 1 0 1 0 1 0 1 1 1 22368196A1F7377899F9438546D0 62DD9609660892D600A8B469905B 0 (0800006A)",
  " 1 1 1 1 -1 0 0 1 0 0 0 (080C0102) (08000065) (08000065) (08000065) (08000065) (08000065) (08000065) (0800006A)",
  " 0 1 0 0 0 1 0 65 076b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5 0 (08000064) (080C0102) (08000068) (08000064) (08000065)",
  " 1 1 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000065)",
  " 1 0 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000064) (08000065)",
  " 1 0 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000066) (08000065)",
  " 1 0 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000066) (08000065)",
  " 1 0 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000066) (08000065)",
  " 1 0 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000066) (08000065)",
  " 1 0 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000066) (08000065)",
  " 1 0 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000066) (08000065)",
  " 1 0 0 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F4 0 (0800006B) (08000065)",
  " 1 0 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000066) (08000065)",
  " 1 0 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000066) (08000065)",
  " 1 1 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000065)",
  " 1 1 1 0 0 (0800006A) (08000065)",
  " 1 0 1 1 6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 0 (08000066) (08000065)",
  " 1 1 0 66485C780E2F83D72433BD5D84A06BB6541C2AF31DAE871728BF856A174F93F4 1 1 0 99B7A386F1D07C29DBCC42A27B5F9449ABE3D50DE25178E8D7407A95E8B06C0B 0 1 0 0 0 1 0 0 (0800006B) (08000066)",
  " 0 0 0 0 0 1 0 0 0 1 0 0 (0800006E) (0800006A) (0800006E) (0800006A) (0800006B) (08000066)",
  " 1 1 0 01 1 1 0 01 0 1 0 0 0 1 0 0 (0800006B) (08000066)",
  " 1 1 0 0 1 1 1 1"]

/-- spec 021 FR25: what the same calls print here is what they print in the release. -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.CurvesTest
