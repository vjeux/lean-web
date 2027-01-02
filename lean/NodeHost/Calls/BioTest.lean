import NodeHost.Printed

/-! `crates/node-source/tests/openssl/bio.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.BioTest

open Node.Cpp

section
variable [Surroundings]

/-- The place of `buf_mem_st::data`. -/
@[simp] abbrev at_buf_mem_st_data : Nat := 8

/-- The place of `buf_mem_st::length`. -/
@[simp] abbrev at_buf_mem_st_length : Nat := 0

/-- How many bytes a `buf_mem_st` has. -/
@[simp] abbrev size_of_buf_mem_st : Nat := 32

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- What is called here and stands elsewhere, of `c`. -/
structure OutsideC where
  /-- `stdout` -/
  place_of_stdout : M Ptr
  /-- `printf` -/
  printf : Ptr → Ptr → M Int32
  /-- `strstr` -/
  strstr : Ptr → Ptr → M Ptr

/-- What is called here and stands elsewhere, of `given`. -/
structure OutsideGiven where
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
  /-- `BIO_ctrl` -/
  BIO_ctrl : Ptr → Int32 → Int64 → Ptr → M Int64
  /-- `BIO_f_brotli` -/
  BIO_f_brotli : M Ptr
  /-- `BIO_f_zlib` -/
  BIO_f_zlib : M Ptr
  /-- `BIO_f_zstd` -/
  BIO_f_zstd : M Ptr
  /-- `BIO_free_all` -/
  BIO_free_all : Ptr → M Unit
  /-- `BIO_get_data` -/
  BIO_get_data : Ptr → M Ptr
  /-- `BIO_get_init` -/
  BIO_get_init : Ptr → M Int32
  /-- `BIO_get_shutdown` -/
  BIO_get_shutdown : Ptr → M Int32
  /-- `BIO_meth_new` -/
  BIO_meth_new : Int32 → Ptr → M Ptr
  /-- `BIO_meth_set_create` -/
  BIO_meth_set_create : Ptr → Ptr → M Int32
  /-- `BIO_meth_set_ctrl` -/
  BIO_meth_set_ctrl : Ptr → Ptr → M Int32
  /-- `BIO_meth_set_destroy` -/
  BIO_meth_set_destroy : Ptr → Ptr → M Int32
  /-- `BIO_meth_set_gets` -/
  BIO_meth_set_gets : Ptr → Ptr → M Int32
  /-- `BIO_meth_set_puts` -/
  BIO_meth_set_puts : Ptr → Ptr → M Int32
  /-- `BIO_meth_set_read` -/
  BIO_meth_set_read : Ptr → Ptr → M Int32
  /-- `BIO_meth_set_write` -/
  BIO_meth_set_write : Ptr → Ptr → M Int32
  /-- `BIO_new` -/
  BIO_new : Ptr → M Ptr
  /-- `BIO_new_file` -/
  BIO_new_file : Ptr → Ptr → M Ptr
  /-- `BIO_new_fp` -/
  BIO_new_fp : Ptr → Int32 → M Ptr
  /-- `BIO_new_mem_buf` -/
  BIO_new_mem_buf : Ptr → Int32 → M Ptr
  /-- `BIO_printf` -/
  BIO_printf : Ptr → Ptr → Ptr → M Int32
  /-- `BIO_s_mem` -/
  BIO_s_mem : M Ptr
  /-- `BIO_set_data` -/
  BIO_set_data : Ptr → Ptr → M Unit
  /-- `BIO_set_init` -/
  BIO_set_init : Ptr → Int32 → M Unit
  /-- `BIO_set_shutdown` -/
  BIO_set_shutdown : Ptr → Int32 → M Unit
  /-- `BIO_write` -/
  BIO_write : Ptr → Ptr → Int32 → M Int32
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit

/-- What is called here and stands elsewhere, by whose it is. -/
structure Outside where
  c : OutsideC
  given : OutsideGiven
  openssl : OutsideOpenssl

/-- The calls that a pointer or an object decides. -/
structure Through where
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
  Node.Cpp.text 1 "print",
  Node.Cpp.text 1 "%5d|%-4s|%x",
  Node.Cpp.text 1 "ab",
  Node.Cpp.text 1 "%s",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 " to a %s\n",
  Node.Cpp.text 1 "file",
  Node.Cpp.text 1 "none",
  Node.Cpp.text 1 "/nowhere/at/all",
  Node.Cpp.text 1 "r",
  Node.Cpp.text 1 "filters",
  Node.Cpp.text 1 "own",
  Node.Cpp.text 1 "ours",
  Node.Cpp.text 1 "a",
  Node.Cpp.text 1 "abc",
  Node.Cpp.text 1 "ctrl",
  Node.Cpp.text 1 "gets",
  Node.Cpp.text 1 "read",
  Node.Cpp.text 1 "write",
  Node.Cpp.text 1 "destroy",
  Node.Cpp.text 1 "create",
  Node.Cpp.text 1 "memory",
  Node.Cpp.text 1 "defg",
  Node.Cpp.text 1 "x",
  Node.Cpp.text 1 "hi",
  Node.Cpp.text 1 "only to read",
  Node.Cpp.text 1 "text",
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

/-- `std::initializer_list::begin`, initializer_list:83 -/
def std.initializer_list_int.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 8) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 27 0) t1

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 35 0) t1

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
    let t6 : Int32 ← outside.c.printf (Ptr.to 32 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 31 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 34 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 33 0) t2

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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 28 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 29 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 4 0) else (Ptr.to 31 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 30 0) t15
  return (1 : Int32) -- :27

/-- `(anonymous namespace)::State`, openssl/bio.cc:11 -/
def unnamed.State (outside : Outside) (bio : Ptr) : M Unit := do
  let mut bio' : Ptr := bio
  let t1 : Int64 ← outside.openssl.BIO_ctrl bio' (2 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :12
  unnamed.N outside (cast Int64 (cast Int32 t1))
  let t2 : Int64 ← outside.openssl.BIO_ctrl bio' (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :13
  unnamed.N outside (cast Int64 (cast Int32 t2))
  let t3 : Int64 ← outside.openssl.BIO_ctrl bio' (13 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :14
  unnamed.N outside (cast Int64 (cast Int32 t3))
  let t4 : Int64 ← outside.openssl.BIO_ctrl bio' (8 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :15
  unnamed.N outside (cast Int64 (cast Int32 t4))
  let t5 : Int64 ← outside.openssl.BIO_ctrl bio' (11 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :16
  unnamed.N outside (cast Int64 (cast Int32 t5))
  let data : Ptr ← alloc 8 -- :17
  store data Ptr.null
  let t6 : Int64 ← outside.openssl.BIO_ctrl bio' (3 : Int32) (cast Int64 (0 : Int32)) data -- :18
  let mut n : Int64 := t6
  unnamed.N outside n -- :19
  if (decide (n > (cast Int64 (0 : Int32)))) then -- :20
    let t7 : Ptr ← load Ptr data
    unnamed.Bytes outside t7 (cast UInt64 n)
  let memory : Ptr ← alloc 8 -- :21
  store memory Ptr.null
  let t8 : Int64 ← outside.openssl.BIO_ctrl bio' (115 : Int32) (cast Int64 (0 : Int32)) memory -- :22
  unnamed.N outside t8
  let t9 : Ptr ← load Ptr memory -- :23
  let t10 : UInt64 ← load UInt64 (t9 +ₚ at_buf_mem_st_length)
  unnamed.N outside (cast Int64 t10)
  let t11 : Ptr ← load Ptr memory -- :24
  let t12 : Ptr ← load Ptr (t11 +ₚ at_buf_mem_st_data)
  let t13 : Ptr ← load Ptr data
  unnamed.N outside (cast Int64 (t12 == t13))

/-- `(anonymous namespace)::Memory`, openssl/bio.cc:27 :53 -/
def unnamed.Memory.loop_53 (outside : Outside) (bio₀ : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M (Ptr × Ptr) := do
  let mut bio : Ptr := bio₀
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :53
    if !(begin1 != end1) then
      break
    let t24 : Int32 ← load Int32 begin1
    let mut size : Int32 := t24
    let t25 : Ptr ← outside.openssl.BIO_new_mem_buf (Ptr.to 26 0) size -- :54
    let t26 : Ptr := t25
    bio := t26
    let t27 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 14 0) (3 : Int32) -- :55
    unnamed.N outside (cast Int64 t27)
    unnamed.State outside bio -- :56
    let t28 : Int64 ← outside.openssl.BIO_ctrl bio (1 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :57
    unnamed.N outside (cast Int64 (cast Int32 t28))
    unnamed.State outside bio -- :58
    outside.openssl.BIO_free_all bio -- :59
    unnamed.End outside -- :60
    let t29 : Ptr := begin1
    let t30 : Ptr ← forward t29 1 4
    let t31 : Ptr := t30
    begin1 := t31
  return (bio, begin1)

/-- `(anonymous namespace)::Memory`, openssl/bio.cc:27 -/
def unnamed.Memory (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 21 0) -- :28
  let t1 : Ptr ← outside.openssl.BIO_s_mem -- :29
  let t2 : Ptr ← outside.openssl.BIO_new t1
  let mut bio : Ptr := t2
  unnamed.State outside bio -- :30
  let t3 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 14 0) (3 : Int32) -- :31
  unnamed.N outside (cast Int64 t3)
  let t4 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 22 0) (4 : Int32) -- :32
  unnamed.N outside (cast Int64 t4)
  unnamed.State outside bio -- :33
  let t5 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 23 0) (0 : Int32) -- :34
  unnamed.N outside (cast Int64 t5)
  let t6 : Int32 ← negate (1 : Int32) -- :35
  let t7 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 23 0) t6
  unnamed.N outside (cast Int64 t7)
  let t8 : Int32 ← outside.openssl.BIO_write Ptr.null (Ptr.to 23 0) (1 : Int32) -- :36
  unnamed.N outside (cast Int64 t8)
  let t9 : Int64 ← outside.openssl.BIO_ctrl Ptr.null (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :37
  unnamed.N outside t9
  let t10 : Int64 ← outside.openssl.BIO_ctrl bio (12345 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :38
  unnamed.N outside t10
  let t11 : Int64 ← outside.openssl.BIO_ctrl bio (1 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :39
  unnamed.N outside (cast Int64 (cast Int32 t11))
  unnamed.State outside bio -- :40
  let t12 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 24 0) (2 : Int32) -- :41
  unnamed.N outside (cast Int64 t12)
  unnamed.State outside bio -- :42
  let t13 : Int64 ← outside.openssl.BIO_ctrl bio (9 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :43
  unnamed.N outside (cast Int64 (cast Int32 t13))
  let t14 : Int64 ← outside.openssl.BIO_ctrl bio (8 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :44
  unnamed.N outside (cast Int64 (cast Int32 t14))
  let t15 : Int64 ← outside.openssl.BIO_ctrl bio (9 : Int32) (cast Int64 (1 : Int32)) Ptr.null -- :45
  unnamed.N outside (cast Int64 (cast Int32 t15))
  let t16 : Int64 ← outside.openssl.BIO_ctrl bio (130 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :46
  unnamed.N outside t16
  let t17 : Int32 ← outside.openssl.BIO_get_init bio -- :47
  unnamed.N outside (cast Int64 t17)
  let t18 : Int32 ← outside.openssl.BIO_get_shutdown bio -- :48
  unnamed.N outside (cast Int64 t18)
  outside.openssl.BIO_free_all bio -- :49
  outside.openssl.BIO_free_all Ptr.null -- :50
  unnamed.End outside -- :51
  unnamed.S outside (Ptr.to 25 0) -- :52
  let t19 : Ptr ← alloc size_of_std_initializer_list_int -- :53
  let t20 : Ptr ← alloc 12
  let t21 : Int32 ← negate (1 : Int32)
  store t20 t21
  store (t20 +ₚ 4) (0 : Int32)
  store (t20 +ₚ 8) (3 : Int32)
  store t19 t20
  store (t19 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t19
  let t22 : Ptr ← std.initializer_list_int.begin range1
  let mut begin1 : Ptr := t22
  let t23 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t23
  let loop_53 : (Ptr × Ptr) ← unnamed.Memory.loop_53 outside bio begin1 end1 -- :53
  bio := loop_53.1
  begin1 := loop_53.2
  let t32 : Ptr ← outside.openssl.BIO_new_mem_buf Ptr.null (3 : Int32) -- :62
  unnamed.N outside (cast Int64 (t32 == Ptr.null))
  unnamed.End outside -- :63

/-- `(anonymous namespace)::Own`, openssl/bio.cc:110 -/
def unnamed.Own (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 11 0) -- :111
  let t1 : Ptr ← outside.openssl.BIO_meth_new ((1 : Int32) ||| (1024 : Int32)) (Ptr.to 12 0) -- :112
  let mut kind : Ptr := t1
  let t2 : Ptr ← outside.openssl.BIO_new kind -- :113
  let mut bio : Ptr := t2
  let t3 : Int32 ← outside.openssl.BIO_get_init bio -- :114
  unnamed.N outside (cast Int64 t3)
  let t4 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 13 0) (1 : Int32) -- :115
  unnamed.N outside (cast Int64 t4)
  let t5 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :116
  unnamed.N outside (cast Int64 (cast Int32 t5))
  outside.openssl.BIO_set_init bio (0 : Int32) -- :117
  let t6 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 13 0) (1 : Int32) -- :118
  unnamed.N outside (cast Int64 t6)
  outside.openssl.BIO_free_all bio -- :119
  unnamed.End outside -- :120
  let t7 : Int32 ← outside.openssl.BIO_meth_set_write kind (Ptr.code 0) -- :121
  unnamed.N outside (cast Int64 t7)
  let t8 : Int32 ← outside.openssl.BIO_meth_set_read kind (Ptr.code 1) -- :122
  unnamed.N outside (cast Int64 t8)
  let t9 : Int32 ← outside.openssl.BIO_meth_set_puts kind (Ptr.code 2) -- :123
  unnamed.N outside (cast Int64 t9)
  let t10 : Int32 ← outside.openssl.BIO_meth_set_gets kind (Ptr.code 3) -- :124
  unnamed.N outside (cast Int64 t10)
  let t11 : Int32 ← outside.openssl.BIO_meth_set_ctrl kind (Ptr.code 4) -- :125
  unnamed.N outside (cast Int64 t11)
  let t12 : Int32 ← outside.openssl.BIO_meth_set_destroy kind (Ptr.code 5) -- :126
  unnamed.N outside (cast Int64 t12)
  let t13 : Int32 ← outside.openssl.BIO_meth_set_create kind (Ptr.code 6) -- :127
  unnamed.N outside (cast Int64 t13)
  let t14 : Ptr ← outside.openssl.BIO_new kind -- :128
  unnamed.N outside (cast Int64 (t14 == Ptr.null))
  unnamed.End outside -- :129
  let t15 : Int32 ← outside.openssl.BIO_meth_set_create kind (Ptr.code 7) -- :130
  unnamed.N outside (cast Int64 t15)
  let t16 : Ptr ← outside.openssl.BIO_new kind -- :131
  let t17 : Ptr := t16
  bio := t17
  let t18 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 14 0) (3 : Int32) -- :132
  unnamed.N outside (cast Int64 t18)
  let t19 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 14 0) (0 : Int32) -- :133
  unnamed.N outside (cast Int64 t19)
  let t20 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :134
  unnamed.N outside (cast Int64 (cast Int32 t20))
  let t21 : Int64 ← outside.openssl.BIO_ctrl bio (1 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :135
  unnamed.N outside (cast Int64 (cast Int32 t21))
  outside.openssl.BIO_set_init bio (0 : Int32) -- :136
  let t22 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 14 0) (3 : Int32) -- :137
  unnamed.N outside (cast Int64 t22)
  let t23 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :138
  unnamed.N outside (cast Int64 (cast Int32 t23))
  outside.openssl.BIO_set_init bio (1 : Int32) -- :139
  outside.openssl.BIO_set_shutdown bio (0 : Int32) -- :140
  let t24 : Int32 ← outside.openssl.BIO_get_shutdown bio -- :141
  unnamed.N outside (cast Int64 t24)
  outside.openssl.BIO_free_all bio -- :142
  unnamed.End outside -- :143

/-- `(anonymous namespace)::Print`, openssl/bio.cc:147 -/
def unnamed.Print (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 0 0) -- :148
  let t1 : Ptr ← outside.openssl.BIO_s_mem -- :149
  let t2 : Ptr ← outside.openssl.BIO_new t1
  let mut bio : Ptr := t2
  let t3 : Ptr ← alloc 24 -- :150
  store t3 (42 : Int32)
  store (t3 +ₚ 8) (Ptr.to 2 0)
  store (t3 +ₚ 16) (255 : UInt32)
  let t4 : Int32 ← outside.openssl.BIO_printf bio (Ptr.to 1 0) t3
  unnamed.N outside (cast Int64 t4)
  let t5 : Ptr ← alloc 8 -- :151
  store t5 (Ptr.to 4 0)
  let t6 : Int32 ← outside.openssl.BIO_printf bio (Ptr.to 3 0) t5
  unnamed.N outside (cast Int64 t6)
  unnamed.State outside bio -- :152
  outside.openssl.BIO_free_all bio -- :153
  unnamed.End outside -- :154
  let t7 : Ptr ← outside.c.place_of_stdout -- :155
  let t8 : Ptr ← load Ptr t7
  let t9 : Ptr ← outside.openssl.BIO_new_fp t8 (0 : Int32)
  let t10 : Ptr := t9
  bio := t10
  let t11 : Ptr ← alloc 8 -- :156
  store t11 (Ptr.to 6 0)
  let t12 : Int32 ← outside.openssl.BIO_printf bio (Ptr.to 5 0) t11
  unnamed.N outside (cast Int64 t12)
  let t13 : Int64 ← outside.openssl.BIO_ctrl bio (8 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :157
  unnamed.N outside (cast Int64 (cast Int32 t13))
  let t14 : Int32 ← outside.openssl.BIO_get_init bio -- :158
  unnamed.N outside (cast Int64 t14)
  let t15 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :159
  unnamed.N outside (cast Int64 (cast Int32 t15))
  let t16 : Int64 ← outside.openssl.BIO_ctrl bio (2 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :160
  unnamed.N outside (cast Int64 (cast Int32 t16))
  let t17 : Int64 ← outside.openssl.BIO_ctrl bio (11 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :161
  unnamed.N outside (cast Int64 (cast Int32 t17))
  let t18 : Int64 ← outside.openssl.BIO_ctrl bio (1 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :162
  unnamed.N outside (cast Int64 ((cast Int32 t18) == (0 : Int32)))
  outside.openssl.BIO_free_all bio -- :163
  unnamed.End outside -- :164
  unnamed.S outside (Ptr.to 7 0) -- :165
  let t19 : Ptr ← outside.openssl.BIO_new_file (Ptr.to 8 0) (Ptr.to 9 0) -- :166
  unnamed.N outside (cast Int64 (t19 == Ptr.null))
  unnamed.End outside -- :167
  unnamed.S outside (Ptr.to 10 0) -- :168
  let t20 : Ptr ← outside.openssl.BIO_f_zlib -- :169
  unnamed.N outside (cast Int64 (t20 == Ptr.null))
  let t21 : Ptr ← outside.openssl.BIO_f_brotli -- :170
  unnamed.N outside (cast Int64 (t21 == Ptr.null))
  let t22 : Ptr ← outside.openssl.BIO_f_zstd -- :171
  unnamed.N outside (cast Int64 (t22 == Ptr.null))
  let t23 : Ptr ← outside.openssl.BIO_f_zlib -- :172
  let t24 : Ptr ← outside.openssl.BIO_f_brotli
  unnamed.N outside (cast Int64 (t23 == t24))
  unnamed.End outside -- :173

/-- `calls`, openssl/bio.cc:178 -/
def calls_2 (outside : Outside) : M Unit := do
  unnamed.Memory outside -- :179
  unnamed.Own outside -- :180
  unnamed.Print outside -- :181

/-- `(anonymous namespace)::Ctrl`, openssl/bio.cc:101 -/
def unnamed.Ctrl (outside : Outside) (bio : Ptr) (command : Int32) (number : Int64) (place : Ptr) : M Int64 := do
  let mut bio' : Ptr := bio
  let mut command' : Int32 := command
  let mut number' : Int64 := number
  let mut place' : Ptr := place
  unnamed.S outside (Ptr.to 15 0) -- :102
  unnamed.N outside (cast Int64 command') -- :103
  unnamed.N outside number' -- :104
  unnamed.N outside (cast Int64 (place' == Ptr.null)) -- :105
  let t1 : Int32 ← outside.openssl.BIO_get_init bio' -- :106
  unnamed.N outside (cast Int64 t1)
  return (cast Int64 (77 : Int32)) -- :107

/-- `(anonymous namespace)::Puts`, openssl/bio.cc:100 -/
def unnamed.Puts (unnamed' : Ptr) (unnamed'3 : Ptr) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let mut unnamed'4 : Ptr := unnamed'3
  return (5 : Int32) -- :100

/-- `(anonymous namespace)::Gets`, openssl/bio.cc:94 -/
def unnamed.Gets (outside : Outside) (unnamed' : Ptr) (to : Ptr) (size : Int32) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let mut to' : Ptr := to
  let mut size' : Int32 := size
  unnamed.S outside (Ptr.to 16 0) -- :95
  unnamed.N outside (cast Int64 size') -- :96
  let t1 : Ptr ← forward to' (toInt (0 : Int32)) 1 -- :97
  let t2 : Int8 := (cast Int8 (0 : Int32))
  store t1 t2
  return (0 : Int32) -- :98

/-- `(anonymous namespace)::Read`, openssl/bio.cc:88 -/
def unnamed.Read (outside : Outside) (bio : Ptr) (to : Ptr) (size : Int32) : M Int32 := do
  let mut bio' : Ptr := bio
  let mut to' : Ptr := to
  let mut size' : Int32 := size
  unnamed.S outside (Ptr.to 17 0) -- :89
  unnamed.N outside (cast Int64 size') -- :90
  let t1 : Ptr ← forward to' (toInt (0 : Int32)) 1 -- :91
  let t2 : Int8 := (97 : Int8)
  store t1 t2
  let t3 : Ptr ← outside.openssl.BIO_get_data bio' -- :92
  let mut t4 : Int32 := (default : Int32)
  if (t3 == bio') then
    t4 := (1 : Int32)
  else
    let t5 : Int32 ← negate (1 : Int32)
    t4 := t5
  let t6 : Int32 := t4
  return t6

/-- `(anonymous namespace)::Write`, openssl/bio.cc:82 -/
def unnamed.Write (outside : Outside) (unnamed' : Ptr) (data : Ptr) (size : Int32) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let mut data' : Ptr := data
  let mut size' : Int32 := size
  unnamed.S outside (Ptr.to 18 0) -- :83
  unnamed.N outside (cast Int64 size') -- :84
  let t1 : Ptr ← forward data' (toInt (0 : Int32)) 1 -- :85
  let t2 : Int8 ← load Int8 t1
  unnamed.N outside (cast Int64 t2)
  let t3 : Int32 ← sub size' (1 : Int32) -- :86
  return t3

/-- `(anonymous namespace)::Destroy`, openssl/bio.cc:77 -/
def unnamed.Destroy (outside : Outside) (bio : Ptr) : M Int32 := do
  let mut bio' : Ptr := bio
  unnamed.S outside (Ptr.to 19 0) -- :78
  let t1 : Ptr ← outside.openssl.BIO_get_data bio' -- :79
  unnamed.N outside (cast Int64 (t1 == bio'))
  return (1 : Int32) -- :80

/-- `(anonymous namespace)::Refuse`, openssl/bio.cc:76 -/
def unnamed.Refuse (unnamed' : Ptr) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  return (0 : Int32) -- :76

/-- `(anonymous namespace)::Create`, openssl/bio.cc:67 -/
def unnamed.Create (outside : Outside) (bio : Ptr) : M Int32 := do
  let mut bio' : Ptr := bio
  unnamed.S outside (Ptr.to 20 0) -- :68
  let t1 : Int32 ← outside.openssl.BIO_get_init bio' -- :69
  unnamed.N outside (cast Int64 t1)
  let t2 : Int32 ← outside.openssl.BIO_get_shutdown bio' -- :70
  unnamed.N outside (cast Int64 t2)
  let t3 : Ptr ← outside.openssl.BIO_get_data bio' -- :71
  unnamed.N outside (cast Int64 (t3 == Ptr.null))
  outside.openssl.BIO_set_data bio' bio' -- :72
  outside.openssl.BIO_set_init bio' (1 : Int32) -- :73
  return (1 : Int32) -- :74

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) : M Int32 := do
  if f == Ptr.code 5 then
    return (← unnamed.Destroy outside a0)
  if f == Ptr.code 6 then
    return (← unnamed.Refuse a0)
  if f == Ptr.code 7 then
    return (← unnamed.Create outside a0)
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
  if f == Ptr.code 4 then
    return (← unnamed.Ctrl outside a0 a1 a2 a3)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32_Int64_Ptr_Int64 f a0 a1 a2 a3)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) : M Int32 := do
  if f == Ptr.code 2 then
    return (← unnamed.Puts a0 a1)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Int32 f a0 a1)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Int32_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) (a2 : Int32) : M Int32 := do
  if f == Ptr.code 0 then
    return (← unnamed.Write outside a0 a1 a2)
  if f == Ptr.code 1 then
    return (← unnamed.Read outside a0 a1 a2)
  if f == Ptr.code 3 then
    return (← unnamed.Gets outside a0 a1 a2)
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
def called.byPointer_Ptr_UInt64_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : UInt64) (a2 : Ptr) : M Int32 := do
  if f == Ptr.code 8 then
    return (← unnamed.Error outside a0 a1 a2)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_UInt64_Ptr_Int32 f a0 a1 a2)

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

/-- One that is too deep never ends. -/
def never : Through where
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
    place_of_stdout := c.place_of_stdout
    printf := c.printf
    strstr := c.strstr }
  openssl := {
    BIO_ctrl := openssl.BIO_ctrl
    BIO_f_brotli := openssl.BIO_f_brotli
    BIO_f_zlib := openssl.BIO_f_zlib
    BIO_f_zstd := openssl.BIO_f_zstd
    BIO_free_all := openssl.BIO_free_all
    BIO_get_data := openssl.BIO_get_data
    BIO_get_init := openssl.BIO_get_init
    BIO_get_shutdown := openssl.BIO_get_shutdown
    BIO_meth_new := openssl.BIO_meth_new
    BIO_meth_set_create := openssl.BIO_meth_set_create
    BIO_meth_set_ctrl := openssl.BIO_meth_set_ctrl
    BIO_meth_set_destroy := openssl.BIO_meth_set_destroy
    BIO_meth_set_gets := openssl.BIO_meth_set_gets
    BIO_meth_set_puts := openssl.BIO_meth_set_puts
    BIO_meth_set_read := openssl.BIO_meth_set_read
    BIO_meth_set_write := openssl.BIO_meth_set_write
    BIO_new := openssl.BIO_new
    BIO_new_file := openssl.BIO_new_file
    BIO_new_fp := openssl.BIO_new_fp
    BIO_new_mem_buf := openssl.BIO_new_mem_buf
    BIO_printf := openssl.BIO_printf
    BIO_s_mem := openssl.BIO_s_mem
    BIO_set_data := openssl.BIO_set_data
    BIO_set_init := openssl.BIO_set_init
    BIO_set_shutdown := openssl.BIO_set_shutdown
    BIO_write := openssl.BIO_write
    ERR_print_errors_cb := openssl.ERR_print_errors_cb }
  given := {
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
    password := through.byPointer_Ptr_Int32_Int32_Ptr_Int32 }

/-- What the release prints. -/
def wanted : List String := [
  " memory 1 0 0 1 1 0 1 0 1 3 4 0 7 0 1 1 7 61626364656667 1 7 1 0 0 0 -1 0 1 1 0 0 1 1 0 1 0 1 2 0 2 0 1 1 2 6869 1 2 1 1 0 1 1 1 1",
  " only to read -1 0 4 0 1 1 4 74657874 1 4 1 1 0 4 0 1 1 4 74657874 1 4 1 (1000007E)",
  " -1 1 0 0 1 1 0 1 0 1 1 1 0 0 1 1 0 1 0 1 (1000007E)",
  " -1 0 3 0 1 1 3 746578 1 3 1 1 0 3 0 1 1 3 746578 1 3 1 (1000007E)",
  " 1 (100C0102)",
  " own 1 -2 -2 -2 (10000079) (10000079) (10000079)",
  " 1 1 1 1 1 1 1 1 (100C0105)",
  " 1 create 0 1 1 write 3 97 2 0 ctrl 10 0 1 1 77 ctrl 1 0 1 1 77 -1 ctrl 10 0 1 0 77 0 destroy 1 (10000078)",
  " print 13 0 0 13 0 1 1 13 20202034327c616220207c6666 1 13 1",
  " to a file",
  " 11 0 1 0 0 1 0",
  " none 1 (80000002 calling fopen(/nowhere/at/all, r)) (10000080)",
  " filters 0 0 0 0"]

/-- spec 021 FR25: what the same calls print here is what they print in the release. -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.BioTest
