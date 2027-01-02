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

/-- The place of `buf_mem_st::max`. -/
@[simp] abbrev at_buf_mem_st_max : Nat := 16

/-- How many bytes a `buf_mem_st` has. -/
@[simp] abbrev size_of_buf_mem_st : Nat := 32

/-- How many bytes a `std::initializer_list<const char *>` has. -/
@[simp] abbrev size_of_std_initializer_list : Nat := 16

/-- How many bytes a `std::initializer_list<bool>` has. -/
@[simp] abbrev size_of_std_initializer_list_bool : Nat := 16

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- What is called here and stands elsewhere, of `c`. -/
structure OutsideC where
  /-- `fflush` -/
  fflush : Ptr → M Int32
  /-- `stderr` -/
  place_of_stderr : M Ptr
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
  /-- `BIO_set_flags` -/
  BIO_set_flags : Ptr → Int32 → M Unit
  /-- `BIO_set_init` -/
  BIO_set_init : Ptr → Int32 → M Unit
  /-- `BIO_set_shutdown` -/
  BIO_set_shutdown : Ptr → Int32 → M Unit
  /-- `BIO_write` -/
  BIO_write : Ptr → Ptr → Int32 → M Int32
  /-- `ERR_new` -/
  ERR_new : M Unit
  /-- `ERR_print_errors` -/
  ERR_print_errors : Ptr → M Unit
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit
  /-- `ERR_set_debug` -/
  ERR_set_debug : Ptr → Int32 → Ptr → M Unit
  /-- `ERR_set_error` -/
  ERR_set_error : Int32 → Int32 → Ptr → Ptr → M Unit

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
  Node.Cpp.text 1 "print",
  Node.Cpp.text 1 "%5d|%-4s|%x",
  Node.Cpp.text 1 "ab",
  Node.Cpp.text 1 "%s",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 " to a %s\n",
  Node.Cpp.text 1 "file",
  Node.Cpp.text 1 "none",
  Node.Cpp.text 1 "r",
  Node.Cpp.text 1 "w",
  Node.Cpp.text 1 "a+",
  Node.Cpp.text 1 "rb",
  Node.Cpp.text 1 "q",
  Node.Cpp.text 1 "/nowhere/at/all",
  Node.Cpp.text 1 "errors",
  Node.Cpp.text 1 "function",
  Node.Cpp.text 1 "%d",
  Node.Cpp.text 1 "%c",
  Node.Cpp.text 1 "another file",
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
  Node.Cpp.text 1 "places",
  Node.Cpp.text 1 "0123456789",
  Node.Cpp.text 1 "x",
  Node.Cpp.text 1 "room",
  Node.Cpp.text 1 "gone",
  Node.Cpp.text 1 "memory",
  Node.Cpp.text 1 "defg",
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
def std.initializer_list.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_bool.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 1 "Bool") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Ptr") this)

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 9) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 40 0) t1
  let t3 : Ptr ← outside.c.place_of_stdout -- :34
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← outside.c.fflush t4

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 48 0) t1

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
    let t6 : Int32 ← outside.c.printf (Ptr.to 45 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 44 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 47 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 46 0) t2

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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 41 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 42 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 4 0) else (Ptr.to 44 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 43 0) t15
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
    let t25 : Ptr ← outside.openssl.BIO_new_mem_buf (Ptr.to 39 0) size -- :54
    let t26 : Ptr := t25
    bio := t26
    let t27 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 23 0) (3 : Int32) -- :55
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
  unnamed.S outside (Ptr.to 35 0) -- :28
  let t1 : Ptr ← outside.openssl.BIO_s_mem -- :29
  let t2 : Ptr ← outside.openssl.BIO_new t1
  let mut bio : Ptr := t2
  unnamed.State outside bio -- :30
  let t3 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 23 0) (3 : Int32) -- :31
  unnamed.N outside (cast Int64 t3)
  let t4 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 36 0) (4 : Int32) -- :32
  unnamed.N outside (cast Int64 t4)
  unnamed.State outside bio -- :33
  let t5 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 32 0) (0 : Int32) -- :34
  unnamed.N outside (cast Int64 t5)
  let t6 : Int32 ← negate (1 : Int32) -- :35
  let t7 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 32 0) t6
  unnamed.N outside (cast Int64 t7)
  let t8 : Int32 ← outside.openssl.BIO_write Ptr.null (Ptr.to 32 0) (1 : Int32) -- :36
  unnamed.N outside (cast Int64 t8)
  let t9 : Int64 ← outside.openssl.BIO_ctrl Ptr.null (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :37
  unnamed.N outside t9
  let t10 : Int64 ← outside.openssl.BIO_ctrl bio (12345 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :38
  unnamed.N outside t10
  let t11 : Int64 ← outside.openssl.BIO_ctrl bio (1 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :39
  unnamed.N outside (cast Int64 (cast Int32 t11))
  unnamed.State outside bio -- :40
  let t12 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 37 0) (2 : Int32) -- :41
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
  unnamed.S outside (Ptr.to 38 0) -- :52
  let t19 : Ptr ← alloc size_of_std_initializer_list_int -- :53
  let t20 : Ptr ← alloc 12
  let t21 : Int32 ← negate (1 : Int32)
  store t20 t21
  store (t20 +ₚ 4) (0 : Int32)
  store (t20 +ₚ 8) (3 : Int32)
  store t19 t20
  store (t19 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t19
  let t22 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t22
  let t23 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t23
  let loop_53 : (Ptr × Ptr) ← unnamed.Memory.loop_53 outside bio begin1 end1 -- :53
  bio := loop_53.1
  begin1 := loop_53.2
  let t32 : Ptr ← outside.openssl.BIO_new_mem_buf Ptr.null (3 : Int32) -- :62
  unnamed.N outside (cast Int64 (t32 == Ptr.null))
  unnamed.End outside -- :63

/-- `(anonymous namespace)::Own`, openssl/bio.cc:174 -/
def unnamed.Own (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 20 0) -- :175
  let t1 : Ptr ← outside.openssl.BIO_meth_new ((1 : Int32) ||| (1024 : Int32)) (Ptr.to 21 0) -- :176
  let mut kind : Ptr := t1
  let t2 : Ptr ← outside.openssl.BIO_new kind -- :177
  let mut bio : Ptr := t2
  let t3 : Int32 ← outside.openssl.BIO_get_init bio -- :178
  unnamed.N outside (cast Int64 t3)
  let t4 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 22 0) (1 : Int32) -- :179
  unnamed.N outside (cast Int64 t4)
  let t5 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :180
  unnamed.N outside (cast Int64 (cast Int32 t5))
  outside.openssl.BIO_set_init bio (0 : Int32) -- :181
  let t6 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 22 0) (1 : Int32) -- :182
  unnamed.N outside (cast Int64 t6)
  outside.openssl.BIO_free_all bio -- :183
  unnamed.End outside -- :184
  let t7 : Int32 ← outside.openssl.BIO_meth_set_write kind (Ptr.code 0) -- :185
  unnamed.N outside (cast Int64 t7)
  let t8 : Int32 ← outside.openssl.BIO_meth_set_read kind (Ptr.code 1) -- :186
  unnamed.N outside (cast Int64 t8)
  let t9 : Int32 ← outside.openssl.BIO_meth_set_puts kind (Ptr.code 2) -- :187
  unnamed.N outside (cast Int64 t9)
  let t10 : Int32 ← outside.openssl.BIO_meth_set_gets kind (Ptr.code 3) -- :188
  unnamed.N outside (cast Int64 t10)
  let t11 : Int32 ← outside.openssl.BIO_meth_set_ctrl kind (Ptr.code 4) -- :189
  unnamed.N outside (cast Int64 t11)
  let t12 : Int32 ← outside.openssl.BIO_meth_set_destroy kind (Ptr.code 5) -- :190
  unnamed.N outside (cast Int64 t12)
  let t13 : Int32 ← outside.openssl.BIO_meth_set_create kind (Ptr.code 6) -- :191
  unnamed.N outside (cast Int64 t13)
  let t14 : Ptr ← outside.openssl.BIO_new kind -- :192
  unnamed.N outside (cast Int64 (t14 == Ptr.null))
  unnamed.End outside -- :193
  let t15 : Int32 ← outside.openssl.BIO_meth_set_create kind (Ptr.code 7) -- :194
  unnamed.N outside (cast Int64 t15)
  let t16 : Ptr ← outside.openssl.BIO_new kind -- :195
  let t17 : Ptr := t16
  bio := t17
  unnamed.N outside (cast Int64 (bio == Ptr.null)) -- :196
  let t18 : Int32 ← outside.openssl.BIO_get_init bio -- :197
  unnamed.N outside (cast Int64 t18)
  let t19 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 23 0) (3 : Int32) -- :198
  unnamed.N outside (cast Int64 t19)
  outside.openssl.BIO_set_data bio bio -- :199
  outside.openssl.BIO_free_all bio -- :200
  unnamed.End outside -- :201
  let t20 : Int32 ← outside.openssl.BIO_meth_set_create kind (Ptr.code 8) -- :202
  unnamed.N outside (cast Int64 t20)
  let t21 : Ptr ← outside.openssl.BIO_new kind -- :203
  let t22 : Ptr := t21
  bio := t22
  let t23 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 23 0) (3 : Int32) -- :204
  unnamed.N outside (cast Int64 t23)
  let t24 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 23 0) (0 : Int32) -- :205
  unnamed.N outside (cast Int64 t24)
  let t25 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :206
  unnamed.N outside (cast Int64 (cast Int32 t25))
  let t26 : Int64 ← outside.openssl.BIO_ctrl bio (1 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :207
  unnamed.N outside (cast Int64 (cast Int32 t26))
  outside.openssl.BIO_set_init bio (0 : Int32) -- :208
  let t27 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 23 0) (3 : Int32) -- :209
  unnamed.N outside (cast Int64 t27)
  let t28 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :210
  unnamed.N outside (cast Int64 (cast Int32 t28))
  outside.openssl.BIO_set_init bio (1 : Int32) -- :211
  outside.openssl.BIO_set_shutdown bio (0 : Int32) -- :212
  let t29 : Int32 ← outside.openssl.BIO_get_shutdown bio -- :213
  unnamed.N outside (cast Int64 t29)
  outside.openssl.BIO_free_all bio -- :214
  unnamed.End outside -- :215

/-- `(anonymous namespace)::Places`, openssl/bio.cc:67 :106 -/
def unnamed.Places.loop_106 (outside : Outside) (bio' : Ptr) (memory : Ptr) (text : Ptr) (last₀ : Ptr) (begin1'₀ : Ptr) (end1' : Ptr) : M (Ptr × Ptr) := do
  let mut last : Ptr := last₀
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :106
    if !(begin1' != end1') then
      break
    let t50 : Int32 ← load Int32 begin1'
    let mut n : Int32 := t50
    let t51 : Int32 ← outside.openssl.BIO_write bio' text n -- :107
    unnamed.N outside (cast Int64 t51)
    let t52 : Ptr ← load Ptr memory -- :108
    let t53 : UInt64 ← load UInt64 (t52 +ₚ at_buf_mem_st_length)
    unnamed.N outside (cast Int64 t53)
    let t54 : Ptr ← load Ptr memory -- :109
    let t55 : UInt64 ← load UInt64 (t54 +ₚ at_buf_mem_st_max)
    unnamed.N outside (cast Int64 t55)
    let t56 : Ptr ← load Ptr memory -- :110
    let t57 : Ptr ← load Ptr (t56 +ₚ at_buf_mem_st_data)
    unnamed.N outside (cast Int64 (t57 == last))
    let t58 : Ptr ← load Ptr memory -- :111
    let t59 : Ptr ← load Ptr (t58 +ₚ at_buf_mem_st_data)
    let t60 : Ptr := t59
    last := t60
    let t61 : Ptr := begin1'
    let t62 : Ptr ← forward t61 1 4
    let t63 : Ptr := t62
    begin1' := t63
  return (last, begin1')

/-- `(anonymous namespace)::Places`, openssl/bio.cc:67 :95 -/
def unnamed.Places.from_95 (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 33 0) -- :95
  let t36 : Ptr ← outside.openssl.BIO_s_mem -- :96
  let t37 : Ptr ← outside.openssl.BIO_new t36
  let mut bio' : Ptr := t37
  let memory : Ptr ← alloc 8 -- :97
  store memory Ptr.null
  let t38 : Int64 ← outside.openssl.BIO_ctrl bio' (1 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :98
  unnamed.N outside (cast Int64 (cast Int32 t38))
  let t39 : Int64 ← outside.openssl.BIO_ctrl bio' (115 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :99
  unnamed.N outside t39
  let t40 : Int64 ← outside.openssl.BIO_ctrl bio' (115 : Int32) (cast Int64 (0 : Int32)) memory -- :100
  unnamed.N outside t40
  let t41 : Ptr ← load Ptr memory -- :101
  let t42 : UInt64 ← load UInt64 (t41 +ₚ at_buf_mem_st_max)
  unnamed.N outside (cast Int64 t42)
  let t43 : Ptr ← load Ptr memory -- :102
  let t44 : Ptr ← load Ptr (t43 +ₚ at_buf_mem_st_data)
  unnamed.N outside (cast Int64 (t44 == Ptr.null))
  let text : Ptr ← alloc 300 -- :103
  let t45 : Ptr ← Library.memset text (cast Int32 (116 : Int8)) (300 : UInt64) -- :104
  let mut last : Ptr := Ptr.null -- :105
  let t46 : Ptr ← alloc size_of_std_initializer_list_int -- :106
  let t47 : Ptr ← alloc 36
  store t47 (1 : Int32)
  store (t47 +ₚ 4) (1 : Int32)
  store (t47 +ₚ 8) (2 : Int32)
  store (t47 +ₚ 12) (3 : Int32)
  store (t47 +ₚ 16) (1 : Int32)
  store (t47 +ₚ 20) (50 : Int32)
  store (t47 +ₚ 24) (20 : Int32)
  store (t47 +ₚ 28) (300 : Int32)
  store (t47 +ₚ 32) (5 : Int32)
  store t46 t47
  store (t46 +ₚ 8) (9 : UInt64)
  let range1' : Ptr := t46
  let t48 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t48
  let t49 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t49
  let loop_106 : (Ptr × Ptr) ← unnamed.Places.loop_106 outside bio' memory text last begin1' end1' -- :106
  last := loop_106.1
  begin1' := loop_106.2
  let t64 : Int32 ← outside.openssl.BIO_write bio' Ptr.null (3 : Int32) -- :113
  unnamed.N outside (cast Int64 t64)
  let t65 : Int32 ← outside.openssl.BIO_write bio' Ptr.null (0 : Int32) -- :114
  unnamed.N outside (cast Int64 t65)
  unnamed.End outside -- :115
  let t66 : Ptr ← outside.openssl.BIO_s_mem -- :116
  let t67 : Ptr ← outside.openssl.BIO_new t66
  let mut other : Ptr := t67
  let t68 : Int32 ← outside.openssl.BIO_write other (Ptr.to 34 0) (4 : Int32) -- :117
  unnamed.N outside (cast Int64 t68)
  let t69 : Ptr ← load Ptr memory -- :118
  let t70 : Int64 ← outside.openssl.BIO_ctrl other (114 : Int32) (cast Int64 (0 : Int32)) t69
  unnamed.N outside t70
  let t71 : Int64 ← outside.openssl.BIO_ctrl other (8 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :119
  unnamed.N outside (cast Int64 (cast Int32 t71))
  let t72 : Int64 ← outside.openssl.BIO_ctrl other (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :120
  unnamed.N outside (cast Int64 (cast Int32 t72))
  let t73 : Int64 ← outside.openssl.BIO_ctrl other (128 : Int32) (cast Int64 (380 : Int32)) Ptr.null -- :121
  unnamed.N outside (cast Int64 (cast Int32 t73))
  unnamed.State outside other -- :122
  outside.openssl.BIO_free_all other -- :123
  let t74 : Ptr ← load Ptr memory -- :124
  let t75 : UInt64 ← load UInt64 (t74 +ₚ at_buf_mem_st_length)
  unnamed.N outside (cast Int64 t75)
  outside.openssl.BIO_free_all bio' -- :125
  unnamed.End outside -- :126
  return ()

/-- `(anonymous namespace)::Places`, openssl/bio.cc:67 :72 -/
def unnamed.Places.loop_72 (outside : Outside) (bio : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :72
    if !(begin2 != end2) then
      break
    let t18 : Int32 ← load Int32 begin2
    let mut at_ : Int32 := t18
    let t19 : Int64 ← outside.openssl.BIO_ctrl bio (128 : Int32) (cast Int64 at_) Ptr.null -- :73
    unnamed.N outside (cast Int64 (cast Int32 t19))
    let t20 : Int64 ← outside.openssl.BIO_ctrl bio (133 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :74
    unnamed.N outside (cast Int64 (cast Int32 t20))
    let t21 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :75
    unnamed.N outside (cast Int64 (cast Int32 t21))
    let t22 : Int64 ← outside.openssl.BIO_ctrl bio (2 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :76
    unnamed.N outside (cast Int64 (cast Int32 t22))
    let t23 : Ptr := begin2
    let t24 : Ptr ← forward t23 1 4
    let t25 : Ptr := t24
    begin2 := t25
  return begin2

/-- `(anonymous namespace)::Places`, openssl/bio.cc:67 :68 -/
def unnamed.Places.loop_68 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :68
    if !(begin1 != end1) then
      break
    let t5 : Bool ← load Bool begin1
    let mut isOnlyRead : Bool := t5
    unnamed.S outside (Ptr.to 30 0) -- :69
    let mut t6 : Ptr := (default : Ptr) -- :70
    if isOnlyRead then
      let t7 : Int32 ← negate (1 : Int32)
      let t8 : Ptr ← outside.openssl.BIO_new_mem_buf (Ptr.to 31 0) t7
      t6 := t8
    else
      let t9 : Ptr ← outside.openssl.BIO_s_mem
      let t10 : Ptr ← outside.openssl.BIO_new t9
      t6 := t10
    let t11 : Ptr := t6
    let mut bio : Ptr := t11
    if (!isOnlyRead) then -- :71
      let t12 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 31 0) (10 : Int32)
      unnamed.N outside (cast Int64 t12)
    let t13 : Ptr ← alloc size_of_std_initializer_list_int -- :72
    let t14 : Ptr ← alloc 28
    store t14 (3 : Int32)
    store (t14 +ₚ 4) (0 : Int32)
    store (t14 +ₚ 8) (10 : Int32)
    store (t14 +ₚ 12) (11 : Int32)
    let t15 : Int32 ← negate (1 : Int32)
    store (t14 +ₚ 16) t15
    store (t14 +ₚ 20) (7 : Int32)
    store (t14 +ₚ 24) (2 : Int32)
    store t13 t14
    store (t13 +ₚ 8) (7 : UInt64)
    let range2 : Ptr := t13
    let t16 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t16
    let t17 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t17
    let loop_72 : Ptr ← unnamed.Places.loop_72 outside bio begin2 end2 -- :72
    begin2 := loop_72
    unnamed.End outside -- :78
    let data : Ptr ← alloc 8 -- :79
    store data Ptr.null
    let t26 : Int64 ← outside.openssl.BIO_ctrl bio (3 : Int32) (cast Int64 (0 : Int32)) data -- :80
    unnamed.N outside t26
    let t27 : Ptr ← load Ptr data -- :81
    unnamed.Bytes outside t27 (cast UInt64 (8 : Int32))
    unnamed.State outside bio -- :82
    let t28 : Int64 ← outside.openssl.BIO_ctrl bio (133 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :83
    unnamed.N outside (cast Int64 (cast Int32 t28))
    unnamed.End outside -- :84
    let t29 : Int64 ← outside.openssl.BIO_ctrl bio (128 : Int32) (cast Int64 (5 : Int32)) Ptr.null -- :85
    unnamed.N outside (cast Int64 (cast Int32 t29))
    let t30 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 32 0) (1 : Int32) -- :86
    unnamed.N outside (cast Int64 t30)
    unnamed.State outside bio -- :87
    outside.openssl.BIO_set_flags bio (1024 : Int32) -- :88
    let t31 : Int64 ← outside.openssl.BIO_ctrl bio (128 : Int32) (cast Int64 (2 : Int32)) Ptr.null -- :89
    unnamed.N outside (cast Int64 (cast Int32 t31))
    let t32 : Int64 ← outside.openssl.BIO_ctrl bio (1 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :90
    unnamed.N outside (cast Int64 (cast Int32 t32))
    unnamed.State outside bio -- :91
    unnamed.End outside -- :92
    outside.openssl.BIO_free_all bio -- :93
    let t33 : Ptr := begin1
    let t34 : Ptr ← forward t33 1 1
    let t35 : Ptr := t34
    begin1 := t35
  return begin1

/-- `(anonymous namespace)::Places`, openssl/bio.cc:67 -/
def unnamed.Places (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list_bool -- :68
  let t2 : Ptr ← alloc 2
  store t2 false
  store (t2 +ₚ 1) true
  store t1 t2
  store (t1 +ₚ 8) (2 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list_bool.end_ range1
  let mut end1 : Ptr := t4
  let loop_68 : Ptr ← unnamed.Places.loop_68 outside begin1 end1 -- :68
  begin1 := loop_68
  let from_95 : Unit ← unnamed.Places.from_95 outside -- :95
  return from_95

/-- `(anonymous namespace)::Print`, openssl/bio.cc:219 :276 -/
def unnamed.Print.loop_276 (outside : Outside) (file : Ptr) (name : Ptr) (begin1'2₀ : Ptr) (end1'2 : Ptr) : M Ptr := do
  let mut begin1'2 : Ptr := begin1'2₀
  for _ in Rounds.mk do -- :276
    if !(begin1'2 != end1'2) then
      break
    let t92 : Int32 ← load Int32 begin1'2
    let mut how : Int32 := t92
    let t93 : Int64 ← outside.openssl.BIO_ctrl file (108 : Int32) (cast Int64 how) name -- :277
    unnamed.N outside t93
    let t94 : Int64 ← outside.openssl.BIO_ctrl file (8 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :278
    unnamed.N outside (cast Int64 (cast Int32 t94))
    unnamed.End outside -- :279
    let t95 : Ptr := begin1'2
    let t96 : Ptr ← forward t95 1 4
    let t97 : Ptr := t96
    begin1'2 := t97
  return begin1'2

/-- `(anonymous namespace)::Print`, openssl/bio.cc:219 :273 -/
def unnamed.Print.from_273 (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 18 0) -- :273
  let t85 : Ptr ← outside.c.place_of_stderr -- :274
  let t86 : Ptr ← load Ptr t85
  let t87 : Ptr ← outside.openssl.BIO_new_fp t86 (0 : Int32)
  let mut file : Ptr := t87
  let name : Ptr ← alloc 16 -- :275
  copy 16 name (Ptr.to 13 0)
  let t88 : Ptr ← alloc size_of_std_initializer_list_int -- :276
  let t89 : Ptr ← alloc 28
  store t89 (2 : Int32)
  store (t89 +ₚ 4) (4 : Int32)
  store (t89 +ₚ 8) (8 : Int32)
  store (t89 +ₚ 12) ((2 : Int32) ||| (4 : Int32))
  store (t89 +ₚ 16) (((8 : Int32) ||| (2 : Int32)) ||| (1 : Int32))
  store (t89 +ₚ 20) (0 : Int32)
  store (t89 +ₚ 24) ((16 : Int32) ||| (1 : Int32))
  store t88 t89
  store (t88 +ₚ 8) (7 : UInt64)
  let range1'2 : Ptr := t88
  let t90 : Ptr ← std.initializer_list.begin range1'2
  let mut begin1'2 : Ptr := t90
  let t91 : Ptr ← std.initializer_list_int.end_ range1'2
  let mut end1'2 : Ptr := t91
  let loop_276 : Ptr ← unnamed.Print.loop_276 outside file name begin1'2 end1'2 -- :276
  begin1'2 := loop_276
  outside.openssl.BIO_free_all file -- :281
  unnamed.S outside (Ptr.to 19 0) -- :282
  let t98 : Ptr ← outside.openssl.BIO_f_zlib -- :283
  unnamed.N outside (cast Int64 (t98 == Ptr.null))
  let t99 : Ptr ← outside.openssl.BIO_f_brotli -- :284
  unnamed.N outside (cast Int64 (t99 == Ptr.null))
  let t100 : Ptr ← outside.openssl.BIO_f_zstd -- :285
  unnamed.N outside (cast Int64 (t100 == Ptr.null))
  let t101 : Ptr ← outside.openssl.BIO_f_zlib -- :286
  let t102 : Ptr ← outside.openssl.BIO_f_brotli
  unnamed.N outside (cast Int64 (t101 == t102))
  unnamed.End outside -- :287
  return ()

/-- `(anonymous namespace)::Print`, openssl/bio.cc:219 :249 -/
def unnamed.Print.loop_249 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :249
    if !(begin1 != end1) then
      break
    let t39 : Ptr ← load Ptr begin1
    let mut mode : Ptr := t39
    let t40 : Ptr ← outside.openssl.BIO_new_file (Ptr.to 13 0) mode -- :250
    unnamed.N outside (cast Int64 (t40 == Ptr.null))
    unnamed.End outside -- :251
    let t41 : Ptr := begin1
    let t42 : Ptr ← forward t41 1 8
    let t43 : Ptr := t42
    begin1 := t43
  return begin1

/-- `(anonymous namespace)::Print`, openssl/bio.cc:219 :257 -/
def unnamed.Print.loop_257 (outside : Outside) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :257
    if !(begin2 != end2) then
      break
    let t59 : Int32 ← load Int32 begin2
    let mut i : Int32 := t59
    outside.openssl.ERR_new -- :258
    outside.openssl.ERR_set_debug (Ptr.to 6 0) i (Ptr.to 15 0) -- :259
    let t60 : Int32 ← add (100 : Int32) i -- :260
    let t61 : Ptr ← alloc 8
    store t61 i
    outside.openssl.ERR_set_error (6 : Int32) t60 (Ptr.to 16 0) t61
    let t62 : Ptr := begin2
    let t63 : Ptr ← forward t62 1 4
    let t64 : Ptr := t63
    begin2 := t64
  return begin2

/-- `(anonymous namespace)::Print`, openssl/bio.cc:219 :266 -/
def unnamed.Print.loop_266 (outside : Outside) (data : Ptr) (length : Int64) (i'₀ : Int64) (at_₀ : Int64) : M (Int64 × Int64) := do
  let mut i' : Int64 := i'₀
  let mut at_ : Int64 := at_₀
  for _ in Rounds.mk do -- :266
    if !(decide (i' < length)) then
      break
    if (decide (at_ ≥ (cast Int64 (16 : Int32)))) then -- :267
      let t66 : Ptr ← load Ptr data
      let t67 : Ptr ← forward t66 (toInt i') 1
      let t68 : Int8 ← load Int8 t67
      let t69 : Ptr ← alloc 8
      store t69 (cast Int32 t68)
      let t70 : Int32 ← outside.c.printf (Ptr.to 17 0) t69
    let t71 : Ptr ← load Ptr data -- :268
    let t72 : Ptr ← forward t71 (toInt i') 1
    let t73 : Int8 ← load Int8 t72
    if ((cast Int32 t73) == (cast Int32 (10 : Int8))) then
      let t74 : Int32 ← negate (1 : Int32)
      let t75 : Int64 := (cast Int64 t74)
      at_ := t75
    let t76 : Int64 := i'
    let t77 : Int64 ← add t76 (1 : Int64)
    let t78 : Int64 := t77
    i' := t78
    let t79 : Int64 := at_
    let t80 : Int64 ← add t79 (1 : Int64)
    let t81 : Int64 := t80
    at_ := t81
  return (i', at_)

/-- `(anonymous namespace)::Print`, openssl/bio.cc:219 :255 -/
def unnamed.Print.loop_255 (outside : Outside) (bio₀ : Ptr) (begin1'₀ : Ptr) (end1' : Ptr) : M (Ptr × Ptr) := do
  let mut bio : Ptr := bio₀
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :255
    if !(begin1' != end1') then
      break
    let t48 : Bool ← load Bool begin1'
    let mut isOnlyRead : Bool := t48
    let mut t49 : Ptr := (default : Ptr) -- :256
    if isOnlyRead then
      let t50 : Ptr ← outside.openssl.BIO_new_mem_buf (Ptr.to 4 0) (0 : Int32)
      t49 := t50
    else
      let t51 : Ptr ← outside.openssl.BIO_s_mem
      let t52 : Ptr ← outside.openssl.BIO_new t51
      t49 := t52
    let t53 : Ptr := t49
    let t54 : Ptr := t53
    bio := t54
    let t55 : Ptr ← alloc size_of_std_initializer_list_int -- :257
    let t56 : Ptr ← alloc 12
    store t56 (1 : Int32)
    store (t56 +ₚ 4) (2 : Int32)
    store (t56 +ₚ 8) (3 : Int32)
    store t55 t56
    store (t55 +ₚ 8) (3 : UInt64)
    let range2 : Ptr := t55
    let t57 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t57
    let t58 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t58
    let loop_257 : Ptr ← unnamed.Print.loop_257 outside begin2 end2 -- :257
    begin2 := loop_257
    outside.openssl.ERR_print_errors bio -- :262
    let data : Ptr ← alloc 8 -- :263
    store data Ptr.null
    let t65 : Int64 ← outside.openssl.BIO_ctrl bio (3 : Int32) (cast Int64 (0 : Int32)) data -- :264
    let mut length : Int64 := t65
    let mut i' : Int64 := (cast Int64 (0 : Int32)) -- :266
    let mut at_ : Int64 := (cast Int64 (0 : Int32))
    let loop_266 : (Int64 × Int64) ← unnamed.Print.loop_266 outside data length i' at_ -- :266
    i' := loop_266.1
    at_ := loop_266.2
    outside.openssl.BIO_free_all bio -- :270
    unnamed.End outside -- :271
    let t82 : Ptr := begin1'
    let t83 : Ptr ← forward t82 1 1
    let t84 : Ptr := t83
    begin1' := t84
  return (bio, begin1')

/-- `(anonymous namespace)::Print`, openssl/bio.cc:219 :244 -/
def unnamed.Print.from_244 (outside : Outside) (bio₀ : Ptr) (own : Ptr) : M Unit := do
  let mut bio : Ptr := bio₀
  let t31 : Ptr ← load Ptr own -- :244
  let t32 : Ptr ← outside.c.place_of_stderr
  let t33 : Ptr ← load Ptr t32
  unnamed.N outside (cast Int64 (t31 == t33))
  let t34 : Int64 ← outside.openssl.BIO_ctrl bio (9 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :245
  unnamed.N outside (cast Int64 (cast Int32 t34))
  outside.openssl.BIO_free_all bio -- :246
  unnamed.End outside -- :247
  unnamed.S outside (Ptr.to 7 0) -- :248
  let t35 : Ptr ← alloc size_of_std_initializer_list -- :249
  let t36 : Ptr ← alloc 48
  store t36 (Ptr.to 8 0)
  store (t36 +ₚ 8) (Ptr.to 9 0)
  store (t36 +ₚ 16) (Ptr.to 10 0)
  store (t36 +ₚ 24) (Ptr.to 11 0)
  store (t36 +ₚ 32) (Ptr.to 12 0)
  store (t36 +ₚ 40) (Ptr.to 4 0)
  store t35 t36
  store (t35 +ₚ 8) (6 : UInt64)
  let range1 : Ptr := t35
  let t37 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t37
  let t38 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t38
  let loop_249 : Ptr ← unnamed.Print.loop_249 outside begin1 end1 -- :249
  begin1 := loop_249
  unnamed.S outside (Ptr.to 14 0) -- :254
  let t44 : Ptr ← alloc size_of_std_initializer_list_bool -- :255
  let t45 : Ptr ← alloc 2
  store t45 false
  store (t45 +ₚ 1) true
  store t44 t45
  store (t44 +ₚ 8) (2 : UInt64)
  let range1' : Ptr := t44
  let t46 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t46
  let t47 : Ptr ← std.initializer_list_bool.end_ range1'
  let mut end1' : Ptr := t47
  let loop_255 : (Ptr × Ptr) ← unnamed.Print.loop_255 outside bio begin1' end1' -- :255
  bio := loop_255.1
  begin1' := loop_255.2
  let from_273 : Unit ← unnamed.Print.from_273 outside -- :273
  return from_273

/-- `(anonymous namespace)::Print`, openssl/bio.cc:219 -/
def unnamed.Print (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 0 0) -- :220
  let t1 : Ptr ← outside.openssl.BIO_s_mem -- :221
  let t2 : Ptr ← outside.openssl.BIO_new t1
  let mut bio : Ptr := t2
  let t3 : Ptr ← alloc 24 -- :222
  store t3 (42 : Int32)
  store (t3 +ₚ 8) (Ptr.to 2 0)
  store (t3 +ₚ 16) (255 : UInt32)
  let t4 : Int32 ← outside.openssl.BIO_printf bio (Ptr.to 1 0) t3
  unnamed.N outside (cast Int64 t4)
  let t5 : Ptr ← alloc 8 -- :223
  store t5 (Ptr.to 4 0)
  let t6 : Int32 ← outside.openssl.BIO_printf bio (Ptr.to 3 0) t5
  unnamed.N outside (cast Int64 t6)
  unnamed.State outside bio -- :224
  outside.openssl.BIO_free_all bio -- :225
  unnamed.End outside -- :226
  let t7 : Ptr ← outside.c.place_of_stdout -- :227
  let t8 : Ptr ← load Ptr t7
  let t9 : Ptr ← outside.openssl.BIO_new_fp t8 (0 : Int32)
  let t10 : Ptr := t9
  bio := t10
  let t11 : Ptr ← alloc 8 -- :228
  store t11 (Ptr.to 6 0)
  let t12 : Int32 ← outside.openssl.BIO_printf bio (Ptr.to 5 0) t11
  unnamed.N outside (cast Int64 t12)
  let t13 : Int64 ← outside.openssl.BIO_ctrl bio (8 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :229
  unnamed.N outside (cast Int64 (cast Int32 t13))
  let t14 : Int32 ← outside.openssl.BIO_get_init bio -- :230
  unnamed.N outside (cast Int64 t14)
  let t15 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :231
  unnamed.N outside (cast Int64 (cast Int32 t15))
  let t16 : Int64 ← outside.openssl.BIO_ctrl bio (2 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :232
  unnamed.N outside (cast Int64 (cast Int32 t16))
  let t17 : Int64 ← outside.openssl.BIO_ctrl bio (11 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :233
  unnamed.N outside (cast Int64 (cast Int32 t17))
  let t18 : Int64 ← outside.openssl.BIO_ctrl bio (1 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :234
  unnamed.N outside (cast Int64 ((cast Int32 t18) == (0 : Int32)))
  let t19 : Int64 ← outside.openssl.BIO_ctrl bio (133 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :235
  unnamed.N outside (cast Int64 (cast Int32 t19))
  let t20 : Int64 ← outside.openssl.BIO_ctrl bio (128 : Int32) (cast Int64 (3 : Int32)) Ptr.null -- :236
  unnamed.N outside (cast Int64 (cast Int32 t20))
  let t21 : Int64 ← outside.openssl.BIO_ctrl bio (12345 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :237
  unnamed.N outside t21
  let own : Ptr ← alloc 8 -- :238
  store own Ptr.null
  let t22 : Int64 ← outside.openssl.BIO_ctrl bio (107 : Int32) (cast Int64 (0 : Int32)) own -- :239
  unnamed.N outside t22
  let t23 : Ptr ← load Ptr own -- :240
  let t24 : Ptr ← outside.c.place_of_stdout
  let t25 : Ptr ← load Ptr t24
  unnamed.N outside (cast Int64 (t23 == t25))
  let t26 : Ptr ← outside.c.place_of_stderr -- :241
  let t27 : Ptr ← load Ptr t26
  let t28 : Int64 ← outside.openssl.BIO_ctrl bio (106 : Int32) (cast Int64 (7 : Int32)) t27
  unnamed.N outside t28
  let t29 : Int64 ← outside.openssl.BIO_ctrl bio (8 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :242
  unnamed.N outside (cast Int64 (cast Int32 t29))
  let t30 : Int64 ← outside.openssl.BIO_ctrl bio (107 : Int32) (cast Int64 (0 : Int32)) own -- :243
  unnamed.N outside t30
  let from_244 : Unit ← unnamed.Print.from_244 outside bio own -- :244
  return from_244

/-- `calls`, openssl/bio.cc:292 -/
def calls_2 (outside : Outside) : M Unit := do
  unnamed.Memory outside -- :293
  unnamed.Places outside -- :294
  unnamed.Own outside -- :295
  unnamed.Print outside -- :296

/-- `(anonymous namespace)::Ctrl`, openssl/bio.cc:165 -/
def unnamed.Ctrl (outside : Outside) (bio : Ptr) (command : Int32) (number : Int64) (place : Ptr) : M Int64 := do
  let mut bio' : Ptr := bio
  let mut command' : Int32 := command
  let mut number' : Int64 := number
  let mut place' : Ptr := place
  unnamed.S outside (Ptr.to 24 0) -- :166
  unnamed.N outside (cast Int64 command') -- :167
  unnamed.N outside number' -- :168
  unnamed.N outside (cast Int64 (place' == Ptr.null)) -- :169
  let t1 : Int32 ← outside.openssl.BIO_get_init bio' -- :170
  unnamed.N outside (cast Int64 t1)
  return (cast Int64 (77 : Int32)) -- :171

/-- `(anonymous namespace)::Puts`, openssl/bio.cc:164 -/
def unnamed.Puts (unnamed' : Ptr) (unnamed'3 : Ptr) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let mut unnamed'4 : Ptr := unnamed'3
  return (5 : Int32) -- :164

/-- `(anonymous namespace)::Gets`, openssl/bio.cc:158 -/
def unnamed.Gets (outside : Outside) (unnamed' : Ptr) (to : Ptr) (size : Int32) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let mut to' : Ptr := to
  let mut size' : Int32 := size
  unnamed.S outside (Ptr.to 25 0) -- :159
  unnamed.N outside (cast Int64 size') -- :160
  let t1 : Ptr ← forward to' (toInt (0 : Int32)) 1 -- :161
  let t2 : Int8 := (cast Int8 (0 : Int32))
  store t1 t2
  return (0 : Int32) -- :162

/-- `(anonymous namespace)::Read`, openssl/bio.cc:152 -/
def unnamed.Read (outside : Outside) (bio : Ptr) (to : Ptr) (size : Int32) : M Int32 := do
  let mut bio' : Ptr := bio
  let mut to' : Ptr := to
  let mut size' : Int32 := size
  unnamed.S outside (Ptr.to 26 0) -- :153
  unnamed.N outside (cast Int64 size') -- :154
  let t1 : Ptr ← forward to' (toInt (0 : Int32)) 1 -- :155
  let t2 : Int8 := (97 : Int8)
  store t1 t2
  let t3 : Ptr ← outside.openssl.BIO_get_data bio' -- :156
  let mut t4 : Int32 := (default : Int32)
  if (t3 == bio') then
    t4 := (1 : Int32)
  else
    let t5 : Int32 ← negate (1 : Int32)
    t4 := t5
  let t6 : Int32 := t4
  return t6

/-- `(anonymous namespace)::Write`, openssl/bio.cc:146 -/
def unnamed.Write (outside : Outside) (unnamed' : Ptr) (data : Ptr) (size : Int32) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let mut data' : Ptr := data
  let mut size' : Int32 := size
  unnamed.S outside (Ptr.to 27 0) -- :147
  unnamed.N outside (cast Int64 size') -- :148
  let t1 : Ptr ← forward data' (toInt (0 : Int32)) 1 -- :149
  let t2 : Int8 ← load Int8 t1
  unnamed.N outside (cast Int64 t2)
  let t3 : Int32 ← sub size' (1 : Int32) -- :150
  return t3

/-- `(anonymous namespace)::Destroy`, openssl/bio.cc:141 -/
def unnamed.Destroy (outside : Outside) (bio : Ptr) : M Int32 := do
  let mut bio' : Ptr := bio
  unnamed.S outside (Ptr.to 28 0) -- :142
  let t1 : Ptr ← outside.openssl.BIO_get_data bio' -- :143
  unnamed.N outside (cast Int64 (t1 == bio'))
  return (1 : Int32) -- :144

/-- `(anonymous namespace)::Odd`, openssl/bio.cc:140 -/
def unnamed.Odd (unnamed' : Ptr) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let t1 : Int32 ← negate (1 : Int32) -- :140
  return t1

/-- `(anonymous namespace)::Refuse`, openssl/bio.cc:139 -/
def unnamed.Refuse (unnamed' : Ptr) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  return (0 : Int32) -- :139

/-- `(anonymous namespace)::Create`, openssl/bio.cc:130 -/
def unnamed.Create (outside : Outside) (bio : Ptr) : M Int32 := do
  let mut bio' : Ptr := bio
  unnamed.S outside (Ptr.to 29 0) -- :131
  let t1 : Int32 ← outside.openssl.BIO_get_init bio' -- :132
  unnamed.N outside (cast Int64 t1)
  let t2 : Int32 ← outside.openssl.BIO_get_shutdown bio' -- :133
  unnamed.N outside (cast Int64 t2)
  let t3 : Ptr ← outside.openssl.BIO_get_data bio' -- :134
  unnamed.N outside (cast Int64 (t3 == Ptr.null))
  outside.openssl.BIO_set_data bio' bio' -- :135
  outside.openssl.BIO_set_init bio' (1 : Int32) -- :136
  return (1 : Int32) -- :137

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Int32) (a1 : Int32) (a2 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Int32_Int32_Ptr_Int32 f a0 a1 a2)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32_Int32_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Int32) (a2 : Int32) (a3 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32_Int32_Ptr_Int32 f a0 a1 a2 a3)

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
  if f == Ptr.code 9 then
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

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) : M Int32 := do
  if f == Ptr.code 5 then
    return (← unnamed.Destroy outside a0)
  if f == Ptr.code 6 then
    return (← unnamed.Refuse a0)
  if f == Ptr.code 7 then
    return (← unnamed.Odd a0)
  if f == Ptr.code 8 then
    return (← unnamed.Create outside a0)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32 f a0)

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
    place_of_stderr := c.place_of_stderr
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
    BIO_set_flags := openssl.BIO_set_flags
    BIO_set_init := openssl.BIO_set_init
    BIO_set_shutdown := openssl.BIO_set_shutdown
    BIO_write := openssl.BIO_write
    ERR_new := openssl.ERR_new
    ERR_print_errors := openssl.ERR_print_errors
    ERR_print_errors_cb := openssl.ERR_print_errors_cb
    ERR_set_debug := openssl.ERR_set_debug
    ERR_set_error := openssl.ERR_set_error }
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
  " memory 1 0 0 1 1 0 1 0 1 3 4 0 7 0 1 1 7 61626364656667 1 7 1 0 0 0 -1 0 1 1 0 0 1 1 0 1 0 1 2 0 2 0 1 1 2 6869 1 2 1 1 0 1 1 1 1",
  " only to read -1 0 4 0 1 1 4 74657874 1 4 1 1 0 4 0 1 1 4 74657874 1 4 1 (1000007E)",
  " -1 1 0 0 1 1 0 1 0 1 1 1 0 0 1 1 0 1 0 1 (1000007E)",
  " -1 0 3 0 1 1 3 746578 1 3 1 1 0 3 0 1 1 3 746578 1 3 1 (1000007E)",
  " 1 (100C0102)",
  " places 10 3 3 7 0 0 0 10 0 10 10 0 1 -1 10 0 1 -1 10 0 1 7 7 3 0 2 2 8 0",
  " 8 3233343536373839 0 8 0 1 1 8 3233343536373839 1 8 0 0",
  " 5 1 0 4 0 1 1 4 37383978 1 4 1 2 1 0 4 0 1 1 4 37383978 1 4 1",
  " places 3 3 7 0 0 0 10 0 10 10 0 1 -1 10 0 1 -1 10 0 1 7 7 3 0 2 2 8 0",
  " 8 3233343536373839 0 8 0 1 1 8 3233343536373839 1 8 1 2",
  " 5 -1 0 5 0 1 1 5 3536373839 1 5 1 2 1 0 10 0 1 1 10 30313233343536373839 1 10 1 (1000007E)",
  " room 1 1 1 0 1 1 1 4 0 1 2 4 1 2 4 4 1 3 7 12 0 1 8 12 1 50 58 80 0 20 78 80 1 300 378 508 0 5 383 508 1 -1 0 (100C0102)",
  " 4 1 0 383 380 0 3 0 0 1 3 747474 1 3 0 3",
  " own 1 -2 -2 -2 (10000079) (10000079) (10000079)",
  " 1 1 1 1 1 1 1 1 (100C0105)",
  " 1 0 0 -1 destroy 1 (10000078)",
  " 1 create 0 1 1 write 3 97 2 0 ctrl 10 0 1 1 77 ctrl 1 0 1 1 77 -1 ctrl 10 0 1 0 77 0 destroy 1 (10000078)",
  " print 13 0 0 13 0 1 1 13 20202034327c616220207c6666 1 13 1",
  " to a file",
  " 11 0 1 0 0 1 0 -1 -1 0 1 1 1 1 1 1 1",
  " none 1 (80000002 calling fopen(/nowhere/at/all, r)) (10000080)",
  " 1 (80000002 calling fopen(/nowhere/at/all, w)) (10000080)",
  " 1 (80000002 calling fopen(/nowhere/at/all, a+)) (10000080)",
  " 1 (80000002 calling fopen(/nowhere/at/all, rb)) (10000080)",
  " 1 (80000016 calling fopen(/nowhere/at/all, q)) (10080002)",
  " 1 (80000016 calling fopen(/nowhere/at/all, )) (10080002)",
  " errors:error:03000065:digital envelope routines:function:different key types:file:1:1",
  ":error:03000066:digital envelope routines:function:reason(102):file:2:2",
  ":error:03000067:digital envelope routines:function:missing parameters:file:3:3",
  "",
  " (03000066 2) (03000067 3) (1000007E)",
  " another file 0 0 (80000002 calling fopen(/nowhere/at/all, r)) (10080002)",
  " 0 0 (80000002 calling fopen(/nowhere/at/all, w)) (10080002)",
  " 0 0 (80000002 calling fopen(/nowhere/at/all, a)) (10080002)",
  " 0 0 (80000002 calling fopen(/nowhere/at/all, r+)) (10080002)",
  " 0 1 (80000002 calling fopen(/nowhere/at/all, a+)) (10080002)",
  " 0 0 (10000065)",
  " 0 1 (10000065)",
  " filters 0 0 0 0"]

/-- spec 021 FR25: what the same calls print here is what they print in the release. -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.BioTest
