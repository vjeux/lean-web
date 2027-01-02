import NodeHost.Printed

/-! `crates/node-source/tests/openssl/errors.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.ErrorsTest

open Node.Cpp

section
variable [Surroundings]

/-- The place of `ossl_param_st::data`. -/
@[simp] abbrev at_ossl_param_st_data : Nat := 16

/-- The place of `ossl_param_st::data_size`. -/
@[simp] abbrev at_ossl_param_st_data_size : Nat := 24

/-- The place of `ossl_param_st::data_type`. -/
@[simp] abbrev at_ossl_param_st_data_type : Nat := 8

/-- The place of `ossl_param_st::key`. -/
@[simp] abbrev at_ossl_param_st_key : Nat := 0

/-- The place of `ossl_param_st::return_size`. -/
@[simp] abbrev at_ossl_param_st_return_size : Nat := 32

/-- How many bytes a `ossl_param_st` has. -/
@[simp] abbrev size_of_ossl_param_st : Nat := 40

/-- How many bytes a `std::initializer_list<const char *>` has. -/
@[simp] abbrev size_of_std_initializer_list : Nat := 16

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- How many bytes a `std::initializer_list<unsigned long>` has. -/
@[simp] abbrev size_of_std_initializer_list_unsigned_long : Nat := 16

/-- What is called here and stands elsewhere, of `c`. -/
structure OutsideC where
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
  /-- `CRYPTO_clear_free` -/
  CRYPTO_clear_free : Ptr → UInt64 → Ptr → Int32 → M Unit
  /-- `CRYPTO_free` -/
  CRYPTO_free : Ptr → Ptr → Int32 → M Unit
  /-- `CRYPTO_malloc` -/
  CRYPTO_malloc : UInt64 → Ptr → Int32 → M Ptr
  /-- `CRYPTO_memcmp` -/
  CRYPTO_memcmp : Ptr → Ptr → UInt64 → M Int32
  /-- `CRYPTO_memdup` -/
  CRYPTO_memdup : Ptr → UInt64 → Ptr → Int32 → M Ptr
  /-- `CRYPTO_realloc` -/
  CRYPTO_realloc : Ptr → UInt64 → Ptr → Int32 → M Ptr
  /-- `CRYPTO_secure_allocated` -/
  CRYPTO_secure_allocated : Ptr → M Int32
  /-- `CRYPTO_secure_clear_free` -/
  CRYPTO_secure_clear_free : Ptr → UInt64 → Ptr → Int32 → M Unit
  /-- `CRYPTO_secure_malloc_initialized` -/
  CRYPTO_secure_malloc_initialized : M Int32
  /-- `CRYPTO_secure_zalloc` -/
  CRYPTO_secure_zalloc : UInt64 → Ptr → Int32 → M Ptr
  /-- `CRYPTO_zalloc` -/
  CRYPTO_zalloc : UInt64 → Ptr → Int32 → M Ptr
  /-- `ERR_clear_error` -/
  ERR_clear_error : M Unit
  /-- `ERR_error_string_n` -/
  ERR_error_string_n : UInt64 → Ptr → UInt64 → M Unit
  /-- `ERR_get_error` -/
  ERR_get_error : M UInt64
  /-- `ERR_lib_error_string` -/
  ERR_lib_error_string : UInt64 → M Ptr
  /-- `ERR_new` -/
  ERR_new : M Unit
  /-- `ERR_peek_error` -/
  ERR_peek_error : M UInt64
  /-- `ERR_peek_last_error` -/
  ERR_peek_last_error : M UInt64
  /-- `ERR_pop_to_mark` -/
  ERR_pop_to_mark : M Int32
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit
  /-- `ERR_reason_error_string` -/
  ERR_reason_error_string : UInt64 → M Ptr
  /-- `ERR_set_debug` -/
  ERR_set_debug : Ptr → Int32 → Ptr → M Unit
  /-- `ERR_set_error` -/
  ERR_set_error : Int32 → Int32 → Ptr → Ptr → M Unit
  /-- `ERR_set_mark` -/
  ERR_set_mark : M Int32
  /-- `OBJ_length` -/
  OBJ_length : Ptr → M UInt64
  /-- `OBJ_nid2ln` -/
  OBJ_nid2ln : Int32 → M Ptr
  /-- `OBJ_nid2obj` -/
  OBJ_nid2obj : Int32 → M Ptr
  /-- `OBJ_nid2sn` -/
  OBJ_nid2sn : Int32 → M Ptr
  /-- `OBJ_obj2nid` -/
  OBJ_obj2nid : Ptr → M Int32
  /-- `OBJ_obj2txt` -/
  OBJ_obj2txt : Ptr → Int32 → Ptr → Int32 → M Int32
  /-- `OBJ_sn2nid` -/
  OBJ_sn2nid : Ptr → M Int32
  /-- `OPENSSL_cleanse` -/
  OPENSSL_cleanse : Ptr → UInt64 → M Unit
  /-- `OSSL_PARAM_construct_end` -/
  OSSL_PARAM_construct_end : Ptr → M Unit
  /-- `OSSL_PARAM_construct_int` -/
  OSSL_PARAM_construct_int : Ptr → Ptr → Ptr → M Unit
  /-- `OSSL_PARAM_construct_octet_string` -/
  OSSL_PARAM_construct_octet_string : Ptr → Ptr → Ptr → UInt64 → M Unit
  /-- `OSSL_PARAM_construct_size_t` -/
  OSSL_PARAM_construct_size_t : Ptr → Ptr → Ptr → M Unit
  /-- `OSSL_PARAM_construct_uint32` -/
  OSSL_PARAM_construct_uint32 : Ptr → Ptr → Ptr → M Unit
  /-- `OSSL_PARAM_construct_uint64` -/
  OSSL_PARAM_construct_uint64 : Ptr → Ptr → Ptr → M Unit
  /-- `OSSL_PARAM_construct_utf8_string` -/
  OSSL_PARAM_construct_utf8_string : Ptr → Ptr → Ptr → UInt64 → M Unit
  /-- `OSSL_PARAM_locate_const` -/
  OSSL_PARAM_locate_const : Ptr → Ptr → M Ptr
  /-- `OSSL_PARAM_modified` -/
  OSSL_PARAM_modified : Ptr → M Int32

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
  Node.Cpp.text 1 "memory",
  Node.Cpp.text 1 "crates/node-source/tests/openssl/errors.cc",
  Node.Cpp.text 1 "ab",
  Node.Cpp.text 1 "ac",
  Node.Cpp.text 1 "abc",
  Node.Cpp.text 1 "word",
  Node.Cpp.text 1 "parameters",
  Node.Cpp.text 1 "int",
  Node.Cpp.text 1 "size",
  Node.Cpp.text 1 "small",
  Node.Cpp.text 1 "large",
  Node.Cpp.text 1 "text",
  Node.Cpp.text 1 "part",
  Node.Cpp.text 1 "bytes",
  Node.Cpp.text 1 "none",
  Node.Cpp.text 1 "no text",
  Node.Cpp.text 1 "INT",
  Node.Cpp.text 1 "nope",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 "SHA256",
  Node.Cpp.text 1 "sha256",
  Node.Cpp.text 1 "RSA-SHA256",
  Node.Cpp.text 1 "prime256v1",
  Node.Cpp.text 1 "UNDEF",
  Node.Cpp.text 1 "CN",
  Node.Cpp.text 1 "object",
  Node.Cpp.text 1 "?",
  Node.Cpp.text 1 "room",
  Node.Cpp.text 1 "(unknown function)",
  Node.Cpp.text 1 "printed",
  Node.Cpp.text 1 "file.c",
  Node.Cpp.text 1 "a_function",
  Node.Cpp.text 1 "%s and %d",
  Node.Cpp.text 1 "a text",
  Node.Cpp.text 1 "other.c",
  Node.Cpp.text 1 "marks",
  Node.Cpp.text 1 "error %lx",
  Node.Cpp.text 1 "|",
  Node.Cpp.text 1 "[%d]%.*s|",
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
  outside.openssl.ERR_print_errors_cb (Ptr.code 1) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 39 0) t1

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 47 0) t1

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 46 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 45 0) t2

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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 40 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 41 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 18 0) else (Ptr.to 43 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 42 0) t15
  return (1 : Int32) -- :27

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
    let t6 : Int32 ← outside.c.printf (Ptr.to 44 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 43 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

/-- `std::initializer_list::begin`, initializer_list:83 -/
def std.initializer_list.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Ptr") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_unsigned_long.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "UInt64") this)

/-- `ERR_GET_LIB`, openssl/err.h:243 -/
def ERR_GET_LIB (errcode : UInt64) : M Int32 := do
  let mut errcode' : UInt64 := errcode
  if ((errcode' &&& (cast UInt64 ((cast UInt32 (2147483647 : Int32)) + (cast UInt32 (1 : Int32))))) != (cast UInt64 (0 : Int32))) then -- :245
    return (2 : Int32) -- :246
  let t1 : UInt64 ← shiftRight errcode' (23 : Int64) -- :247
  return (cast Int32 (t1 &&& (cast UInt64 (255 : Int32))))

/-- `ERR_GET_REASON`, openssl/err.h:257 -/
def ERR_GET_REASON (errcode : UInt64) : M Int32 := do
  let mut errcode' : UInt64 := errcode
  if ((errcode' &&& (cast UInt64 ((cast UInt32 (2147483647 : Int32)) + (cast UInt32 (1 : Int32))))) != (cast UInt64 (0 : Int32))) then -- :259
    return (cast Int32 (errcode' &&& (cast UInt64 (cast UInt32 (2147483647 : Int32))))) -- :260
  return (cast Int32 (errcode' &&& (cast UInt64 (8388607 : Int32)))) -- :261

/-- `(anonymous namespace)::Print`, openssl/errors.cc:12 -/
def unnamed.Print (outside : Outside) (line : Ptr) (size : UInt64) (data : Ptr) : M Int32 := do
  let mut line' : Ptr := line
  let mut size' : UInt64 := size
  let mut data' : Ptr := data
  let t1 : Ptr ← Library.strchr line' (cast Int32 (58 : Int8)) -- :13
  let mut colon : Ptr := t1
  let t2 : Int ← Node.Cpp.distance colon line' 1 -- :14
  let t3 : Int ← Node.Cpp.distance colon line' 1
  let t4 : Ptr ← alloc 24
  store t4 (cast Int32 (ofInt t2 : Int64))
  store (t4 +ₚ 8) (cast Int32 ((size' - (cast UInt64 (ofInt t3 : Int64))) - (cast UInt64 (1 : Int32))))
  store (t4 +ₚ 16) colon
  let t5 : Int32 ← outside.c.printf (Ptr.to 38 0) t4
  return (if (data' == Ptr.null) then (1 : Int32) else (0 : Int32)) -- :15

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

/-- `(anonymous namespace)::Marks`, openssl/errors.cc:39 -/
def unnamed.Marks (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 35 0) -- :40
  let t1 : Int32 ← outside.openssl.ERR_set_mark -- :41
  unnamed.N outside (cast Int64 t1)
  let t2 : Int32 ← outside.openssl.ERR_pop_to_mark -- :42
  unnamed.N outside (cast Int64 t2)
  outside.openssl.ERR_new -- :43
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (43 : Int32) (Ptr.to 28 0)
  let t3 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (6 : Int32) (100 : Int32) Ptr.null t3
  let t4 : Int32 ← outside.openssl.ERR_set_mark -- :44
  unnamed.N outside (cast Int64 t4)
  let t5 : UInt64 ← outside.openssl.ERR_peek_error -- :45
  unnamed.N outside (cast Int64 t5)
  let t6 : UInt64 ← outside.openssl.ERR_peek_last_error -- :46
  unnamed.N outside (cast Int64 t6)
  let t7 : Int32 ← outside.openssl.ERR_set_mark -- :47
  unnamed.N outside (cast Int64 t7)
  outside.openssl.ERR_new -- :48
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (48 : Int32) (Ptr.to 28 0)
  let t8 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (57 : Int32) (101 : Int32) Ptr.null t8
  outside.openssl.ERR_new -- :49
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (49 : Int32) (Ptr.to 28 0)
  let t9 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (57 : Int32) (102 : Int32) Ptr.null t9
  let t10 : Int32 ← outside.openssl.ERR_pop_to_mark -- :50
  unnamed.N outside (cast Int64 t10)
  let t11 : UInt64 ← outside.openssl.ERR_peek_last_error -- :51
  unnamed.N outside (cast Int64 t11)
  outside.openssl.ERR_new -- :52
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (52 : Int32) (Ptr.to 28 0)
  let t12 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (57 : Int32) (102 : Int32) Ptr.null t12
  let t13 : UInt64 ← outside.openssl.ERR_peek_last_error -- :53
  unnamed.N outside (cast Int64 t13)
  let t14 : Int32 ← outside.openssl.ERR_pop_to_mark -- :54
  unnamed.N outside (cast Int64 t14)
  let t15 : UInt64 ← outside.openssl.ERR_peek_last_error -- :55
  unnamed.N outside (cast Int64 t15)
  let t16 : Int32 ← outside.openssl.ERR_pop_to_mark -- :56
  unnamed.N outside (cast Int64 t16)
  let t17 : UInt64 ← outside.openssl.ERR_peek_last_error -- :57
  unnamed.N outside (cast Int64 t17)
  unnamed.End outside -- :58

/-- `(anonymous namespace)::Memory`, openssl/errors.cc:163 -/
def unnamed.Memory (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 0 0) -- :164
  let t1 : Ptr ← outside.openssl.CRYPTO_malloc (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (165 : Int32) -- :165
  unnamed.N outside (cast Int64 (t1 == Ptr.null))
  let t2 : Ptr ← outside.openssl.CRYPTO_zalloc (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (166 : Int32) -- :166
  unnamed.N outside (cast Int64 (t2 == Ptr.null))
  let t3 : Ptr ← outside.openssl.CRYPTO_memdup (Ptr.to 2 0) (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (167 : Int32) -- :167
  unnamed.N outside (cast Int64 (t3 == Ptr.null))
  let t4 : Ptr ← outside.openssl.CRYPTO_memdup Ptr.null (cast UInt64 (3 : Int32)) (Ptr.to 1 0) (168 : Int32) -- :168
  unnamed.N outside (cast Int64 (t4 == Ptr.null))
  let t5 : Ptr ← outside.openssl.CRYPTO_realloc Ptr.null (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (169 : Int32) -- :169
  unnamed.N outside (cast Int64 (t5 == Ptr.null))
  let t6 : Ptr ← outside.openssl.CRYPTO_malloc (cast UInt64 (4 : Int32)) (Ptr.to 1 0) (170 : Int32) -- :170
  let t7 : Ptr ← outside.openssl.CRYPTO_realloc t6 (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (170 : Int32)
  unnamed.N outside (cast Int64 (t7 == Ptr.null))
  let t8 : Ptr ← outside.openssl.CRYPTO_secure_zalloc (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (171 : Int32) -- :171
  unnamed.N outside (cast Int64 (t8 == Ptr.null))
  let t9 : Int32 ← outside.openssl.CRYPTO_memcmp (Ptr.to 2 0) (Ptr.to 2 0) (cast UInt64 (2 : Int32)) -- :172
  unnamed.N outside (cast Int64 t9)
  let t10 : Int32 ← outside.openssl.CRYPTO_memcmp (Ptr.to 2 0) (Ptr.to 3 0) (cast UInt64 (2 : Int32)) -- :173
  unnamed.N outside (cast Int64 (t10 != (0 : Int32)))
  let t11 : Int32 ← outside.openssl.CRYPTO_memcmp (Ptr.to 2 0) (Ptr.to 3 0) (cast UInt64 (1 : Int32)) -- :174
  unnamed.N outside (cast Int64 t11)
  let t12 : Int32 ← outside.openssl.CRYPTO_memcmp (Ptr.to 2 0) (Ptr.to 3 0) (cast UInt64 (0 : Int32)) -- :175
  unnamed.N outside (cast Int64 t12)
  let t13 : Int32 ← outside.openssl.CRYPTO_secure_malloc_initialized -- :176
  unnamed.N outside (cast Int64 t13)
  let t14 : Ptr ← outside.openssl.CRYPTO_secure_zalloc (cast UInt64 (10 : Int32)) (Ptr.to 1 0) (177 : Int32) -- :177
  let mut p : Ptr := t14
  let t15 : Int32 ← outside.openssl.CRYPTO_secure_allocated p -- :178
  unnamed.N outside (cast Int64 t15)
  outside.openssl.CRYPTO_secure_clear_free p (cast UInt64 (10 : Int32)) (Ptr.to 1 0) (179 : Int32) -- :179
  let t16 : Ptr ← outside.openssl.CRYPTO_malloc (cast UInt64 (3 : Int32)) (Ptr.to 1 0) (180 : Int32) -- :180
  outside.openssl.CRYPTO_clear_free t16 (cast UInt64 (3 : Int32)) (Ptr.to 1 0) (180 : Int32)
  outside.openssl.CRYPTO_clear_free Ptr.null (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (181 : Int32) -- :181
  let t17 : Ptr ← outside.openssl.CRYPTO_memdup (Ptr.to 4 0) (cast UInt64 (4 : Int32)) (Ptr.to 1 0) (182 : Int32) -- :182
  let mut copy_ : Ptr := t17
  let t18 : Ptr ← outside.openssl.CRYPTO_realloc copy_ (cast UInt64 (8 : Int32)) (Ptr.to 1 0) (183 : Int32) -- :183
  let t19 : Ptr := t18
  copy_ := t19
  unnamed.S outside copy_ -- :184
  outside.openssl.OPENSSL_cleanse copy_ (cast UInt64 (2 : Int32)) -- :185
  let t20 : Ptr ← forward copy_ (toInt (0 : Int32)) 1 -- :186
  let t21 : Int8 ← load Int8 t20
  unnamed.N outside (cast Int64 t21)
  let t22 : Ptr ← forward copy_ (toInt (2 : Int32)) 1 -- :187
  let t23 : Int8 ← load Int8 t22
  unnamed.N outside (cast Int64 t23)
  outside.openssl.CRYPTO_free copy_ (Ptr.to 1 0) (188 : Int32) -- :188
  unnamed.End outside -- :189

/-- `(anonymous namespace)::Objects`, openssl/errors.cc:98 :117 -/
def unnamed.Objects.loop_117 (outside : Outside) (own : Ptr) (room : Int32) (numbers₀ : Int32) : M Int32 := do
  let mut numbers : Int32 := numbers₀
  for _ in Rounds.mk do -- :117
    if !(decide (numbers < (2 : Int32))) then
      break
    let out'4 : Ptr ← alloc 80 -- :118
    copy 2 out'4 (Ptr.to 26 0)
    zero 78 (out'4 +ₚ 2)
    let t30 : Int32 ← outside.openssl.OBJ_obj2txt out'4 room own numbers -- :119
    unnamed.N outside (cast Int64 t30)
    unnamed.S outside out'4 -- :120
    let t31 : Int32 := numbers
    let t32 : Int32 ← add t31 (1 : Int32)
    let t33 : Int32 := t32
    numbers := t33
  return numbers

/-- `(anonymous namespace)::Objects`, openssl/errors.cc:98 :116 -/
def unnamed.Objects.loop_116 (outside : Outside) (own : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :116
    if !(begin2 != end2) then
      break
    let t29 : Int32 ← load Int32 begin2
    let mut room : Int32 := t29
    let mut numbers : Int32 := (0 : Int32) -- :117
    let loop_117 : Int32 ← unnamed.Objects.loop_117 outside own room numbers -- :117
    numbers := loop_117
    let t34 : Ptr := begin2
    let t35 : Ptr ← forward t34 1 4
    let t36 : Ptr := t35
    begin2 := t36
  return begin2

/-- `(anonymous namespace)::Objects`, openssl/errors.cc:98 :104 -/
def unnamed.Objects.loop_104 (outside : Outside) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :104
    if !(begin1' != end1') then
      break
    let t15 : Int32 ← load Int32 begin1'
    let mut n : Int32 := t15
    unnamed.S outside (Ptr.to 25 0) -- :105
    unnamed.N outside (cast Int64 n) -- :106
    let t16 : Ptr ← outside.openssl.OBJ_nid2obj n -- :107
    let mut own : Ptr := t16
    let t17 : Ptr ← outside.openssl.OBJ_nid2obj n -- :108
    unnamed.N outside (cast Int64 (own == t17))
    unnamed.N outside (cast Int64 (own == Ptr.null)) -- :109
    let t18 : Ptr ← outside.openssl.OBJ_nid2sn n -- :110
    unnamed.S outside t18
    let t19 : Ptr ← outside.openssl.OBJ_nid2ln n -- :111
    unnamed.S outside t19
    unnamed.End outside -- :112
    if (own == Ptr.null) then -- :113
      let t20 : Ptr := begin1'
      let t21 : Ptr ← forward t20 1 4
      let t22 : Ptr := t21
      begin1' := t22
      continue
    let t23 : Int32 ← outside.openssl.OBJ_obj2nid own -- :114
    unnamed.N outside (cast Int64 t23)
    let t24 : UInt64 ← outside.openssl.OBJ_length own -- :115
    unnamed.N outside (cast Int64 t24)
    let t25 : Ptr ← alloc size_of_std_initializer_list_int -- :116
    let t26 : Ptr ← alloc 12
    store t26 (80 : Int32)
    store (t26 +ₚ 4) (10 : Int32)
    store (t26 +ₚ 8) (1 : Int32)
    store t25 t26
    store (t25 +ₚ 8) (3 : UInt64)
    let range2 : Ptr := t25
    let t27 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t27
    let t28 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t28
    let loop_116 : Ptr ← unnamed.Objects.loop_116 outside own begin2 end2 -- :116
    begin2 := loop_116
    let t37 : Int32 ← outside.openssl.OBJ_obj2txt Ptr.null (0 : Int32) own (1 : Int32) -- :123
    unnamed.N outside (cast Int64 t37)
    unnamed.End outside -- :124
    let t38 : Ptr := begin1'
    let t39 : Ptr ← forward t38 1 4
    let t40 : Ptr := t39
    begin1' := t40
  return begin1'

/-- `(anonymous namespace)::Objects`, openssl/errors.cc:98 :99 -/
def unnamed.Objects.loop_99 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :99
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut name : Ptr := t5
    unnamed.S outside name -- :100
    let t6 : Int32 ← outside.openssl.OBJ_sn2nid name -- :101
    unnamed.N outside (cast Int64 t6)
    unnamed.End outside -- :102
    let t7 : Ptr := begin1
    let t8 : Ptr ← forward t7 1 8
    let t9 : Ptr := t8
    begin1 := t9
  return begin1

/-- `(anonymous namespace)::Objects`, openssl/errors.cc:98 -/
def unnamed.Objects (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :99
  let t2 : Ptr ← alloc 64
  store t2 (Ptr.to 19 0)
  store (t2 +ₚ 8) (Ptr.to 20 0)
  store (t2 +ₚ 16) (Ptr.to 21 0)
  store (t2 +ₚ 24) (Ptr.to 22 0)
  store (t2 +ₚ 32) (Ptr.to 17 0)
  store (t2 +ₚ 40) (Ptr.to 18 0)
  store (t2 +ₚ 48) (Ptr.to 23 0)
  store (t2 +ₚ 56) (Ptr.to 24 0)
  store t1 t2
  store (t1 +ₚ 8) (8 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_99 : Ptr ← unnamed.Objects.loop_99 outside begin1 end1 -- :99
  begin1 := loop_99
  let t10 : Ptr ← alloc size_of_std_initializer_list_int -- :104
  let t11 : Ptr ← alloc 36
  let t12 : Int32 ← negate (1 : Int32)
  store t11 t12
  store (t11 +ₚ 4) (0 : Int32)
  store (t11 +ₚ 8) (1 : Int32)
  store (t11 +ₚ 12) (6 : Int32)
  store (t11 +ₚ 16) (13 : Int32)
  store (t11 +ₚ 20) (672 : Int32)
  store (t11 +ₚ 24) (714 : Int32)
  store (t11 +ₚ 28) (1019 : Int32)
  store (t11 +ₚ 32) (5000 : Int32)
  store t10 t11
  store (t10 +ₚ 8) (9 : UInt64)
  let range1' : Ptr := t10
  let t13 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t13
  let t14 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t14
  let loop_104 : Ptr ← unnamed.Objects.loop_104 outside begin1' end1' -- :104
  begin1' := loop_104
  return ()

/-- `(anonymous namespace)::Parameters`, openssl/errors.cc:128 :147 -/
def unnamed.Parameters.loop_147 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :147
    if !(begin1 != end1) then
      break
    let own : Ptr := begin1
    let t2 : Ptr ← load Ptr (own +ₚ at_ossl_param_st_key) -- :148
    unnamed.S outside t2
    let t3 : UInt32 ← load UInt32 (own +ₚ at_ossl_param_st_data_type) -- :149
    unnamed.N outside (cast Int64 t3)
    let t4 : UInt64 ← load UInt64 (own +ₚ at_ossl_param_st_data_size) -- :150
    unnamed.N outside (cast Int64 t4)
    let t5 : UInt64 ← load UInt64 (own +ₚ at_ossl_param_st_return_size) -- :151
    unnamed.N outside (cast Int64 t5)
    let t6 : Ptr ← load Ptr (own +ₚ at_ossl_param_st_data) -- :152
    unnamed.N outside (cast Int64 (t6 == Ptr.null))
    let t7 : Ptr := begin1
    let t8 : Ptr ← forward t7 1 40
    let t9 : Ptr := t8
    begin1 := t9
  return begin1

/-- `(anonymous namespace)::Parameters`, openssl/errors.cc:128 :155 -/
def unnamed.Parameters.loop_155 (outside : Outside) (all : Ptr) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :155
    if !(begin1' != end1') then
      break
    let t15 : Ptr ← load Ptr begin1'
    let mut name : Ptr := t15
    let t16 : Ptr ← outside.openssl.OSSL_PARAM_locate_const all name -- :156
    let mut own' : Ptr := t16
    let mut t17 : Int64 := (default : Int64) -- :157
    if (own' == Ptr.null) then
      let t18 : Int32 ← negate (1 : Int32)
      t17 := (cast Int64 t18)
    else
      let t19 : Int ← Node.Cpp.distance own' all 40
      t17 := (ofInt t19 : Int64)
    let t20 : Int64 := t17
    unnamed.N outside t20
    let t21 : Ptr := begin1'
    let t22 : Ptr ← forward t21 1 8
    let t23 : Ptr := t22
    begin1' := t23
  return begin1'

/-- `(anonymous namespace)::Parameters`, openssl/errors.cc:128 -/
def unnamed.Parameters (outside : Outside) : M Unit := do
  let n : Ptr ← alloc 4 -- :129
  store n (3 : Int32)
  let size : Ptr ← alloc 8 -- :130
  store size (cast UInt64 (4 : Int32))
  let small : Ptr ← alloc 4 -- :131
  store small (cast UInt32 (5 : Int32))
  let large : Ptr ← alloc 8 -- :132
  store large (cast UInt64 (6 : Int32))
  let word : Ptr ← alloc 5 -- :133
  copy 5 word (Ptr.to 5 0)
  unnamed.S outside (Ptr.to 6 0) -- :134
  let all : Ptr ← alloc (10 * size_of_ossl_param_st) -- :135
  outside.openssl.OSSL_PARAM_construct_int all (Ptr.to 7 0) n
  outside.openssl.OSSL_PARAM_construct_size_t (all +ₚ 40) (Ptr.to 8 0) size
  outside.openssl.OSSL_PARAM_construct_uint32 (all +ₚ 80) (Ptr.to 9 0) small
  outside.openssl.OSSL_PARAM_construct_uint64 (all +ₚ 120) (Ptr.to 10 0) large
  outside.openssl.OSSL_PARAM_construct_utf8_string (all +ₚ 160) (Ptr.to 11 0) word (cast UInt64 (0 : Int32))
  outside.openssl.OSSL_PARAM_construct_utf8_string (all +ₚ 200) (Ptr.to 12 0) word (cast UInt64 (2 : Int32))
  outside.openssl.OSSL_PARAM_construct_octet_string (all +ₚ 240) (Ptr.to 13 0) word (cast UInt64 (3 : Int32))
  outside.openssl.OSSL_PARAM_construct_octet_string (all +ₚ 280) (Ptr.to 14 0) Ptr.null (cast UInt64 (0 : Int32))
  outside.openssl.OSSL_PARAM_construct_utf8_string (all +ₚ 320) (Ptr.to 15 0) Ptr.null (cast UInt64 (0 : Int32))
  outside.openssl.OSSL_PARAM_construct_end (all +ₚ 360)
  let range1 : Ptr := all -- :147
  let mut begin1 : Ptr := range1
  let t1 : Ptr ← forward range1 (toInt (10 : Int64)) 40
  let mut end1 : Ptr := t1
  let loop_147 : Ptr ← unnamed.Parameters.loop_147 outside begin1 end1 -- :147
  begin1 := loop_147
  let t10 : Int32 ← outside.openssl.OSSL_PARAM_modified all -- :154
  unnamed.N outside (cast Int64 t10)
  let t11 : Ptr ← alloc size_of_std_initializer_list -- :155
  let t12 : Ptr ← alloc 40
  store t12 (Ptr.to 7 0)
  store (t12 +ₚ 8) (Ptr.to 11 0)
  store (t12 +ₚ 16) (Ptr.to 16 0)
  store (t12 +ₚ 24) (Ptr.to 17 0)
  store (t12 +ₚ 32) (Ptr.to 18 0)
  store t11 t12
  store (t11 +ₚ 8) (5 : UInt64)
  let range1' : Ptr := t11
  let t13 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t13
  let t14 : Ptr ← std.initializer_list.end_ range1'
  let mut end1' : Ptr := t14
  let loop_155 : Ptr ← unnamed.Parameters.loop_155 outside all begin1' end1' -- :155
  begin1' := loop_155
  let t24 : Ptr ← outside.openssl.OSSL_PARAM_locate_const Ptr.null (Ptr.to 7 0) -- :159
  unnamed.N outside (cast Int64 (t24 == Ptr.null))
  unnamed.End outside -- :160

/-- `(anonymous namespace)::Printed`, openssl/errors.cc:61 :63 -/
def unnamed.Printed.loop_63 (outside : Outside) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :63
    if !(decide (i < (2 : Int32))) then
      break
    let data : Ptr ← alloc 4 -- :64
    store data (0 : Int32)
    outside.openssl.ERR_new -- :65
    outside.openssl.ERR_set_debug (Ptr.to 30 0) (12 : Int32) (Ptr.to 31 0) -- :66
    let t1 : Ptr ← alloc 16 -- :67
    store t1 (Ptr.to 33 0)
    store (t1 +ₚ 8) (7 : Int32)
    outside.openssl.ERR_set_error (6 : Int32) (100 : Int32) (Ptr.to 32 0) t1
    outside.openssl.ERR_new -- :68
    outside.openssl.ERR_set_debug (Ptr.to 34 0) (3 : Int32) Ptr.null -- :69
    let t2 : Ptr ← alloc 0 -- :70
    outside.openssl.ERR_set_error (2 : Int32) (2 : Int32) Ptr.null t2
    outside.openssl.ERR_new -- :71
    let t3 : Int32 ← shiftLeft (2 : Int32) (18 : Int64) -- :72
    let t4 : Ptr ← alloc 0
    outside.openssl.ERR_set_error (6 : Int32) ((268 : Int32) ||| t3) Ptr.null t4
    outside.openssl.ERR_print_errors_cb (Ptr.code 0) (if (i == (0 : Int32)) then Ptr.null else data) -- :73
    unnamed.End outside -- :74
    let t6 : Int32 := i
    let t7 : Int32 ← add t6 (1 : Int32)
    let t8 : Int32 := t7
    i := t8
  return i

/-- `(anonymous namespace)::Printed`, openssl/errors.cc:61 -/
def unnamed.Printed (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 29 0) -- :62
  let mut i : Int32 := (0 : Int32) -- :63
  let loop_63 : Int32 ← unnamed.Printed.loop_63 outside i -- :63
  i := loop_63

/-- `(anonymous namespace)::Room`, openssl/errors.cc:79 :83 -/
def unnamed.Room.loop_83 (outside : Outside) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :83
    if !(decide (i ≤ (20 : Int32))) then
      break
    outside.openssl.ERR_new
    outside.openssl.ERR_set_debug (Ptr.to 1 0) (83 : Int32) (Ptr.to 28 0)
    let t3 : Ptr ← alloc 0
    outside.openssl.ERR_set_error (6 : Int32) i Ptr.null t3
    let t4 : Int32 := i
    let t5 : Int32 ← add t4 (1 : Int32)
    let t6 : Int32 := t5
    i := t6
  return i

/-- `(anonymous namespace)::Room`, openssl/errors.cc:79 :87 -/
def unnamed.Room.loop_87 (outside : Outside) (i'₀ : Int32) : M Int32 := do
  let mut i' : Int32 := i'₀
  for _ in Rounds.mk do -- :87
    if !(decide (i' ≤ (20 : Int32))) then
      break
    outside.openssl.ERR_new
    outside.openssl.ERR_set_debug (Ptr.to 1 0) (87 : Int32) (Ptr.to 28 0)
    let t9 : Ptr ← alloc 0
    outside.openssl.ERR_set_error (6 : Int32) i' Ptr.null t9
    let t10 : Int32 := i'
    let t11 : Int32 ← add t10 (1 : Int32)
    let t12 : Int32 := t11
    i' := t12
  return i'

/-- `(anonymous namespace)::Room`, openssl/errors.cc:79 :90 -/
def unnamed.Room.loop_90 (outside : Outside) (i'2₀ : Int32) : M Int32 := do
  let mut i'2 : Int32 := i'2₀
  for _ in Rounds.mk do -- :90
    if !(decide (i'2 ≤ (3 : Int32))) then
      break
    outside.openssl.ERR_new
    outside.openssl.ERR_set_debug (Ptr.to 1 0) (90 : Int32) (Ptr.to 28 0)
    let t14 : Ptr ← alloc 0
    outside.openssl.ERR_set_error (6 : Int32) i'2 Ptr.null t14
    let t15 : Int32 := i'2
    let t16 : Int32 ← add t15 (1 : Int32)
    let t17 : Int32 := t16
    i'2 := t17
  return i'2

/-- `(anonymous namespace)::Room`, openssl/errors.cc:79 -/
def unnamed.Room (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 27 0) -- :80
  outside.openssl.ERR_new -- :81
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (81 : Int32) (Ptr.to 28 0)
  let t1 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (6 : Int32) (1 : Int32) Ptr.null t1
  let t2 : Int32 ← outside.openssl.ERR_set_mark -- :82
  let mut i : Int32 := (2 : Int32) -- :83
  let loop_83 : Int32 ← unnamed.Room.loop_83 outside i -- :83
  i := loop_83
  unnamed.End outside -- :84
  outside.openssl.ERR_new -- :85
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (85 : Int32) (Ptr.to 28 0)
  let t7 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (6 : Int32) (1 : Int32) Ptr.null t7
  let t8 : Int32 ← outside.openssl.ERR_set_mark -- :86
  let mut i' : Int32 := (2 : Int32) -- :87
  let loop_87 : Int32 ← unnamed.Room.loop_87 outside i' -- :87
  i' := loop_87
  let t13 : Int32 ← outside.openssl.ERR_pop_to_mark -- :88
  unnamed.N outside (cast Int64 t13)
  unnamed.End outside -- :89
  let mut i'2 : Int32 := (1 : Int32) -- :90
  let loop_90 : Int32 ← unnamed.Room.loop_90 outside i'2 -- :90
  i'2 := loop_90
  let t18 : UInt64 ← outside.openssl.ERR_get_error -- :91
  unnamed.N outside (cast Int64 t18)
  let t19 : UInt64 ← outside.openssl.ERR_get_error -- :92
  unnamed.N outside (cast Int64 t19)
  outside.openssl.ERR_clear_error -- :93
  let t20 : UInt64 ← outside.openssl.ERR_get_error -- :94
  unnamed.N outside (cast Int64 t20)
  unnamed.End outside -- :95

/-- `(anonymous namespace)::Texts`, openssl/errors.cc:18 :29 -/
def unnamed.Texts.loop_29 (outside : Outside) (e : UInt64) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :29
    if !(begin2 != end2) then
      break
    let t17 : UInt64 ← load UInt64 begin2
    let mut room : UInt64 := t17
    let less : Ptr ← alloc 256 -- :30
    copy 2 less (Ptr.to 26 0)
    zero 254 (less +ₚ 2)
    outside.openssl.ERR_error_string_n e less room -- :31
    unnamed.S outside less -- :32
    let t18 : Ptr ← alloc 0 -- :33
    let t19 : Int32 ← outside.c.printf (Ptr.to 37 0) t18
    let t20 : Ptr := begin2
    let t21 : Ptr ← forward t20 1 8
    let t22 : Ptr := t21
    begin2 := t22
  return begin2

/-- `(anonymous namespace)::Texts`, openssl/errors.cc:18 :19 -/
def unnamed.Texts.loop_19 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :19
    if !(begin1 != end1) then
      break
    let t5 : UInt64 ← load UInt64 begin1
    let mut e : UInt64 := t5
    let t6 : Ptr ← alloc 8 -- :20
    store t6 e
    let t7 : Int32 ← outside.c.printf (Ptr.to 36 0) t6
    let t8 : Int32 ← ERR_GET_LIB e -- :21
    unnamed.N outside (cast Int64 t8)
    let t9 : Int32 ← ERR_GET_REASON e -- :22
    unnamed.N outside (cast Int64 t9)
    let t10 : Ptr ← outside.openssl.ERR_lib_error_string e -- :23
    unnamed.S outside t10
    let t11 : Ptr ← outside.openssl.ERR_reason_error_string e -- :24
    unnamed.S outside t11
    unnamed.End outside -- :25
    let out' : Ptr ← alloc 256 -- :26
    outside.openssl.ERR_error_string_n e out' (256 : UInt64) -- :27
    let t12 : UInt64 ← Library.strlen out' -- :28
    let mut whole : UInt64 := t12
    let t13 : Ptr ← alloc size_of_std_initializer_list_unsigned_long -- :29
    let t14 : Ptr ← alloc 64
    store t14 (whole + (cast UInt64 (2 : Int32)))
    store (t14 +ₚ 8) (whole + (cast UInt64 (1 : Int32)))
    store (t14 +ₚ 16) whole
    store (t14 +ₚ 24) (cast UInt64 (30 : Int32))
    store (t14 +ₚ 32) (cast UInt64 (8 : Int32))
    store (t14 +ₚ 40) (cast UInt64 (2 : Int32))
    store (t14 +ₚ 48) (cast UInt64 (1 : Int32))
    store (t14 +ₚ 56) (cast UInt64 (0 : Int32))
    store t13 t14
    store (t13 +ₚ 8) (8 : UInt64)
    let range2 : Ptr := t13
    let t15 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t15
    let t16 : Ptr ← std.initializer_list_unsigned_long.end_ range2
    let mut end2 : Ptr := t16
    let loop_29 : Ptr ← unnamed.Texts.loop_29 outside e begin2 end2 -- :29
    begin2 := loop_29
    unnamed.End outside -- :35
    let t23 : Ptr := begin1
    let t24 : Ptr ← forward t23 1 8
    let t25 : Ptr := t24
    begin1 := t25
  return begin1

/-- `(anonymous namespace)::Texts`, openssl/errors.cc:18 -/
def unnamed.Texts (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list_unsigned_long -- :19
  let t2 : Ptr ← alloc 96
  store t2 (0 : UInt64)
  store (t2 +ₚ 8) (50860031 : UInt64)
  store (t2 +ₚ 16) (2147483648 : UInt64)
  store (t2 +ₚ 24) (50856204 : UInt64)
  store (t2 +ₚ 32) (100663396 : UInt64)
  store (t2 +ₚ 40) (478150763 : UInt64)
  store (t2 +ₚ 48) (2147483650 : UInt64)
  store (t2 +ₚ 56) (2147488308 : UInt64)
  store (t2 +ₚ 64) (50335743 : UInt64)
  store (t2 +ₚ 72) (2130706433 : UInt64)
  store (t2 +ₚ 80) (503841036 : UInt64)
  store (t2 +ₚ 88) (185073667 : UInt64)
  store t1 t2
  store (t1 +ₚ 8) (12 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list_unsigned_long.end_ range1
  let mut end1 : Ptr := t4
  let loop_19 : Ptr ← unnamed.Texts.loop_19 outside begin1 end1 -- :19
  begin1 := loop_19

/-- `calls`, openssl/errors.cc:194 -/
def calls_2 (outside : Outside) : M Unit := do
  unnamed.Texts outside -- :195
  unnamed.Marks outside -- :196
  unnamed.Printed outside -- :197
  unnamed.Room outside -- :198
  unnamed.Objects outside -- :199
  unnamed.Parameters outside -- :200
  unnamed.Memory outside -- :201

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_UInt64_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : UInt64) (a2 : Ptr) : M Int32 := do
  if f == Ptr.code 0 then
    return (← unnamed.Print outside a0 a1 a2)
  if f == Ptr.code 1 then
    return (← unnamed.Error outside a0 a1 a2)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_UInt64_Ptr_Int32 f a0 a1 a2)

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
    printf := c.printf
    strstr := c.strstr }
  openssl := {
    CRYPTO_clear_free := openssl.CRYPTO_clear_free
    CRYPTO_free := openssl.CRYPTO_free
    CRYPTO_malloc := openssl.CRYPTO_malloc
    CRYPTO_memcmp := openssl.CRYPTO_memcmp
    CRYPTO_memdup := openssl.CRYPTO_memdup
    CRYPTO_realloc := openssl.CRYPTO_realloc
    CRYPTO_secure_allocated := openssl.CRYPTO_secure_allocated
    CRYPTO_secure_clear_free := openssl.CRYPTO_secure_clear_free
    CRYPTO_secure_malloc_initialized := openssl.CRYPTO_secure_malloc_initialized
    CRYPTO_secure_zalloc := openssl.CRYPTO_secure_zalloc
    CRYPTO_zalloc := openssl.CRYPTO_zalloc
    ERR_clear_error := openssl.ERR_clear_error
    ERR_error_string_n := openssl.ERR_error_string_n
    ERR_get_error := openssl.ERR_get_error
    ERR_lib_error_string := openssl.ERR_lib_error_string
    ERR_new := openssl.ERR_new
    ERR_peek_error := openssl.ERR_peek_error
    ERR_peek_last_error := openssl.ERR_peek_last_error
    ERR_pop_to_mark := openssl.ERR_pop_to_mark
    ERR_print_errors_cb := openssl.ERR_print_errors_cb
    ERR_reason_error_string := openssl.ERR_reason_error_string
    ERR_set_debug := openssl.ERR_set_debug
    ERR_set_error := openssl.ERR_set_error
    ERR_set_mark := openssl.ERR_set_mark
    OBJ_length := openssl.OBJ_length
    OBJ_nid2ln := openssl.OBJ_nid2ln
    OBJ_nid2obj := openssl.OBJ_nid2obj
    OBJ_nid2sn := openssl.OBJ_nid2sn
    OBJ_obj2nid := openssl.OBJ_obj2nid
    OBJ_obj2txt := openssl.OBJ_obj2txt
    OBJ_sn2nid := openssl.OBJ_sn2nid
    OPENSSL_cleanse := openssl.OPENSSL_cleanse
    OSSL_PARAM_construct_end := openssl.OSSL_PARAM_construct_end
    OSSL_PARAM_construct_int := openssl.OSSL_PARAM_construct_int
    OSSL_PARAM_construct_octet_string := openssl.OSSL_PARAM_construct_octet_string
    OSSL_PARAM_construct_size_t := openssl.OSSL_PARAM_construct_size_t
    OSSL_PARAM_construct_uint32 := openssl.OSSL_PARAM_construct_uint32
    OSSL_PARAM_construct_uint64 := openssl.OSSL_PARAM_construct_uint64
    OSSL_PARAM_construct_utf8_string := openssl.OSSL_PARAM_construct_utf8_string
    OSSL_PARAM_locate_const := openssl.OSSL_PARAM_locate_const
    OSSL_PARAM_modified := openssl.OSSL_PARAM_modified }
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
  "error 0 0 0 null null",
  " error:00000000:lib(0)::reason(0)| err:0:0:0:0| err:0:0:0:0| err:0:0:0:0| err:0:0| e| | ?|",
  "error 3080fff 6 528383 digital envelope routines null",
  " error:03080FFF:digital envelope routines::reason(4095)| err:3080fff:6:0:80fff| err:3080fff:6:0:80fff| err:3080fff:6:0:80fff| err:308| e| | ?|",
  "error 80000000 2 0 system library null",
  " error:80000000:system library::Success| err:80000000:2:0:0| err:80000000:2:0:0| err:80000000:2:0:0| err:800| e| | ?|",
  "error 308010c 6 524556 digital envelope routines unsupported",
  " error:0308010C:digital envelope routines::unsupported| err:308010c:6:0:8010c| err:308010c:6:0:8010c| err:308010c:6:0:8010c| err:308| e| | ?|",
  "error 6000064 12 100 null null",
  " error:06000064:lib(12)::reason(100)| err:6000064:c:0:64| err:6000064:c:0:64| err:6000064:c:0:64| err:600| e| | ?|",
  "error 1c80006b 57 107 Provider routines wrong final block length",
  " error:1C80006B:Provider routines::wrong final block length| err:1c80006b:39:0:6b| err:1c80006b:39:0:6b| err:1c80006b:39:0:6b| err:1c8| e| | ?|",
  "error 80000002 2 2 system library null",
  " error:80000002:system library::No such file or directory| err:80000002:2:0:2| err:80000002:2:0:2| err:80000002:2:0:2| err:800| e| | ?|",
  "error 80001234 2 4660 system library null",
  " error:80001234:system library::reason(4660)| err:80001234:2:0:1234| err:80001234:2:0:1234| err:80001234:2:0:1234| err:800| e| | ?|",
  "error 3000fff 6 4095 digital envelope routines null",
  " error:03000FFF:digital envelope routines::reason(4095)| err:3000fff:6:0:fff| err:3000fff:6:0:fff| err:3000fff:6:0:fff| err:300| e| | ?|",
  "error 7f000001 254 1 null null",
  " error:7F000001:lib(254)::reason(1)| err:7f000001:fe:0:1| err:7f000001:fe:0:1| err:7f000001:fe:0:1| err:7f0| e| | ?|",
  "error 1e08010c 60 524556 DECODER routines unsupported",
  " error:1E08010C:DECODER routines::unsupported| err:1e08010c:3c:0:8010c| err:1e08010c:3c:0:8010c| err:1e08010c:3c:0:8010c| err:1e0| e| | ?|",
  "error b080003 22 524291 null BN lib",
  " error:0B080003:lib(22)::BN lib| err:b080003:16:0:80003| err:b080003:16:0:80003| err:b080003:16:0:80003| err:b08| e| | ?|",
  " marks 0 0 1 50331748 50331748 1 1 50331748 478150758 1 50331748 0 0",
  " printed[16]:error:03000064:digital envelope routines:a_function:bad decrypt:file.c:12:a text and 7|[16]:error:80000002:system library::No such file or directory:other.c:3:|[16]:error:0308010C:digital envelope routines::unsupported::-1:|",
  "[16]:error:03000064:digital envelope routines:a_function:bad decrypt:file.c:12:a text and 7| (80000002) (0308010C)",
  " room (03000006) (03000007) (03000008) (03000009) (0300000A) (0300000B) (0300000C) (0300000D) (0300000E) (0300000F) (03000010) (03000011) (03000012) (03000013) (03000014)",
  " 0",
  " 50331649 50331650 0",
  " SHA256 672",
  " sha256 0",
  " RSA-SHA256 668",
  " prime256v1 415",
  " nope 0",
  "  0",
  " UNDEF 0",
  " CN 13",
  " object -1 1 1 null null (04000065) (04000065) (04000065) (04000065)",
  " object 0 1 0 UNDEF undefined",
  " 0 0 0  0  0  0  0  0  0",
  " object 1 1 0 rsadsi RSA Data Security, Inc.",
  " 1 6 23 RSA Data Security, Inc. 14 1.2.840.113549 23 RSA Data  14 1.2.840.1 23  14  14",
  " object 6 1 0 rsaEncryption rsaEncryption",
  " 6 9 13 rsaEncryption 20 1.2.840.113549.1.1.1 13 rsaEncryp 20 1.2.840.1 13  20  20",
  " object 13 1 0 CN commonName",
  " 13 3 10 commonName 7 2.5.4.3 10 commonNam 7 2.5.4.3 10  7  7",
  " object 672 1 0 SHA256 sha256",
  " 672 9 6 sha256 22 2.16.840.1.101.3.4.2.1 6 sha256 22 2.16.840. 6  22  22",
  " object 714 1 0 secp256k1 secp256k1",
  " 714 5 9 secp256k1 12 1.3.132.0.10 9 secp256k1 12 1.3.132.0 9  12  12",
  " object 1019 1 0 ChaCha20 chacha20",
  " 1019 0 0  0  0  0  0  0  0",
  " object 5000 1 1 null null (04000065) (04000065) (04000065) (04000065)",
  " parameters int 1 4 -1 0 size 2 8 -1 0 small 2 4 -1 0 large 2 8 -1 0 text 4 4 -1 0 part 4 2 -1 0 bytes 5 3 -1 0 none 5 0 -1 1 no text 4 0 -1 1 null 0 0 0 1 0 0 4 -1 -1 -1 1",
  " memory 1 1 1 1 1 1 1 0 1 0 0 0 0 abc 0 99"]

/-- spec 021 FR25: what the same calls print here is what they print in the release. -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.ErrorsTest
