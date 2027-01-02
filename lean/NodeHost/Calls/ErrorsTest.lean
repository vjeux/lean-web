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
  /-- `fflush` -/
  fflush : Ptr → M Int32
  /-- `stdout` -/
  place_of_stdout : M Ptr
  /-- `printf` -/
  printf : Ptr → Ptr → M Int32
  /-- `pthread_self` -/
  pthread_self : M UInt64
  /-- `strerror` -/
  strerror : Int32 → M Ptr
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
  Node.Cpp.text 1 "system %d",
  Node.Cpp.text 1 "long",
  Node.Cpp.text 1 "a",
  Node.Cpp.text 1 "b",
  Node.Cpp.text 1 "%s",
  Node.Cpp.text 1 "no number",
  Node.Cpp.text 1 "bits",
  Node.Cpp.text 1 "%02X",
  Node.Cpp.text 1 "%.20s",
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

/-- `std::initializer_list::begin`, initializer_list:83 -/
def std.initializer_list.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Ptr") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_unsigned_long.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "UInt64") this)

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 2) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 48 0) t1
  let t3 : Ptr ← outside.c.place_of_stdout -- :34
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← outside.c.fflush t4

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 55 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 54 0) t2

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 56 0) t1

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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 49 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 50 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 18 0) else (Ptr.to 52 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 51 0) t15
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
    let t6 : Int32 ← outside.c.printf (Ptr.to 53 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 52 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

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

/-- `(anonymous namespace)::Long`, openssl/errors.cc:56 :93 -/
def unnamed.Long.loop_93 (outside : Outside) (n'2 : Int32) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :93
    if !(begin2 != end2) then
      break
    let t48 : Int32 ← load Int32 begin2
    let mut part : Int32 := t48
    outside.openssl.ERR_new -- :94
    outside.openssl.ERR_set_debug (Ptr.to 1 0) (94 : Int32) (Ptr.to 28 0)
    let t49 : Ptr ← alloc 0
    outside.openssl.ERR_set_error part n'2 Ptr.null t49
    let out'5 : Ptr ← alloc 256 -- :95
    let t50 : UInt64 ← outside.openssl.ERR_get_error -- :96
    let mut own : UInt64 := t50
    outside.openssl.ERR_error_string_n own out'5 (256 : UInt64) -- :97
    unnamed.S outside out'5 -- :98
    let t51 : Ptr := begin2
    let t52 : Ptr ← forward t51 1 4
    let t53 : Ptr := t52
    begin2 := t53
  return begin2

/-- `(anonymous namespace)::Long`, openssl/errors.cc:56 :92 -/
def unnamed.Long.loop_92 (outside : Outside) (begin1'2₀ : Ptr) (end1'2 : Ptr) : M Ptr := do
  let mut begin1'2 : Ptr := begin1'2₀
  for _ in Rounds.mk do -- :92
    if !(begin1'2 != end1'2) then
      break
    let t42 : Int32 ← load Int32 begin1'2
    let mut n'2 : Int32 := t42
    let t43 : Ptr ← alloc size_of_std_initializer_list_int -- :93
    let t44 : Ptr ← alloc 20
    store t44 (2 : Int32)
    store (t44 +ₚ 4) (6 : Int32)
    store (t44 +ₚ 8) (0 : Int32)
    store (t44 +ₚ 12) (300 : Int32)
    let t45 : Int32 ← negate (1 : Int32)
    store (t44 +ₚ 16) t45
    store t43 t44
    store (t43 +ₚ 8) (5 : UInt64)
    let range2 : Ptr := t43
    let t46 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t46
    let t47 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t47
    let loop_93 : Ptr ← unnamed.Long.loop_93 outside n'2 begin2 end2 -- :93
    begin2 := loop_93
    let t54 : Ptr := begin1'2
    let t55 : Ptr ← forward t54 1 4
    let t56 : Ptr := t55
    begin1'2 := t56
  return begin1'2

/-- `(anonymous namespace)::Long`, openssl/errors.cc:56 :78 -/
def unnamed.Long.from_78 (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 41 0) -- :78
  outside.openssl.ERR_new -- :79
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (79 : Int32) (Ptr.to 28 0)
  let t30 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (6 : Int32) (100 : Int32) Ptr.null t30
  outside.openssl.ERR_new -- :80
  outside.openssl.ERR_new -- :81
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (81 : Int32) (Ptr.to 28 0)
  let t31 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (6 : Int32) (101 : Int32) Ptr.null t31
  outside.openssl.ERR_print_errors_cb (Ptr.code 1) Ptr.null -- :82
  let t32 : UInt64 ← outside.openssl.ERR_peek_error -- :83
  unnamed.N outside (cast Int64 t32)
  unnamed.End outside -- :84
  outside.openssl.ERR_new -- :85
  outside.openssl.ERR_new -- :86
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (86 : Int32) (Ptr.to 28 0)
  let t33 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (6 : Int32) (102 : Int32) Ptr.null t33
  let t34 : UInt64 ← outside.openssl.ERR_get_error -- :87
  unnamed.N outside (cast Int64 t34)
  let t35 : UInt64 ← outside.openssl.ERR_get_error -- :88
  unnamed.N outside (cast Int64 t35)
  let t36 : UInt64 ← outside.openssl.ERR_get_error -- :89
  unnamed.N outside (cast Int64 t36)
  unnamed.End outside -- :90
  unnamed.S outside (Ptr.to 42 0) -- :91
  let t37 : Ptr ← alloc size_of_std_initializer_list_int -- :92
  let t38 : Ptr ← alloc 20
  store t38 (305419896 : Int32)
  store (t38 +ₚ 4) (2147483647 : Int32)
  store (t38 +ₚ 8) (8388608 : Int32)
  store (t38 +ₚ 12) (262144 : Int32)
  let t39 : Int32 ← negate (5 : Int32)
  store (t38 +ₚ 16) t39
  store t37 t38
  store (t37 +ₚ 8) (5 : UInt64)
  let range1'2 : Ptr := t37
  let t40 : Ptr ← std.initializer_list.begin range1'2
  let mut begin1'2 : Ptr := t40
  let t41 : Ptr ← std.initializer_list_int.end_ range1'2
  let mut end1'2 : Ptr := t41
  let loop_92 : Ptr ← unnamed.Long.loop_92 outside begin1'2 end1'2 -- :92
  begin1'2 := loop_92
  unnamed.End outside -- :101
  return ()

/-- `(anonymous namespace)::Long`, openssl/errors.cc:56 :62 -/
def unnamed.Long.loop_62 (outside : Outside) (name : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :62
    if !(decide (i < (2 : Int32))) then
      break
    outside.openssl.ERR_new -- :63
    outside.openssl.ERR_set_debug (if (i == (0 : Int32)) then name else (Ptr.to 38 0)) (3 : Int32) (if (i == (1 : Int32)) then name else (Ptr.to 39 0)) -- :64
    let t11 : Ptr ← alloc 8 -- :65
    store t11 (Ptr.to 11 0)
    outside.openssl.ERR_set_error (6 : Int32) (100 : Int32) (Ptr.to 40 0) t11
    let t12 : Int32 := i
    let t13 : Int32 ← add t12 (1 : Int32)
    let t14 : Int32 := t13
    i := t14
  return i

/-- `(anonymous namespace)::Long`, openssl/errors.cc:56 :58 -/
def unnamed.Long.loop_58 (outside : Outside) (name : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :58
    if !(begin1 != end1) then
      break
    let t5 : Int32 ← load Int32 begin1
    let mut n : UInt64 := (cast UInt64 t5)
    let t6 : Ptr ← Library.memset name (cast Int32 (110 : Int8)) n -- :59
    let t7 : Ptr ← forward name (toInt n) 1 -- :60
    let t8 : Int8 := (cast Int8 (0 : Int32))
    store t7 t8
    unnamed.S outside (Ptr.to 37 0) -- :61
    let mut i : Int32 := (0 : Int32) -- :62
    let loop_62 : Int32 ← unnamed.Long.loop_62 outside name i -- :62
    i := loop_62
    outside.openssl.ERR_print_errors_cb (Ptr.code 1) Ptr.null -- :67
    unnamed.End outside -- :68
    let t15 : Ptr := begin1
    let t16 : Ptr ← forward t15 1 4
    let t17 : Ptr := t16
    begin1 := t17
  return begin1

/-- `(anonymous namespace)::Long`, openssl/errors.cc:56 :70 -/
def unnamed.Long.loop_70 (outside : Outside) (name : Ptr) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :70
    if !(begin1' != end1') then
      break
    let t22 : Int32 ← load Int32 begin1'
    let mut n' : UInt64 := (cast UInt64 t22)
    let t23 : Ptr ← Library.memset name (cast Int32 (110 : Int8)) n' -- :71
    let t24 : Ptr ← forward name (toInt n') 1 -- :72
    let t25 : Int8 := (cast Int8 (0 : Int32))
    store t24 t25
    outside.openssl.ERR_new -- :73
    let t26 : Ptr ← alloc 8 -- :74
    store t26 name
    outside.openssl.ERR_set_error (6 : Int32) (100 : Int32) (Ptr.to 40 0) t26
    outside.openssl.ERR_print_errors_cb (Ptr.code 1) Ptr.null -- :75
    unnamed.End outside -- :76
    let t27 : Ptr := begin1'
    let t28 : Ptr ← forward t27 1 4
    let t29 : Ptr := t28
    begin1' := t29
  return begin1'

/-- `(anonymous namespace)::Long`, openssl/errors.cc:56 -/
def unnamed.Long (outside : Outside) : M Unit := do
  let name : Ptr ← alloc 5000 -- :57
  let t1 : Ptr ← alloc size_of_std_initializer_list_int -- :58
  let t2 : Ptr ← alloc 20
  store t2 (3000 : Int32)
  store (t2 +ₚ 4) (3900 : Int32)
  store (t2 +ₚ 8) (4000 : Int32)
  store (t2 +ₚ 12) (4090 : Int32)
  store (t2 +ₚ 16) (4900 : Int32)
  store t1 t2
  store (t1 +ₚ 8) (5 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t4
  let loop_58 : Ptr ← unnamed.Long.loop_58 outside name begin1 end1 -- :58
  begin1 := loop_58
  let t18 : Ptr ← alloc size_of_std_initializer_list_int -- :70
  let t19 : Ptr ← alloc 8
  store t19 (1023 : Int32)
  store (t19 +ₚ 4) (1024 : Int32)
  store t18 t19
  store (t18 +ₚ 8) (2 : UInt64)
  let range1' : Ptr := t18
  let t20 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t20
  let t21 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t21
  let loop_70 : Ptr ← unnamed.Long.loop_70 outside name begin1' end1' -- :70
  begin1' := loop_70
  let from_78 : Unit ← unnamed.Long.from_78 outside -- :78
  return from_78

/-- `(anonymous namespace)::Marks`, openssl/errors.cc:114 -/
def unnamed.Marks (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 35 0) -- :115
  let t1 : Int32 ← outside.openssl.ERR_set_mark -- :116
  unnamed.N outside (cast Int64 t1)
  let t2 : Int32 ← outside.openssl.ERR_pop_to_mark -- :117
  unnamed.N outside (cast Int64 t2)
  outside.openssl.ERR_new -- :118
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (118 : Int32) (Ptr.to 28 0)
  let t3 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (6 : Int32) (100 : Int32) Ptr.null t3
  let t4 : Int32 ← outside.openssl.ERR_set_mark -- :119
  unnamed.N outside (cast Int64 t4)
  let t5 : UInt64 ← outside.openssl.ERR_peek_error -- :120
  unnamed.N outside (cast Int64 t5)
  let t6 : UInt64 ← outside.openssl.ERR_peek_last_error -- :121
  unnamed.N outside (cast Int64 t6)
  let t7 : Int32 ← outside.openssl.ERR_set_mark -- :122
  unnamed.N outside (cast Int64 t7)
  outside.openssl.ERR_new -- :123
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (123 : Int32) (Ptr.to 28 0)
  let t8 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (57 : Int32) (101 : Int32) Ptr.null t8
  outside.openssl.ERR_new -- :124
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (124 : Int32) (Ptr.to 28 0)
  let t9 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (57 : Int32) (102 : Int32) Ptr.null t9
  let t10 : Int32 ← outside.openssl.ERR_pop_to_mark -- :125
  unnamed.N outside (cast Int64 t10)
  let t11 : UInt64 ← outside.openssl.ERR_peek_last_error -- :126
  unnamed.N outside (cast Int64 t11)
  outside.openssl.ERR_new -- :127
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (127 : Int32) (Ptr.to 28 0)
  let t12 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (57 : Int32) (102 : Int32) Ptr.null t12
  let t13 : UInt64 ← outside.openssl.ERR_peek_last_error -- :128
  unnamed.N outside (cast Int64 t13)
  let t14 : Int32 ← outside.openssl.ERR_pop_to_mark -- :129
  unnamed.N outside (cast Int64 t14)
  let t15 : UInt64 ← outside.openssl.ERR_peek_last_error -- :130
  unnamed.N outside (cast Int64 t15)
  let t16 : Int32 ← outside.openssl.ERR_pop_to_mark -- :131
  unnamed.N outside (cast Int64 t16)
  let t17 : UInt64 ← outside.openssl.ERR_peek_last_error -- :132
  unnamed.N outside (cast Int64 t17)
  unnamed.End outside -- :133

/-- `(anonymous namespace)::Memory`, openssl/errors.cc:238 -/
def unnamed.Memory (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 0 0) -- :239
  let t1 : Ptr ← outside.openssl.CRYPTO_malloc (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (240 : Int32) -- :240
  unnamed.N outside (cast Int64 (t1 == Ptr.null))
  let t2 : Ptr ← outside.openssl.CRYPTO_zalloc (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (241 : Int32) -- :241
  unnamed.N outside (cast Int64 (t2 == Ptr.null))
  let t3 : Ptr ← outside.openssl.CRYPTO_memdup (Ptr.to 2 0) (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (242 : Int32) -- :242
  unnamed.N outside (cast Int64 (t3 == Ptr.null))
  let t4 : Ptr ← outside.openssl.CRYPTO_memdup Ptr.null (cast UInt64 (3 : Int32)) (Ptr.to 1 0) (243 : Int32) -- :243
  unnamed.N outside (cast Int64 (t4 == Ptr.null))
  let t5 : Ptr ← outside.openssl.CRYPTO_realloc Ptr.null (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (244 : Int32) -- :244
  unnamed.N outside (cast Int64 (t5 == Ptr.null))
  let t6 : Ptr ← outside.openssl.CRYPTO_malloc (cast UInt64 (4 : Int32)) (Ptr.to 1 0) (245 : Int32) -- :245
  let t7 : Ptr ← outside.openssl.CRYPTO_realloc t6 (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (245 : Int32)
  unnamed.N outside (cast Int64 (t7 == Ptr.null))
  let t8 : Ptr ← outside.openssl.CRYPTO_secure_zalloc (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (246 : Int32) -- :246
  unnamed.N outside (cast Int64 (t8 == Ptr.null))
  let t9 : Int32 ← outside.openssl.CRYPTO_memcmp (Ptr.to 2 0) (Ptr.to 2 0) (cast UInt64 (2 : Int32)) -- :247
  unnamed.N outside (cast Int64 t9)
  let t10 : Int32 ← outside.openssl.CRYPTO_memcmp (Ptr.to 2 0) (Ptr.to 3 0) (cast UInt64 (2 : Int32)) -- :248
  unnamed.N outside (cast Int64 (t10 != (0 : Int32)))
  let t11 : Int32 ← outside.openssl.CRYPTO_memcmp (Ptr.to 2 0) (Ptr.to 3 0) (cast UInt64 (1 : Int32)) -- :249
  unnamed.N outside (cast Int64 t11)
  let t12 : Int32 ← outside.openssl.CRYPTO_memcmp (Ptr.to 2 0) (Ptr.to 3 0) (cast UInt64 (0 : Int32)) -- :250
  unnamed.N outside (cast Int64 t12)
  let t13 : Int32 ← outside.openssl.CRYPTO_secure_malloc_initialized -- :251
  unnamed.N outside (cast Int64 t13)
  let t14 : Ptr ← outside.openssl.CRYPTO_secure_zalloc (cast UInt64 (10 : Int32)) (Ptr.to 1 0) (252 : Int32) -- :252
  let mut p : Ptr := t14
  let t15 : Int32 ← outside.openssl.CRYPTO_secure_allocated p -- :253
  unnamed.N outside (cast Int64 t15)
  outside.openssl.CRYPTO_secure_clear_free p (cast UInt64 (10 : Int32)) (Ptr.to 1 0) (254 : Int32) -- :254
  let t16 : Ptr ← outside.openssl.CRYPTO_malloc (cast UInt64 (3 : Int32)) (Ptr.to 1 0) (255 : Int32) -- :255
  outside.openssl.CRYPTO_clear_free t16 (cast UInt64 (3 : Int32)) (Ptr.to 1 0) (255 : Int32)
  outside.openssl.CRYPTO_clear_free Ptr.null (cast UInt64 (0 : Int32)) (Ptr.to 1 0) (256 : Int32) -- :256
  let t17 : Ptr ← outside.openssl.CRYPTO_memdup (Ptr.to 4 0) (cast UInt64 (4 : Int32)) (Ptr.to 1 0) (257 : Int32) -- :257
  let mut copy_ : Ptr := t17
  let t18 : Ptr ← outside.openssl.CRYPTO_realloc copy_ (cast UInt64 (8 : Int32)) (Ptr.to 1 0) (258 : Int32) -- :258
  let t19 : Ptr := t18
  copy_ := t19
  unnamed.S outside copy_ -- :259
  outside.openssl.OPENSSL_cleanse copy_ (cast UInt64 (2 : Int32)) -- :260
  let t20 : Ptr ← forward copy_ (toInt (0 : Int32)) 1 -- :261
  let t21 : Int8 ← load Int8 t20
  unnamed.N outside (cast Int64 t21)
  let t22 : Ptr ← forward copy_ (toInt (2 : Int32)) 1 -- :262
  let t23 : Int8 ← load Int8 t22
  unnamed.N outside (cast Int64 t23)
  outside.openssl.CRYPTO_free copy_ (Ptr.to 1 0) (263 : Int32) -- :263
  unnamed.End outside -- :264

/-- `(anonymous namespace)::Objects`, openssl/errors.cc:173 :174 -/
def unnamed.Objects.loop_174 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :174
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut name : Ptr := t5
    unnamed.S outside name -- :175
    let t6 : Int32 ← outside.openssl.OBJ_sn2nid name -- :176
    unnamed.N outside (cast Int64 t6)
    unnamed.End outside -- :177
    let t7 : Ptr := begin1
    let t8 : Ptr ← forward t7 1 8
    let t9 : Ptr := t8
    begin1 := t9
  return begin1

/-- `(anonymous namespace)::Objects`, openssl/errors.cc:173 :192 -/
def unnamed.Objects.loop_192 (outside : Outside) (own : Ptr) (room : Int32) (numbers₀ : Int32) : M Int32 := do
  let mut numbers : Int32 := numbers₀
  for _ in Rounds.mk do -- :192
    if !(decide (numbers < (2 : Int32))) then
      break
    let out'4 : Ptr ← alloc 80 -- :193
    copy 2 out'4 (Ptr.to 26 0)
    zero 78 (out'4 +ₚ 2)
    let t30 : Int32 ← outside.openssl.OBJ_obj2txt out'4 room own numbers -- :194
    unnamed.N outside (cast Int64 t30)
    unnamed.S outside out'4 -- :195
    let t31 : Int32 := numbers
    let t32 : Int32 ← add t31 (1 : Int32)
    let t33 : Int32 := t32
    numbers := t33
  return numbers

/-- `(anonymous namespace)::Objects`, openssl/errors.cc:173 :191 -/
def unnamed.Objects.loop_191 (outside : Outside) (own : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :191
    if !(begin2 != end2) then
      break
    let t29 : Int32 ← load Int32 begin2
    let mut room : Int32 := t29
    let mut numbers : Int32 := (0 : Int32) -- :192
    let loop_192 : Int32 ← unnamed.Objects.loop_192 outside own room numbers -- :192
    numbers := loop_192
    let t34 : Ptr := begin2
    let t35 : Ptr ← forward t34 1 4
    let t36 : Ptr := t35
    begin2 := t36
  return begin2

/-- `(anonymous namespace)::Objects`, openssl/errors.cc:173 :179 -/
def unnamed.Objects.loop_179 (outside : Outside) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :179
    if !(begin1' != end1') then
      break
    let t15 : Int32 ← load Int32 begin1'
    let mut n : Int32 := t15
    unnamed.S outside (Ptr.to 25 0) -- :180
    unnamed.N outside (cast Int64 n) -- :181
    let t16 : Ptr ← outside.openssl.OBJ_nid2obj n -- :182
    let mut own : Ptr := t16
    let t17 : Ptr ← outside.openssl.OBJ_nid2obj n -- :183
    unnamed.N outside (cast Int64 (own == t17))
    unnamed.N outside (cast Int64 (own == Ptr.null)) -- :184
    let t18 : Ptr ← outside.openssl.OBJ_nid2sn n -- :185
    unnamed.S outside t18
    let t19 : Ptr ← outside.openssl.OBJ_nid2ln n -- :186
    unnamed.S outside t19
    unnamed.End outside -- :187
    if (own == Ptr.null) then -- :188
      let t20 : Ptr := begin1'
      let t21 : Ptr ← forward t20 1 4
      let t22 : Ptr := t21
      begin1' := t22
      continue
    let t23 : Int32 ← outside.openssl.OBJ_obj2nid own -- :189
    unnamed.N outside (cast Int64 t23)
    let t24 : UInt64 ← outside.openssl.OBJ_length own -- :190
    unnamed.N outside (cast Int64 t24)
    let t25 : Ptr ← alloc size_of_std_initializer_list_int -- :191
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
    let loop_191 : Ptr ← unnamed.Objects.loop_191 outside own begin2 end2 -- :191
    begin2 := loop_191
    let t37 : Int32 ← outside.openssl.OBJ_obj2txt Ptr.null (0 : Int32) own (1 : Int32) -- :198
    unnamed.N outside (cast Int64 t37)
    unnamed.End outside -- :199
    let t38 : Ptr := begin1'
    let t39 : Ptr ← forward t38 1 4
    let t40 : Ptr := t39
    begin1' := t40
  return begin1'

/-- `(anonymous namespace)::Objects`, openssl/errors.cc:173 -/
def unnamed.Objects (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :174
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
  let loop_174 : Ptr ← unnamed.Objects.loop_174 outside begin1 end1 -- :174
  begin1 := loop_174
  let t10 : Ptr ← alloc size_of_std_initializer_list_int -- :179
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
  let loop_179 : Ptr ← unnamed.Objects.loop_179 outside begin1' end1' -- :179
  begin1' := loop_179
  return ()

/-- `(anonymous namespace)::OfSystem`, openssl/errors.cc:105 :106 -/
def unnamed.OfSystem.loop_106 (outside : Outside) (n₀ : Int32) : M Int32 := do
  let mut n : Int32 := n₀
  for _ in Rounds.mk do -- :106
    if !(decide (n < (140 : Int32))) then
      break
    let t2 : Ptr ← alloc 8 -- :107
    store t2 n
    let t3 : Int32 ← outside.c.printf (Ptr.to 36 0) t2
    let t4 : Ptr ← outside.c.strerror n -- :108
    unnamed.S outside t4
    outside.openssl.ERR_new -- :109
    outside.openssl.ERR_set_debug (Ptr.to 1 0) (109 : Int32) (Ptr.to 28 0)
    let t5 : Ptr ← alloc 0
    outside.openssl.ERR_set_error (2 : Int32) n Ptr.null t5
    unnamed.End outside -- :110
    let t6 : Int32 := n
    let t7 : Int32 ← add t6 (1 : Int32)
    let t8 : Int32 := t7
    n := t8
  return n

/-- `(anonymous namespace)::OfSystem`, openssl/errors.cc:105 -/
def unnamed.OfSystem (outside : Outside) : M Unit := do
  let t1 : Int32 ← negate (1 : Int32) -- :106
  let mut n : Int32 := t1
  let loop_106 : Int32 ← unnamed.OfSystem.loop_106 outside n -- :106
  n := loop_106

/-- `(anonymous namespace)::Parameters`, openssl/errors.cc:203 :222 -/
def unnamed.Parameters.loop_222 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :222
    if !(begin1 != end1) then
      break
    let own : Ptr := begin1
    let t2 : Ptr ← load Ptr (own +ₚ at_ossl_param_st_key) -- :223
    unnamed.S outside t2
    let t3 : UInt32 ← load UInt32 (own +ₚ at_ossl_param_st_data_type) -- :224
    unnamed.N outside (cast Int64 t3)
    let t4 : UInt64 ← load UInt64 (own +ₚ at_ossl_param_st_data_size) -- :225
    unnamed.N outside (cast Int64 t4)
    let t5 : UInt64 ← load UInt64 (own +ₚ at_ossl_param_st_return_size) -- :226
    unnamed.N outside (cast Int64 t5)
    let t6 : Ptr ← load Ptr (own +ₚ at_ossl_param_st_data) -- :227
    unnamed.N outside (cast Int64 (t6 == Ptr.null))
    let t7 : Ptr := begin1
    let t8 : Ptr ← forward t7 1 40
    let t9 : Ptr := t8
    begin1 := t9
  return begin1

/-- `(anonymous namespace)::Parameters`, openssl/errors.cc:203 :230 -/
def unnamed.Parameters.loop_230 (outside : Outside) (all : Ptr) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :230
    if !(begin1' != end1') then
      break
    let t15 : Ptr ← load Ptr begin1'
    let mut name : Ptr := t15
    let t16 : Ptr ← outside.openssl.OSSL_PARAM_locate_const all name -- :231
    let mut own' : Ptr := t16
    let mut t17 : Int64 := (default : Int64) -- :232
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

/-- `(anonymous namespace)::Parameters`, openssl/errors.cc:203 -/
def unnamed.Parameters (outside : Outside) : M Unit := do
  let n : Ptr ← alloc 4 -- :204
  store n (3 : Int32)
  let size : Ptr ← alloc 8 -- :205
  store size (cast UInt64 (4 : Int32))
  let small : Ptr ← alloc 4 -- :206
  store small (cast UInt32 (5 : Int32))
  let large : Ptr ← alloc 8 -- :207
  store large (cast UInt64 (6 : Int32))
  let word : Ptr ← alloc 5 -- :208
  copy 5 word (Ptr.to 5 0)
  unnamed.S outside (Ptr.to 6 0) -- :209
  let all : Ptr ← alloc (10 * size_of_ossl_param_st) -- :210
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
  let range1 : Ptr := all -- :222
  let mut begin1 : Ptr := range1
  let t1 : Ptr ← forward range1 (toInt (10 : Int64)) 40
  let mut end1 : Ptr := t1
  let loop_222 : Ptr ← unnamed.Parameters.loop_222 outside begin1 end1 -- :222
  begin1 := loop_222
  let t10 : Int32 ← outside.openssl.OSSL_PARAM_modified all -- :229
  unnamed.N outside (cast Int64 t10)
  let t11 : Ptr ← alloc size_of_std_initializer_list -- :230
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
  let loop_230 : Ptr ← unnamed.Parameters.loop_230 outside all begin1' end1' -- :230
  begin1' := loop_230
  let t24 : Ptr ← outside.openssl.OSSL_PARAM_locate_const Ptr.null (Ptr.to 7 0) -- :234
  unnamed.N outside (cast Int64 (t24 == Ptr.null))
  unnamed.End outside -- :235

/-- `(anonymous namespace)::Printed`, openssl/errors.cc:136 :138 -/
def unnamed.Printed.loop_138 (outside : Outside) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :138
    if !(decide (i < (2 : Int32))) then
      break
    let data : Ptr ← alloc 4 -- :139
    store data (0 : Int32)
    outside.openssl.ERR_new -- :140
    outside.openssl.ERR_set_debug (Ptr.to 30 0) (12 : Int32) (Ptr.to 31 0) -- :141
    let t1 : Ptr ← alloc 16 -- :142
    store t1 (Ptr.to 33 0)
    store (t1 +ₚ 8) (7 : Int32)
    outside.openssl.ERR_set_error (6 : Int32) (100 : Int32) (Ptr.to 32 0) t1
    outside.openssl.ERR_new -- :143
    outside.openssl.ERR_set_debug (Ptr.to 34 0) (3 : Int32) Ptr.null -- :144
    let t2 : Ptr ← alloc 0 -- :145
    outside.openssl.ERR_set_error (2 : Int32) (2 : Int32) Ptr.null t2
    outside.openssl.ERR_new -- :146
    let t3 : Int32 ← shiftLeft (2 : Int32) (18 : Int64) -- :147
    let t4 : Ptr ← alloc 0
    outside.openssl.ERR_set_error (6 : Int32) ((268 : Int32) ||| t3) Ptr.null t4
    outside.openssl.ERR_print_errors_cb (Ptr.code 0) (if (i == (0 : Int32)) then Ptr.null else data) -- :148
    unnamed.End outside -- :149
    let t6 : Int32 := i
    let t7 : Int32 ← add t6 (1 : Int32)
    let t8 : Int32 := t7
    i := t8
  return i

/-- `(anonymous namespace)::Printed`, openssl/errors.cc:136 -/
def unnamed.Printed (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 29 0) -- :137
  let mut i : Int32 := (0 : Int32) -- :138
  let loop_138 : Int32 ← unnamed.Printed.loop_138 outside i -- :138
  i := loop_138

/-- `(anonymous namespace)::Room`, openssl/errors.cc:154 :158 -/
def unnamed.Room.loop_158 (outside : Outside) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :158
    if !(decide (i ≤ (20 : Int32))) then
      break
    outside.openssl.ERR_new
    outside.openssl.ERR_set_debug (Ptr.to 1 0) (158 : Int32) (Ptr.to 28 0)
    let t3 : Ptr ← alloc 0
    outside.openssl.ERR_set_error (6 : Int32) i Ptr.null t3
    let t4 : Int32 := i
    let t5 : Int32 ← add t4 (1 : Int32)
    let t6 : Int32 := t5
    i := t6
  return i

/-- `(anonymous namespace)::Room`, openssl/errors.cc:154 :162 -/
def unnamed.Room.loop_162 (outside : Outside) (i'₀ : Int32) : M Int32 := do
  let mut i' : Int32 := i'₀
  for _ in Rounds.mk do -- :162
    if !(decide (i' ≤ (20 : Int32))) then
      break
    outside.openssl.ERR_new
    outside.openssl.ERR_set_debug (Ptr.to 1 0) (162 : Int32) (Ptr.to 28 0)
    let t9 : Ptr ← alloc 0
    outside.openssl.ERR_set_error (6 : Int32) i' Ptr.null t9
    let t10 : Int32 := i'
    let t11 : Int32 ← add t10 (1 : Int32)
    let t12 : Int32 := t11
    i' := t12
  return i'

/-- `(anonymous namespace)::Room`, openssl/errors.cc:154 :165 -/
def unnamed.Room.loop_165 (outside : Outside) (i'2₀ : Int32) : M Int32 := do
  let mut i'2 : Int32 := i'2₀
  for _ in Rounds.mk do -- :165
    if !(decide (i'2 ≤ (3 : Int32))) then
      break
    outside.openssl.ERR_new
    outside.openssl.ERR_set_debug (Ptr.to 1 0) (165 : Int32) (Ptr.to 28 0)
    let t14 : Ptr ← alloc 0
    outside.openssl.ERR_set_error (6 : Int32) i'2 Ptr.null t14
    let t15 : Int32 := i'2
    let t16 : Int32 ← add t15 (1 : Int32)
    let t17 : Int32 := t16
    i'2 := t17
  return i'2

/-- `(anonymous namespace)::Room`, openssl/errors.cc:154 -/
def unnamed.Room (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 27 0) -- :155
  outside.openssl.ERR_new -- :156
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (156 : Int32) (Ptr.to 28 0)
  let t1 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (6 : Int32) (1 : Int32) Ptr.null t1
  let t2 : Int32 ← outside.openssl.ERR_set_mark -- :157
  let mut i : Int32 := (2 : Int32) -- :158
  let loop_158 : Int32 ← unnamed.Room.loop_158 outside i -- :158
  i := loop_158
  unnamed.End outside -- :159
  outside.openssl.ERR_new -- :160
  outside.openssl.ERR_set_debug (Ptr.to 1 0) (160 : Int32) (Ptr.to 28 0)
  let t7 : Ptr ← alloc 0
  outside.openssl.ERR_set_error (6 : Int32) (1 : Int32) Ptr.null t7
  let t8 : Int32 ← outside.openssl.ERR_set_mark -- :161
  let mut i' : Int32 := (2 : Int32) -- :162
  let loop_162 : Int32 ← unnamed.Room.loop_162 outside i' -- :162
  i' := loop_162
  let t13 : Int32 ← outside.openssl.ERR_pop_to_mark -- :163
  unnamed.N outside (cast Int64 t13)
  unnamed.End outside -- :164
  let mut i'2 : Int32 := (1 : Int32) -- :165
  let loop_165 : Int32 ← unnamed.Room.loop_165 outside i'2 -- :165
  i'2 := loop_165
  let t18 : UInt64 ← outside.openssl.ERR_get_error -- :166
  unnamed.N outside (cast Int64 t18)
  let t19 : UInt64 ← outside.openssl.ERR_get_error -- :167
  unnamed.N outside (cast Int64 t19)
  outside.openssl.ERR_clear_error -- :168
  let t20 : UInt64 ← outside.openssl.ERR_get_error -- :169
  unnamed.N outside (cast Int64 t20)
  unnamed.End outside -- :170

/-- `(anonymous namespace)::Texts`, openssl/errors.cc:21 :32 -/
def unnamed.Texts.loop_32 (outside : Outside) (e : UInt64) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :32
    if !(begin2 != end2) then
      break
    let t17 : UInt64 ← load UInt64 begin2
    let mut room : UInt64 := t17
    let less : Ptr ← alloc 256 -- :33
    copy 2 less (Ptr.to 26 0)
    zero 254 (less +ₚ 2)
    outside.openssl.ERR_error_string_n e less room -- :34
    unnamed.S outside less -- :35
    let t18 : Ptr ← alloc 0 -- :36
    let t19 : Int32 ← outside.c.printf (Ptr.to 46 0) t18
    let t20 : Ptr := begin2
    let t21 : Ptr ← forward t20 1 8
    let t22 : Ptr := t21
    begin2 := t22
  return begin2

/-- `(anonymous namespace)::Texts`, openssl/errors.cc:21 :22 -/
def unnamed.Texts.loop_22 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :22
    if !(begin1 != end1) then
      break
    let t5 : UInt64 ← load UInt64 begin1
    let mut e : UInt64 := t5
    let t6 : Ptr ← alloc 8 -- :23
    store t6 e
    let t7 : Int32 ← outside.c.printf (Ptr.to 45 0) t6
    let t8 : Int32 ← ERR_GET_LIB e -- :24
    unnamed.N outside (cast Int64 t8)
    let t9 : Int32 ← ERR_GET_REASON e -- :25
    unnamed.N outside (cast Int64 t9)
    let t10 : Ptr ← outside.openssl.ERR_lib_error_string e -- :26
    unnamed.S outside t10
    let t11 : Ptr ← outside.openssl.ERR_reason_error_string e -- :27
    unnamed.S outside t11
    unnamed.End outside -- :28
    let out' : Ptr ← alloc 256 -- :29
    outside.openssl.ERR_error_string_n e out' (256 : UInt64) -- :30
    let t12 : UInt64 ← Library.strlen out' -- :31
    let mut whole : UInt64 := t12
    let t13 : Ptr ← alloc size_of_std_initializer_list_unsigned_long -- :32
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
    let loop_32 : Ptr ← unnamed.Texts.loop_32 outside e begin2 end2 -- :32
    begin2 := loop_32
    unnamed.End outside -- :38
    let t23 : Ptr := begin1
    let t24 : Ptr ← forward t23 1 8
    let t25 : Ptr := t24
    begin1 := t25
  return begin1

/-- `(anonymous namespace)::Texts`, openssl/errors.cc:21 -/
def unnamed.Texts (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list_unsigned_long -- :22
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
  let loop_22 : Ptr ← unnamed.Texts.loop_22 outside begin1 end1 -- :22
  begin1 := loop_22

/-- `calls`, openssl/errors.cc:269 -/
def calls_2 (outside : Outside) : M Unit := do
  unnamed.Texts outside -- :270
  unnamed.Long outside -- :271
  unnamed.OfSystem outside -- :272
  unnamed.Marks outside -- :273
  unnamed.Printed outside -- :274
  unnamed.Room outside -- :275
  unnamed.Objects outside -- :276
  unnamed.Parameters outside -- :277
  unnamed.Memory outside -- :278

/-- `(anonymous namespace)::Measure`, openssl/errors.cc:43 :48 -/
def unnamed.Measure.loop_48 (bytes : Ptr) (number : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :48
    if !(decide (i < (8 : Int32))) then
      break
    let t3 : Int32 ← mul (2 : Int32) i
    let t4 : Ptr ← forward number (toInt t3) 1
    let t5 : Ptr ← forward bytes (toInt i) 1
    let t6 : UInt8 ← load UInt8 t5
    let t7 : Ptr ← alloc 8
    store t7 (cast Int32 t6)
    let t8 : Int32 ← Library.snprintf t4 (cast UInt64 (3 : Int32)) (Ptr.to 43 0) t7
    let t9 : Int32 := i
    let t10 : Int32 ← add t9 (1 : Int32)
    let t11 : Int32 := t10
    i := t11
  return i

/-- `(anonymous namespace)::Measure`, openssl/errors.cc:43 -/
def unnamed.Measure (outside : Outside) (line : Ptr) (size : UInt64) (unnamed' : Ptr) : M Int32 := do
  let mut line' : Ptr := line
  let mut size' : UInt64 := size
  let mut unnamed'2 : Ptr := unnamed'
  let own : Ptr ← alloc 8 -- :44
  let t1 : UInt64 ← outside.c.pthread_self
  store own t1
  let bytes : Ptr ← alloc 8 -- :45
  let t2 : Ptr ← Library.memcpy bytes own (cast UInt64 (8 : Int32)) -- :46
  let number : Ptr ← alloc 17 -- :47
  let mut i : Int32 := (0 : Int32) -- :48
  let loop_48 : Int32 ← unnamed.Measure.loop_48 bytes number i -- :48
  i := loop_48
  let t12 : Int32 ← Library.strncmp line' number (cast UInt64 (16 : Int32)) -- :49
  unnamed.N outside (cast Int64 (t12 == (0 : Int32)))
  unnamed.N outside (cast Int64 size') -- :50
  let t13 : Ptr ← forward line' (toInt (size' - (cast UInt64 (1 : Int32)))) 1 -- :51
  let t14 : Int8 ← load Int8 t13
  unnamed.N outside (cast Int64 ((cast Int32 t14) == (cast Int32 (10 : Int8))))
  let t15 : Ptr ← forward line' (toInt (16 : Int32)) 1 -- :52
  let t16 : Ptr ← alloc 8
  store t16 t15
  let t17 : Int32 ← outside.c.printf (Ptr.to 44 0) t16
  return (1 : Int32) -- :53

/-- `(anonymous namespace)::Print`, openssl/errors.cc:15 -/
def unnamed.Print (outside : Outside) (line : Ptr) (size : UInt64) (data : Ptr) : M Int32 := do
  let mut line' : Ptr := line
  let mut size' : UInt64 := size
  let mut data' : Ptr := data
  let t1 : Ptr ← Library.strchr line' (cast Int32 (58 : Int8)) -- :16
  let mut colon : Ptr := t1
  let t2 : Int ← Node.Cpp.distance colon line' 1 -- :17
  let t3 : Int ← Node.Cpp.distance colon line' 1
  let t4 : Ptr ← alloc 24
  store t4 (cast Int32 (ofInt t2 : Int64))
  store (t4 +ₚ 8) (cast Int32 ((size' - (cast UInt64 (ofInt t3 : Int64))) - (cast UInt64 (1 : Int32))))
  store (t4 +ₚ 16) colon
  let t5 : Int32 ← outside.c.printf (Ptr.to 47 0) t4
  return (if (data' == Ptr.null) then (1 : Int32) else (0 : Int32)) -- :18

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

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_UInt64_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : UInt64) (a2 : Ptr) : M Int32 := do
  if f == Ptr.code 0 then
    return (← unnamed.Print outside a0 a1 a2)
  if f == Ptr.code 1 then
    return (← unnamed.Measure outside a0 a1 a2)
  if f == Ptr.code 2 then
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
    pthread_self := c.pthread_self
    strerror := c.strerror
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
  " long 1 3080 1:error:03000064:digi 1 3080 1:error:03000064:digi",
  " long 1 3980 1:error:03000064:digi 1 3980 1:error:03000064:digi",
  " long 1 4080 1:error:03000064:digi 1 4080 1:error:03000064:digi",
  " long 1 4095 0:error:03000064:digi 1 45 1:err:3000064:6:0:64:",
  " long 1 4095 0:error:03000064:digi 1 45 1:err:3000064:6:0:64:",
  " 1 1099 1:error:03000064:digi",
  " 1 76 1:error:03000064:digi",
  " no number 1 136 1:error:03000064:digi 50331749 (03000065)",
  " 0 50331750 0",
  " bits error:92345678:system library::reason(302012024) error:03345678:digital envelope routines::reason(22136) error:00345678:lib(0)::reason(22136) error:16345678:STORE routines::reason(22136) error:7FB45678:lib(255)::reason(22136) error:FFFFFFFF:system library::reason(2139357183) error:037FFFFF:digital envelope routines::reason(262143) error:007FFFFF:lib(0)::reason(262143) error:167FFFFF:STORE routines::reason(262143) error:7FFFFFFF:lib(255)::reason(262143) error:80800000:system library::reason(8388608) error:03000000:digital envelope routines::digital envelope routines error:00000000:lib(0)::reason(0) error:16000000:STORE routines::STORE routines error:7F800000:lib(255)::reason(0) error:80040000:system library::reason(0) error:03040000:digital envelope routines::reason(0) error:00040000:lib(0)::reason(0) error:16040000:STORE routines::reason(0) error:7F840000:lib(255)::reason(0) error:FFFFFFFB:system library::reason(2139357179) error:037FFFFB:digital envelope routines::reason(262139) error:007FFFFB:lib(0)::reason(262139) error:167FFFFB:STORE routines::reason(262139) error:7FFFFFFB:lib(255)::reason(262139)",
  "system -1 Unknown error -1 (FFFFFFFF)",
  "system 0 Success (80000000)",
  "system 1 Operation not permitted (80000001)",
  "system 2 No such file or directory (80000002)",
  "system 3 No such process (80000003)",
  "system 4 Interrupted system call (80000004)",
  "system 5 Input/output error (80000005)",
  "system 6 No such device or address (80000006)",
  "system 7 Argument list too long (80000007)",
  "system 8 Exec format error (80000008)",
  "system 9 Bad file descriptor (80000009)",
  "system 10 No child processes (8000000A)",
  "system 11 Resource temporarily unavailable (8000000B)",
  "system 12 Cannot allocate memory (8000000C)",
  "system 13 Permission denied (8000000D)",
  "system 14 Bad address (8000000E)",
  "system 15 Block device required (8000000F)",
  "system 16 Device or resource busy (80000010)",
  "system 17 File exists (80000011)",
  "system 18 Invalid cross-device link (80000012)",
  "system 19 No such device (80000013)",
  "system 20 Not a directory (80000014)",
  "system 21 Is a directory (80000015)",
  "system 22 Invalid argument (80000016)",
  "system 23 Too many open files in system (80000017)",
  "system 24 Too many open files (80000018)",
  "system 25 Inappropriate ioctl for device (80000019)",
  "system 26 Text file busy (8000001A)",
  "system 27 File too large (8000001B)",
  "system 28 No space left on device (8000001C)",
  "system 29 Illegal seek (8000001D)",
  "system 30 Read-only file system (8000001E)",
  "system 31 Too many links (8000001F)",
  "system 32 Broken pipe (80000020)",
  "system 33 Numerical argument out of domain (80000021)",
  "system 34 Numerical result out of range (80000022)",
  "system 35 Resource deadlock avoided (80000023)",
  "system 36 File name too long (80000024)",
  "system 37 No locks available (80000025)",
  "system 38 Function not implemented (80000026)",
  "system 39 Directory not empty (80000027)",
  "system 40 Too many levels of symbolic links (80000028)",
  "system 41 Unknown error 41 (80000029)",
  "system 42 No message of desired type (8000002A)",
  "system 43 Identifier removed (8000002B)",
  "system 44 Channel number out of range (8000002C)",
  "system 45 Level 2 not synchronized (8000002D)",
  "system 46 Level 3 halted (8000002E)",
  "system 47 Level 3 reset (8000002F)",
  "system 48 Link number out of range (80000030)",
  "system 49 Protocol driver not attached (80000031)",
  "system 50 No CSI structure available (80000032)",
  "system 51 Level 2 halted (80000033)",
  "system 52 Invalid exchange (80000034)",
  "system 53 Invalid request descriptor (80000035)",
  "system 54 Exchange full (80000036)",
  "system 55 No anode (80000037)",
  "system 56 Invalid request code (80000038)",
  "system 57 Invalid slot (80000039)",
  "system 58 Unknown error 58 (8000003A)",
  "system 59 Bad font file format (8000003B)",
  "system 60 Device not a stream (8000003C)",
  "system 61 No data available (8000003D)",
  "system 62 Timer expired (8000003E)",
  "system 63 Out of streams resources (8000003F)",
  "system 64 Machine is not on the network (80000040)",
  "system 65 Package not installed (80000041)",
  "system 66 Object is remote (80000042)",
  "system 67 Link has been severed (80000043)",
  "system 68 Advertise error (80000044)",
  "system 69 Srmount error (80000045)",
  "system 70 Communication error on send (80000046)",
  "system 71 Protocol error (80000047)",
  "system 72 Multihop attempted (80000048)",
  "system 73 RFS specific error (80000049)",
  "system 74 Bad message (8000004A)",
  "system 75 Value too large for defined data type (8000004B)",
  "system 76 Name not unique on network (8000004C)",
  "system 77 File descriptor in bad state (8000004D)",
  "system 78 Remote address changed (8000004E)",
  "system 79 Can not access a needed shared library (8000004F)",
  "system 80 Accessing a corrupted shared library (80000050)",
  "system 81 .lib section in a.out corrupted (80000051)",
  "system 82 Attempting to link in too many shared libraries (80000052)",
  "system 83 Cannot exec a shared library directly (80000053)",
  "system 84 Invalid or incomplete multibyte or wide character (80000054)",
  "system 85 Interrupted system call should be restarted (80000055)",
  "system 86 Streams pipe error (80000056)",
  "system 87 Too many users (80000057)",
  "system 88 Socket operation on non-socket (80000058)",
  "system 89 Destination address required (80000059)",
  "system 90 Message too long (8000005A)",
  "system 91 Protocol wrong type for socket (8000005B)",
  "system 92 Protocol not available (8000005C)",
  "system 93 Protocol not supported (8000005D)",
  "system 94 Socket type not supported (8000005E)",
  "system 95 Operation not supported (8000005F)",
  "system 96 Protocol family not supported (80000060)",
  "system 97 Address family not supported by protocol (80000061)",
  "system 98 Address already in use (80000062)",
  "system 99 Cannot assign requested address (80000063)",
  "system 100 Network is down (80000064)",
  "system 101 Network is unreachable (80000065)",
  "system 102 Network dropped connection on reset (80000066)",
  "system 103 Software caused connection abort (80000067)",
  "system 104 Connection reset by peer (80000068)",
  "system 105 No buffer space available (80000069)",
  "system 106 Transport endpoint is already connected (8000006A)",
  "system 107 Transport endpoint is not connected (8000006B)",
  "system 108 Cannot send after transport endpoint shutdown (8000006C)",
  "system 109 Too many references: cannot splice (8000006D 109:)",
  "system 110 Connection timed out (8000006E)",
  "system 111 Connection refused (8000006F)",
  "system 112 Host is down (80000070)",
  "system 113 No route to host (80000071)",
  "system 114 Operation already in progress (80000072)",
  "system 115 Operation now in progress (80000073)",
  "system 116 Stale file handle (80000074)",
  "system 117 Structure needs cleaning (80000075)",
  "system 118 Not a XENIX named type file (80000076)",
  "system 119 No XENIX semaphores available (80000077)",
  "system 120 Is a named type file (80000078)",
  "system 121 Remote I/O error (80000079)",
  "system 122 Disk quota exceeded (8000007A)",
  "system 123 No medium found (8000007B)",
  "system 124 Wrong medium type (8000007C)",
  "system 125 Operation canceled (8000007D)",
  "system 126 Required key not available (8000007E)",
  "system 127 Key has expired (8000007F)",
  "system 128 Key has been revoked (80000080)",
  "system 129 Key was rejected by service (80000081)",
  "system 130 Owner died (80000082)",
  "system 131 State not recoverable (80000083)",
  "system 132 Operation not possible due to RF-kill (80000084)",
  "system 133 Memory page has hardware error (80000085)",
  "system 134 Unknown error 134 (80000086)",
  "system 135 Unknown error 135 (80000087)",
  "system 136 Unknown error 136 (80000088)",
  "system 137 Unknown error 137 (80000089)",
  "system 138 Unknown error 138 (8000008A)",
  "system 139 Unknown error 139 (8000008B)",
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
