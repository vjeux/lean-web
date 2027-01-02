import NodeHost.Printed

/-! `crates/node-source/tests/openssl/derivations.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.DerivationsTest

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

/-- The place of `(anonymous namespace)::Derivation::own`. -/
@[simp] abbrev at_unnamed_Derivation_own : Nat := 0

/-- The place of `(anonymous namespace)::Words::all`. -/
@[simp] abbrev at_unnamed_Words_all : Nat := 0

/-- The place of `(anonymous namespace)::Words::count`. -/
@[simp] abbrev at_unnamed_Words_count : Nat := 728

/-- The place of `(anonymous namespace)::Words::numbers`. -/
@[simp] abbrev at_unnamed_Words_numbers : Nat := 672

/-- The place of `(anonymous namespace)::Words::sizes`. -/
@[simp] abbrev at_unnamed_Words_sizes : Nat := 560

/-- How many bytes a `ossl_param_st` has. -/
@[simp] abbrev size_of_ossl_param_st : Nat := 40

/-- How many bytes a `std::initializer_list<const char *>` has. -/
@[simp] abbrev size_of_std_initializer_list : Nat := 16

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- How many bytes a `(anonymous namespace)::Derivation` has. -/
@[simp] abbrev size_of_unnamed_Derivation : Nat := 8

/-- How many bytes a `(anonymous namespace)::Words` has. -/
@[simp] abbrev size_of_unnamed_Words : Nat := 736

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
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit
  /-- `EVP_KDF_CTX_free` -/
  EVP_KDF_CTX_free : Ptr → M Unit
  /-- `EVP_KDF_CTX_new` -/
  EVP_KDF_CTX_new : Ptr → M Ptr
  /-- `EVP_KDF_derive` -/
  EVP_KDF_derive : Ptr → Ptr → UInt64 → Ptr → M Int32
  /-- `EVP_KDF_fetch` -/
  EVP_KDF_fetch : Ptr → Ptr → Ptr → M Ptr
  /-- `EVP_KDF_free` -/
  EVP_KDF_free : Ptr → M Unit
  /-- `OSSL_LIB_CTX_free` -/
  OSSL_LIB_CTX_free : Ptr → M Unit
  /-- `OSSL_LIB_CTX_new` -/
  OSSL_LIB_CTX_new : M Ptr
  /-- `OSSL_PARAM_construct_end` -/
  OSSL_PARAM_construct_end : Ptr → M Unit
  /-- `OSSL_PARAM_construct_octet_string` -/
  OSSL_PARAM_construct_octet_string : Ptr → Ptr → Ptr → UInt64 → M Unit
  /-- `OSSL_PARAM_construct_uint32` -/
  OSSL_PARAM_construct_uint32 : Ptr → Ptr → Ptr → M Unit
  /-- `OSSL_PARAM_construct_uint64` -/
  OSSL_PARAM_construct_uint64 : Ptr → Ptr → Ptr → M Unit
  /-- `OSSL_PARAM_construct_utf8_string` -/
  OSSL_PARAM_construct_utf8_string : Ptr → Ptr → Ptr → UInt64 → M Unit
  /-- `OSSL_set_max_threads` -/
  OSSL_set_max_threads : Ptr → UInt64 → M Int32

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
  Node.Cpp.zeros 800,
  Node.Cpp.zeros 40000,
  Node.Cpp.text 1 "hkdf",
  Node.Cpp.text 1 "HKDF",
  Node.Cpp.text 1 "scrypt",
  Node.Cpp.text 1 "id-scrypt",
  Node.Cpp.text 1 "PBKDF2",
  Node.Cpp.text 1 "1.2.840.113549.1.5.12",
  Node.Cpp.text 1 "argon2id",
  Node.Cpp.text 1 "nope",
  Node.Cpp.text 1 "sha256",
  Node.Cpp.text 1 "ARGON2D",
  Node.Cpp.text 1 "argon2i",
  Node.Cpp.text 1 "ARGON2ID",
  Node.Cpp.text 1 "pass",
  Node.Cpp.text 1 "salt",
  Node.Cpp.text 1 "iter",
  Node.Cpp.text 1 "memcost",
  Node.Cpp.text 1 "lanes",
  Node.Cpp.text 1 "secret",
  Node.Cpp.text 1 "ad",
  Node.Cpp.text 1 "0123456789",
  Node.Cpp.text 1 "threads",
  Node.Cpp.text 1 "size",
  Node.Cpp.text 1 "version",
  Node.Cpp.text 1 "early_clean",
  Node.Cpp.text 1 "properties",
  Node.Cpp.text 1 "provider=other",
  Node.Cpp.text 1 "SCRYPT",
  Node.Cpp.text 1 "n",
  Node.Cpp.text 1 "r",
  Node.Cpp.text 1 "p",
  Node.Cpp.text 1 "maxmem_bytes",
  Node.Cpp.text 1 "abc",
  Node.Cpp.text 1 "provider=default",
  Node.Cpp.text 1 "sha1",
  Node.Cpp.text 1 "SHA256",
  Node.Cpp.text 1 "sha3-256",
  Node.Cpp.text 1 "sm3",
  Node.Cpp.text 1 "shake256",
  Node.Cpp.text 1 "null",
  Node.Cpp.text 1 "digest",
  Node.Cpp.text 1 "pkcs5",
  Node.Cpp.text 1 "5",
  Node.Cpp.text 1 "sha3-512",
  Node.Cpp.text 1 "blake2s256",
  Node.Cpp.text 1 "shake128",
  Node.Cpp.text 1 "md5-sha1",
  Node.Cpp.text 1 "extract_and_expand",
  Node.Cpp.text 1 "EXTRACT_ONLY",
  Node.Cpp.text 1 "EXPAND_ONLY",
  Node.Cpp.text 1 "other",
  Node.Cpp.text 1 "mode",
  Node.Cpp.text 1 "key",
  Node.Cpp.text 1 "info",
  Node.Cpp.text 1 "\n",
  Node.Cpp.text 1 ":error:",
  Node.Cpp.text 1 " (%.8s",
  Node.Cpp.text 1 "%s%.*s)",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 " ",
  Node.Cpp.text 1 "%02x",
  Node.Cpp.text 1 " %s",
  Node.Cpp.text 1 " %ld"]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0]).toArray

/-- `std::initializer_list::begin`, initializer_list:83 -/
def std.initializer_list.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Ptr") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `calls`, openssl/derivations.cc:238 :239 -/
def calls_2.loop_239 (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :239
    if !(decide (i < (800 : Int32))) then
      break
    let t1 : Int32 ← mul i (7 : Int32)
    let t2 : Int32 ← quotient i (256 : Int32)
    let t3 : Int32 ← add t1 t2
    let t4 : Ptr ← forward (Ptr.to 0 0) (toInt i) 1
    let t5 : UInt8 := (cast UInt8 t3)
    store t4 t5
    let t6 : Int32 := i
    let t7 : Int32 ← add t6 (1 : Int32)
    let t8 : Int32 := t7
    i := t8
  return i

/-- `(anonymous namespace)::Derivation::Derivation`, openssl/derivations.cc:41 -/
def unnamed.Derivation.Derivation_41 (outside : Outside) (this : Ptr) (name : Ptr) (library : Ptr) : M Unit := do
  let mut name' : Ptr := name
  let mut library' : Ptr := library
  let t1 : Ptr ← outside.openssl.EVP_KDF_fetch library' name' Ptr.null -- :41
  let t2 : Ptr ← outside.openssl.EVP_KDF_CTX_new t1
  let t3 : Ptr := t2
  store (this +ₚ at_unnamed_Derivation_own) t3

/-- `(anonymous namespace)::Derivation::~Derivation`, openssl/derivations.cc:48 -/
def unnamed.Derivation.end_Derivation (outside : Outside) (this : Ptr) : M Unit := do
  let t1 : Ptr ← load Ptr (this +ₚ at_unnamed_Derivation_own) -- :48
  outside.openssl.EVP_KDF_CTX_free t1

/-- `(anonymous namespace)::Words::Words`, openssl/derivations.cc:15 -/
def unnamed.Words.Words_15 (this : Ptr) : M Unit := do
  store (this +ₚ at_unnamed_Words_count) (0 : Int32)

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 63 0) t1

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 40 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 62 0) t2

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
    let t6 : Int32 ← outside.c.printf (Ptr.to 61 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 60 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 0) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 55 0) t1
  let t3 : Ptr ← outside.c.place_of_stdout -- :34
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← outside.c.fflush t4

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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 56 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 57 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 59 0) else (Ptr.to 60 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 58 0) t15
  return (1 : Int32) -- :27

/-- `ossl_param_st::operator=`, node/openssl/core.h:85 -/
def ossl_param_st.operatorIs_85 (this : Ptr) (unnamed' : Ptr) : M Ptr := do
  let t1 : Ptr ← load Ptr (unnamed' +ₚ at_ossl_param_st_key) -- :85
  let t2 : Ptr := t1
  store (this +ₚ at_ossl_param_st_key) t2
  let t3 : UInt32 ← load UInt32 (unnamed' +ₚ at_ossl_param_st_data_type)
  let t4 : UInt32 := t3
  store (this +ₚ at_ossl_param_st_data_type) t4
  let t5 : Ptr ← load Ptr (unnamed' +ₚ at_ossl_param_st_data)
  let t6 : Ptr := t5
  store (this +ₚ at_ossl_param_st_data) t6
  let t7 : UInt64 ← load UInt64 (unnamed' +ₚ at_ossl_param_st_data_size)
  let t8 : UInt64 := t7
  store (this +ₚ at_ossl_param_st_data_size) t8
  let t9 : UInt64 ← load UInt64 (unnamed' +ₚ at_ossl_param_st_return_size)
  let t10 : UInt64 := t9
  store (this +ₚ at_ossl_param_st_return_size) t10
  return this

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

/-- `calls`, openssl/derivations.cc:238 :240 -/
def calls_2.loop_240 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :240
    if !(begin1 != end1) then
      break
    let t13 : Ptr ← load Ptr begin1
    let mut name : Ptr := t13
    let t14 : Ptr ← outside.openssl.EVP_KDF_fetch Ptr.null name Ptr.null -- :241
    let mut own : Ptr := t14
    unnamed.S outside name -- :242
    unnamed.N outside (cast Int64 (own == Ptr.null)) -- :243
    outside.openssl.EVP_KDF_free own -- :244
    let t15 : Ptr := begin1
    let t16 : Ptr ← forward t15 1 8
    let t17 : Ptr := t16
    begin1 := t17
  return begin1

/-- `(anonymous namespace)::Words::End`, openssl/derivations.cc:33 -/
def unnamed.Words.End (outside : Outside) (this : Ptr) : M Ptr := do
  let t1 : Ptr ← alloc size_of_ossl_param_st -- :34
  outside.openssl.OSSL_PARAM_construct_end t1
  let t2 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t3 : Ptr ← forward (this +ₚ at_unnamed_Words_all) (toInt t2) 40
  let t4 : Ptr ← ossl_param_st.operatorIs_85 t3 t1
  return (this +ₚ at_unnamed_Words_all) -- :35

/-- `(anonymous namespace)::Derivation::Derive`, openssl/derivations.cc:42 -/
def unnamed.Derivation.Derive (outside : Outside) (this : Ptr) (words : Ptr) (n : UInt64) (hasPlace : Bool) : M Unit := do
  let mut words' : Ptr := words
  let mut n' : UInt64 := n
  let mut hasPlace' : Bool := hasPlace
  let out : Ptr ← alloc 300 -- :43
  let t1 : Ptr ← load Ptr (this +ₚ at_unnamed_Derivation_own) -- :44
  let mut t3 : Ptr := (default : Ptr)
  if (words' == Ptr.null) then
    t3 := Ptr.null
  else
    let t4 : Ptr ← unnamed.Words.End outside words'
    t3 := t4
  let t5 : Ptr := t3
  let t6 : Int32 ← outside.openssl.EVP_KDF_derive t1 (if hasPlace' then out else Ptr.null) n' t5
  let mut done : Int32 := t6
  unnamed.N outside (cast Int64 done) -- :45
  if ((done == (1 : Int32)) && hasPlace') then -- :46
    unnamed.Bytes outside out n'

/-- `(anonymous namespace)::Words::Large`, openssl/derivations.cc:23 -/
def unnamed.Words.Large (outside : Outside) (this : Ptr) (name : Ptr) (n : UInt64) : M Unit := do
  let mut name' : Ptr := name
  let mut n' : UInt64 := n
  let t1 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count) -- :24
  let t2 : Ptr ← forward (this +ₚ at_unnamed_Words_sizes) (toInt t1) 8
  let t3 : UInt64 := n'
  store t2 t3
  let t4 : Ptr ← alloc size_of_ossl_param_st -- :25
  let t5 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t6 : Ptr ← forward (this +ₚ at_unnamed_Words_sizes) (toInt t5) 8
  outside.openssl.OSSL_PARAM_construct_uint64 t4 name' t6
  let t7 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t8 : Ptr ← forward (this +ₚ at_unnamed_Words_all) (toInt t7) 40
  let t9 : Ptr ← ossl_param_st.operatorIs_85 t8 t4
  let t10 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count) -- :26
  let t11 : Int32 ← add t10 (1 : Int32)
  let t12 : Int32 := t11
  store (this +ₚ at_unnamed_Words_count) t12

/-- `(anonymous namespace)::Words::Number`, openssl/derivations.cc:28 -/
def unnamed.Words.Number (outside : Outside) (this : Ptr) (name : Ptr) (n : UInt32) : M Unit := do
  let mut name' : Ptr := name
  let mut n' : UInt32 := n
  let t1 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count) -- :29
  let t2 : Ptr ← forward (this +ₚ at_unnamed_Words_numbers) (toInt t1) 4
  let t3 : UInt32 := n'
  store t2 t3
  let t4 : Ptr ← alloc size_of_ossl_param_st -- :30
  let t5 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t6 : Ptr ← forward (this +ₚ at_unnamed_Words_numbers) (toInt t5) 4
  outside.openssl.OSSL_PARAM_construct_uint32 t4 name' t6
  let t7 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t8 : Ptr ← forward (this +ₚ at_unnamed_Words_all) (toInt t7) 40
  let t9 : Ptr ← ossl_param_st.operatorIs_85 t8 t4
  let t10 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count) -- :31
  let t11 : Int32 ← add t10 (1 : Int32)
  let t12 : Int32 := t11
  store (this +ₚ at_unnamed_Words_count) t12

/-- `(anonymous namespace)::Words::Octets`, openssl/derivations.cc:22 -/
def unnamed.Words.Octets (outside : Outside) (this : Ptr) (name : Ptr) (own : Ptr) (n : UInt64) : M Unit := do
  let mut name' : Ptr := name
  let mut own' : Ptr := own
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc size_of_ossl_param_st -- :22
  outside.openssl.OSSL_PARAM_construct_octet_string t1 name' own' n'
  let t2 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t3 : Int32 ← add t2 (1 : Int32)
  let t4 : Int32 := t3
  store (this +ₚ at_unnamed_Words_count) t4
  let t5 : Ptr ← forward (this +ₚ at_unnamed_Words_all) (toInt t2) 40
  let t6 : Ptr ← ossl_param_st.operatorIs_85 t5 t1

/-- `(anonymous namespace)::Words::Text`, openssl/derivations.cc:21 -/
def unnamed.Words.Text (outside : Outside) (this : Ptr) (name : Ptr) (own : Ptr) : M Unit := do
  let mut name' : Ptr := name
  let mut own' : Ptr := own
  let t1 : Ptr ← alloc size_of_ossl_param_st -- :21
  outside.openssl.OSSL_PARAM_construct_utf8_string t1 name' own' (cast UInt64 (0 : Int32))
  let t2 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t3 : Int32 ← add t2 (1 : Int32)
  let t4 : Int32 := t3
  store (this +ₚ at_unnamed_Words_count) t4
  let t5 : Ptr ← forward (this +ₚ at_unnamed_Words_all) (toInt t2) 40
  let t6 : Ptr ← ossl_param_st.operatorIs_85 t5 t1

/-- `(anonymous namespace)::Argon2`, openssl/derivations.cc:173 :196 -/
def unnamed.Argon2.loop_196 (outside : Outside) (library : Ptr) (step₀ : Int32) : M Int32 := do
  let mut step : Int32 := step₀
  for _ in Rounds.mk do -- :196
    if !(decide (step < (32 : Int32))) then
      break
    let own' : Ptr ← alloc size_of_unnamed_Derivation -- :197
    unnamed.Derivation.Derivation_41 outside own' (Ptr.to 13 0) (if (decide (step ≥ (24 : Int32))) then library else Ptr.null)
    let words' : Ptr ← alloc size_of_unnamed_Words -- :198
    unnamed.Words.Words_15 words'
    if (step != (1 : Int32)) then -- :199
      unnamed.Words.Octets outside words' (Ptr.to 14 0) (Ptr.to 0 0) (cast UInt64 (if (step == (2 : Int32)) then (0 : Int32) else (5 : Int32)))
    if (step == (3 : Int32)) then -- :200
      unnamed.Words.Octets outside words' (Ptr.to 14 0) Ptr.null (cast UInt64 (0 : Int32))
    if (step != (4 : Int32)) then -- :201
      unnamed.Words.Octets outside words' (Ptr.to 15 0) (Ptr.to 0 0) (cast UInt64 (if (step == (5 : Int32)) then (7 : Int32) else (16 : Int32)))
    if (step == (6 : Int32)) then -- :202
      unnamed.Words.Text outside words' (Ptr.to 15 0) (Ptr.to 21 0)
    if (step == (7 : Int32)) then -- :203
      unnamed.Words.Number outside words' (Ptr.to 16 0) (cast UInt32 (0 : Int32))
    if (step == (8 : Int32)) then -- :204
      unnamed.Words.Number outside words' (Ptr.to 17 0) (cast UInt32 (7 : Int32))
    if (step == (9 : Int32)) then -- :205
      unnamed.Words.Number outside words' (Ptr.to 18 0) (cast UInt32 (0 : Int32))
    if (step == (10 : Int32)) then -- :206
      unnamed.Words.Number outside words' (Ptr.to 18 0) (cast UInt32 (16777216 : Int32))
    if (step == (11 : Int32)) then -- :207
      unnamed.Words.Number outside words' (Ptr.to 18 0) (cast UInt32 (2 : Int32))
    if (step == (12 : Int32)) then -- :208
      unnamed.Words.Number outside words' (Ptr.to 22 0) (cast UInt32 (0 : Int32))
    if (step == (13 : Int32)) then -- :209
      unnamed.Words.Number outside words' (Ptr.to 22 0) (cast UInt32 (16777216 : Int32))
    if (step == (14 : Int32)) then -- :210
      unnamed.Words.Number outside words' (Ptr.to 22 0) (cast UInt32 (2 : Int32))
    if (step == (15 : Int32)) then -- :211
      unnamed.Words.Number outside words' (Ptr.to 23 0) (cast UInt32 (3 : Int32))
    if (step == (16 : Int32)) then -- :212
      unnamed.Words.Number outside words' (Ptr.to 23 0) (cast UInt32 (30 : Int32))
    if (step == (17 : Int32)) then -- :213
      unnamed.Words.Number outside words' (Ptr.to 23 0) (cast UInt32 (32 : Int32))
    if (step == (18 : Int32)) then -- :214
      unnamed.Words.Number outside words' (Ptr.to 24 0) (cast UInt32 (19 : Int32))
    if (step == (19 : Int32)) then -- :215
      unnamed.Words.Number outside words' (Ptr.to 24 0) (cast UInt32 (18 : Int32))
    if (step == (20 : Int32)) then -- :216
      unnamed.Words.Number outside words' (Ptr.to 25 0) (cast UInt32 (1 : Int32))
    if (step == (20 : Int32)) then -- :217
      let t37 : Ptr ← forward (Ptr.to 0 0) (toInt (9 : Int32)) 1
      unnamed.Words.Octets outside words' (Ptr.to 19 0) t37 (cast UInt64 (4 : Int32))
    if (step == (21 : Int32)) then -- :218
      unnamed.Words.Text outside words' (Ptr.to 26 0) (Ptr.to 27 0)
    if (step == (22 : Int32)) then -- :219
      unnamed.Words.Number outside words' (Ptr.to 26 0) (cast UInt32 (1 : Int32))
    if (step == (23 : Int32)) then -- :220
      let t38 : UInt64 ← shiftLeft (1 : UInt64) (40 : Int32)
      unnamed.Words.Large outside words' (Ptr.to 16 0) t38
    if (decide (step ≥ (24 : Int32))) then -- :221
      let t39 : Int32 ← sub step (23 : Int32) -- :222
      unnamed.Words.Number outside words' (Ptr.to 22 0) (cast UInt32 t39)
      unnamed.Words.Number outside words' (Ptr.to 18 0) (cast UInt32 (if (decide (step < (27 : Int32))) then (3 : Int32) else (8 : Int32))) -- :223
      unnamed.Words.Number outside words' (Ptr.to 17 0) (cast UInt32 (64 : Int32)) -- :224
    unnamed.Derivation.Derive outside own' words' (cast UInt64 (32 : Int32)) true -- :226
    unnamed.Derivation.Derive outside own' Ptr.null (cast UInt64 (32 : Int32)) true -- :227
    unnamed.Derivation.Derive outside own' Ptr.null (cast UInt64 (3 : Int32)) true -- :228
    unnamed.End outside -- :229
    unnamed.Derivation.end_Derivation outside own'
    let t41 : Int32 := step
    let t42 : Int32 ← add t41 (1 : Int32)
    let t43 : Int32 := t42
    step := t43
  return step

/-- `(anonymous namespace)::Argon2`, openssl/derivations.cc:173 :194 -/
def unnamed.Argon2.from_194 (outside : Outside) : M Unit := do
  let t32 : Ptr ← outside.openssl.OSSL_LIB_CTX_new -- :194
  let mut library : Ptr := t32
  let t33 : Int32 ← outside.openssl.OSSL_set_max_threads library (cast UInt64 (3 : Int32)) -- :195
  unnamed.N outside (cast Int64 t33)
  let mut step : Int32 := (0 : Int32) -- :196
  let loop_196 : Int32 ← unnamed.Argon2.loop_196 outside library step -- :196
  step := loop_196
  outside.openssl.OSSL_LIB_CTX_free library -- :231
  let t44 : Int32 ← outside.openssl.OSSL_set_max_threads Ptr.null (cast UInt64 (0 : Int32)) -- :232
  unnamed.N outside (cast Int64 t44)
  unnamed.End outside -- :233
  return ()

/-- `(anonymous namespace)::Argon2`, openssl/derivations.cc:173 :177 -/
def unnamed.Argon2.loop_177 (outside : Outside) (name : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :177
    if !(begin2 != end2) then
      break
    let one : Ptr := begin2
    let own : Ptr ← alloc size_of_unnamed_Derivation -- :178
    unnamed.Derivation.Derivation_41 outside own name Ptr.null
    let words : Ptr ← alloc size_of_unnamed_Words -- :179
    unnamed.Words.Words_15 words
    unnamed.Words.Octets outside words (Ptr.to 14 0) (Ptr.to 0 0) (cast UInt64 (11 : Int32)) -- :180
    let t7 : Ptr ← forward (Ptr.to 0 0) (toInt (50 : Int32)) 1 -- :181
    unnamed.Words.Octets outside words (Ptr.to 15 0) t7 (cast UInt64 (8 : Int32))
    let t8 : Ptr ← forward one (toInt (0 : Int32)) 4 -- :182
    let t9 : UInt32 ← load UInt32 t8
    unnamed.Words.Number outside words (Ptr.to 16 0) t9
    let t10 : Ptr ← forward one (toInt (1 : Int32)) 4 -- :183
    let t11 : UInt32 ← load UInt32 t10
    unnamed.Words.Number outside words (Ptr.to 17 0) t11
    let t12 : Ptr ← forward one (toInt (2 : Int32)) 4 -- :184
    let t13 : UInt32 ← load UInt32 t12
    unnamed.Words.Number outside words (Ptr.to 18 0) t13
    let t14 : Ptr ← forward one (toInt (3 : Int32)) 4 -- :185
    let t15 : UInt32 ← load UInt32 t14
    let mut t18 : Bool := (t15 == (cast UInt32 (64 : Int32)))
    if !t18 then
      let t16 : Ptr ← forward one (toInt (3 : Int32)) 4
      let t17 : UInt32 ← load UInt32 t16
      t18 := (t17 == (cast UInt32 (12 : Int32)))
    let t19 : Bool := t18
    if t19 then
      let t20 : Ptr ← forward (Ptr.to 0 0) (toInt (3 : Int32)) 1 -- :186
      unnamed.Words.Octets outside words (Ptr.to 19 0) t20 (cast UInt64 (8 : Int32))
      let t21 : Ptr ← forward (Ptr.to 0 0) (toInt (4 : Int32)) 1 -- :187
      unnamed.Words.Octets outside words (Ptr.to 20 0) t21 (cast UInt64 (12 : Int32))
    let t22 : Ptr ← forward one (toInt (3 : Int32)) 4 -- :189
    let t23 : UInt32 ← load UInt32 t22
    unnamed.Derivation.Derive outside own words (cast UInt64 t23) true
    let t24 : Ptr ← forward one (toInt (3 : Int32)) 4 -- :190
    let t25 : UInt32 ← load UInt32 t24
    unnamed.Derivation.Derive outside own Ptr.null (cast UInt64 t25) true
    unnamed.End outside -- :191
    unnamed.Derivation.end_Derivation outside own
    let t26 : Ptr := begin2
    let t27 : Ptr ← forward t26 1 16
    let t28 : Ptr := t27
    begin2 := t28
  return begin2

/-- `(anonymous namespace)::Argon2`, openssl/derivations.cc:173 :174 -/
def unnamed.Argon2.loop_174 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :174
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut name : Ptr := t5
    unnamed.S outside name -- :175
    let all : Ptr ← alloc 80 -- :176
    store all (cast UInt32 (1 : Int32))
    store (all +ₚ 4) (cast UInt32 (8 : Int32))
    store (all +ₚ 8) (cast UInt32 (1 : Int32))
    store (all +ₚ 12) (cast UInt32 (4 : Int32))
    store (all +ₚ 16) (cast UInt32 (3 : Int32))
    store ((all +ₚ 16) +ₚ 4) (cast UInt32 (32 : Int32))
    store ((all +ₚ 16) +ₚ 8) (cast UInt32 (1 : Int32))
    store ((all +ₚ 16) +ₚ 12) (cast UInt32 (64 : Int32))
    store (all +ₚ 32) (cast UInt32 (2 : Int32))
    store ((all +ₚ 32) +ₚ 4) (cast UInt32 (40 : Int32))
    store ((all +ₚ 32) +ₚ 8) (cast UInt32 (2 : Int32))
    store ((all +ₚ 32) +ₚ 12) (cast UInt32 (65 : Int32))
    store (all +ₚ 48) (cast UInt32 (1 : Int32))
    store ((all +ₚ 48) +ₚ 4) (cast UInt32 (71 : Int32))
    store ((all +ₚ 48) +ₚ 8) (cast UInt32 (4 : Int32))
    store ((all +ₚ 48) +ₚ 12) (cast UInt32 (128 : Int32))
    store (all +ₚ 64) (cast UInt32 (3 : Int32))
    store ((all +ₚ 64) +ₚ 4) (cast UInt32 (33 : Int32))
    store ((all +ₚ 64) +ₚ 8) (cast UInt32 (4 : Int32))
    store ((all +ₚ 64) +ₚ 12) (cast UInt32 (12 : Int32))
    let range2 : Ptr := all -- :177
    let mut begin2 : Ptr := range2
    let t6 : Ptr ← forward range2 (toInt (5 : Int64)) 16
    let mut end2 : Ptr := t6
    let loop_177 : Ptr ← unnamed.Argon2.loop_177 outside name begin2 end2 -- :177
    begin2 := loop_177
    let t29 : Ptr := begin1
    let t30 : Ptr ← forward t29 1 8
    let t31 : Ptr := t30
    begin1 := t31
  return begin1

/-- `(anonymous namespace)::Argon2`, openssl/derivations.cc:173 -/
def unnamed.Argon2 (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :174
  let t2 : Ptr ← alloc 24
  store t2 (Ptr.to 11 0)
  store (t2 +ₚ 8) (Ptr.to 12 0)
  store (t2 +ₚ 16) (Ptr.to 13 0)
  store t1 t2
  store (t1 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_174 : Ptr ← unnamed.Argon2.loop_174 outside begin1 end1 -- :174
  begin1 := loop_174
  let from_194 : Unit ← unnamed.Argon2.from_194 outside -- :194
  return from_194

/-- `(anonymous namespace)::Hkdf`, openssl/derivations.cc:51 :70 -/
def unnamed.Hkdf.loop_70 (outside : Outside) (step₀ : Int32) : M Int32 := do
  let mut step : Int32 := step₀
  for _ in Rounds.mk do -- :70
    if !(decide (step < (16 : Int32))) then
      break
    let own' : Ptr ← alloc size_of_unnamed_Derivation -- :71
    unnamed.Derivation.Derivation_41 outside own' (Ptr.to 3 0) Ptr.null
    let words' : Ptr ← alloc size_of_unnamed_Words -- :72
    unnamed.Words.Words_15 words'
    if (step != (1 : Int32)) then -- :73
      unnamed.Words.Text outside words' (Ptr.to 41 0) (Ptr.to 10 0)
    if (step == (2 : Int32)) then -- :74
      unnamed.Words.Number outside words' (Ptr.to 52 0) (cast UInt32 (2 : Int32))
    if (step == (3 : Int32)) then -- :75
      unnamed.Words.Number outside words' (Ptr.to 52 0) (cast UInt32 (3 : Int32))
    if (step == (4 : Int32)) then -- :76
      unnamed.Words.Octets outside words' (Ptr.to 52 0) (Ptr.to 0 0) (cast UInt64 (4 : Int32))
    if (step != (5 : Int32)) then -- :77
      unnamed.Words.Octets outside words' (Ptr.to 53 0) (Ptr.to 0 0) (cast UInt64 (if (step == (6 : Int32)) then (0 : Int32) else (20 : Int32)))
    if (step == (7 : Int32)) then -- :78
      unnamed.Words.Octets outside words' (Ptr.to 15 0) (Ptr.to 0 0) (cast UInt64 (0 : Int32))
    if (step == (8 : Int32)) then -- :79
      unnamed.Words.Octets outside words' (Ptr.to 15 0) Ptr.null (cast UInt64 (0 : Int32))
    if (step == (9 : Int32)) then -- :80
      unnamed.Words.Text outside words' (Ptr.to 15 0) (Ptr.to 33 0)
    if (step == (10 : Int32)) then -- :81
      unnamed.Words.Octets outside words' (Ptr.to 54 0) (Ptr.to 0 0) (cast UInt64 (3 : Int32)) -- :82
      unnamed.Words.Octets outside words' (Ptr.to 54 0) Ptr.null (cast UInt64 (0 : Int32)) -- :83
      let t28 : Ptr ← forward (Ptr.to 0 0) (toInt (5 : Int32)) 1 -- :84
      unnamed.Words.Octets outside words' (Ptr.to 54 0) t28 (cast UInt64 (4 : Int32))
    if (step == (11 : Int32)) then -- :86
      unnamed.Words.Octets outside words' (Ptr.to 54 0) (Ptr.to 1 0) (cast UInt64 (32768 : Int32))
    if (step == (12 : Int32)) then -- :87
      unnamed.Words.Octets outside words' (Ptr.to 54 0) (Ptr.to 1 0) (cast UInt64 (32769 : Int32))
    if (step == (13 : Int32)) then -- :88
      unnamed.Words.Text outside words' (Ptr.to 54 0) (Ptr.to 33 0)
    if (step == (14 : Int32)) then -- :89
      unnamed.Words.Octets outside words' (Ptr.to 41 0) (Ptr.to 0 0) (cast UInt64 (3 : Int32))
    unnamed.Derivation.Derive outside own' words' (cast UInt64 (33 : Int32)) true -- :90
    unnamed.Derivation.Derive outside own' Ptr.null (cast UInt64 (0 : Int32)) true -- :91
    let t29 : Int32 ← mul (255 : Int32) (32 : Int32) -- :92
    let t30 : Int32 ← add t29 (1 : Int32)
    unnamed.Derivation.Derive outside own' Ptr.null (cast UInt64 t30) false
    unnamed.Derivation.Derive outside own' Ptr.null (cast UInt64 (32 : Int32)) false -- :93
    unnamed.End outside -- :94
    unnamed.Derivation.end_Derivation outside own'
    let t31 : Int32 := step
    let t32 : Int32 ← add t31 (1 : Int32)
    let t33 : Int32 := t32
    step := t33
  return step

/-- `(anonymous namespace)::Hkdf`, openssl/derivations.cc:51 :70 -/
def unnamed.Hkdf.from_70 (outside : Outside) : M Unit := do
  let mut step : Int32 := (0 : Int32) -- :70
  let loop_70 : Int32 ← unnamed.Hkdf.loop_70 outside step -- :70
  step := loop_70
  return ()

/-- `(anonymous namespace)::Hkdf`, openssl/derivations.cc:51 :55 -/
def unnamed.Hkdf.loop_55 (outside : Outside) (digest : Ptr) (mode : Ptr) (begin3₀ : Ptr) (end3 : Ptr) : M Ptr := do
  let mut begin3 : Ptr := begin3₀
  for _ in Rounds.mk do -- :55
    if !(begin3 != end3) then
      break
    let t15 : Int32 ← load Int32 begin3
    let mut n : UInt64 := (cast UInt64 t15)
    let own : Ptr ← alloc size_of_unnamed_Derivation -- :56
    unnamed.Derivation.Derivation_41 outside own (Ptr.to 3 0) Ptr.null
    let words : Ptr ← alloc size_of_unnamed_Words -- :57
    unnamed.Words.Words_15 words
    unnamed.Words.Text outside words (Ptr.to 41 0) digest -- :58
    unnamed.Words.Text outside words (Ptr.to 52 0) mode -- :59
    unnamed.Words.Octets outside words (Ptr.to 53 0) (Ptr.to 0 0) (cast UInt64 (32 : Int32)) -- :60
    let t16 : Ptr ← forward (Ptr.to 0 0) (toInt (50 : Int32)) 1 -- :61
    unnamed.Words.Octets outside words (Ptr.to 15 0) t16 (cast UInt64 (7 : Int32))
    let t17 : Ptr ← forward (Ptr.to 0 0) (toInt (60 : Int32)) 1 -- :62
    unnamed.Words.Octets outside words (Ptr.to 54 0) t17 (cast UInt64 (9 : Int32))
    unnamed.Derivation.Derive outside own words n true -- :63
    unnamed.Derivation.Derive outside own Ptr.null n true -- :65
    unnamed.Derivation.end_Derivation outside own
    let t18 : Ptr := begin3
    let t19 : Ptr ← forward t18 1 4
    let t20 : Ptr := t19
    begin3 := t20
  return begin3

/-- `(anonymous namespace)::Hkdf`, openssl/derivations.cc:51 :54 -/
def unnamed.Hkdf.loop_54 (outside : Outside) (digest : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :54
    if !(begin2 != end2) then
      break
    let t10 : Ptr ← load Ptr begin2
    let mut mode : Ptr := t10
    let t11 : Ptr ← alloc size_of_std_initializer_list_int -- :55
    let t12 : Ptr ← alloc 16
    store t12 (20 : Int32)
    store (t12 +ₚ 4) (32 : Int32)
    store (t12 +ₚ 8) (64 : Int32)
    store (t12 +ₚ 12) (100 : Int32)
    store t11 t12
    store (t11 +ₚ 8) (4 : UInt64)
    let range3 : Ptr := t11
    let t13 : Ptr ← std.initializer_list.begin range3
    let mut begin3 : Ptr := t13
    let t14 : Ptr ← std.initializer_list_int.end_ range3
    let mut end3 : Ptr := t14
    let loop_55 : Ptr ← unnamed.Hkdf.loop_55 outside digest mode begin3 end3 -- :55
    begin3 := loop_55
    unnamed.End outside -- :67
    let t21 : Ptr := begin2
    let t22 : Ptr ← forward t21 1 8
    let t23 : Ptr := t22
    begin2 := t23
  return begin2

/-- `(anonymous namespace)::Hkdf`, openssl/derivations.cc:51 :53 -/
def unnamed.Hkdf.loop_53 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :53
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut digest : Ptr := t5
    let t6 : Ptr ← alloc size_of_std_initializer_list -- :54
    let t7 : Ptr ← alloc 32
    store t7 (Ptr.to 48 0)
    store (t7 +ₚ 8) (Ptr.to 49 0)
    store (t7 +ₚ 16) (Ptr.to 50 0)
    store (t7 +ₚ 24) (Ptr.to 51 0)
    store t6 t7
    store (t6 +ₚ 8) (4 : UInt64)
    let range2 : Ptr := t6
    let t8 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t8
    let t9 : Ptr ← std.initializer_list.end_ range2
    let mut end2 : Ptr := t9
    let loop_54 : Ptr ← unnamed.Hkdf.loop_54 outside digest begin2 end2 -- :54
    begin2 := loop_54
    let t24 : Ptr := begin1
    let t25 : Ptr ← forward t24 1 8
    let t26 : Ptr := t25
    begin1 := t26
  return begin1

/-- `(anonymous namespace)::Hkdf`, openssl/derivations.cc:51 -/
def unnamed.Hkdf (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 3 0) -- :52
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :53
  let t2 : Ptr ← alloc 64
  store t2 (Ptr.to 35 0)
  store (t2 +ₚ 8) (Ptr.to 36 0)
  store (t2 +ₚ 16) (Ptr.to 44 0)
  store (t2 +ₚ 24) (Ptr.to 45 0)
  store (t2 +ₚ 32) (Ptr.to 46 0)
  store (t2 +ₚ 40) (Ptr.to 40 0)
  store (t2 +ₚ 48) (Ptr.to 9 0)
  store (t2 +ₚ 56) (Ptr.to 47 0)
  store t1 t2
  store (t1 +ₚ 8) (8 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_53 : Ptr ← unnamed.Hkdf.loop_53 outside begin1 end1 -- :53
  begin1 := loop_53
  let from_70 : Unit ← unnamed.Hkdf.from_70 outside -- :70
  return from_70

/-- `(anonymous namespace)::Pbkdf2`, openssl/derivations.cc:98 :113 -/
def unnamed.Pbkdf2.loop_113 (outside : Outside) (step₀ : Int32) : M Int32 := do
  let mut step : Int32 := step₀
  for _ in Rounds.mk do -- :113
    if !(decide (step < (18 : Int32))) then
      break
    let own' : Ptr ← alloc size_of_unnamed_Derivation -- :114
    unnamed.Derivation.Derivation_41 outside own' (Ptr.to 6 0) Ptr.null
    let words' : Ptr ← alloc size_of_unnamed_Words -- :115
    unnamed.Words.Words_15 words'
    let mut isStrict : Bool := (decide (step ≥ (10 : Int32))) -- :116
    if isStrict then -- :117
      unnamed.Words.Number outside words' (Ptr.to 42 0) (cast UInt32 (0 : Int32))
    if (step != (1 : Int32)) then -- :118
      unnamed.Words.Octets outside words' (Ptr.to 14 0) (if (step == (2 : Int32)) then Ptr.null else (Ptr.to 0 0)) (cast UInt64 (if ((step == (2 : Int32)) || (step == (3 : Int32))) then (0 : Int32) else (5 : Int32)))
    if (step == (4 : Int32)) then -- :119
      unnamed.Words.Text outside words' (Ptr.to 15 0) (Ptr.to 33 0)
    if (step == (5 : Int32)) then -- :120
      unnamed.Words.Octets outside words' (Ptr.to 15 0) Ptr.null (cast UInt64 (0 : Int32))
    if (step == (6 : Int32)) then -- :121
      unnamed.Words.Octets outside words' (Ptr.to 15 0) Ptr.null (cast UInt64 (3 : Int32))
    if (decide (step > (6 : Int32))) then -- :122
      let t20 : Ptr ← forward (Ptr.to 0 0) (toInt (9 : Int32)) 1
      unnamed.Words.Octets outside words' (Ptr.to 15 0) t20 (cast UInt64 (if (step == (11 : Int32)) then (15 : Int32) else (16 : Int32)))
    if (step == (8 : Int32)) then -- :123
      unnamed.Words.Number outside words' (Ptr.to 16 0) (cast UInt32 (0 : Int32))
    if (step == (9 : Int32)) then -- :124
      unnamed.Words.Number outside words' (Ptr.to 42 0) (cast UInt32 (1 : Int32))
    if (step == (12 : Int32)) then -- :125
      unnamed.Words.Number outside words' (Ptr.to 16 0) (cast UInt32 (999 : Int32))
    if (step == (13 : Int32)) then -- :126
      unnamed.Words.Number outside words' (Ptr.to 16 0) (cast UInt32 (1000 : Int32))
    if ((step != (8 : Int32)) && (decide (step < (12 : Int32)))) then -- :127
      unnamed.Words.Number outside words' (Ptr.to 16 0) (cast UInt32 (if isStrict then (1001 : Int32) else (3 : Int32)))
    if (step == (14 : Int32)) then -- :128
      unnamed.Words.Number outside words' (Ptr.to 16 0) (cast UInt32 (1002 : Int32))
    if (step == (15 : Int32)) then -- :129
      unnamed.Words.Text outside words' (Ptr.to 16 0) (Ptr.to 43 0)
    if (step == (16 : Int32)) then -- :130
      unnamed.Words.Number outside words' (Ptr.to 16 0) (cast UInt32 (1003 : Int32))
    unnamed.Derivation.Derive outside own' words' (cast UInt64 (if (step == (14 : Int32)) then (13 : Int32) else (if (step == (16 : Int32)) then (14 : Int32) else (16 : Int32)))) true -- :131
    if (step != (17 : Int32)) then -- :132
      unnamed.Derivation.Derive outside own' Ptr.null (cast UInt64 (0 : Int32)) true
    unnamed.End outside -- :133
    unnamed.Derivation.end_Derivation outside own'
    let t25 : Int32 := step
    let t26 : Int32 ← add t25 (1 : Int32)
    let t27 : Int32 := t26
    step := t27
  return step

/-- `(anonymous namespace)::Pbkdf2`, openssl/derivations.cc:98 :113 -/
def unnamed.Pbkdf2.from_113 (outside : Outside) : M Unit := do
  let mut step : Int32 := (0 : Int32) -- :113
  let loop_113 : Int32 ← unnamed.Pbkdf2.loop_113 outside step -- :113
  step := loop_113
  return ()

/-- `(anonymous namespace)::Pbkdf2`, openssl/derivations.cc:98 :101 -/
def unnamed.Pbkdf2.loop_101 (outside : Outside) (digest : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :101
    if !(begin2 != end2) then
      break
    let t10 : Int32 ← load Int32 begin2
    let mut rounds : UInt64 := (cast UInt64 t10)
    let own : Ptr ← alloc size_of_unnamed_Derivation -- :102
    unnamed.Derivation.Derivation_41 outside own (Ptr.to 6 0) Ptr.null
    let words : Ptr ← alloc size_of_unnamed_Words -- :103
    unnamed.Words.Words_15 words
    unnamed.Words.Text outside words (Ptr.to 41 0) digest -- :104
    unnamed.Words.Octets outside words (Ptr.to 14 0) (Ptr.to 0 0) (cast UInt64 (11 : Int32)) -- :105
    let t11 : Ptr ← forward (Ptr.to 0 0) (toInt (50 : Int32)) 1 -- :106
    unnamed.Words.Octets outside words (Ptr.to 15 0) t11 (cast UInt64 (9 : Int32))
    unnamed.Words.Large outside words (Ptr.to 16 0) rounds -- :107
    unnamed.Derivation.Derive outside own words (cast UInt64 (50 : Int32)) true -- :108
    unnamed.Derivation.Derive outside own Ptr.null (cast UInt64 (7 : Int32)) true -- :109
    unnamed.Derivation.end_Derivation outside own
    let t12 : Ptr := begin2
    let t13 : Ptr ← forward t12 1 4
    let t14 : Ptr := t13
    begin2 := t14
  return begin2

/-- `(anonymous namespace)::Pbkdf2`, openssl/derivations.cc:98 :100 -/
def unnamed.Pbkdf2.loop_100 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :100
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut digest : Ptr := t5
    let t6 : Ptr ← alloc size_of_std_initializer_list_int -- :101
    let t7 : Ptr ← alloc 12
    store t7 (1 : Int32)
    store (t7 +ₚ 4) (2 : Int32)
    store (t7 +ₚ 8) (5 : Int32)
    store t6 t7
    store (t6 +ₚ 8) (3 : UInt64)
    let range2 : Ptr := t6
    let t8 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t8
    let t9 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t9
    let loop_101 : Ptr ← unnamed.Pbkdf2.loop_101 outside digest begin2 end2 -- :101
    begin2 := loop_101
    unnamed.End outside -- :111
    let t15 : Ptr := begin1
    let t16 : Ptr ← forward t15 1 8
    let t17 : Ptr := t16
    begin1 := t17
  return begin1

/-- `(anonymous namespace)::Pbkdf2`, openssl/derivations.cc:98 -/
def unnamed.Pbkdf2 (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 6 0) -- :99
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :100
  let t2 : Ptr ← alloc 56
  store t2 (Ptr.to 35 0)
  store (t2 +ₚ 8) (Ptr.to 36 0)
  store (t2 +ₚ 16) (Ptr.to 37 0)
  store (t2 +ₚ 24) (Ptr.to 38 0)
  store (t2 +ₚ 32) (Ptr.to 39 0)
  store (t2 +ₚ 40) (Ptr.to 40 0)
  store (t2 +ₚ 48) (Ptr.to 9 0)
  store t1 t2
  store (t1 +ₚ 8) (7 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_100 : Ptr ← unnamed.Pbkdf2.loop_100 outside begin1 end1 -- :100
  begin1 := loop_100
  let from_113 : Unit ← unnamed.Pbkdf2.from_113 outside -- :113
  return from_113

/-- `(anonymous namespace)::Scrypt`, openssl/derivations.cc:137 :142 -/
def unnamed.Scrypt.loop_142 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :142
    if !(begin1 != end1) then
      break
    let one : Ptr := begin1
    let own : Ptr ← alloc size_of_unnamed_Derivation -- :143
    unnamed.Derivation.Derivation_41 outside own (Ptr.to 28 0) Ptr.null
    let words : Ptr ← alloc size_of_unnamed_Words -- :144
    unnamed.Words.Words_15 words
    unnamed.Words.Octets outside words (Ptr.to 14 0) (Ptr.to 0 0) (cast UInt64 (11 : Int32)) -- :145
    let t20 : Ptr ← forward (Ptr.to 0 0) (toInt (50 : Int32)) 1 -- :146
    unnamed.Words.Octets outside words (Ptr.to 15 0) t20 (cast UInt64 (9 : Int32))
    let t21 : Ptr ← forward one (toInt (0 : Int32)) 8 -- :147
    let t22 : UInt64 ← load UInt64 t21
    unnamed.Words.Large outside words (Ptr.to 29 0) t22
    let t23 : Ptr ← forward one (toInt (1 : Int32)) 8 -- :148
    let t24 : UInt64 ← load UInt64 t23
    unnamed.Words.Large outside words (Ptr.to 30 0) t24
    let t25 : Ptr ← forward one (toInt (2 : Int32)) 8 -- :149
    let t26 : UInt64 ← load UInt64 t25
    unnamed.Words.Large outside words (Ptr.to 31 0) t26
    let t27 : Ptr ← forward one (toInt (3 : Int32)) 8 -- :150
    let t28 : UInt64 ← load UInt64 t27
    unnamed.Words.Large outside words (Ptr.to 32 0) t28
    unnamed.Derivation.Derive outside own words (cast UInt64 (40 : Int32)) false -- :151
    let t29 : Ptr ← forward one (toInt (0 : Int32)) 8 -- :152
    let t30 : UInt64 ← load UInt64 t29
    let mut t33 : Bool := (decide (t30 < (cast UInt64 (100 : Int32))))
    if t33 then
      let t31 : Ptr ← forward one (toInt (1 : Int32)) 8
      let t32 : UInt64 ← load UInt64 t31
      t33 := (decide (t32 < (cast UInt64 (10 : Int32))))
    let t34 : Bool := t33
    let mut t37 : Bool := t34
    if t37 then
      let t35 : Ptr ← forward one (toInt (2 : Int32)) 8
      let t36 : UInt64 ← load UInt64 t35
      t37 := (decide (t36 < (cast UInt64 (10 : Int32))))
    let t38 : Bool := t37
    if t38 then
      unnamed.Derivation.Derive outside own words (cast UInt64 (40 : Int32)) true
    unnamed.End outside -- :153
    unnamed.Derivation.end_Derivation outside own
    let t39 : Ptr := begin1
    let t40 : Ptr ← forward t39 1 32
    let t41 : Ptr := t40
    begin1 := t41
  return begin1

/-- `(anonymous namespace)::Scrypt`, openssl/derivations.cc:137 :155 -/
def unnamed.Scrypt.loop_155 (outside : Outside) (step₀ : Int32) : M Int32 := do
  let mut step : Int32 := step₀
  for _ in Rounds.mk do -- :155
    if !(decide (step < (10 : Int32))) then
      break
    let own' : Ptr ← alloc size_of_unnamed_Derivation -- :156
    unnamed.Derivation.Derivation_41 outside own' (Ptr.to 28 0) Ptr.null
    let words' : Ptr ← alloc size_of_unnamed_Words -- :157
    unnamed.Words.Words_15 words'
    if (step != (1 : Int32)) then -- :158
      unnamed.Words.Octets outside words' (Ptr.to 14 0) (Ptr.to 0 0) (cast UInt64 (if (step == (2 : Int32)) then (0 : Int32) else (5 : Int32)))
    if (step != (3 : Int32)) then -- :159
      unnamed.Words.Octets outside words' (Ptr.to 15 0) (if (step == (4 : Int32)) then Ptr.null else (Ptr.to 0 0)) (cast UInt64 (if (step == (4 : Int32)) then (0 : Int32) else (3 : Int32)))
    if (step == (5 : Int32)) then -- :160
      unnamed.Words.Text outside words' (Ptr.to 14 0) (Ptr.to 33 0)
    if (step == (6 : Int32)) then -- :161
      unnamed.Words.Text outside words' (Ptr.to 26 0) (Ptr.to 27 0)
    if (step == (7 : Int32)) then -- :162
      unnamed.Words.Number outside words' (Ptr.to 26 0) (cast UInt32 (1 : Int32))
    if (step == (8 : Int32)) then -- :163
      unnamed.Words.Text outside words' (Ptr.to 26 0) (Ptr.to 34 0)
    if (step != (9 : Int32)) then -- :164
      unnamed.Words.Number outside words' (Ptr.to 29 0) (cast UInt32 (4 : Int32))
    unnamed.Words.Number outside words' (Ptr.to 30 0) (cast UInt32 (1 : Int32)) -- :165
    unnamed.Derivation.Derive outside own' words' (cast UInt64 (20 : Int32)) (step != (9 : Int32)) -- :166
    unnamed.Derivation.Derive outside own' Ptr.null (cast UInt64 (0 : Int32)) (step != (9 : Int32)) -- :167
    unnamed.Derivation.Derive outside own' Ptr.null (cast UInt64 (65 : Int32)) (step != (9 : Int32)) -- :168
    unnamed.End outside -- :169
    unnamed.Derivation.end_Derivation outside own'
    let t45 : Int32 := step
    let t46 : Int32 ← add t45 (1 : Int32)
    let t47 : Int32 := t46
    step := t47
  return step

/-- `(anonymous namespace)::Scrypt`, openssl/derivations.cc:137 :142 -/
def unnamed.Scrypt.from_142 (outside : Outside) (all : Ptr) : M Unit := do
  let range1 : Ptr := all -- :142
  let mut begin1 : Ptr := range1
  let t19 : Ptr ← forward range1 (toInt (22 : Int64)) 32
  let mut end1 : Ptr := t19
  let loop_142 : Ptr ← unnamed.Scrypt.loop_142 outside begin1 end1 -- :142
  begin1 := loop_142
  let mut step : Int32 := (0 : Int32) -- :155
  let loop_155 : Int32 ← unnamed.Scrypt.loop_155 outside step -- :155
  step := loop_155
  return ()

/-- `(anonymous namespace)::Scrypt`, openssl/derivations.cc:137 -/
def unnamed.Scrypt (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 28 0) -- :138
  let all : Ptr ← alloc 704 -- :139
  store all (cast UInt64 (2 : Int32))
  store (all +ₚ 8) (cast UInt64 (1 : Int32))
  store (all +ₚ 16) (cast UInt64 (1 : Int32))
  let t1 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store (all +ₚ 24) (cast UInt64 t1)
  store (all +ₚ 32) (cast UInt64 (16 : Int32))
  store ((all +ₚ 32) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 32) +ₚ 16) (cast UInt64 (1 : Int32))
  let t2 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store ((all +ₚ 32) +ₚ 24) (cast UInt64 t2)
  store (all +ₚ 64) (cast UInt64 (16 : Int32))
  store ((all +ₚ 64) +ₚ 8) (cast UInt64 (8 : Int32))
  store ((all +ₚ 64) +ₚ 16) (cast UInt64 (2 : Int32))
  let t3 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store ((all +ₚ 64) +ₚ 24) (cast UInt64 t3)
  store (all +ₚ 96) (cast UInt64 (64 : Int32))
  store ((all +ₚ 96) +ₚ 8) (cast UInt64 (2 : Int32))
  store ((all +ₚ 96) +ₚ 16) (cast UInt64 (3 : Int32))
  let t4 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store ((all +ₚ 96) +ₚ 24) (cast UInt64 t4)
  store (all +ₚ 128) (cast UInt64 (1 : Int32))
  store ((all +ₚ 128) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 128) +ₚ 16) (cast UInt64 (1 : Int32))
  let t5 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store ((all +ₚ 128) +ₚ 24) (cast UInt64 t5)
  store (all +ₚ 160) (cast UInt64 (0 : Int32))
  store ((all +ₚ 160) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 160) +ₚ 16) (cast UInt64 (1 : Int32))
  let t6 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store ((all +ₚ 160) +ₚ 24) (cast UInt64 t6)
  store (all +ₚ 192) (cast UInt64 (3 : Int32))
  store ((all +ₚ 192) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 192) +ₚ 16) (cast UInt64 (1 : Int32))
  let t7 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store ((all +ₚ 192) +ₚ 24) (cast UInt64 t7)
  store (all +ₚ 224) (cast UInt64 (2 : Int32))
  store ((all +ₚ 224) +ₚ 8) (cast UInt64 (0 : Int32))
  store ((all +ₚ 224) +ₚ 16) (cast UInt64 (1 : Int32))
  let t8 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store ((all +ₚ 224) +ₚ 24) (cast UInt64 t8)
  store (all +ₚ 256) (cast UInt64 (2 : Int32))
  store ((all +ₚ 256) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 256) +ₚ 16) (cast UInt64 (0 : Int32))
  let t9 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store ((all +ₚ 256) +ₚ 24) (cast UInt64 t9)
  store (all +ₚ 288) (cast UInt64 (2 : Int32))
  store ((all +ₚ 288) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 288) +ₚ 16) (cast UInt64 (1 : Int32))
  store ((all +ₚ 288) +ₚ 24) (cast UInt64 (0 : Int32))
  store (all +ₚ 320) (cast UInt64 (16 : Int32))
  store ((all +ₚ 320) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 320) +ₚ 16) (cast UInt64 (1 : Int32))
  store ((all +ₚ 320) +ₚ 24) (cast UInt64 (2431 : Int32))
  store (all +ₚ 352) (cast UInt64 (16 : Int32))
  store ((all +ₚ 352) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 352) +ₚ 16) (cast UInt64 (1 : Int32))
  store ((all +ₚ 352) +ₚ 24) (cast UInt64 (2432 : Int32))
  store (all +ₚ 384) (cast UInt64 (65536 : Int32))
  store ((all +ₚ 384) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 384) +ₚ 16) (cast UInt64 (1 : Int32))
  store ((all +ₚ 384) +ₚ 24) (~~~(0 : UInt64))
  store (all +ₚ 416) (cast UInt64 (32768 : Int32))
  store ((all +ₚ 416) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 416) +ₚ 16) (cast UInt64 (1 : Int32))
  let t10 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store ((all +ₚ 416) +ₚ 24) (cast UInt64 t10)
  store (all +ₚ 448) (cast UInt64 (2 : Int32))
  let t11 : Int32 ← shiftLeft (1 : Int32) (30 : Int32)
  store ((all +ₚ 448) +ₚ 8) (cast UInt64 t11)
  store ((all +ₚ 448) +ₚ 16) (cast UInt64 (1 : Int32))
  store ((all +ₚ 448) +ₚ 24) (~~~(0 : UInt64))
  store (all +ₚ 480) (cast UInt64 (2 : Int32))
  store ((all +ₚ 480) +ₚ 8) (cast UInt64 (1 : Int32))
  let t12 : Int32 ← shiftLeft (1 : Int32) (30 : Int32)
  store ((all +ₚ 480) +ₚ 16) (cast UInt64 t12)
  store ((all +ₚ 480) +ₚ 24) (~~~(0 : UInt64))
  store (all +ₚ 512) (cast UInt64 (2 : Int32))
  let t13 : Int32 ← shiftLeft (1 : Int32) (30 : Int32)
  let t14 : Int32 ← sub t13 (1 : Int32)
  store ((all +ₚ 512) +ₚ 8) (cast UInt64 t14)
  store ((all +ₚ 512) +ₚ 16) (cast UInt64 (1 : Int32))
  store ((all +ₚ 512) +ₚ 24) (~~~(0 : UInt64))
  store (all +ₚ 544) (cast UInt64 (2 : Int32))
  store ((all +ₚ 544) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 544) +ₚ 16) (cast UInt64 (16777215 : Int32))
  store ((all +ₚ 544) +ₚ 24) (~~~(0 : UInt64))
  store (all +ₚ 576) (cast UInt64 (2 : Int32))
  store ((all +ₚ 576) +ₚ 8) (cast UInt64 (1 : Int32))
  store ((all +ₚ 576) +ₚ 16) (cast UInt64 (16777216 : Int32))
  store ((all +ₚ 576) +ₚ 24) (~~~(0 : UInt64))
  let t15 : UInt64 ← shiftLeft (1 : UInt64) (63 : Int32)
  store (all +ₚ 608) t15
  store ((all +ₚ 608) +ₚ 8) (cast UInt64 (4 : Int32))
  store ((all +ₚ 608) +ₚ 16) (cast UInt64 (1 : Int32))
  store ((all +ₚ 608) +ₚ 24) (~~~(0 : UInt64))
  let t16 : UInt64 ← shiftLeft (1 : UInt64) (50 : Int32)
  store (all +ₚ 640) t16
  store ((all +ₚ 640) +ₚ 8) (cast UInt64 (8 : Int32))
  store ((all +ₚ 640) +ₚ 16) (cast UInt64 (1 : Int32))
  store ((all +ₚ 640) +ₚ 24) (~~~(0 : UInt64))
  let t17 : UInt64 ← shiftLeft (1 : UInt64) (50 : Int32)
  store (all +ₚ 672) t17
  let t18 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  store ((all +ₚ 672) +ₚ 8) (cast UInt64 t18)
  store ((all +ₚ 672) +ₚ 16) (cast UInt64 (1 : Int32))
  store ((all +ₚ 672) +ₚ 24) (~~~(0 : UInt64))
  let from_142 : Unit ← unnamed.Scrypt.from_142 outside all -- :142
  return from_142

/-- `calls`, openssl/derivations.cc:238 -/
def calls_2 (outside : Outside) : M Unit := do
  let mut i : Int32 := (0 : Int32) -- :239
  let loop_239 : Int32 ← calls_2.loop_239 i -- :239
  i := loop_239
  let t9 : Ptr ← alloc size_of_std_initializer_list -- :240
  let t10 : Ptr ← alloc 72
  store t10 (Ptr.to 2 0)
  store (t10 +ₚ 8) (Ptr.to 3 0)
  store (t10 +ₚ 16) (Ptr.to 4 0)
  store (t10 +ₚ 24) (Ptr.to 5 0)
  store (t10 +ₚ 32) (Ptr.to 6 0)
  store (t10 +ₚ 40) (Ptr.to 7 0)
  store (t10 +ₚ 48) (Ptr.to 8 0)
  store (t10 +ₚ 56) (Ptr.to 9 0)
  store (t10 +ₚ 64) (Ptr.to 10 0)
  store t9 t10
  store (t9 +ₚ 8) (9 : UInt64)
  let range1 : Ptr := t9
  let t11 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t11
  let t12 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t12
  let loop_240 : Ptr ← calls_2.loop_240 outside begin1 end1 -- :240
  begin1 := loop_240
  let t18 : Ptr ← outside.openssl.EVP_KDF_CTX_new Ptr.null -- :246
  unnamed.N outside (cast Int64 (t18 == Ptr.null))
  outside.openssl.EVP_KDF_CTX_free Ptr.null -- :247
  let t19 : Int32 ← outside.openssl.EVP_KDF_derive Ptr.null (Ptr.to 0 0) (cast UInt64 (1 : Int32)) Ptr.null -- :248
  unnamed.N outside (cast Int64 t19)
  unnamed.End outside -- :249
  unnamed.Hkdf outside -- :250
  unnamed.Pbkdf2 outside -- :251
  unnamed.Scrypt outside -- :252
  unnamed.Argon2 outside -- :253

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
    ERR_print_errors_cb := openssl.ERR_print_errors_cb
    EVP_KDF_CTX_free := openssl.EVP_KDF_CTX_free
    EVP_KDF_CTX_new := openssl.EVP_KDF_CTX_new
    EVP_KDF_derive := openssl.EVP_KDF_derive
    EVP_KDF_fetch := openssl.EVP_KDF_fetch
    EVP_KDF_free := openssl.EVP_KDF_free
    OSSL_LIB_CTX_free := openssl.OSSL_LIB_CTX_free
    OSSL_LIB_CTX_new := openssl.OSSL_LIB_CTX_new
    OSSL_PARAM_construct_end := openssl.OSSL_PARAM_construct_end
    OSSL_PARAM_construct_octet_string := openssl.OSSL_PARAM_construct_octet_string
    OSSL_PARAM_construct_uint32 := openssl.OSSL_PARAM_construct_uint32
    OSSL_PARAM_construct_uint64 := openssl.OSSL_PARAM_construct_uint64
    OSSL_PARAM_construct_utf8_string := openssl.OSSL_PARAM_construct_utf8_string
    OSSL_set_max_threads := openssl.OSSL_set_max_threads }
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
  " hkdf 0 HKDF 0 scrypt 0 id-scrypt 0 PBKDF2 0 1.2.840.113549.1.5.12 0 argon2id 0 nope 1 sha256 1 1 0 (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (0308010C Global default library context, Algorithm (sha256 : 103), Properties (<null>))",
  " HKDF 1 2b195582fac8302399cf388d8f1de63efdfe3711 1 2b195582fac8302399cf388d8f1de63efdfe3711 1 2b195582fac8302399cf388d8f1de63efdfe37111160e4f5ee9aeb336a8e7e93 1 2b195582fac8302399cf388d8f1de63efdfe37111160e4f5ee9aeb336a8e7e93 1 2b195582fac8302399cf388d8f1de63efdfe37111160e4f5ee9aeb336a8e7e93b8f79ee7e23ca2110948d36b979e6d3c52454b25d4063dff904d9f215a05a28e 1 2b195582fac8302399cf388d8f1de63efdfe37111160e4f5ee9aeb336a8e7e93b8f79ee7e23ca2110948d36b979e6d3c52454b25d4063dff904d9f215a05a28e 1 2b195582fac8302399cf388d8f1de63efdfe37111160e4f5ee9aeb336a8e7e93b8f79ee7e23ca2110948d36b979e6d3c52454b25d4063dff904d9f215a05a28ebd6df3f48635974ff80d00ed11beed047a1ed87891ef71d5957f03881bafa5380b6120bf 1 2b195582fac8302399cf388d8f1de63efdfe37111160e4f5ee9aeb336a8e7e93b8f79ee7e23ca2110948d36b979e6d3c52454b25d4063dff904d9f215a05a28ebd6df3f48635974ff80d00ed11beed047a1ed87891ef71d5957f03881bafa5380b6120bf",
  " 1 d3ed43c8b32e9282203efbfc25f532fbc20118f9 1 d3ed43c8b32e9282203efbfc25f532fbc20118f9 0 0 0 0 0 0 (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B)",
  " 1 d53f77adf3471af44ba42e82c30668e9fc21f334 1 d53f77adf3471af44ba42e82c30668e9fc21f334 1 d53f77adf3471af44ba42e82c30668e9fc21f33477638a9e72918981edc4af31 1 d53f77adf3471af44ba42e82c30668e9fc21f33477638a9e72918981edc4af31 1 d53f77adf3471af44ba42e82c30668e9fc21f33477638a9e72918981edc4af31d20925b26c81c5a0d0ffcb098df4c24a29c4e00aebaa7c8c3b00862de6013c70 1 d53f77adf3471af44ba42e82c30668e9fc21f33477638a9e72918981edc4af31d20925b26c81c5a0d0ffcb098df4c24a29c4e00aebaa7c8c3b00862de6013c70 1 d53f77adf3471af44ba42e82c30668e9fc21f33477638a9e72918981edc4af31d20925b26c81c5a0d0ffcb098df4c24a29c4e00aebaa7c8c3b00862de6013c700b9047894c25709b626eb39e6d02188069b505ac34224704a10d1727df94db20049dac6f 1 d53f77adf3471af44ba42e82c30668e9fc21f33477638a9e72918981edc4af31d20925b26c81c5a0d0ffcb098df4c24a29c4e00aebaa7c8c3b00862de6013c700b9047894c25709b626eb39e6d02188069b505ac34224704a10d1727df94db20049dac6f",
  " 0 0 0 0 0 0 0 0 (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080)",
  " 1 607c38eaabfe2e7ea72427f0d9a550c73f33e723 1 607c38eaabfe2e7ea72427f0d9a550c73f33e723 1 607c38eaabfe2e7ea72427f0d9a550c73f33e7230c91e910cafeaf93c549a0e7 1 607c38eaabfe2e7ea72427f0d9a550c73f33e7230c91e910cafeaf93c549a0e7 1 607c38eaabfe2e7ea72427f0d9a550c73f33e7230c91e910cafeaf93c549a0e7ae2bc2bd9ed23cec4a33bfd3ebb2502a1f27900604734bfd569afe1d034436bf 1 607c38eaabfe2e7ea72427f0d9a550c73f33e7230c91e910cafeaf93c549a0e7ae2bc2bd9ed23cec4a33bfd3ebb2502a1f27900604734bfd569afe1d034436bf 1 607c38eaabfe2e7ea72427f0d9a550c73f33e7230c91e910cafeaf93c549a0e7ae2bc2bd9ed23cec4a33bfd3ebb2502a1f27900604734bfd569afe1d034436bf57c8d4d3dbd8f1c12a20771dd0ef896c9bbaf8e60938c2abf3d7d56a5aae7866dac5b1c7 1 607c38eaabfe2e7ea72427f0d9a550c73f33e7230c91e910cafeaf93c549a0e7ae2bc2bd9ed23cec4a33bfd3ebb2502a1f27900604734bfd569afe1d034436bf57c8d4d3dbd8f1c12a20771dd0ef896c9bbaf8e60938c2abf3d7d56a5aae7866dac5b1c7",
  " 0 0 1 1ae14569beb9cda1e3957e414783ec5da253bd06a7730a37ac3cd2543571df02 1 1ae14569beb9cda1e3957e414783ec5da253bd06a7730a37ac3cd2543571df02 0 0 0 0 (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B)",
  " 1 5012e22bb4eb0a862bf76fef6de38b12ac6b9fce 1 5012e22bb4eb0a862bf76fef6de38b12ac6b9fce 1 5012e22bb4eb0a862bf76fef6de38b12ac6b9fcee545ca24078e26533a21b809 1 5012e22bb4eb0a862bf76fef6de38b12ac6b9fcee545ca24078e26533a21b809 1 5012e22bb4eb0a862bf76fef6de38b12ac6b9fcee545ca24078e26533a21b80954637667905da4795562c6cc6c8e2e46afe630904066bd1668bf512a37cf0ddc 1 5012e22bb4eb0a862bf76fef6de38b12ac6b9fcee545ca24078e26533a21b80954637667905da4795562c6cc6c8e2e46afe630904066bd1668bf512a37cf0ddc 1 5012e22bb4eb0a862bf76fef6de38b12ac6b9fcee545ca24078e26533a21b80954637667905da4795562c6cc6c8e2e46afe630904066bd1668bf512a37cf0ddcafe4b67cdfd8c6cc8a3144cabd5b74548dc572b3cc7b80158744c5b94c2a00bdf589bf52 1 5012e22bb4eb0a862bf76fef6de38b12ac6b9fcee545ca24078e26533a21b80954637667905da4795562c6cc6c8e2e46afe630904066bd1668bf512a37cf0ddcafe4b67cdfd8c6cc8a3144cabd5b74548dc572b3cc7b80158744c5b94c2a00bdf589bf52",
  " 0 0 0 0 0 0 0 0 (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080)",
  " 1 61ee843a78e25f921d467c7beceb875958ed8436 1 61ee843a78e25f921d467c7beceb875958ed8436 1 61ee843a78e25f921d467c7beceb875958ed8436b397701a950883b3eedf5d7b 1 61ee843a78e25f921d467c7beceb875958ed8436b397701a950883b3eedf5d7b 1 61ee843a78e25f921d467c7beceb875958ed8436b397701a950883b3eedf5d7b7ebaac962e1231ce9b4860bd2a06d78879e2413b31813a37892a675834ee3961 1 61ee843a78e25f921d467c7beceb875958ed8436b397701a950883b3eedf5d7b7ebaac962e1231ce9b4860bd2a06d78879e2413b31813a37892a675834ee3961 1 61ee843a78e25f921d467c7beceb875958ed8436b397701a950883b3eedf5d7b7ebaac962e1231ce9b4860bd2a06d78879e2413b31813a37892a675834ee3961df60326500e0e9051f61cb00b07b689a8215bee71810bd12a58cd1d9e93f8c62b9255dae 1 61ee843a78e25f921d467c7beceb875958ed8436b397701a950883b3eedf5d7b7ebaac962e1231ce9b4860bd2a06d78879e2413b31813a37892a675834ee3961df60326500e0e9051f61cb00b07b689a8215bee71810bd12a58cd1d9e93f8c62b9255dae",
  " 0 0 0 0 1 abb0abd8477046ce3e015ea57bacaf4022675a0d44470c62cedc2f8af618ed195a5f20b2262ed7342e4c8ce7dd479ba937211b4855128795d8389dea6e3ac181 1 abb0abd8477046ce3e015ea57bacaf4022675a0d44470c62cedc2f8af618ed195a5f20b2262ed7342e4c8ce7dd479ba937211b4855128795d8389dea6e3ac181 0 0 (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B)",
  " 1 a796d38872d75741621a8a4ec1b0b5afaf7e9575 1 a796d38872d75741621a8a4ec1b0b5afaf7e9575 1 a796d38872d75741621a8a4ec1b0b5afaf7e9575594c49cc7b260b9abbd5c08f 1 a796d38872d75741621a8a4ec1b0b5afaf7e9575594c49cc7b260b9abbd5c08f 1 a796d38872d75741621a8a4ec1b0b5afaf7e9575594c49cc7b260b9abbd5c08fc619bbcdaaeaff69731d1941fd93e1224cc97eeec407c891bd7684c42c86169b 1 a796d38872d75741621a8a4ec1b0b5afaf7e9575594c49cc7b260b9abbd5c08fc619bbcdaaeaff69731d1941fd93e1224cc97eeec407c891bd7684c42c86169b 1 a796d38872d75741621a8a4ec1b0b5afaf7e9575594c49cc7b260b9abbd5c08fc619bbcdaaeaff69731d1941fd93e1224cc97eeec407c891bd7684c42c86169bc3874a26d6abbd8dc324f6da0910fc84ab74cda9ace34bb98679b4623bc17c977a97d086 1 a796d38872d75741621a8a4ec1b0b5afaf7e9575594c49cc7b260b9abbd5c08fc619bbcdaaeaff69731d1941fd93e1224cc97eeec407c891bd7684c42c86169bc3874a26d6abbd8dc324f6da0910fc84ab74cda9ace34bb98679b4623bc17c977a97d086",
  " 0 0 0 0 0 0 0 0 (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080)",
  " 1 13d8106dc1173fda5bad9ffec4c489a7078e78cc 1 13d8106dc1173fda5bad9ffec4c489a7078e78cc 1 13d8106dc1173fda5bad9ffec4c489a7078e78ccd37bf5ef514508d32a594e50 1 13d8106dc1173fda5bad9ffec4c489a7078e78ccd37bf5ef514508d32a594e50 1 13d8106dc1173fda5bad9ffec4c489a7078e78ccd37bf5ef514508d32a594e50d395a7fbacad7e12f3b3dc9193dcceb3a3490de5dd5835ece9e1b99aa6ed96ce 1 13d8106dc1173fda5bad9ffec4c489a7078e78ccd37bf5ef514508d32a594e50d395a7fbacad7e12f3b3dc9193dcceb3a3490de5dd5835ece9e1b99aa6ed96ce 1 13d8106dc1173fda5bad9ffec4c489a7078e78ccd37bf5ef514508d32a594e50d395a7fbacad7e12f3b3dc9193dcceb3a3490de5dd5835ece9e1b99aa6ed96ceaa4d26b40ab376dd903bfe65f843db9112a5f6c95337ad0818903f3021145440334ee62b 1 13d8106dc1173fda5bad9ffec4c489a7078e78ccd37bf5ef514508d32a594e50d395a7fbacad7e12f3b3dc9193dcceb3a3490de5dd5835ece9e1b99aa6ed96ceaa4d26b40ab376dd903bfe65f843db9112a5f6c95337ad0818903f3021145440334ee62b",
  " 0 0 1 b56911a1649e84c27c1c85b337504ff5e48e22b6991ecff173083e2133414f29 1 b56911a1649e84c27c1c85b337504ff5e48e22b6991ecff173083e2133414f29 0 0 0 0 (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B)",
  " 1 29e0a0ad608ffdf71a7660e6a0bda9117354a3ca 1 29e0a0ad608ffdf71a7660e6a0bda9117354a3ca 1 29e0a0ad608ffdf71a7660e6a0bda9117354a3ca97dcab5ef0e609a186523d04 1 29e0a0ad608ffdf71a7660e6a0bda9117354a3ca97dcab5ef0e609a186523d04 1 29e0a0ad608ffdf71a7660e6a0bda9117354a3ca97dcab5ef0e609a186523d047fab2514c9c65a12338d1f26d916e4ec7841fc147674bb54b392eb36d5dafa27 1 29e0a0ad608ffdf71a7660e6a0bda9117354a3ca97dcab5ef0e609a186523d047fab2514c9c65a12338d1f26d916e4ec7841fc147674bb54b392eb36d5dafa27 1 29e0a0ad608ffdf71a7660e6a0bda9117354a3ca97dcab5ef0e609a186523d047fab2514c9c65a12338d1f26d916e4ec7841fc147674bb54b392eb36d5dafa2796907b1be57bd10fe6ff87dcc9097f67a7cafb8766813ea9891281b559333524b39cbfec 1 29e0a0ad608ffdf71a7660e6a0bda9117354a3ca97dcab5ef0e609a186523d047fab2514c9c65a12338d1f26d916e4ec7841fc147674bb54b392eb36d5dafa2796907b1be57bd10fe6ff87dcc9097f67a7cafb8766813ea9891281b559333524b39cbfec",
  " 0 0 0 0 0 0 0 0 (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080)",
  " 0 0 0 0 0 0 0 0 (1C8000B7) (1C800080) (1C8000B7) (1C800080) (1C8000B7) (1C800080) (1C8000B7) (1C800080)",
  " 0 0 0 0 0 0 0 0 (1C8000B7) (1C800080) (1C8000B7) (1C800080) (1C8000B7) (1C800080) (1C8000B7) (1C800080)",
  " 0 0 0 0 0 0 0 0 (1C8000B7) (1C800080) (1C8000B7) (1C800080) (1C8000B7) (1C800080) (1C8000B7) (1C800080)",
  " 0 0 0 0 0 0 0 0 (1C8000B7) (1C800080) (1C8000B7) (1C800080) (1C8000B7) (1C800080) (1C8000B7) (1C800080)",
  " 0 0 0 0 0 0 0 0",
  " 0 0 0 0 0 0 0 0",
  " 0 0 0 0 0 0 0 0",
  " 0 0 0 0 0 0 0 0 (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080)",
  " 0 0 0 0 0 0 0 0 (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081)",
  " 0 0 0 0 0 0 0 0 (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081)",
  " 0 0 0 0 0 0 0 0 (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081)",
  " 0 0 0 0 0 0 0 0 (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800081)",
  " 1 663e4a3a380c9e05e26b5bae6eb0c505e57979f0 1 663e4a3a380c9e05e26b5bae6eb0c505e57979f0 1 663e4a3a380c9e05e26b5bae6eb0c505e57979f0ecd902f1ba42d21e2b4e5c5b 1 663e4a3a380c9e05e26b5bae6eb0c505e57979f0ecd902f1ba42d21e2b4e5c5b 1 663e4a3a380c9e05e26b5bae6eb0c505e57979f0ecd902f1ba42d21e2b4e5c5bfed546c79ebc3d03f5bc4a037c753143cb6aea22ad1f9d656be2fc1766ea7d7b 1 663e4a3a380c9e05e26b5bae6eb0c505e57979f0ecd902f1ba42d21e2b4e5c5bfed546c79ebc3d03f5bc4a037c753143cb6aea22ad1f9d656be2fc1766ea7d7b 1 663e4a3a380c9e05e26b5bae6eb0c505e57979f0ecd902f1ba42d21e2b4e5c5bfed546c79ebc3d03f5bc4a037c753143cb6aea22ad1f9d656be2fc1766ea7d7ba0d87de566e2fd0c26c77068e53c8f5e5e011fff4aeff3727df8748bc5fecc12027fff00 1 663e4a3a380c9e05e26b5bae6eb0c505e57979f0ecd902f1ba42d21e2b4e5c5bfed546c79ebc3d03f5bc4a037c753143cb6aea22ad1f9d656be2fc1766ea7d7ba0d87de566e2fd0c26c77068e53c8f5e5e011fff4aeff3727df8748bc5fecc12027fff00",
  " 0 0 0 0 0 0 0 0 (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B) (1C80008B)",
  " 1 a4feaca0030ac8ba0dd75f4710a30e9b42a7bfd3 1 a4feaca0030ac8ba0dd75f4710a30e9b42a7bfd3 1 a4feaca0030ac8ba0dd75f4710a30e9b42a7bfd3986580da3d66cf154bca37ac 1 a4feaca0030ac8ba0dd75f4710a30e9b42a7bfd3986580da3d66cf154bca37ac 1 a4feaca0030ac8ba0dd75f4710a30e9b42a7bfd3986580da3d66cf154bca37ac376b1959b4b17d62bf01e01b3e880f1716b9c3bb4251b850847ca2eed1ba51c9 1 a4feaca0030ac8ba0dd75f4710a30e9b42a7bfd3986580da3d66cf154bca37ac376b1959b4b17d62bf01e01b3e880f1716b9c3bb4251b850847ca2eed1ba51c9 1 a4feaca0030ac8ba0dd75f4710a30e9b42a7bfd3986580da3d66cf154bca37ac376b1959b4b17d62bf01e01b3e880f1716b9c3bb4251b850847ca2eed1ba51c93f1bd55163bf4aa9f9fdab4c9872a5e7150ebc0a0ef79f3021fdf6fbaadca32bb871c005 1 a4feaca0030ac8ba0dd75f4710a30e9b42a7bfd3986580da3d66cf154bca37ac376b1959b4b17d62bf01e01b3e880f1716b9c3bb4251b850847ca2eed1ba51c93f1bd55163bf4aa9f9fdab4c9872a5e7150ebc0a0ef79f3021fdf6fbaadca32bb871c005",
  " 0 0 0 0 0 0 0 0 (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080) (1C80007D) (1C800080)",
  " 1 85e01591d870df7e4e579aba7b16f3bbb8104b578270457828bd94148af471f660 0 0 0 (1C800069)",
  " 0 0 0 0 (1C800081) (1C800081) (1C800081) (1C800081)",
  " 1 9d735230bce0ae90790b061cc24979ddc1f1afa951a80c8b844d468ee553a717da 0 0 0 (1C800069)",
  " 0 0 0 0 (1C80007D) (1C800080) (1C800080) (1C800080)",
  " 0 0 0 0 (07800081) (1C80007D) (1C800080) (1C800080) (1C800080)",
  " 0 0 0 0 (1C800080) (1C800080) (1C800080) (1C800080)",
  " 1 eb70f01dede9afafa449eee1b1286504e1f62388b3f7dd4f956697b0e828fe181e 0 0 0 (1C800069)",
  " 1 85e01591d870df7e4e579aba7b16f3bbb8104b578270457828bd94148af471f660 0 0 0 (1C800069)",
  " 0 0 0 0 (078C0102) (1C800069)",
  " 0 0 0 0 (07800081) (1C800069)",
  " 1 1ed8e672fc6f740bad1cc0478096afd0e602b09c433695b49e839934db13ed281d 0 0 0 (1C800069)",
  " 1 5fb1530741882091ebbe2ae19d1433ec871e967ec23ae6059099194a337cb396a3 0 0 0 (1C800069)",
  " 0 0 0 0 (1C800069)",
  " 0 0 0 0 (1C800069)",
  " 1 85e01591d870df7e4e579aba7b16f3bbb8104b578270457828bd94148af471f660 0 0 0 (1C800069)",
  " 1 85e01591d870df7e4e579aba7b16f3bbb8104b578270457828bd94148af471f660 0 0 0 (1C800069)",
  " PBKDF2 1 decff7ced74afebffea22d5da5b6a45b83026b71339d2d686191046f86e1a85e2d9c11792aba3171ede74c45997103383997 1 decff7ced74afe 1 fc10af2c3cb4096d64bb831238bb05022748ce2670a0cd49a068beb60f77f9e43f68f9ac4cc1960e69f72535ec7b0a847725 1 fc10af2c3cb409 1 286eaf25313990796fe05c50fce78395ec6b61bf113c66bad9816bf862f2554390e6dc3ac3963ff31887fe734423778c77bc 1 286eaf25313990",
  " 1 0c0a2c95d68865c0d3ac7a11fcf1bd8548f23a7c25e88ba92a09541cf182763d4aac69a42d469c1e2ae560e98bffcbe7fffb 1 0c0a2c95d68865 1 417c0d8f6e8eea752e125c40017cbfb56883facf6b85cfea91c9e66d0f696c4259f5c81d0294b8849cc15c21a00ebc0857d5 1 417c0d8f6e8eea 1 a7a4955baaed63944af2553694fc2e7a63cc5af4a98bb2b933fa80f7b87ece58d9f554d1019b99e0852875273903430592d9 1 a7a4955baaed63",
  " 1 ee8147fa9ccc1d70974cd5ab72465a964258a2ff031b4ef79738d57a54272e60b08da361edb50f6e80ff2d691f3cc6cda876 1 ee8147fa9ccc1d 1 1693ba274f535a794bc3169df1bdaf667275e6cd53101449c1797911b968911d1b7c62d442f6a1b3d560542834791a8d03ae 1 1693ba274f535a 1 577de25dbf511ff4e340831f8017d4cc81749b3c23143e0f8b5fc1f8d7d8fa140fb68c10ade41b18b406cf7b959c29e9b1f8 1 577de25dbf511f",
  " 1 989e46f44142ffbc2fe294947f92cc05c79ec7d9b6845de8f2ec9bc3f7ae2dab812ab3555e551fd24324af69360105baa77d 1 989e46f44142ff 1 2baaa935cceb3444317590425b6a30895a8145cbf36c14539c9ff3eb64cf30c43f203109b7b76169fdb12de0a0fc243b1b31 1 2baaa935cceb34 1 7ea17d8b46e2f34d21cc5faff06fa70f91f38fa49dd15f88f27392a9fffd00fe05a599fa31b1f3eece33e4ca5052b4e70147 1 7ea17d8b46e2f3",
  " 0 0 0 0 0 0 (1C8000B7) (1C800082) (1C8000B7) (1C800082) (1C8000B7) (1C800082)",
  " 0 0 0 0 0 0",
  " 0 0 0 0 0 0 (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800082) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800082) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (1C800082)",
  " 0 0 (1C800083) (1C800083)",
  " 0 0 (1C800082) (1C800082)",
  " 0 0 (1C800083) (1C800083)",
  " 0 0 (1C800083) (1C800083)",
  " 0 0 (07800081) (1C800083)",
  " 1 6d833bbcb5ce2ca5a866df9f8b849721 1 ",
  " 0 0 (1C800083) (1C800083)",
  " 1 5f7de103600deb940b724548f0e85120 1 ",
  " 0 1  (1C80007B)",
  " 1 5f7de103600deb940b724548f0e85120 1 ",
  " 1 62cd16f7ce122ae56467d67396196285 0 (1C8000AB)",
  " 0 0 (1C800070) (1C800083)",
  " 0 0 (1C80007B) (1C8000AB)",
  " 1 1fff48ed5c5b1e554c65cc2c0e8cd734 0 (1C8000AB)",
  " 0 0 (1C8000AB) (1C8000AB)",
  " 0 0 (07800081) (1C8000AB)",
  " 1 ed7a3959a2b3fe983a882c120072 0 (1C8000AB)",
  " 1 db589d2c00b9a66457636dc5c7795d6a",
  " SCRYPT 1 1 cdfef00b3d5f79fff82282e7dd6243f6bc7ad461bbee35c08e24b6f832653060da3f5c7facc7b0f1",
  " 1 1 5cd2f7d6754db8617ee1b86b29bcda9834844b66b44e19fd0f10cde94d45f70bf4a0a8434232afa1",
  " 1 1 145417f48f3e91d236960e95a1e71659f76b5ce8668eca9956383103286c9754ea513da75f7f7fb6",
  " 1 1 ba5b291eb984a34e532c859d2a906016d158e2396980a47ef277157b0a853ea831e39030fd84950b",
  " 0 0",
  " 0 0",
  " 0 0",
  " 0 0",
  " 0 0",
  " 0 0",
  " 0 0 (030000AC) (030000AC)",
  " 1 1 5cd2f7d6754db8617ee1b86b29bcda9834844b66b44e19fd0f10cde94d45f70bf4a0a8434232afa1",
  " 0 (030000AC)",
  " 0 (030000AC)",
  " 0 (030000AC)",
  " 0 (030000AC)",
  " 0 (030000AC)",
  " 1",
  " 0 (030000AC)",
  " 0 (030000AC)",
  " 1",
  " 0 (030000AC)",
  " 1 a9a69401a12ac262bd804b671b6d6a6076dc749e 1  1 a9a69401a12ac262bd804b671b6d6a6076dc749eadac677377afb9a5a7f70ccd1e4942ccecb2c3881939fb546ca2350c5b4dfffdefd7c5dfff443204720b3ecf3c",
  " 0 0 0 (1C800082) (1C800082) (1C800082)",
  " 1 f7d62a40302eda886634454baa2b692f3af47228 1  1 f7d62a40302eda886634454baa2b692f3af472281e1fee27c19d6df25c333c6bd4c2140179b736e97b3258f0932be8476b186cc37b0f33a48b868cd5c15cbb14c3",
  " 0 0 0 (1C800083) (1C800083) (1C800083)",
  " 1 8c20b5da1e42087d4cffe579826cc1bf65cd2698 1  1 8c20b5da1e42087d4cffe579826cc1bf65cd2698429423961c302a787e1cc88ce76167496ed3a695f6220e2dadd3f2bd305343c4d06b0a39ca63edca006e91d480",
  " 1 a9a69401a12ac262bd804b671b6d6a6076dc749e 1  1 a9a69401a12ac262bd804b671b6d6a6076dc749eadac677377afb9a5a7f70ccd1e4942ccecb2c3881939fb546ca2350c5b4dfffdefd7c5dfff443204720b3ecf3c",
  " 0 0 0 (0308010C Global default library context, Algorithm (sha256 : 103), Properties (provider=other)) (1C800093) (0308010C Global default library context, Algorithm (sha256 : 103), Properties (provider=other)) (1C800093) (0308010C Global default library context, Algorithm (sha256 : 103), Properties (provider=other)) (1C800093)",
  " 0 1  1 a9a69401a12ac262bd804b671b6d6a6076dc749eadac677377afb9a5a7f70ccd1e4942ccecb2c3881939fb546ca2350c5b4dfffdefd7c5dfff443204720b3ecf3c",
  " 1 a9a69401a12ac262bd804b671b6d6a6076dc749e 1  1 a9a69401a12ac262bd804b671b6d6a6076dc749eadac677377afb9a5a7f70ccd1e4942ccecb2c3881939fb546ca2350c5b4dfffdefd7c5dfff443204720b3ecf3c",
  " 0 0 0 (030000AC) (030000AC) (030000AC)",
  " ARGON2D 1 124d6d5d 1 124d6d5d",
  " 1 4eba1028de66b12bc3eb7a53c432d55fc4f56e1fa893ba0ff6f013abce6f8766bedeb37245e54626e5d862f90b4a9271a1b103025c58747982214749f9b1a8e9 1 4eba1028de66b12bc3eb7a53c432d55fc4f56e1fa893ba0ff6f013abce6f8766bedeb37245e54626e5d862f90b4a9271a1b103025c58747982214749f9b1a8e9",
  " 1 c2e6ec6ba5f27f4a0e552ab95ab274228db535caa3a059798cbb48a93d751a123fd5615fd83bb620ae3bf251346a4f5a198d0c7bc00756ad1533898cf231e13fdd 1 c2e6ec6ba5f27f4a0e552ab95ab274228db535caa3a059798cbb48a93d751a123fd5615fd83bb620ae3bf251346a4f5a198d0c7bc00756ad1533898cf231e13fdd",
  " 1 1d7e4a49c3ba87c8cf48863abe5801b2ae001b431cb3cf36b828d88359b61870066fb3d6fdbf64108ba83b1b7dffcb7c7b39eeb2d0fb90e640e1020bac7380068dde7ee5312955800577020807d865a59280036c544cb413990a2826446b729f57ecd78cd29eeff87a40cac4e49cb148a28f552f89f8a31ed248fe0c4697967a 1 1d7e4a49c3ba87c8cf48863abe5801b2ae001b431cb3cf36b828d88359b61870066fb3d6fdbf64108ba83b1b7dffcb7c7b39eeb2d0fb90e640e1020bac7380068dde7ee5312955800577020807d865a59280036c544cb413990a2826446b729f57ecd78cd29eeff87a40cac4e49cb148a28f552f89f8a31ed248fe0c4697967a",
  " 1 7b01956d4d9dbd9cba081cda 1 7b01956d4d9dbd9cba081cda",
  " argon2i 1 83303a8c 1 83303a8c",
  " 1 f63657324b411543ca84036a7254d1db59f5b4a2782aa139e945433e4c4930620d5de444561ed2f1db86f69309b727152048c5e3fdbc695f331017a7babf733f 1 f63657324b411543ca84036a7254d1db59f5b4a2782aa139e945433e4c4930620d5de444561ed2f1db86f69309b727152048c5e3fdbc695f331017a7babf733f",
  " 1 c665b7e7ff8f30244ffb5f717ef52748b7f435af9b2895a804e72c46078ca18927cf57a583f909352f0f28c08bab072cf8d5734710959345af21d7e5f0cc21a5d0 1 c665b7e7ff8f30244ffb5f717ef52748b7f435af9b2895a804e72c46078ca18927cf57a583f909352f0f28c08bab072cf8d5734710959345af21d7e5f0cc21a5d0",
  " 1 69c38ce87024f44b02b514fc6cb858d97a14a1b45c9db6e41c605903f221b8c6f292c599e55c40fee3d40a6708b5344aad3fe98faca32e728db635388d9758750e0ddbf282b49cd637a5a4fd587709375593104258491c4eaf4e729d601bbecb5ca9e70d7bda958cac2eeaacda54c128bf41528f164eacfe6a0f99ae96fc0470 1 69c38ce87024f44b02b514fc6cb858d97a14a1b45c9db6e41c605903f221b8c6f292c599e55c40fee3d40a6708b5344aad3fe98faca32e728db635388d9758750e0ddbf282b49cd637a5a4fd587709375593104258491c4eaf4e729d601bbecb5ca9e70d7bda958cac2eeaacda54c128bf41528f164eacfe6a0f99ae96fc0470",
  " 1 15f90fbd25420c1863cf57ee 1 15f90fbd25420c1863cf57ee",
  " ARGON2ID 1 2e067651 1 2e067651",
  " 1 0cb07789b4b36a26a9ae3f18898721de15d2943f874abb3f120314449abc0f0108cd66c2a70ec3dd45db8e8e2753695978cc33486e789bd596d94fbbc191efaf 1 0cb07789b4b36a26a9ae3f18898721de15d2943f874abb3f120314449abc0f0108cd66c2a70ec3dd45db8e8e2753695978cc33486e789bd596d94fbbc191efaf",
  " 1 9db62561df623ad61c25c26c3eba1ae5e82f2174aea5a37c49481fe6f5c2ad5a72e41561ab2e51e2daf9ccad7b7e6bc931652cd06cd9059fe36f27417ce82ac796 1 9db62561df623ad61c25c26c3eba1ae5e82f2174aea5a37c49481fe6f5c2ad5a72e41561ab2e51e2daf9ccad7b7e6bc931652cd06cd9059fe36f27417ce82ac796",
  " 1 0c87a67f076e1d468f487d1315ef2c760bb1bc559437ba5990d33cb4aeaf0ddebf849c5cc74fe292c9e10f1a36285c6a130abd93ecb2d4d60127064a576f0c439c0d2db3de58691532901f82015a45c1b60405e45c03a80f5ffbdc8ef5ec26e557eef16ef8b3bf0bb570c6ba679dd3560560acb0536519c567f3097cfe47e435 1 0c87a67f076e1d468f487d1315ef2c760bb1bc559437ba5990d33cb4aeaf0ddebf849c5cc74fe292c9e10f1a36285c6a130abd93ecb2d4d60127064a576f0c439c0d2db3de58691532901f82015a45c1b60405e45c03a80f5ffbdc8ef5ec26e557eef16ef8b3bf0bb570c6ba679dd3560560acb0536519c567f3097cfe47e435",
  " 1 e077b30b5adca509441f4adb 1 e077b30b5adca509441f4adb",
  " 1 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C8000D9 min: 4)",
  " 1 d380656a600a7fe779e4d780035236d4bcc8f6ed83c6644c946686ae3dc3532e 1 d380656a600a7fe779e4d780035236d4bcc8f6ed83c6644c946686ae3dc3532e 0 (1C8000D9 min: 4)",
  " 1 d380656a600a7fe779e4d780035236d4bcc8f6ed83c6644c946686ae3dc3532e 1 d380656a600a7fe779e4d780035236d4bcc8f6ed83c6644c946686ae3dc3532e 0 (1C8000D9 min: 4)",
  " 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C8000D9 min: 4)",
  " 0 0 0 (1C800083) (1C800083) (1C800083)",
  " 0 0 0 (1C800070 min: 8) (1C800083) (1C800083)",
  " 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C8000D9 min: 4)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C80007B min: 1) (1C8000D9 min: 4)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C8000EB min: 8) (1C8000D9 min: 4)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C800068 min lanes: 1) (1C8000D9 min: 4)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C800068 max lanes: 16777215) (1C8000D9 min: 4)",
  " 0 0 0 (1C8000EB m_cost must be greater or equal than 8 times the number of lanes) (1C8000EB m_cost must be greater or equal than 8 times the number of lanes) (1C8000D9 min: 4)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C8000EA min threads: 1) (1C8000D9 min: 4)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C8000EA max threads: 16777215) (1C8000D9 min: 4)",
  " 0 0 0 (1C8000EA requested 2 threads, available: 0) (1C8000EA requested 2 threads, available: 0) (1C8000D9 min: 4)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C8000D9 min: 4) (1C8000D9 min: 4)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C80006A) (1C8000D9 min: 4)",
  " 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C8000D9 min: 4)",
  " 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C8000D9 min: 4)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C80007D invalid Argon2 version) (1C8000D9 min: 4)",
  " 1 1abf0a9cc8252f8528c0f76c8d4e32ce11fd0a32a44eb24187b6e3fa91a663c1 1 d380656a600a7fe779e4d780035236d4bcc8f6ed83c6644c946686ae3dc3532e 0 (1C8000D9 min: 4)",
  " 0 0 0 (0308010C Global default library context, Algorithm (blake2bmac : 206), Properties (provider=other)) (1C800096 cannot fetch blake2bmac) (0308010C Global default library context, Algorithm (blake2bmac : 206), Properties (provider=other)) (1C800096 cannot fetch blake2bmac) (0308010C Global default library context, Algorithm (blake2bmac : 206), Properties (provider=other)) (1C800096 cannot fetch blake2bmac)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (1C8000D9 min: 4)",
  " 0 1 413256bad760331162dc73042553bda4117f2fcdce7f39189bbc298509ded578 0 (0780007E) (1C8000D9 min: 4)",
  " 1 687b144a2af002f4be1bda8fbf04b24ad85bbdf7d963f45b008acb4286d01791 1 687b144a2af002f4be1bda8fbf04b24ad85bbdf7d963f45b008acb4286d01791 0 (1C8000D9 min: 4)",
  " 1 687b144a2af002f4be1bda8fbf04b24ad85bbdf7d963f45b008acb4286d01791 1 687b144a2af002f4be1bda8fbf04b24ad85bbdf7d963f45b008acb4286d01791 0 (1C8000D9 min: 4)",
  " 1 687b144a2af002f4be1bda8fbf04b24ad85bbdf7d963f45b008acb4286d01791 1 687b144a2af002f4be1bda8fbf04b24ad85bbdf7d963f45b008acb4286d01791 0 (1C8000D9 min: 4)",
  " 0 0 0 (1C8000EA requested 4 threads, available: 3) (1C8000EA requested 4 threads, available: 3) (1C8000D9 min: 4)",
  " 0 0 0 (1C8000EA requested 5 threads, available: 3) (1C8000EA requested 5 threads, available: 3) (1C8000D9 min: 4)",
  " 0 0 0 (1C8000EA requested 6 threads, available: 3) (1C8000EA requested 6 threads, available: 3) (1C8000D9 min: 4)",
  " 0 0 0 (1C8000EA requested 7 threads, available: 3) (1C8000EA requested 7 threads, available: 3) (1C8000D9 min: 4)",
  " 0 0 0 (1C8000EA requested 8 threads, available: 3) (1C8000EA requested 8 threads, available: 3) (1C8000D9 min: 4)",
  " 1"]

/-- spec 021 FR25: what the same calls print here is what they print in the release. -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.DerivationsTest
