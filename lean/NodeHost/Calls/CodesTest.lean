import NodeHost.Printed

/-! `crates/node-source/tests/openssl/codes.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.CodesTest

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

/-- The place of `(anonymous namespace)::Code::own`. -/
@[simp] abbrev at_unnamed_Code_own : Nat := 0

/-- The place of `(anonymous namespace)::Words::all`. -/
@[simp] abbrev at_unnamed_Words_all : Nat := 0

/-- The place of `(anonymous namespace)::Words::count`. -/
@[simp] abbrev at_unnamed_Words_count : Nat := 520

/-- The place of `(anonymous namespace)::Words::numbers`. -/
@[simp] abbrev at_unnamed_Words_numbers : Nat := 480

/-- The place of `(anonymous namespace)::Words::sizes`. -/
@[simp] abbrev at_unnamed_Words_sizes : Nat := 400

/-- How many bytes a `ossl_param_st` has. -/
@[simp] abbrev size_of_ossl_param_st : Nat := 40

/-- How many bytes a `std::initializer_list<const char *>` has. -/
@[simp] abbrev size_of_std_initializer_list : Nat := 16

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- How many bytes a `(anonymous namespace)::Code` has. -/
@[simp] abbrev size_of_unnamed_Code : Nat := 8

/-- How many bytes a `(anonymous namespace)::Lists::` has. -/
@[simp] abbrev size_of_unnamed_Lists : Nat := 1

/-- How many bytes a `(anonymous namespace)::WithCiphers::` has. -/
@[simp] abbrev size_of_unnamed_WithCiphers : Nat := 1

/-- How many bytes a `(anonymous namespace)::WithDigests::` has. -/
@[simp] abbrev size_of_unnamed_WithDigests : Nat := 1

/-- How many bytes a `(anonymous namespace)::Words` has. -/
@[simp] abbrev size_of_unnamed_Words : Nat := 528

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
  /-- `EVP_CIPHER_do_all_provided` -/
  EVP_CIPHER_do_all_provided : Ptr → Ptr → Ptr → M Unit
  /-- `EVP_CIPHER_get0_name` -/
  EVP_CIPHER_get0_name : Ptr → M Ptr
  /-- `EVP_CIPHER_get_flags` -/
  EVP_CIPHER_get_flags : Ptr → M UInt64
  /-- `EVP_CIPHER_get_key_length` -/
  EVP_CIPHER_get_key_length : Ptr → M Int32
  /-- `EVP_CIPHER_get_mode` -/
  EVP_CIPHER_get_mode : Ptr → M Int32
  /-- `EVP_MAC_CTX_dup` -/
  EVP_MAC_CTX_dup : Ptr → M Ptr
  /-- `EVP_MAC_CTX_free` -/
  EVP_MAC_CTX_free : Ptr → M Unit
  /-- `EVP_MAC_CTX_get_mac_size` -/
  EVP_MAC_CTX_get_mac_size : Ptr → M UInt64
  /-- `EVP_MAC_CTX_new` -/
  EVP_MAC_CTX_new : Ptr → M Ptr
  /-- `EVP_MAC_CTX_set_params` -/
  EVP_MAC_CTX_set_params : Ptr → Ptr → M Int32
  /-- `EVP_MAC_CTX_settable_params` -/
  EVP_MAC_CTX_settable_params : Ptr → M Ptr
  /-- `EVP_MAC_do_all_provided` -/
  EVP_MAC_do_all_provided : Ptr → Ptr → Ptr → M Unit
  /-- `EVP_MAC_fetch` -/
  EVP_MAC_fetch : Ptr → Ptr → Ptr → M Ptr
  /-- `EVP_MAC_final` -/
  EVP_MAC_final : Ptr → Ptr → Ptr → UInt64 → M Int32
  /-- `EVP_MAC_free` -/
  EVP_MAC_free : Ptr → M Unit
  /-- `EVP_MAC_get0_name` -/
  EVP_MAC_get0_name : Ptr → M Ptr
  /-- `EVP_MAC_get0_provider` -/
  EVP_MAC_get0_provider : Ptr → M Ptr
  /-- `EVP_MAC_init` -/
  EVP_MAC_init : Ptr → Ptr → UInt64 → Ptr → M Int32
  /-- `EVP_MAC_is_a` -/
  EVP_MAC_is_a : Ptr → Ptr → M Int32
  /-- `EVP_MAC_names_do_all` -/
  EVP_MAC_names_do_all : Ptr → Ptr → Ptr → M Int32
  /-- `EVP_MAC_update` -/
  EVP_MAC_update : Ptr → Ptr → UInt64 → M Int32
  /-- `EVP_MD_do_all_provided` -/
  EVP_MD_do_all_provided : Ptr → Ptr → Ptr → M Unit
  /-- `EVP_MD_get0_name` -/
  EVP_MD_get0_name : Ptr → M Ptr
  /-- `OSSL_PARAM_construct_end` -/
  OSSL_PARAM_construct_end : Ptr → M Unit
  /-- `OSSL_PARAM_construct_int` -/
  OSSL_PARAM_construct_int : Ptr → Ptr → Ptr → M Unit
  /-- `OSSL_PARAM_construct_octet_string` -/
  OSSL_PARAM_construct_octet_string : Ptr → Ptr → Ptr → UInt64 → M Unit
  /-- `OSSL_PARAM_construct_size_t` -/
  OSSL_PARAM_construct_size_t : Ptr → Ptr → Ptr → M Unit
  /-- `OSSL_PARAM_construct_utf8_string` -/
  OSSL_PARAM_construct_utf8_string : Ptr → Ptr → Ptr → UInt64 → M Unit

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
  Node.Cpp.numbers 8 8 [1],
  Node.Cpp.text 1 "HMAC",
  Node.Cpp.text 1 "digest",
  Node.Cpp.text 1 "sha256",
  Node.Cpp.text 1 "CMAC",
  Node.Cpp.text 1 "cipher",
  Node.Cpp.text 1 "des-ede3-cbc",
  Node.Cpp.text 1 "aes-128-cbc",
  Node.Cpp.text 1 "GMAC",
  Node.Cpp.text 1 "aes-128-gcm",
  Node.Cpp.text 1 "KMAC-256",
  Node.Cpp.text 1 "BLAKE2SMAC",
  Node.Cpp.text 1 "POLY1305",
  Node.Cpp.text 1 "SIPHASH",
  Node.Cpp.text 1 " /%d",
  Node.Cpp.text 1 "iv",
  Node.Cpp.text 1 "key",
  Node.Cpp.text 1 "SHAKE128",
  Node.Cpp.text 1 "abc",
  Node.Cpp.text 1 "properties",
  Node.Cpp.text 1 "provider=other",
  Node.Cpp.text 1 "tls-data-size",
  Node.Cpp.text 1 "sha1",
  Node.Cpp.text 1 "md5",
  Node.Cpp.text 1 "shake256",
  Node.Cpp.text 1 "aes-128-ecb",
  Node.Cpp.text 1 "nope",
  Node.Cpp.text 1 "aes-256-cbc",
  Node.Cpp.text 1 "aes-128-cbc-cts",
  Node.Cpp.text 1 "AES-128-CBC",
  Node.Cpp.text 1 "0123456789abcdef",
  Node.Cpp.text 1 "aes-256-gcm",
  Node.Cpp.text 1 "AES-128-GCM",
  Node.Cpp.text 1 "KMAC-128",
  Node.Cpp.text 1 "size",
  Node.Cpp.text 1 "xof",
  Node.Cpp.text 1 "custom",
  Node.Cpp.text 1 "1",
  Node.Cpp.text 1 "BLAKE2BMAC",
  Node.Cpp.text 1 "salt",
  Node.Cpp.text 1 "c-rounds",
  Node.Cpp.text 1 "d-rounds",
  Node.Cpp.text 1 "digests by other names",
  Node.Cpp.text 1 "RSA-SHA256",
  Node.Cpp.text 1 "dss1",
  Node.Cpp.text 1 "2.16.840.1.101.3.4.2.1",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 "hmac",
  Node.Cpp.text 1 "cmac",
  Node.Cpp.text 1 "gmac",
  Node.Cpp.text 1 "1.0.9797.3.4",
  Node.Cpp.text 1 "blake2bmac",
  Node.Cpp.text 1 "KMAC128",
  Node.Cpp.text 1 "kmac-256",
  Node.Cpp.text 1 "2.16.840.1.101.3.4.2.19",
  Node.Cpp.text 1 "siphash",
  Node.Cpp.text 1 "Poly1305",
  Node.Cpp.text 1 "kmac-128",
  Node.Cpp.text 1 "SHA256",
  Node.Cpp.text 1 "nobody",
  Node.Cpp.text 1 "provider=default",
  Node.Cpp.text 1 "|%s",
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

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 71 0) t1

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
    let t6 : Int32 ← outside.c.printf (Ptr.to 68 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 67 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 4) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 63 0) t1
  let t3 : Ptr ← outside.c.place_of_stdout -- :34
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← outside.c.fflush t4

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 70 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 69 0) t2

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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 64 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 65 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 47 0) else (Ptr.to 67 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 66 0) t15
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

/-- `std::initializer_list::begin`, initializer_list:83 -/
def std.initializer_list.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Ptr") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `calls`, openssl/codes.cc:486 :487 -/
def calls_2.loop_487 (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :487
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

/-- `(anonymous namespace)::Words::End`, openssl/codes.cc:33 -/
def unnamed.Words.End (outside : Outside) (this : Ptr) : M Ptr := do
  let t1 : Ptr ← alloc size_of_ossl_param_st -- :34
  outside.openssl.OSSL_PARAM_construct_end t1
  let t2 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t3 : Ptr ← forward (this +ₚ at_unnamed_Words_all) (toInt t2) 40
  let t4 : Ptr ← ossl_param_st.operatorIs_85 t3 t1
  return (this +ₚ at_unnamed_Words_all) -- :35

/-- `(anonymous namespace)::Code::Begin`, openssl/codes.cc:79 -/
def unnamed.Code.Begin (outside : Outside) (this : Ptr) (key : Ptr) (n : UInt64) (words : Ptr) : M Int32 := do
  let mut key' : Ptr := key
  let mut n' : UInt64 := n
  let mut words' : Ptr := words
  let t1 : Ptr ← load Ptr (this +ₚ at_unnamed_Code_own) -- :80
  let mut t2 : Ptr := (default : Ptr)
  if (words' == Ptr.null) then
    t2 := Ptr.null
  else
    let t3 : Ptr ← unnamed.Words.End outside words'
    t2 := t3
  let t4 : Ptr := t2
  let t5 : Int32 ← outside.openssl.EVP_MAC_init t1 key' n' t4
  let mut done : Int32 := t5
  unnamed.N outside (cast Int64 done) -- :81
  return done -- :82

/-- `(anonymous namespace)::Random`, openssl/codes.cc:438 -/
def unnamed.Random (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : UInt64 ← load UInt64 (Ptr.to 1 0) -- :439
  let t2 : UInt64 := ((t1 * (6364136223846793005 : UInt64)) + (1442695040888963407 : UInt64))
  store (Ptr.to 1 0) t2
  let t3 : UInt64 ← load UInt64 (Ptr.to 1 0) -- :440
  let t4 : UInt64 ← shiftRight t3 (33 : Int32)
  let t5 : UInt64 ← remainder t4 (cast UInt64 n')
  return (cast Int32 t5)

/-- `(anonymous namespace)::Words::Octets`, openssl/codes.cc:22 -/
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

/-- `(anonymous namespace)::Words::Text`, openssl/codes.cc:21 -/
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

/-- `(anonymous namespace)::Words::Words`, openssl/codes.cc:15 -/
def unnamed.Words.Words_15 (this : Ptr) : M Unit := do
  store (this +ₚ at_unnamed_Words_count) (0 : Int32)

/-- `(anonymous namespace)::AnyOrder`, openssl/codes.cc:444 :455 -/
def unnamed.AnyOrder.part_455 (outside : Outside) (name' : Ptr) (parameter' : Ptr) (algorithm' : Ptr) (code : Ptr) (hasEnded₀ : Bool) : M Bool := do
  let mut hasEnded : Bool := hasEnded₀
  let words : Ptr ← alloc size_of_unnamed_Words -- :456
  unnamed.Words.Words_15 words
  if (parameter' != Ptr.null) then -- :457
    unnamed.Words.Text outside words parameter' algorithm'
  let t9 : Int32 ← unnamed.Random (2 : Int32) -- :459
  let mut t11 : Bool := (t9 == (0 : Int32))
  if !t11 then
    let t10 : Int32 ← Library.strcmp name' (Ptr.to 9 0)
    t11 := (t10 == (0 : Int32))
  let t12 : Bool := t11
  if t12 then
    let t13 : Int32 ← unnamed.Random (50 : Int32)
    let t14 : Ptr ← forward (Ptr.to 0 0) (toInt t13) 1
    unnamed.Words.Octets outside words (Ptr.to 16 0) t14 (cast UInt64 (12 : Int32))
  let t15 : Int32 ← unnamed.Random (50 : Int32) -- :460
  let t16 : Ptr ← forward (Ptr.to 0 0) (toInt t15) 1
  let t17 : Int32 ← unnamed.Random (5 : Int32)
  let mut t18 : Int32 := (default : Int32)
  if (t17 == (0 : Int32)) then
    t18 := (31 : Int32)
  else
    let t19 : Int32 ← Library.strcmp name' (Ptr.to 13 0)
    t18 := (if (t19 == (0 : Int32)) then (32 : Int32) else (16 : Int32))
  let t21 : Int32 := t18
  let t22 : Int32 ← unnamed.Code.Begin outside code t16 (cast UInt64 t21) words
  if (t22 == (1 : Int32)) then
    let t23 : Bool := false
    hasEnded := t23
  return hasEnded -- :461

/-- `(anonymous namespace)::Code::Final`, openssl/codes.cc:85 -/
def unnamed.Code.Final (outside : Outside) (this : Ptr) (room : UInt64) : M Unit := do
  let mut room' : UInt64 := room
  let out : Ptr ← alloc 200 -- :87
  let t1 : Ptr ← Library.memset out (0 : Int32) (200 : UInt64) -- :88
  let n : Ptr ← alloc 8 -- :89
  store n (cast UInt64 (77 : Int32))
  let t2 : Ptr ← load Ptr (this +ₚ at_unnamed_Code_own) -- :90
  let t3 : UInt64 ← outside.openssl.EVP_MAC_CTX_get_mac_size t2
  let mut size : UInt64 := t3
  unnamed.N outside (cast Int64 size) -- :91
  let t4 : Ptr ← load Ptr (this +ₚ at_unnamed_Code_own) -- :92
  let t5 : Int32 ← outside.openssl.EVP_MAC_final t4 out n room'
  let mut done : Int32 := t5
  unnamed.N outside (cast Int64 done) -- :93
  if (done == (1 : Int32)) then -- :94
    let t6 : UInt64 ← load UInt64 n -- :95
    unnamed.N outside (cast Int64 t6)
    let t7 : UInt64 ← load UInt64 n -- :96
    unnamed.Bytes outside out t7

/-- `(anonymous namespace)::Code::Update`, openssl/codes.cc:84 -/
def unnamed.Code.Update (outside : Outside) (this : Ptr) (from_ : Int32) (n : UInt64) : M Unit := do
  let mut from_' : Int32 := from_
  let mut n' : UInt64 := n
  let t1 : Ptr ← load Ptr (this +ₚ at_unnamed_Code_own) -- :84
  let t2 : Ptr ← forward (Ptr.to 0 0) (toInt from_') 1
  let t3 : Int32 ← outside.openssl.EVP_MAC_update t1 t2 n'
  unnamed.N outside (cast Int64 t3)

/-- `(anonymous namespace)::AnyOrder`, openssl/codes.cc:444 :464 -/
def unnamed.AnyOrder.part_464 (outside : Outside) (needsBeginning : Bool) (code : Ptr) (hasEnded₀ : Bool) (t8 : Int32) : M Bool := do
  let mut hasEnded : Bool := hasEnded₀
  if t8 == (2 : Int32) then
    let t24 : Int32 ← unnamed.Code.Begin outside code Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :464
    if (t24 == (1 : Int32)) then
      let t25 : Bool := false
      hasEnded := t25
  else if t8 == (3 : Int32) then
    if ((!needsBeginning) || (!hasEnded)) then -- :467
      unnamed.Code.Final outside code (cast UInt64 (200 : Int32))
    let t26 : Bool := true -- :468
    hasEnded := t26
  else if t8 == (4 : Int32) then
    let t27 : Ptr ← load Ptr (code +ₚ at_unnamed_Code_own) -- :471
    let t28 : Ptr ← outside.openssl.EVP_MAC_CTX_dup t27
    let mut other : Ptr := t28
    unnamed.N outside (cast Int64 (other == Ptr.null)) -- :472
    outside.openssl.EVP_MAC_CTX_free other -- :473
  else
    if ((!needsBeginning) || (!hasEnded)) then -- :477
      let t29 : Int32 ← unnamed.Random (40 : Int32)
      let t30 : Int32 ← unnamed.Random (40 : Int32)
      unnamed.Code.Update outside code t29 (cast UInt64 t30)
  return hasEnded

/-- `(anonymous namespace)::AnyOrder`, openssl/codes.cc:444 :450 -/
def unnamed.AnyOrder.loop_450 (outside : Outside) (name' : Ptr) (parameter' : Ptr) (algorithm' : Ptr) (needsBeginning : Bool) (code : Ptr) (hasEnded₀ : Bool) (i₀ : Int32) : M (Bool × Int32) := do
  let mut hasEnded : Bool := hasEnded₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :450
    if !(decide (i < (14 : Int32))) then
      break
    let t5 : Int32 ← unnamed.Random (8 : Int32) -- :451
    let mut what : Int32 := t5
    let t6 : Ptr ← alloc 8 -- :452
    store t6 what
    let t7 : Int32 ← outside.c.printf (Ptr.to 15 0) t6
    let t8 : Int32 := what -- :453
    if t8 == (0 : Int32) || t8 == (1 : Int32) then
      let part_455 : Bool ← unnamed.AnyOrder.part_455 outside name' parameter' algorithm' code hasEnded -- :455
      hasEnded := part_455
    else
      let part_464 : Bool ← unnamed.AnyOrder.part_464 outside needsBeginning code hasEnded t8 -- :464
      hasEnded := part_464
    unnamed.End outside -- :479
    let t31 : Int32 := i
    let t32 : Int32 ← add t31 (1 : Int32)
    let t33 : Int32 := t32
    i := t33
  return (hasEnded, i)

/-- `(anonymous namespace)::Code::Code`, openssl/codes.cc:77 -/
def unnamed.Code.Code_77 (outside : Outside) (this : Ptr) (name : Ptr) : M Unit := do
  let mut name' : Ptr := name
  let t1 : Ptr ← outside.openssl.EVP_MAC_fetch Ptr.null name' Ptr.null -- :77
  let t2 : Ptr ← outside.openssl.EVP_MAC_CTX_new t1
  let t3 : Ptr := t2
  store (this +ₚ at_unnamed_Code_own) t3

/-- `(anonymous namespace)::Code::~Code`, openssl/codes.cc:99 -/
def unnamed.Code.end_Code (outside : Outside) (this : Ptr) : M Unit := do
  let t1 : Ptr ← load Ptr (this +ₚ at_unnamed_Code_own) -- :99
  outside.openssl.EVP_MAC_CTX_free t1

/-- `(anonymous namespace)::AnyOrder`, openssl/codes.cc:444 :446 -/
def unnamed.AnyOrder.loop_446 (outside : Outside) (name' : Ptr) (parameter' : Ptr) (algorithm' : Ptr) (rounds' : Int32) (needsBeginning : Bool) (round_₀ : Int32) : M Int32 := do
  let mut round_ : Int32 := round_₀
  for _ in Rounds.mk do -- :446
    if !(decide (round_ < rounds')) then
      break
    unnamed.S outside name' -- :447
    let code : Ptr ← alloc size_of_unnamed_Code -- :448
    unnamed.Code.Code_77 outside code name'
    let mut hasEnded : Bool := false -- :449
    let mut i : Int32 := (0 : Int32) -- :450
    let loop_450 : (Bool × Int32) ← unnamed.AnyOrder.loop_450 outside name' parameter' algorithm' needsBeginning code hasEnded i -- :450
    hasEnded := loop_450.1
    i := loop_450.2
    unnamed.Code.end_Code outside code
    let t34 : Int32 := round_
    let t35 : Int32 ← add t34 (1 : Int32)
    let t36 : Int32 := t35
    round_ := t36
  return round_

/-- `(anonymous namespace)::AnyOrder`, openssl/codes.cc:444 -/
def unnamed.AnyOrder (outside : Outside) (name : Ptr) (parameter : Ptr) (algorithm : Ptr) (rounds : Int32) : M Unit := do
  let mut name' : Ptr := name
  let mut parameter' : Ptr := parameter
  let mut algorithm' : Ptr := algorithm
  let mut rounds' : Int32 := rounds
  let t1 : Int32 ← Library.strcmp name' (Ptr.to 5 0) -- :445
  let mut t3 : Bool := (t1 == (0 : Int32))
  if !t3 then
    let t2 : Int32 ← Library.strcmp name' (Ptr.to 13 0)
    t3 := (t2 == (0 : Int32))
  let t4 : Bool := t3
  let mut needsBeginning : Bool := t4
  let mut round_ : Int32 := (0 : Int32) -- :446
  let loop_446 : Int32 ← unnamed.AnyOrder.loop_446 outside name' parameter' algorithm' rounds' needsBeginning round_ -- :446
  round_ := loop_446

/-- `(anonymous namespace)::Lists`, openssl/codes.cc:41 :64 -/
def unnamed.Lists.loop_64 (outside : Outside) (own : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :64
    if !(begin2 != end2) then
      break
    let t16 : Ptr ← load Ptr begin2
    let mut other : Ptr := t16
    let t17 : Int32 ← outside.openssl.EVP_MAC_is_a own other
    unnamed.N outside (cast Int64 t17)
    let t18 : Ptr := begin2
    let t19 : Ptr ← forward t18 1 8
    let t20 : Ptr := t19
    begin2 := t20
  return begin2

/-- `(anonymous namespace)::Lists`, openssl/codes.cc:41 :60 -/
def unnamed.Lists.loop_60 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :60
    if !(begin1 != end1) then
      break
    let t7 : Ptr ← load Ptr begin1
    let mut name : Ptr := t7
    let t8 : Ptr ← outside.openssl.EVP_MAC_fetch Ptr.null name Ptr.null -- :61
    let mut own : Ptr := t8
    unnamed.S outside name -- :62
    let mut t9 : Ptr := (default : Ptr) -- :63
    if (own == Ptr.null) then
      t9 := Ptr.null
    else
      let t10 : Ptr ← outside.openssl.EVP_MAC_get0_name own
      t9 := t10
    let t11 : Ptr := t9
    unnamed.S outside t11
    let t12 : Ptr ← alloc size_of_std_initializer_list -- :64
    let t13 : Ptr ← alloc 40
    store t13 (Ptr.to 2 0)
    store (t13 +ₚ 8) (Ptr.to 49 0)
    store (t13 +ₚ 16) (Ptr.to 58 0)
    store (t13 +ₚ 24) (Ptr.to 59 0)
    store (t13 +ₚ 32) (Ptr.to 60 0)
    store t12 t13
    store (t12 +ₚ 8) (5 : UInt64)
    let range2 : Ptr := t12
    let t14 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t14
    let t15 : Ptr ← std.initializer_list.end_ range2
    let mut end2 : Ptr := t15
    let loop_64 : Ptr ← unnamed.Lists.loop_64 outside own begin2 end2 -- :64
    begin2 := loop_64
    outside.openssl.EVP_MAC_free own -- :65
    unnamed.End outside -- :66
    let t21 : Ptr := begin1
    let t22 : Ptr ← forward t21 1 8
    let t23 : Ptr := t22
    begin1 := t23
  return begin1

/-- `(anonymous namespace)::Lists::::operator void (*)(evp_mac_st *, void *)`, openssl/codes.cc:44 -/
def unnamed.Lists.operator_void_CallStarCallevp_mac_st_Star__void_Star (this : Ptr) : M Ptr := do
  return (Ptr.code 2) -- :44

/-- `(anonymous namespace)::Lists`, openssl/codes.cc:41 -/
def unnamed.Lists (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_unnamed_Lists -- :42
  let t2 : Ptr ← unnamed.Lists.operator_void_CallStarCallevp_mac_st_Star__void_Star t1
  outside.openssl.EVP_MAC_do_all_provided Ptr.null t2 Ptr.null
  let t3 : Ptr ← alloc size_of_std_initializer_list -- :60
  let t4 : Ptr ← alloc 112
  store t4 (Ptr.to 48 0)
  store (t4 +ₚ 8) (Ptr.to 2 0)
  store (t4 +ₚ 16) (Ptr.to 49 0)
  store (t4 +ₚ 24) (Ptr.to 50 0)
  store (t4 +ₚ 32) (Ptr.to 51 0)
  store (t4 +ₚ 40) (Ptr.to 52 0)
  store (t4 +ₚ 48) (Ptr.to 53 0)
  store (t4 +ₚ 56) (Ptr.to 54 0)
  store (t4 +ₚ 64) (Ptr.to 55 0)
  store (t4 +ₚ 72) (Ptr.to 56 0)
  store (t4 +ₚ 80) (Ptr.to 57 0)
  store (t4 +ₚ 88) (Ptr.to 4 0)
  store (t4 +ₚ 96) (Ptr.to 27 0)
  store (t4 +ₚ 104) (Ptr.to 47 0)
  store t3 t4
  store (t3 +ₚ 8) (14 : UInt64)
  let range1 : Ptr := t3
  let t5 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t5
  let t6 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t6
  let loop_60 : Ptr ← unnamed.Lists.loop_60 outside begin1 end1 -- :60
  begin1 := loop_60
  let t24 : Ptr ← outside.openssl.EVP_MAC_fetch Ptr.null (Ptr.to 2 0) (Ptr.to 61 0) -- :68
  let t25 : Ptr ← outside.openssl.EVP_MAC_fetch Ptr.null (Ptr.to 48 0) Ptr.null
  unnamed.N outside (cast Int64 (t24 == t25))
  let t26 : Ptr ← outside.openssl.EVP_MAC_fetch Ptr.null (Ptr.to 2 0) (Ptr.to 21 0) -- :69
  unnamed.N outside (cast Int64 (t26 == Ptr.null))
  outside.openssl.EVP_MAC_CTX_free Ptr.null -- :70
  outside.openssl.EVP_MAC_free Ptr.null -- :71
  unnamed.End outside -- :72

/-- `(anonymous namespace)::Words::Size`, openssl/codes.cc:23 -/
def unnamed.Words.Size (outside : Outside) (this : Ptr) (name : Ptr) (n : UInt64) : M Unit := do
  let mut name' : Ptr := name
  let mut n' : UInt64 := n
  let t1 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count) -- :24
  let t2 : Ptr ← forward (this +ₚ at_unnamed_Words_sizes) (toInt t1) 8
  let t3 : UInt64 := n'
  store t2 t3
  let t4 : Ptr ← alloc size_of_ossl_param_st -- :25
  let t5 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t6 : Ptr ← forward (this +ₚ at_unnamed_Words_sizes) (toInt t5) 8
  outside.openssl.OSSL_PARAM_construct_size_t t4 name' t6
  let t7 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t8 : Ptr ← forward (this +ₚ at_unnamed_Words_all) (toInt t7) 40
  let t9 : Ptr ← ossl_param_st.operatorIs_85 t8 t4
  let t10 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count) -- :26
  let t11 : Int32 ← add t10 (1 : Int32)
  let t12 : Int32 := t11
  store (this +ₚ at_unnamed_Words_count) t12

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :409 -/
def unnamed.Settings.from_409 (outside : Outside) : M Unit := do
  let code'11 : Ptr ← alloc size_of_unnamed_Code -- :410
  unnamed.Code.Code_77 outside code'11 (Ptr.to 14 0)
  unnamed.Code.Update outside code'11 (0 : Int32) (cast UInt64 (3 : Int32)) -- :411
  unnamed.Code.Final outside code'11 (cast UInt64 (200 : Int32)) -- :412
  let t163 : Int32 ← unnamed.Code.Begin outside code'11 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :413
  unnamed.Code.Update outside code'11 (0 : Int32) (cast UInt64 (3 : Int32)) -- :414
  unnamed.Code.Final outside code'11 (cast UInt64 (200 : Int32)) -- :415
  let size' : Ptr ← alloc size_of_unnamed_Words -- :416
  unnamed.Words.Words_15 size'
  unnamed.Words.Size outside size' (Ptr.to 35 0) (cast UInt64 (8 : Int32)) -- :417
  let t164 : Ptr ← load Ptr (code'11 +ₚ at_unnamed_Code_own) -- :418
  let t165 : Ptr ← unnamed.Words.End outside size'
  let t166 : Int32 ← outside.openssl.EVP_MAC_CTX_set_params t164 t165
  unnamed.N outside (cast Int64 t166)
  unnamed.Code.Final outside code'11 (cast UInt64 (200 : Int32)) -- :419
  let words'9 : Ptr ← alloc size_of_unnamed_Words -- :420
  unnamed.Words.Words_15 words'9
  unnamed.Words.Octets outside words'9 (Ptr.to 17 0) (Ptr.to 0 0) (cast UInt64 (16 : Int32)) -- :421
  let t167 : Int32 ← unnamed.Code.Begin outside code'11 Ptr.null (cast UInt64 (0 : Int32)) words'9 -- :422
  unnamed.Code.Update outside code'11 (0 : Int32) (cast UInt64 (11 : Int32)) -- :423
  unnamed.Code.Final outside code'11 (cast UInt64 (200 : Int32)) -- :424
  unnamed.Code.Final outside code'11 (cast UInt64 (200 : Int32)) -- :425
  unnamed.Code.Update outside code'11 (11 : Int32) (cast UInt64 (4 : Int32)) -- :426
  unnamed.Code.Final outside code'11 (cast UInt64 (200 : Int32)) -- :427
  let longer : Ptr ← alloc size_of_unnamed_Words -- :428
  unnamed.Words.Words_15 longer
  unnamed.Words.Size outside longer (Ptr.to 35 0) (cast UInt64 (16 : Int32)) -- :429
  let t168 : Int32 ← unnamed.Code.Begin outside code'11 Ptr.null (cast UInt64 (0 : Int32)) longer -- :430
  unnamed.Code.Update outside code'11 (0 : Int32) (cast UInt64 (15 : Int32)) -- :431
  unnamed.Code.Final outside code'11 (cast UInt64 (200 : Int32)) -- :432
  unnamed.End outside -- :433
  unnamed.Code.end_Code outside code'11
  return ()

/-- `(anonymous namespace)::Code::Code`, openssl/codes.cc:78 -/
def unnamed.Code.Code_78 (this : Ptr) (other : Ptr) : M Unit := do
  let mut other' : Ptr := other
  let t1 : Ptr := other' -- :78
  store (this +ₚ at_unnamed_Code_own) t1

/-- `(anonymous namespace)::Message`, openssl/codes.cc:103 -/
def unnamed.Message (outside : Outside) (code : Ptr) (key : Ptr) (n : UInt64) (words : Ptr) (length : UInt64) : M Unit := do
  let mut code' : Ptr := code
  let mut key' : Ptr := key
  let mut n' : UInt64 := n
  let mut words' : Ptr := words
  let mut length' : UInt64 := length
  let t1 : Int32 ← unnamed.Code.Begin outside code' key' n' words' -- :104
  if (t1 == (1 : Int32)) then
    unnamed.Code.Update outside code' (3 : Int32) length' -- :105
    unnamed.Code.Final outside code' (cast UInt64 (200 : Int32)) -- :106
    let t2 : Int32 ← unnamed.Code.Begin outside code' key' n' Ptr.null -- :107
    let t3 : UInt64 ← quotient length' (cast UInt64 (3 : Int32)) -- :108
    unnamed.Code.Update outside code' (3 : Int32) t3
    let t4 : Ptr ← load Ptr (code' +ₚ at_unnamed_Code_own) -- :109
    let t5 : Ptr ← outside.openssl.EVP_MAC_CTX_dup t4
    let mut other : Ptr := t5
    unnamed.N outside (cast Int64 (other == Ptr.null)) -- :110
    if (other != Ptr.null) then -- :111
      let copy_ : Ptr ← alloc size_of_unnamed_Code -- :112
      unnamed.Code.Code_78 copy_ other
      let t6 : UInt64 ← quotient length' (cast UInt64 (3 : Int32)) -- :113
      let t7 : UInt64 ← quotient length' (cast UInt64 (3 : Int32))
      unnamed.Code.Update outside copy_ (cast Int32 ((cast UInt64 (3 : Int32)) + t6)) (length' - t7)
      unnamed.Code.Final outside copy_ (cast UInt64 (200 : Int32)) -- :114
      unnamed.Code.end_Code outside copy_
  unnamed.End outside -- :117

/-- `(anonymous namespace)::Words::Number`, openssl/codes.cc:28 -/
def unnamed.Words.Number (outside : Outside) (this : Ptr) (name : Ptr) (n : Int32) : M Unit := do
  let mut name' : Ptr := name
  let mut n' : Int32 := n
  let t1 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count) -- :29
  let t2 : Ptr ← forward (this +ₚ at_unnamed_Words_numbers) (toInt t1) 4
  let t3 : Int32 := n'
  store t2 t3
  let t4 : Ptr ← alloc size_of_ossl_param_st -- :30
  let t5 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t6 : Ptr ← forward (this +ₚ at_unnamed_Words_numbers) (toInt t5) 4
  outside.openssl.OSSL_PARAM_construct_int t4 name' t6
  let t7 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count)
  let t8 : Ptr ← forward (this +ₚ at_unnamed_Words_all) (toInt t7) 40
  let t9 : Ptr ← ossl_param_st.operatorIs_85 t8 t4
  let t10 : Int32 ← load Int32 (this +ₚ at_unnamed_Words_count) -- :31
  let t11 : Int32 ← add t10 (1 : Int32)
  let t12 : Int32 := t11
  store (this +ₚ at_unnamed_Words_count) t12

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :396 -/
def unnamed.Settings.loop_396 (outside : Outside) (key'3 : UInt64) (step'5₀ : Int32) : M Int32 := do
  let mut step'5 : Int32 := step'5₀
  for _ in Rounds.mk do -- :396
    if !(decide (step'5 < (8 : Int32))) then
      break
    let code'10 : Ptr ← alloc size_of_unnamed_Code -- :397
    unnamed.Code.Code_77 outside code'10 (Ptr.to 14 0)
    let words'8 : Ptr ← alloc size_of_unnamed_Words -- :398
    unnamed.Words.Words_15 words'8
    if (step'5 == (1 : Int32)) then -- :399
      unnamed.Words.Size outside words'8 (Ptr.to 35 0) (cast UInt64 (8 : Int32))
    if (step'5 == (2 : Int32)) then -- :400
      unnamed.Words.Size outside words'8 (Ptr.to 35 0) (cast UInt64 (16 : Int32))
    if (step'5 == (3 : Int32)) then -- :401
      unnamed.Words.Size outside words'8 (Ptr.to 35 0) (cast UInt64 (0 : Int32))
    if (step'5 == (4 : Int32)) then -- :402
      unnamed.Words.Size outside words'8 (Ptr.to 35 0) (cast UInt64 (12 : Int32))
    if (step'5 == (5 : Int32)) then -- :403
      unnamed.Words.Number outside words'8 (Ptr.to 41 0) (4 : Int32)
    if (step'5 == (6 : Int32)) then -- :404
      unnamed.Words.Number outside words'8 (Ptr.to 42 0) (1 : Int32)
    if (step'5 == (7 : Int32)) then -- :405
      let t155 : Int32 ← negate (4 : Int32)
      unnamed.Words.Number outside words'8 (Ptr.to 41 0) t155
    let t156 : Int32 ← mul (7 : Int32) step'5 -- :406
    unnamed.Message outside code'10 (Ptr.to 0 0) key'3 words'8 (cast UInt64 t156)
    unnamed.Code.end_Code outside code'10
    let t157 : Int32 := step'5
    let t158 : Int32 ← add t157 (1 : Int32)
    let t159 : Int32 := t158
    step'5 := t159
  return step'5

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :395 -/
def unnamed.Settings.loop_395 (outside : Outside) (begin1'3₀ : Ptr) (end1'3 : Ptr) : M Ptr := do
  let mut begin1'3 : Ptr := begin1'3₀
  for _ in Rounds.mk do -- :395
    if !(begin1'3 != end1'3) then
      break
    let t154 : Int32 ← load Int32 begin1'3
    let mut key'3 : UInt64 := (cast UInt64 t154)
    let mut step'5 : Int32 := (0 : Int32) -- :396
    let loop_396 : Int32 ← unnamed.Settings.loop_396 outside key'3 step'5 -- :396
    step'5 := loop_396
    let t160 : Ptr := begin1'3
    let t161 : Ptr ← forward t160 1 4
    let t162 : Ptr := t161
    begin1'3 := t162
  return begin1'3

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :385 -/
def unnamed.Settings.from_385 (outside : Outside) (code'9 : Ptr) (words'7 : Ptr) : M Unit := do
  let t146 : Int32 ← unnamed.Code.Begin outside code'9 Ptr.null (cast UInt64 (0 : Int32)) words'7 -- :385
  let t147 : Int32 ← unnamed.Code.Begin outside code'9 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :386
  unnamed.Code.Update outside code'9 (0 : Int32) (cast UInt64 (10 : Int32)) -- :387
  let t148 : Int32 ← unnamed.Code.Begin outside code'9 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :388
  unnamed.Code.Update outside code'9 (0 : Int32) (cast UInt64 (10 : Int32)) -- :389
  unnamed.Code.Final outside code'9 (cast UInt64 (200 : Int32)) -- :390
  let t149 : Int32 ← unnamed.Code.Begin outside code'9 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :391
  unnamed.End outside -- :392
  unnamed.Code.end_Code outside code'9
  unnamed.S outside (Ptr.to 14 0) -- :394
  let t150 : Ptr ← alloc size_of_std_initializer_list_int -- :395
  let t151 : Ptr ← alloc 16
  store t151 (0 : Int32)
  store (t151 +ₚ 4) (15 : Int32)
  store (t151 +ₚ 8) (16 : Int32)
  store (t151 +ₚ 12) (17 : Int32)
  store t150 t151
  store (t150 +ₚ 8) (4 : UInt64)
  let range1'3 : Ptr := t150
  let t152 : Ptr ← std.initializer_list.begin range1'3
  let mut begin1'3 : Ptr := t152
  let t153 : Ptr ← std.initializer_list_int.end_ range1'3
  let mut end1'3 : Ptr := t153
  let loop_395 : Ptr ← unnamed.Settings.loop_395 outside begin1'3 end1'3 -- :395
  begin1'3 := loop_395
  let from_409 : Unit ← unnamed.Settings.from_409 outside -- :409
  return from_409

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :373 -/
def unnamed.Settings.loop_373 (outside : Outside) (key'2 : UInt64) (begin2'2₀ : Ptr) (end2'2 : Ptr) : M Ptr := do
  let mut begin2'2 : Ptr := begin2'2₀
  for _ in Rounds.mk do -- :373
    if !(begin2'2 != end2'2) then
      break
    let t138 : Int32 ← load Int32 begin2'2
    let mut length : UInt64 := (cast UInt64 t138)
    let code'8 : Ptr ← alloc size_of_unnamed_Code -- :374
    unnamed.Code.Code_77 outside code'8 (Ptr.to 13 0)
    unnamed.Message outside code'8 (Ptr.to 0 0) key'2 Ptr.null length -- :375
    unnamed.Code.end_Code outside code'8
    let t139 : Ptr := begin2'2
    let t140 : Ptr ← forward t139 1 4
    let t141 : Ptr := t140
    begin2'2 := t141
  return begin2'2

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :372 -/
def unnamed.Settings.loop_372 (outside : Outside) (begin1'2₀ : Ptr) (end1'2 : Ptr) : M Ptr := do
  let mut begin1'2 : Ptr := begin1'2₀
  for _ in Rounds.mk do -- :372
    if !(begin1'2 != end1'2) then
      break
    let t133 : Int32 ← load Int32 begin1'2
    let mut key'2 : UInt64 := (cast UInt64 t133)
    let t134 : Ptr ← alloc size_of_std_initializer_list_int -- :373
    let t135 : Ptr ← alloc 28
    store t135 (0 : Int32)
    store (t135 +ₚ 4) (1 : Int32)
    store (t135 +ₚ 8) (15 : Int32)
    store (t135 +ₚ 12) (16 : Int32)
    store (t135 +ₚ 16) (17 : Int32)
    store (t135 +ₚ 20) (64 : Int32)
    store (t135 +ₚ 24) (200 : Int32)
    store t134 t135
    store (t134 +ₚ 8) (7 : UInt64)
    let range2'2 : Ptr := t134
    let t136 : Ptr ← std.initializer_list.begin range2'2
    let mut begin2'2 : Ptr := t136
    let t137 : Ptr ← std.initializer_list_int.end_ range2'2
    let mut end2'2 : Ptr := t137
    let loop_373 : Ptr ← unnamed.Settings.loop_373 outside key'2 begin2'2 end2'2 -- :373
    begin2'2 := loop_373
    let t142 : Ptr := begin1'2
    let t143 : Ptr ← forward t142 1 4
    let t144 : Ptr := t143
    begin1'2 := t144
  return begin1'2

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :371 -/
def unnamed.Settings.from_371 (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 13 0) -- :371
  let t129 : Ptr ← alloc size_of_std_initializer_list_int -- :372
  let t130 : Ptr ← alloc 16
  store t130 (0 : Int32)
  store (t130 +ₚ 4) (31 : Int32)
  store (t130 +ₚ 8) (32 : Int32)
  store (t130 +ₚ 12) (33 : Int32)
  store t129 t130
  store (t129 +ₚ 8) (4 : UInt64)
  let range1'2 : Ptr := t129
  let t131 : Ptr ← std.initializer_list.begin range1'2
  let mut begin1'2 : Ptr := t131
  let t132 : Ptr ← std.initializer_list_int.end_ range1'2
  let mut end1'2 : Ptr := t132
  let loop_372 : Ptr ← unnamed.Settings.loop_372 outside begin1'2 end1'2 -- :372
  begin1'2 := loop_372
  let code'9 : Ptr ← alloc size_of_unnamed_Code -- :379
  unnamed.Code.Code_77 outside code'9 (Ptr.to 13 0)
  unnamed.Code.Update outside code'9 (0 : Int32) (cast UInt64 (0 : Int32)) -- :380
  let t145 : Int32 ← unnamed.Code.Begin outside code'9 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :381
  unnamed.Code.Final outside code'9 (cast UInt64 (200 : Int32)) -- :382
  let words'7 : Ptr ← alloc size_of_unnamed_Words -- :383
  unnamed.Words.Words_15 words'7
  unnamed.Words.Octets outside words'7 (Ptr.to 17 0) (Ptr.to 0 0) (cast UInt64 (32 : Int32)) -- :384
  let from_385 : Unit ← unnamed.Settings.from_385 outside code'9 words'7 -- :385
  return from_385

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :351 -/
def unnamed.Settings.from_351 (outside : Outside) (begin1'₀ : Ptr) (name' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  let code'7 : Ptr ← alloc size_of_unnamed_Code -- :351
  unnamed.Code.Code_77 outside code'7 name'
  unnamed.Code.Update outside code'7 (0 : Int32) (cast UInt64 (3 : Int32)) -- :352
  let t120 : Int32 ← unnamed.Code.Begin outside code'7 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :353
  let words'6 : Ptr ← alloc size_of_unnamed_Words -- :354
  unnamed.Words.Words_15 words'6
  unnamed.Words.Octets outside words'6 (Ptr.to 17 0) (Ptr.to 0 0) (cast UInt64 (20 : Int32)) -- :355
  unnamed.Words.Octets outside words'6 (Ptr.to 37 0) (Ptr.to 0 0) (cast UInt64 (3 : Int32)) -- :356
  unnamed.Words.Octets outside words'6 (Ptr.to 40 0) (Ptr.to 0 0) (cast UInt64 (2 : Int32)) -- :357
  let t121 : Int32 ← unnamed.Code.Begin outside code'7 Ptr.null (cast UInt64 (0 : Int32)) words'6 -- :358
  unnamed.Code.Update outside code'7 (0 : Int32) (cast UInt64 (5 : Int32)) -- :359
  let later' : Ptr ← alloc size_of_unnamed_Words -- :360
  unnamed.Words.Words_15 later'
  unnamed.Words.Octets outside later' (Ptr.to 17 0) (Ptr.to 0 0) (cast UInt64 (21 : Int32)) -- :361
  unnamed.Words.Octets outside later' (Ptr.to 37 0) (Ptr.to 0 0) (cast UInt64 (0 : Int32)) -- :362
  let t122 : Ptr ← load Ptr (code'7 +ₚ at_unnamed_Code_own) -- :363
  let t123 : Ptr ← unnamed.Words.End outside later'
  let t124 : Int32 ← outside.openssl.EVP_MAC_CTX_set_params t122 t123
  unnamed.N outside (cast Int64 t124)
  unnamed.Code.Update outside code'7 (5 : Int32) (cast UInt64 (140 : Int32)) -- :364
  unnamed.Code.Final outside code'7 (cast UInt64 (200 : Int32)) -- :365
  let t125 : Int32 ← unnamed.Code.Begin outside code'7 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :366
  unnamed.Code.Update outside code'7 (0 : Int32) (cast UInt64 (140 : Int32)) -- :367
  unnamed.Code.Final outside code'7 (cast UInt64 (200 : Int32)) -- :368
  unnamed.End outside -- :369
  unnamed.Code.end_Code outside code'7
  let t126 : Ptr := begin1'
  let t127 : Ptr ← forward t126 1 8
  let t128 : Ptr := t127
  begin1' := t128
  return begin1'

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :333 -/
def unnamed.Settings.loop_333 (outside : Outside) (name' : Ptr) (key' : UInt64) (step'4₀ : Int32) : M Int32 := do
  let mut step'4 : Int32 := step'4₀
  for _ in Rounds.mk do -- :333
    if !(decide (step'4 < (12 : Int32))) then
      break
    let code'6 : Ptr ← alloc size_of_unnamed_Code -- :334
    unnamed.Code.Code_77 outside code'6 name'
    let words'5 : Ptr ← alloc size_of_unnamed_Words -- :335
    unnamed.Words.Words_15 words'5
    if (step'4 == (1 : Int32)) then -- :336
      unnamed.Words.Size outside words'5 (Ptr.to 35 0) (cast UInt64 (0 : Int32))
    if (step'4 == (2 : Int32)) then -- :337
      unnamed.Words.Size outside words'5 (Ptr.to 35 0) (cast UInt64 (1 : Int32))
    if (step'4 == (3 : Int32)) then -- :338
      unnamed.Words.Size outside words'5 (Ptr.to 35 0) (cast UInt64 (20 : Int32))
    if (step'4 == (4 : Int32)) then -- :339
      unnamed.Words.Size outside words'5 (Ptr.to 35 0) (cast UInt64 (32 : Int32))
    if (step'4 == (5 : Int32)) then -- :340
      unnamed.Words.Size outside words'5 (Ptr.to 35 0) (cast UInt64 (65 : Int32))
    if (step'4 == (6 : Int32)) then -- :341
      unnamed.Words.Octets outside words'5 (Ptr.to 37 0) (Ptr.to 0 0) (cast UInt64 (8 : Int32))
    if (step'4 == (7 : Int32)) then -- :342
      unnamed.Words.Octets outside words'5 (Ptr.to 40 0) (Ptr.to 0 0) (cast UInt64 (5 : Int32))
    if (step'4 == (8 : Int32)) then -- :343
      unnamed.Words.Octets outside words'5 (Ptr.to 40 0) (Ptr.to 0 0) (cast UInt64 (16 : Int32))
    if (step'4 == (9 : Int32)) then -- :344
      unnamed.Words.Octets outside words'5 (Ptr.to 40 0) (Ptr.to 0 0) (cast UInt64 (17 : Int32))
    if (step'4 == (10 : Int32)) then -- :345
      unnamed.Words.Octets outside words'5 (Ptr.to 37 0) (Ptr.to 0 0) (cast UInt64 (17 : Int32))
    if (step'4 == (11 : Int32)) then -- :346
      unnamed.Words.Text outside words'5 (Ptr.to 35 0) (Ptr.to 38 0)
    if ((decide (step'4 > (0 : Int32))) && (key' != (cast UInt64 (1 : Int32)))) then -- :347
      unnamed.Code.end_Code outside code'6
      let t111 : Int32 := step'4
      let t112 : Int32 ← add t111 (1 : Int32)
      let t113 : Int32 := t112
      step'4 := t113
      continue
    unnamed.Message outside code'6 (Ptr.to 0 0) key' words'5 (cast UInt64 (300 : Int32)) -- :348
    unnamed.Code.end_Code outside code'6
    let t114 : Int32 := step'4
    let t115 : Int32 ← add t114 (1 : Int32)
    let t116 : Int32 := t115
    step'4 := t116
  return step'4

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :332 -/
def unnamed.Settings.loop_332 (outside : Outside) (name' : Ptr) (begin2'₀ : Ptr) (end2' : Ptr) : M Ptr := do
  let mut begin2' : Ptr := begin2'₀
  for _ in Rounds.mk do -- :332
    if !(begin2' != end2') then
      break
    let t110 : Int32 ← load Int32 begin2'
    let mut key' : UInt64 := (cast UInt64 t110)
    let mut step'4 : Int32 := (0 : Int32) -- :333
    let loop_333 : Int32 ← unnamed.Settings.loop_333 outside name' key' step'4 -- :333
    step'4 := loop_333
    let t117 : Ptr := begin2'
    let t118 : Ptr ← forward t117 1 4
    let t119 : Ptr := t118
    begin2' := t119
  return begin2'

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :330 -/
def unnamed.Settings.loop_330 (outside : Outside) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :330
    if !(begin1' != end1') then
      break
    let t105 : Ptr ← load Ptr begin1'
    let mut name' : Ptr := t105
    unnamed.S outside name' -- :331
    let t106 : Ptr ← alloc size_of_std_initializer_list_int -- :332
    let t107 : Ptr ← alloc 24
    store t107 (0 : Int32)
    store (t107 +ₚ 4) (1 : Int32)
    store (t107 +ₚ 8) (32 : Int32)
    store (t107 +ₚ 12) (33 : Int32)
    store (t107 +ₚ 16) (64 : Int32)
    store (t107 +ₚ 20) (65 : Int32)
    store t106 t107
    store (t106 +ₚ 8) (6 : UInt64)
    let range2' : Ptr := t106
    let t108 : Ptr ← std.initializer_list.begin range2'
    let mut begin2' : Ptr := t108
    let t109 : Ptr ← std.initializer_list_int.end_ range2'
    let mut end2' : Ptr := t109
    let loop_332 : Ptr ← unnamed.Settings.loop_332 outside name' begin2' end2' -- :332
    begin2' := loop_332
    let from_351 : Ptr ← unnamed.Settings.from_351 outside begin1' name' -- :351
    begin1' := from_351
  return begin1'

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :330 -/
def unnamed.Settings.from_330 (outside : Outside) : M Unit := do
  let t101 : Ptr ← alloc size_of_std_initializer_list -- :330
  let t102 : Ptr ← alloc 16
  store t102 (Ptr.to 39 0)
  store (t102 +ₚ 8) (Ptr.to 12 0)
  store t101 t102
  store (t101 +ₚ 8) (2 : UInt64)
  let range1' : Ptr := t101
  let t103 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t103
  let t104 : Ptr ← std.initializer_list.end_ range1'
  let mut end1' : Ptr := t104
  let loop_330 : Ptr ← unnamed.Settings.loop_330 outside begin1' end1' -- :330
  begin1' := loop_330
  let from_371 : Unit ← unnamed.Settings.from_371 outside -- :371
  return from_371

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :256 -/
def unnamed.Settings.loop_256 (outside : Outside) (step'2₀ : Int32) : M Int32 := do
  let mut step'2 : Int32 := step'2₀
  for _ in Rounds.mk do -- :256
    if !(decide (step'2 < (9 : Int32))) then
      break
    let code'3 : Ptr ← alloc size_of_unnamed_Code -- :257
    unnamed.Code.Code_77 outside code'3 (Ptr.to 9 0)
    let words'2 : Ptr ← alloc size_of_unnamed_Words -- :258
    unnamed.Words.Words_15 words'2
    if (step'2 != (1 : Int32)) then -- :259
      unnamed.Words.Text outside words'2 (Ptr.to 6 0) (if (step'2 == (2 : Int32)) then (Ptr.to 8 0) else (if (step'2 == (3 : Int32)) then (Ptr.to 27 0) else (if (step'2 == (4 : Int32)) then (Ptr.to 32 0) else (Ptr.to 33 0))))
    if (step'2 == (5 : Int32)) then -- :260
      unnamed.Words.Octets outside words'2 (Ptr.to 17 0) (Ptr.to 0 0) (cast UInt64 (16 : Int32))
    if (step'2 == (6 : Int32)) then -- :261
      unnamed.Words.Octets outside words'2 (Ptr.to 17 0) (Ptr.to 0 0) (cast UInt64 (15 : Int32))
    if (step'2 == (7 : Int32)) then -- :262
      unnamed.Words.Octets outside words'2 (Ptr.to 16 0) (Ptr.to 0 0) (cast UInt64 (0 : Int32))
    if (step'2 == (8 : Int32)) then -- :263
      unnamed.Words.Octets outside words'2 (Ptr.to 16 0) (Ptr.to 0 0) (cast UInt64 (128 : Int32))
    let t51 : Ptr ← load Ptr (code'3 +ₚ at_unnamed_Code_own) -- :264
    let t52 : Ptr ← outside.openssl.EVP_MAC_CTX_dup t51
    unnamed.N outside (cast Int64 (t52 == Ptr.null))
    let t53 : Ptr ← load Ptr (code'3 +ₚ at_unnamed_Code_own) -- :265
    let t54 : Ptr ← unnamed.Words.End outside words'2
    let t55 : Int32 ← outside.openssl.EVP_MAC_CTX_set_params t53 t54
    unnamed.N outside (cast Int64 t55)
    unnamed.Code.Update outside code'3 (0 : Int32) (cast UInt64 (0 : Int32)) -- :266
    unnamed.Code.Update outside code'3 (0 : Int32) (cast UInt64 (3 : Int32)) -- :267
    let t56 : Int32 ← unnamed.Code.Begin outside code'3 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :268
    let t57 : Int32 ← unnamed.Code.Begin outside code'3 (Ptr.to 0 0) (cast UInt64 (16 : Int32)) Ptr.null -- :269
    let vector : Ptr ← alloc size_of_unnamed_Words -- :270
    unnamed.Words.Words_15 vector
    let t58 : Ptr ← forward (Ptr.to 0 0) (toInt (40 : Int32)) 1 -- :271
    unnamed.Words.Octets outside vector (Ptr.to 16 0) t58 (cast UInt64 (13 : Int32))
    let t59 : Int32 ← unnamed.Code.Begin outside code'3 Ptr.null (cast UInt64 (0 : Int32)) vector -- :272
    unnamed.Code.Update outside code'3 (0 : Int32) (cast UInt64 (20 : Int32)) -- :273
    unnamed.Code.Final outside code'3 (cast UInt64 (200 : Int32)) -- :274
    unnamed.Code.Final outside code'3 (cast UInt64 (200 : Int32)) -- :275
    let t60 : Int32 ← unnamed.Code.Begin outside code'3 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :276
    unnamed.Code.Update outside code'3 (0 : Int32) (cast UInt64 (20 : Int32)) -- :277
    let t61 : Int32 ← unnamed.Code.Begin outside code'3 Ptr.null (cast UInt64 (0 : Int32)) vector -- :278
    unnamed.Code.Update outside code'3 (0 : Int32) (cast UInt64 (20 : Int32)) -- :279
    unnamed.Code.Final outside code'3 (cast UInt64 (200 : Int32)) -- :280
    unnamed.End outside -- :281
    unnamed.Code.end_Code outside code'3
    let t62 : Int32 := step'2
    let t63 : Int32 ← add t62 (1 : Int32)
    let t64 : Int32 := t63
    step'2 := t64
  return step'2

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :301 -/
def unnamed.Settings.from_301 (outside : Outside) (begin1₀ : Ptr) (name : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  let code'5 : Ptr ← alloc size_of_unnamed_Code -- :301
  unnamed.Code.Code_77 outside code'5 name
  unnamed.Code.Update outside code'5 (0 : Int32) (cast UInt64 (3 : Int32)) -- :302
  unnamed.Code.Update outside code'5 (0 : Int32) (cast UInt64 (0 : Int32)) -- :303
  unnamed.Code.Final outside code'5 (cast UInt64 (200 : Int32)) -- :304
  let t84 : Int32 ← unnamed.Code.Begin outside code'5 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :305
  let words'4 : Ptr ← alloc size_of_unnamed_Words -- :306
  unnamed.Words.Words_15 words'4
  unnamed.Words.Octets outside words'4 (Ptr.to 17 0) (Ptr.to 0 0) (cast UInt64 (40 : Int32)) -- :307
  let t85 : Int32 ← negate (5 : Int32) -- :308
  unnamed.Words.Number outside words'4 (Ptr.to 36 0) t85
  unnamed.Words.Octets outside words'4 (Ptr.to 37 0) Ptr.null (cast UInt64 (3 : Int32)) -- :309
  let t86 : Int32 ← unnamed.Code.Begin outside code'5 Ptr.null (cast UInt64 (0 : Int32)) words'4 -- :310
  unnamed.Code.Update outside code'5 (0 : Int32) (cast UInt64 (5 : Int32)) -- :311
  let later : Ptr ← alloc size_of_unnamed_Words -- :312
  unnamed.Words.Words_15 later
  unnamed.Words.Size outside later (Ptr.to 35 0) (cast UInt64 (9 : Int32)) -- :313
  unnamed.Words.Number outside later (Ptr.to 36 0) (0 : Int32) -- :314
  let t87 : Ptr ← load Ptr (code'5 +ₚ at_unnamed_Code_own) -- :315
  let t88 : Ptr ← unnamed.Words.End outside later
  let t89 : Int32 ← outside.openssl.EVP_MAC_CTX_set_params t87 t88
  unnamed.N outside (cast Int64 t89)
  unnamed.Code.Final outside code'5 (cast UInt64 (200 : Int32)) -- :316
  unnamed.Code.Final outside code'5 (cast UInt64 (200 : Int32)) -- :317
  unnamed.Code.Update outside code'5 (0 : Int32) (cast UInt64 (5 : Int32)) -- :318
  let t90 : Int32 ← unnamed.Code.Begin outside code'5 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :319
  unnamed.Code.Update outside code'5 (0 : Int32) (cast UInt64 (5 : Int32)) -- :320
  unnamed.Code.Final outside code'5 (cast UInt64 (200 : Int32)) -- :321
  let wrong : Ptr ← alloc size_of_unnamed_Words -- :322
  unnamed.Words.Words_15 wrong
  unnamed.Words.Text outside wrong (Ptr.to 36 0) (Ptr.to 38 0) -- :323
  let t91 : Ptr ← load Ptr (code'5 +ₚ at_unnamed_Code_own) -- :324
  let t92 : Ptr ← unnamed.Words.End outside wrong
  let t93 : Int32 ← outside.openssl.EVP_MAC_CTX_set_params t91 t92
  unnamed.N outside (cast Int64 t93)
  let large : Ptr ← alloc size_of_unnamed_Words -- :325
  unnamed.Words.Words_15 large
  let t94 : UInt64 ← shiftLeft (1 : UInt64) (40 : Int32) -- :326
  unnamed.Words.Size outside large (Ptr.to 36 0) t94
  let t95 : Ptr ← load Ptr (code'5 +ₚ at_unnamed_Code_own) -- :327
  let t96 : Ptr ← unnamed.Words.End outside large
  let t97 : Int32 ← outside.openssl.EVP_MAC_CTX_set_params t95 t96
  unnamed.N outside (cast Int64 t97)
  unnamed.End outside -- :328
  unnamed.Code.end_Code outside code'5
  let t98 : Ptr := begin1
  let t99 : Ptr ← forward t98 1 8
  let t100 : Ptr := t99
  begin1 := t100
  return begin1

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :286 -/
def unnamed.Settings.loop_286 (outside : Outside) (name : Ptr) (key : UInt64) (step'3₀ : Int32) : M Int32 := do
  let mut step'3 : Int32 := step'3₀
  for _ in Rounds.mk do -- :286
    if !(decide (step'3 < (9 : Int32))) then
      break
    let code'4 : Ptr ← alloc size_of_unnamed_Code -- :287
    unnamed.Code.Code_77 outside code'4 name
    let words'3 : Ptr ← alloc size_of_unnamed_Words -- :288
    unnamed.Words.Words_15 words'3
    if (step'3 == (1 : Int32)) then -- :289
      unnamed.Words.Size outside words'3 (Ptr.to 35 0) (cast UInt64 (0 : Int32))
    if (step'3 == (2 : Int32)) then -- :290
      unnamed.Words.Size outside words'3 (Ptr.to 35 0) (cast UInt64 (7 : Int32))
    if (step'3 == (3 : Int32)) then -- :291
      unnamed.Words.Size outside words'3 (Ptr.to 35 0) (cast UInt64 (200 : Int32))
    if (step'3 == (4 : Int32)) then -- :292
      unnamed.Words.Size outside words'3 (Ptr.to 35 0) (cast UInt64 (2097152 : Int32))
    if (step'3 == (5 : Int32)) then -- :293
      unnamed.Words.Number outside words'3 (Ptr.to 36 0) (1 : Int32)
    if (step'3 == (6 : Int32)) then -- :294
      unnamed.Words.Octets outside words'3 (Ptr.to 37 0) (Ptr.to 0 0) (cast UInt64 (0 : Int32))
    if (step'3 == (7 : Int32)) then -- :295
      unnamed.Words.Octets outside words'3 (Ptr.to 37 0) (Ptr.to 0 0) (cast UInt64 (512 : Int32))
    if (step'3 == (8 : Int32)) then -- :296
      unnamed.Words.Octets outside words'3 (Ptr.to 37 0) (Ptr.to 0 0) (cast UInt64 (513 : Int32))
    if ((decide (step'3 > (0 : Int32))) && (key != (cast UInt64 (4 : Int32)))) then -- :297
      unnamed.Code.end_Code outside code'4
      let t75 : Int32 := step'3
      let t76 : Int32 ← add t75 (1 : Int32)
      let t77 : Int32 := t76
      step'3 := t77
      continue
    unnamed.Message outside code'4 (Ptr.to 0 0) key words'3 (cast UInt64 (300 : Int32)) -- :298
    unnamed.Code.end_Code outside code'4
    let t78 : Int32 := step'3
    let t79 : Int32 ← add t78 (1 : Int32)
    let t80 : Int32 := t79
    step'3 := t80
  return step'3

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :285 -/
def unnamed.Settings.loop_285 (outside : Outside) (name : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :285
    if !(begin2 != end2) then
      break
    let t74 : Int32 ← load Int32 begin2
    let mut key : UInt64 := (cast UInt64 t74)
    let mut step'3 : Int32 := (0 : Int32) -- :286
    let loop_286 : Int32 ← unnamed.Settings.loop_286 outside name key step'3 -- :286
    step'3 := loop_286
    let t81 : Ptr := begin2
    let t82 : Ptr ← forward t81 1 4
    let t83 : Ptr := t82
    begin2 := t83
  return begin2

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :283 -/
def unnamed.Settings.loop_283 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :283
    if !(begin1 != end1) then
      break
    let t69 : Ptr ← load Ptr begin1
    let mut name : Ptr := t69
    unnamed.S outside name -- :284
    let t70 : Ptr ← alloc size_of_std_initializer_list_int -- :285
    let t71 : Ptr ← alloc 28
    store t71 (0 : Int32)
    store (t71 +ₚ 4) (3 : Int32)
    store (t71 +ₚ 8) (4 : Int32)
    store (t71 +ₚ 12) (5 : Int32)
    store (t71 +ₚ 16) (200 : Int32)
    store (t71 +ₚ 20) (512 : Int32)
    store (t71 +ₚ 24) (513 : Int32)
    store t70 t71
    store (t70 +ₚ 8) (7 : UInt64)
    let range2 : Ptr := t70
    let t72 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t72
    let t73 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t73
    let loop_285 : Ptr ← unnamed.Settings.loop_285 outside name begin2 end2 -- :285
    begin2 := loop_285
    let from_301 : Ptr ← unnamed.Settings.from_301 outside begin1 name -- :301
    begin1 := from_301
  return begin1

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :255 -/
def unnamed.Settings.from_255 (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 9 0) -- :255
  let mut step'2 : Int32 := (0 : Int32) -- :256
  let loop_256 : Int32 ← unnamed.Settings.loop_256 outside step'2 -- :256
  step'2 := loop_256
  let t65 : Ptr ← alloc size_of_std_initializer_list -- :283
  let t66 : Ptr ← alloc 16
  store t66 (Ptr.to 34 0)
  store (t66 +ₚ 8) (Ptr.to 11 0)
  store t65 t66
  store (t65 +ₚ 8) (2 : UInt64)
  let range1 : Ptr := t65
  let t67 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t67
  let t68 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t68
  let loop_283 : Ptr ← unnamed.Settings.loop_283 outside begin1 end1 -- :283
  begin1 := loop_283
  let from_330 : Unit ← unnamed.Settings.from_330 outside -- :330
  return from_330

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :226 -/
def unnamed.Settings.loop_226 (outside : Outside) (step'₀ : Int32) : M Int32 := do
  let mut step' : Int32 := step'₀
  for _ in Rounds.mk do -- :226
    if !(decide (step' < (8 : Int32))) then
      break
    let code'2 : Ptr ← alloc size_of_unnamed_Code -- :227
    unnamed.Code.Code_77 outside code'2 (Ptr.to 5 0)
    let words' : Ptr ← alloc size_of_unnamed_Words -- :228
    unnamed.Words.Words_15 words'
    if (step' != (1 : Int32)) then -- :229
      unnamed.Words.Text outside words' (Ptr.to 6 0) (if (step' == (2 : Int32)) then (Ptr.to 26 0) else (if (step' == (3 : Int32)) then (Ptr.to 27 0) else (if (step' == (4 : Int32)) then (Ptr.to 28 0) else (if (step' == (7 : Int32)) then (Ptr.to 29 0) else (Ptr.to 30 0)))))
    if (step' == (5 : Int32)) then -- :230
      unnamed.Words.Octets outside words' (Ptr.to 17 0) (Ptr.to 0 0) (cast UInt64 (16 : Int32))
    if (step' == (6 : Int32)) then -- :231
      unnamed.Words.Text outside words' (Ptr.to 17 0) (Ptr.to 31 0)
    let t26 : Ptr ← load Ptr (code'2 +ₚ at_unnamed_Code_own) -- :232
    let t27 : UInt64 ← outside.openssl.EVP_MAC_CTX_get_mac_size t26
    unnamed.N outside (cast Int64 t27)
    let t28 : Ptr ← load Ptr (code'2 +ₚ at_unnamed_Code_own) -- :233
    let t29 : Ptr ← outside.openssl.EVP_MAC_CTX_dup t28
    unnamed.N outside (cast Int64 (t29 == Ptr.null))
    let t30 : Ptr ← load Ptr (code'2 +ₚ at_unnamed_Code_own) -- :234
    let t31 : Ptr ← unnamed.Words.End outside words'
    let t32 : Int32 ← outside.openssl.EVP_MAC_CTX_set_params t30 t31
    unnamed.N outside (cast Int64 t32)
    let t33 : Ptr ← load Ptr (code'2 +ₚ at_unnamed_Code_own) -- :235
    let t34 : UInt64 ← outside.openssl.EVP_MAC_CTX_get_mac_size t33
    unnamed.N outside (cast Int64 t34)
    unnamed.Code.Update outside code'2 (0 : Int32) (cast UInt64 (3 : Int32)) -- :236
    unnamed.Code.Final outside code'2 (cast UInt64 (200 : Int32)) -- :237
    let t35 : Int32 ← unnamed.Code.Begin outside code'2 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :238
    if (step' == (2 : Int32)) then -- :240
      unnamed.End outside -- :241
      unnamed.Code.end_Code outside code'2 -- :242
      let t36 : Int32 := step'
      let t37 : Int32 ← add t36 (1 : Int32)
      let t38 : Int32 := t37
      step' := t38
      continue
    let t39 : Int32 ← unnamed.Code.Begin outside code'2 (Ptr.to 0 0) (cast UInt64 (16 : Int32)) Ptr.null -- :244
    unnamed.Code.Update outside code'2 (0 : Int32) (cast UInt64 (20 : Int32)) -- :245
    unnamed.Code.Final outside code'2 (cast UInt64 (200 : Int32)) -- :246
    let t40 : Int32 ← unnamed.Code.Begin outside code'2 Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :247
    unnamed.Code.Update outside code'2 (0 : Int32) (cast UInt64 (21 : Int32)) -- :248
    unnamed.Code.Final outside code'2 (cast UInt64 (200 : Int32)) -- :249
    let t41 : Ptr ← forward (Ptr.to 0 0) (toInt (1 : Int32)) 1 -- :250
    let t42 : Int32 ← unnamed.Code.Begin outside code'2 t41 (cast UInt64 (16 : Int32)) Ptr.null
    let t43 : Ptr ← forward (Ptr.to 0 0) (toInt (1 : Int32)) 1 -- :251
    let t44 : Int32 ← unnamed.Code.Begin outside code'2 t43 (cast UInt64 (15 : Int32)) Ptr.null
    unnamed.Code.Update outside code'2 (0 : Int32) (cast UInt64 (21 : Int32)) -- :252
    unnamed.End outside -- :253
    unnamed.Code.end_Code outside code'2
    let t45 : Int32 := step'
    let t46 : Int32 ← add t45 (1 : Int32)
    let t47 : Int32 := t46
    step' := t47
  return step'

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :206 -/
def unnamed.Settings.from_206 (outside : Outside) (code' : Ptr) (first : Ptr) (third : Ptr) : M Unit := do
  unnamed.Code.Update outside code' (0 : Int32) (cast UInt64 (0 : Int32)) -- :206
  let t11 : Int32 ← unnamed.Code.Begin outside code' Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :207
  unnamed.Code.Update outside code' (0 : Int32) (cast UInt64 (30 : Int32)) -- :208
  unnamed.Code.Final outside code' (cast UInt64 (200 : Int32)) -- :209
  unnamed.Code.Final outside code' (cast UInt64 (3 : Int32)) -- :210
  unnamed.End outside -- :211
  let t12 : Int32 ← unnamed.Code.Begin outside code' (Ptr.to 0 0) (cast UInt64 (9 : Int32)) third -- :212
  unnamed.Code.Update outside code' (0 : Int32) (cast UInt64 (30 : Int32)) -- :213
  let size : Ptr ← alloc 8 -- :214
  store size (cast UInt64 (0 : Int32))
  let t13 : Ptr ← load Ptr (code' +ₚ at_unnamed_Code_own) -- :215
  let t14 : Int32 ← outside.openssl.EVP_MAC_final t13 Ptr.null size (cast UInt64 (0 : Int32))
  unnamed.N outside (cast Int64 t14)
  let t15 : UInt64 ← load UInt64 size -- :216
  unnamed.N outside (cast Int64 t15)
  let t16 : Ptr ← load Ptr (code' +ₚ at_unnamed_Code_own) -- :217
  let t17 : Int32 ← outside.openssl.EVP_MAC_final t16 Ptr.null Ptr.null (cast UInt64 (0 : Int32))
  unnamed.N outside (cast Int64 t17)
  let t18 : Int32 ← unnamed.Code.Begin outside code' (Ptr.to 0 0) (cast UInt64 (9 : Int32)) first -- :218
  let t19 : Ptr ← load Ptr (code' +ₚ at_unnamed_Code_own) -- :219
  let t20 : Int32 ← outside.openssl.EVP_MAC_final t19 Ptr.null size (cast UInt64 (0 : Int32))
  unnamed.N outside (cast Int64 t20)
  let t21 : UInt64 ← load UInt64 size -- :220
  unnamed.N outside (cast Int64 t21)
  unnamed.Code.Final outside code' (cast UInt64 (15 : Int32)) -- :221
  unnamed.Code.Final outside code' (cast UInt64 (16 : Int32)) -- :222
  unnamed.End outside -- :223
  unnamed.Code.end_Code outside code'
  unnamed.S outside (Ptr.to 5 0) -- :225
  let mut step' : Int32 := (0 : Int32) -- :226
  let loop_226 : Int32 ← unnamed.Settings.loop_226 outside step' -- :226
  step' := loop_226
  let from_255 : Unit ← unnamed.Settings.from_255 outside -- :255
  return from_255

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 :170 -/
def unnamed.Settings.loop_170 (outside : Outside) (step₀ : Int32) : M Int32 := do
  let mut step : Int32 := step₀
  for _ in Rounds.mk do -- :170
    if !(decide (step < (9 : Int32))) then
      break
    let code : Ptr ← alloc size_of_unnamed_Code -- :171
    unnamed.Code.Code_77 outside code (Ptr.to 2 0)
    let words : Ptr ← alloc size_of_unnamed_Words -- :172
    unnamed.Words.Words_15 words
    if (step == (1 : Int32)) then -- :173
      unnamed.Words.Octets outside words (Ptr.to 17 0) (Ptr.to 0 0) (cast UInt64 (7 : Int32))
    if (step == (2 : Int32)) then -- :174
      unnamed.Words.Text outside words (Ptr.to 3 0) (Ptr.to 18 0)
    if (step == (3 : Int32)) then -- :175
      unnamed.Words.Number outside words (Ptr.to 3 0) (1 : Int32)
    if (step == (4 : Int32)) then -- :176
      unnamed.Words.Text outside words (Ptr.to 17 0) (Ptr.to 19 0)
    if (step == (5 : Int32)) then -- :177
      unnamed.Words.Text outside words (Ptr.to 20 0) (Ptr.to 21 0)
    if (step == (6 : Int32)) then -- :178
      unnamed.Words.Number outside words (Ptr.to 20 0) (1 : Int32)
    if (step == (7 : Int32)) then -- :179
      unnamed.Words.Size outside words (Ptr.to 22 0) (cast UInt64 (0 : Int32))
    if (decide (step ≥ (5 : Int32))) then -- :180
      unnamed.Words.Text outside words (Ptr.to 3 0) (Ptr.to 23 0)
    if (step == (8 : Int32)) then -- :181
      unnamed.Words.Octets outside words (Ptr.to 17 0) Ptr.null (cast UInt64 (0 : Int32))
    let t1 : Ptr ← load Ptr (code +ₚ at_unnamed_Code_own) -- :182
    let t2 : Ptr ← unnamed.Words.End outside words
    let t3 : Int32 ← outside.openssl.EVP_MAC_CTX_set_params t1 t2
    unnamed.N outside (cast Int64 t3)
    let t4 : Int32 ← unnamed.Code.Begin outside code Ptr.null (cast UInt64 (0 : Int32)) Ptr.null -- :183
    unnamed.Code.Update outside code (0 : Int32) (cast UInt64 (3 : Int32)) -- :184
    unnamed.Code.Final outside code (cast UInt64 (200 : Int32)) -- :185
    let t5 : Int32 ← unnamed.Code.Begin outside code (Ptr.to 0 0) (cast UInt64 (4 : Int32)) Ptr.null -- :186
    unnamed.Code.Update outside code (0 : Int32) (cast UInt64 (3 : Int32)) -- :187
    unnamed.Code.Final outside code (cast UInt64 (200 : Int32)) -- :188
    unnamed.End outside -- :189
    unnamed.Code.end_Code outside code
    let t6 : Int32 := step
    let t7 : Int32 ← add t6 (1 : Int32)
    let t8 : Int32 := t7
    step := t8
  return step

/-- `(anonymous namespace)::Settings`, openssl/codes.cc:168 -/
def unnamed.Settings (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 2 0) -- :169
  let mut step : Int32 := (0 : Int32) -- :170
  let loop_170 : Int32 ← unnamed.Settings.loop_170 outside step -- :170
  step := loop_170
  let code' : Ptr ← alloc size_of_unnamed_Code -- :193
  unnamed.Code.Code_77 outside code' (Ptr.to 2 0)
  let first : Ptr ← alloc size_of_unnamed_Words -- :194
  unnamed.Words.Words_15 first
  let second : Ptr ← alloc size_of_unnamed_Words -- :195
  unnamed.Words.Words_15 second
  let third : Ptr ← alloc size_of_unnamed_Words -- :196
  unnamed.Words.Words_15 third
  unnamed.Words.Text outside first (Ptr.to 3 0) (Ptr.to 24 0) -- :197
  unnamed.Words.Text outside second (Ptr.to 3 0) (Ptr.to 23 0) -- :198
  unnamed.Words.Text outside third (Ptr.to 3 0) (Ptr.to 25 0) -- :199
  let t9 : Int32 ← unnamed.Code.Begin outside code' (Ptr.to 0 0) (cast UInt64 (9 : Int32)) first -- :200
  let t10 : Int32 ← unnamed.Code.Begin outside code' Ptr.null (cast UInt64 (0 : Int32)) second -- :201
  unnamed.Code.Update outside code' (0 : Int32) (cast UInt64 (30 : Int32)) -- :202
  unnamed.Code.Final outside code' (cast UInt64 (200 : Int32)) -- :203
  unnamed.Code.Final outside code' (cast UInt64 (200 : Int32)) -- :204
  unnamed.Code.Update outside code' (0 : Int32) (cast UInt64 (1 : Int32)) -- :205
  let from_206 : Unit ← unnamed.Settings.from_206 outside code' first third -- :206
  return from_206

/-- `(anonymous namespace)::WithCiphers::::operator void (*)(evp_cipher_st *, void *)`, openssl/codes.cc:147 -/
def unnamed.WithCiphers.operator_void_CallStarCallevp_cipher_st_Star__void_Star (this : Ptr) : M Ptr := do
  return (Ptr.code 0) -- :147

/-- `(anonymous namespace)::WithCiphers`, openssl/codes.cc:144 -/
def unnamed.WithCiphers (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_unnamed_WithCiphers -- :145
  let t2 : Ptr ← unnamed.WithCiphers.operator_void_CallStarCallevp_cipher_st_Star__void_Star t1
  outside.openssl.EVP_CIPHER_do_all_provided Ptr.null t2 Ptr.null

/-- `(anonymous namespace)::WithDigests`, openssl/codes.cc:120 :135 -/
def unnamed.WithDigests.loop_135 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :135
    if !(begin1 != end1) then
      break
    let t7 : Ptr ← load Ptr begin1
    let mut name : Ptr := t7
    let code : Ptr ← alloc size_of_unnamed_Code -- :136
    unnamed.Code.Code_77 outside code (Ptr.to 2 0)
    let words : Ptr ← alloc size_of_unnamed_Words -- :137
    unnamed.Words.Words_15 words
    unnamed.Words.Text outside words (Ptr.to 3 0) name -- :138
    unnamed.S outside name -- :139
    unnamed.Message outside code (Ptr.to 0 0) (cast UInt64 (5 : Int32)) words (cast UInt64 (40 : Int32)) -- :140
    unnamed.Code.end_Code outside code
    let t8 : Ptr := begin1
    let t9 : Ptr ← forward t8 1 8
    let t10 : Ptr := t9
    begin1 := t10
  return begin1

/-- `(anonymous namespace)::WithDigests::::operator void (*)(evp_md_st *, void *)`, openssl/codes.cc:123 -/
def unnamed.WithDigests.operator_void_CallStarCallevp_md_st_Star__void_Star (this : Ptr) : M Ptr := do
  return (Ptr.code 1) -- :123

/-- `(anonymous namespace)::WithDigests`, openssl/codes.cc:120 -/
def unnamed.WithDigests (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_unnamed_WithDigests -- :121
  let t2 : Ptr ← unnamed.WithDigests.operator_void_CallStarCallevp_md_st_Star__void_Star t1
  outside.openssl.EVP_MD_do_all_provided Ptr.null t2 Ptr.null
  unnamed.S outside (Ptr.to 43 0) -- :134
  let t3 : Ptr ← alloc size_of_std_initializer_list -- :135
  let t4 : Ptr ← alloc 48
  store t4 (Ptr.to 4 0)
  store (t4 +ₚ 8) (Ptr.to 44 0)
  store (t4 +ₚ 16) (Ptr.to 45 0)
  store (t4 +ₚ 24) (Ptr.to 46 0)
  store (t4 +ₚ 32) (Ptr.to 27 0)
  store (t4 +ₚ 40) (Ptr.to 47 0)
  store t3 t4
  store (t3 +ₚ 8) (6 : UInt64)
  let range1 : Ptr := t3
  let t5 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t5
  let t6 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t6
  let loop_135 : Ptr ← unnamed.WithDigests.loop_135 outside begin1 end1 -- :135
  begin1 := loop_135

/-- `calls`, openssl/codes.cc:486 -/
def calls_2 (outside : Outside) : M Unit := do
  let mut i : Int32 := (0 : Int32) -- :487
  let loop_487 : Int32 ← calls_2.loop_487 i -- :487
  i := loop_487
  unnamed.Lists outside -- :488
  unnamed.WithDigests outside -- :489
  unnamed.WithCiphers outside -- :490
  unnamed.Settings outside -- :491
  unnamed.AnyOrder outside (Ptr.to 2 0) (Ptr.to 3 0) (Ptr.to 4 0) (12 : Int32) -- :492
  unnamed.AnyOrder outside (Ptr.to 5 0) (Ptr.to 6 0) (Ptr.to 7 0) (2 : Int32) -- :493
  unnamed.AnyOrder outside (Ptr.to 5 0) (Ptr.to 6 0) (Ptr.to 8 0) (12 : Int32) -- :494
  unnamed.AnyOrder outside (Ptr.to 9 0) (Ptr.to 6 0) (Ptr.to 10 0) (12 : Int32) -- :495
  unnamed.AnyOrder outside (Ptr.to 11 0) Ptr.null Ptr.null (8 : Int32) -- :496
  unnamed.AnyOrder outside (Ptr.to 12 0) Ptr.null Ptr.null (8 : Int32) -- :497
  unnamed.AnyOrder outside (Ptr.to 13 0) Ptr.null Ptr.null (8 : Int32) -- :498
  unnamed.AnyOrder outside (Ptr.to 14 0) Ptr.null Ptr.null (8 : Int32) -- :499

/-- `(anonymous namespace)::WithCiphers::::operator()`, openssl/codes.cc:147 :154 -/
def unnamed.WithCiphers.operatorCall.loop_154 (outside : Outside) (name : Ptr) (n : UInt64) (mode : Int32) (code : Ptr) (begin3₀ : Ptr) (end3 : Ptr) : M Ptr := do
  let mut begin3 : Ptr := begin3₀
  for _ in Rounds.mk do -- :154
    if !(begin3 != end3) then
      break
    let t14 : Int32 ← load Int32 begin3
    let mut length : UInt64 := (cast UInt64 t14)
    if (((decide (length > (cast UInt64 (5 : Int32)))) && (mode != (2 : Int32))) && (mode != (6 : Int32))) then -- :155
      let t15 : Ptr := begin3
      let t16 : Ptr ← forward t15 1 4
      let t17 : Ptr := t16
      begin3 := t17
      continue
    let own'2 : Ptr ← alloc size_of_unnamed_Code -- :156
    unnamed.Code.Code_77 outside own'2 code
    let words : Ptr ← alloc size_of_unnamed_Words -- :157
    unnamed.Words.Words_15 words
    unnamed.Words.Text outside words (Ptr.to 6 0) name -- :158
    let t18 : Int32 ← Library.strcmp code (Ptr.to 9 0) -- :159
    if (t18 == (0 : Int32)) then
      let t19 : Ptr ← forward (Ptr.to 0 0) (toInt (9 : Int32)) 1
      unnamed.Words.Octets outside words (Ptr.to 16 0) t19 (cast UInt64 (12 : Int32))
    unnamed.Message outside own'2 (Ptr.to 0 0) n words length -- :160
    unnamed.Code.end_Code outside own'2
    let t20 : Ptr := begin3
    let t21 : Ptr ← forward t20 1 4
    let t22 : Ptr := t21
    begin3 := t22
  return begin3

/-- `(anonymous namespace)::WithCiphers::::operator()`, openssl/codes.cc:147 :153 -/
def unnamed.WithCiphers.operatorCall.loop_153 (outside : Outside) (name : Ptr) (n : UInt64) (mode : Int32) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :153
    if !(begin2 != end2) then
      break
    let t9 : Ptr ← load Ptr begin2
    let mut code : Ptr := t9
    let t10 : Ptr ← alloc size_of_std_initializer_list_int -- :154
    let t11 : Ptr ← alloc 24
    store t11 (0 : Int32)
    store (t11 +ₚ 4) (5 : Int32)
    store (t11 +ₚ 8) (16 : Int32)
    store (t11 +ₚ 12) (24 : Int32)
    store (t11 +ₚ 16) (32 : Int32)
    store (t11 +ₚ 20) (100 : Int32)
    store t10 t11
    store (t10 +ₚ 8) (6 : UInt64)
    let range3 : Ptr := t10
    let t12 : Ptr ← std.initializer_list.begin range3
    let mut begin3 : Ptr := t12
    let t13 : Ptr ← std.initializer_list_int.end_ range3
    let mut end3 : Ptr := t13
    let loop_154 : Ptr ← unnamed.WithCiphers.operatorCall.loop_154 outside name n mode code begin3 end3 -- :154
    begin3 := loop_154
    let t23 : Ptr := begin2
    let t24 : Ptr ← forward t23 1 8
    let t25 : Ptr := t24
    begin2 := t25
  return begin2

/-- `(anonymous namespace)::WithCiphers::::operator()`, openssl/codes.cc:147 -/
def unnamed.WithCiphers.operatorCall (outside : Outside) (this : Ptr) (own : Ptr) (unnamed' : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let mut unnamed'2 : Ptr := unnamed'
  let t1 : Ptr ← outside.openssl.EVP_CIPHER_get0_name own' -- :148
  let mut name : Ptr := t1
  let t2 : UInt64 ← outside.openssl.EVP_CIPHER_get_flags own' -- :149
  if ((t2 &&& (cast UInt64 (4194304 : Int32))) != (cast UInt64 (0 : Int32))) then
    return ()
  unnamed.S outside name -- :150
  let t3 : Int32 ← outside.openssl.EVP_CIPHER_get_key_length own' -- :151
  let mut n : UInt64 := (cast UInt64 t3)
  let t4 : Int32 ← outside.openssl.EVP_CIPHER_get_mode own' -- :152
  let mut mode : Int32 := t4
  let t5 : Ptr ← alloc size_of_std_initializer_list -- :153
  let t6 : Ptr ← alloc 16
  store t6 (Ptr.to 5 0)
  store (t6 +ₚ 8) (Ptr.to 9 0)
  store t5 t6
  store (t5 +ₚ 8) (2 : UInt64)
  let range2 : Ptr := t5
  let t7 : Ptr ← std.initializer_list.begin range2
  let mut begin2 : Ptr := t7
  let t8 : Ptr ← std.initializer_list.end_ range2
  let mut end2 : Ptr := t8
  let loop_153 : Ptr ← unnamed.WithCiphers.operatorCall.loop_153 outside name n mode begin2 end2 -- :153
  begin2 := loop_153

/-- `(anonymous namespace)::WithCiphers::::__invoke`, openssl/codes.cc:147 -/
def unnamed.WithCiphers.invoke (outside : Outside) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  let t1 : Ptr ← alloc size_of_unnamed_WithCiphers
  unnamed.WithCiphers.operatorCall outside t1 a0 a1

/-- `(anonymous namespace)::WithDigests::::operator()`, openssl/codes.cc:123 :126 -/
def unnamed.WithDigests.operatorCall.loop_126 (outside : Outside) (name : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :126
    if !(begin2 != end2) then
      break
    let t6 : Int32 ← load Int32 begin2
    let mut n : UInt64 := (cast UInt64 t6)
    let code : Ptr ← alloc size_of_unnamed_Code -- :127
    unnamed.Code.Code_77 outside code (Ptr.to 2 0)
    let words : Ptr ← alloc size_of_unnamed_Words -- :128
    unnamed.Words.Words_15 words
    unnamed.Words.Text outside words (Ptr.to 3 0) name -- :129
    unnamed.Message outside code (Ptr.to 0 0) n words ((cast UInt64 (90 : Int32)) + n) -- :130
    unnamed.Code.end_Code outside code
    let t7 : Ptr := begin2
    let t8 : Ptr ← forward t7 1 4
    let t9 : Ptr := t8
    begin2 := t9
  return begin2

/-- `(anonymous namespace)::WithDigests::::operator()`, openssl/codes.cc:123 -/
def unnamed.WithDigests.operatorCall (outside : Outside) (this : Ptr) (own : Ptr) (unnamed' : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let mut unnamed'2 : Ptr := unnamed'
  let t1 : Ptr ← outside.openssl.EVP_MD_get0_name own' -- :124
  let mut name : Ptr := t1
  unnamed.S outside name -- :125
  let t2 : Ptr ← alloc size_of_std_initializer_list_int -- :126
  let t3 : Ptr ← alloc 24
  store t3 (0 : Int32)
  store (t3 +ₚ 4) (3 : Int32)
  store (t3 +ₚ 8) (64 : Int32)
  store (t3 +ₚ 12) (65 : Int32)
  store (t3 +ₚ 16) (136 : Int32)
  store (t3 +ₚ 20) (200 : Int32)
  store t2 t3
  store (t2 +ₚ 8) (6 : UInt64)
  let range2 : Ptr := t2
  let t4 : Ptr ← std.initializer_list.begin range2
  let mut begin2 : Ptr := t4
  let t5 : Ptr ← std.initializer_list_int.end_ range2
  let mut end2 : Ptr := t5
  let loop_126 : Ptr ← unnamed.WithDigests.operatorCall.loop_126 outside name begin2 end2 -- :126
  begin2 := loop_126

/-- `(anonymous namespace)::WithDigests::::__invoke`, openssl/codes.cc:123 -/
def unnamed.WithDigests.invoke (outside : Outside) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  let t1 : Ptr ← alloc size_of_unnamed_WithDigests
  unnamed.WithDigests.operatorCall outside t1 a0 a1

/-- `(anonymous namespace)::Lists::::operator()`, openssl/codes.cc:44 :50 -/
def unnamed.Lists.operatorCall.loop_50 (outside : Outside) (p₀ : Ptr) : M Ptr := do
  let mut p : Ptr := p₀
  for _ in Rounds.mk do -- :50
    let t7 : Ptr ← load Ptr (p +ₚ at_ossl_param_st_key)
    if !(t7 != Ptr.null) then
      break
    let t8 : Ptr ← load Ptr (p +ₚ at_ossl_param_st_key) -- :51
    unnamed.S outside t8
    let t9 : UInt32 ← load UInt32 (p +ₚ at_ossl_param_st_data_type) -- :52
    unnamed.N outside (cast Int64 t9)
    let t10 : UInt64 ← load UInt64 (p +ₚ at_ossl_param_st_data_size) -- :53
    unnamed.N outside (cast Int64 t10)
    let t11 : Ptr := p
    let t12 : Ptr ← forward t11 1 40
    let t13 : Ptr := t12
    p := t13
  return p

/-- `(anonymous namespace)::Lists::::operator()`, openssl/codes.cc:44 -/
def unnamed.Lists.operatorCall (outside : Outside) (this : Ptr) (own : Ptr) (unnamed' : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let mut unnamed'2 : Ptr := unnamed'
  let t1 : Ptr ← outside.openssl.EVP_MAC_get0_name own' -- :45
  unnamed.S outside t1
  let t2 : Ptr ← outside.openssl.EVP_MAC_get0_provider own' -- :46
  unnamed.N outside (cast Int64 (t2 == Ptr.null))
  let t3 : Int32 ← outside.openssl.EVP_MAC_names_do_all own' (Ptr.code 3) Ptr.null -- :47
  unnamed.N outside (cast Int64 t3)
  let t4 : Ptr ← outside.openssl.EVP_MAC_CTX_new own' -- :48
  let mut context : Ptr := t4
  let t5 : UInt64 ← outside.openssl.EVP_MAC_CTX_get_mac_size context -- :49
  unnamed.N outside (cast Int64 t5)
  let t6 : Ptr ← outside.openssl.EVP_MAC_CTX_settable_params context -- :50
  let mut p : Ptr := t6
  let loop_50 : Ptr ← unnamed.Lists.operatorCall.loop_50 outside p -- :50
  p := loop_50
  let t14 : Ptr ← outside.openssl.EVP_MAC_CTX_settable_params context -- :55
  let t15 : Ptr ← outside.openssl.EVP_MAC_CTX_settable_params context
  unnamed.N outside (cast Int64 (t14 == t15))
  outside.openssl.EVP_MAC_CTX_free context -- :56
  unnamed.End outside -- :57

/-- `(anonymous namespace)::Lists::::__invoke`, openssl/codes.cc:44 -/
def unnamed.Lists.invoke (outside : Outside) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  let t1 : Ptr ← alloc size_of_unnamed_Lists
  unnamed.Lists.operatorCall outside t1 a0 a1

/-- `(anonymous namespace)::AddName`, openssl/codes.cc:39 -/
def unnamed.AddName (outside : Outside) (name : Ptr) (unnamed' : Ptr) : M Unit := do
  let mut name' : Ptr := name
  let mut unnamed'2 : Ptr := unnamed'
  let t1 : Ptr ← alloc 8 -- :39
  store t1 name'
  let t2 : Int32 ← outside.c.printf (Ptr.to 62 0) t1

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
def called.byPointer_Ptr_UInt64_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : UInt64) (a2 : Ptr) : M Int32 := do
  if f == Ptr.code 4 then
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
def called.byPointer_Ptr_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  if f == Ptr.code 0 then
    return (← unnamed.WithCiphers.invoke outside a0 a1)
  if f == Ptr.code 1 then
    return (← unnamed.WithDigests.invoke outside a0 a1)
  if f == Ptr.code 2 then
    return (← unnamed.Lists.invoke outside a0 a1)
  if f == Ptr.code 3 then
    return (← unnamed.AddName outside a0 a1)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Unit f a0 a1)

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
    EVP_CIPHER_do_all_provided := openssl.EVP_CIPHER_do_all_provided
    EVP_CIPHER_get0_name := openssl.EVP_CIPHER_get0_name
    EVP_CIPHER_get_flags := openssl.EVP_CIPHER_get_flags
    EVP_CIPHER_get_key_length := openssl.EVP_CIPHER_get_key_length
    EVP_CIPHER_get_mode := openssl.EVP_CIPHER_get_mode
    EVP_MAC_CTX_dup := openssl.EVP_MAC_CTX_dup
    EVP_MAC_CTX_free := openssl.EVP_MAC_CTX_free
    EVP_MAC_CTX_get_mac_size := openssl.EVP_MAC_CTX_get_mac_size
    EVP_MAC_CTX_new := openssl.EVP_MAC_CTX_new
    EVP_MAC_CTX_set_params := openssl.EVP_MAC_CTX_set_params
    EVP_MAC_CTX_settable_params := openssl.EVP_MAC_CTX_settable_params
    EVP_MAC_do_all_provided := openssl.EVP_MAC_do_all_provided
    EVP_MAC_fetch := openssl.EVP_MAC_fetch
    EVP_MAC_final := openssl.EVP_MAC_final
    EVP_MAC_free := openssl.EVP_MAC_free
    EVP_MAC_get0_name := openssl.EVP_MAC_get0_name
    EVP_MAC_get0_provider := openssl.EVP_MAC_get0_provider
    EVP_MAC_init := openssl.EVP_MAC_init
    EVP_MAC_is_a := openssl.EVP_MAC_is_a
    EVP_MAC_names_do_all := openssl.EVP_MAC_names_do_all
    EVP_MAC_update := openssl.EVP_MAC_update
    EVP_MD_do_all_provided := openssl.EVP_MD_do_all_provided
    EVP_MD_get0_name := openssl.EVP_MD_get0_name
    OSSL_PARAM_construct_end := openssl.OSSL_PARAM_construct_end
    OSSL_PARAM_construct_int := openssl.OSSL_PARAM_construct_int
    OSSL_PARAM_construct_octet_string := openssl.OSSL_PARAM_construct_octet_string
    OSSL_PARAM_construct_size_t := openssl.OSSL_PARAM_construct_size_t
    OSSL_PARAM_construct_utf8_string := openssl.OSSL_PARAM_construct_utf8_string }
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
  " BLAKE2BMAC 0|BLAKE2BMAC|1.3.6.1.4.1.1722.12.2.1 1 64 size 2 8 key 5 0 custom 5 0 salt 5 0 1",
  " BLAKE2SMAC 0|BLAKE2SMAC|1.3.6.1.4.1.1722.12.2.2 1 32 size 2 8 key 5 0 custom 5 0 salt 5 0 1",
  " CMAC 0|CMAC 1 0 cipher 4 0 properties 4 0 key 5 0 1",
  " GMAC 0|GMAC|1.0.9797.3.4 1 16 cipher 4 0 properties 4 0 key 5 0 iv 5 0 1",
  " HMAC 0|HMAC 1 0 digest 4 0 properties 4 0 key 5 0 digest-noinit 1 4 digest-oneshot 1 4 tls-data-size 2 8 1 (0300009F)",
  " KMAC-128 0|KMAC-128|KMAC128|2.16.840.1.101.3.4.2.19 1 32 xof 1 4 size 2 8 key 5 0 custom 5 0 1",
  " KMAC-256 0|KMAC-256|KMAC256|2.16.840.1.101.3.4.2.20 1 64 xof 1 4 size 2 8 key 5 0 custom 5 0 1",
  " SIPHASH 0|SIPHASH 1 0 size 2 8 key 5 0 c-rounds 2 4 d-rounds 2 4 1",
  " POLY1305 0|POLY1305 1 16 key 5 0 1",
  " hmac HMAC 1 0 0 0 0",
  " HMAC HMAC 1 0 0 0 0",
  " cmac CMAC 0 1 0 0 0",
  " gmac GMAC 0 0 0 0 0",
  " 1.0.9797.3.4 GMAC 0 0 0 0 0",
  " blake2bmac BLAKE2BMAC 0 0 0 0 0",
  " KMAC128 KMAC-128 0 0 1 0 0",
  " kmac-256 KMAC-256 0 0 0 0 0",
  " 2.16.840.1.101.3.4.2.19 KMAC-128 0 0 1 0 0",
  " siphash SIPHASH 0 0 0 0 0",
  " Poly1305 POLY1305 0 0 0 0 0",
  " sha256 null 0 0 0 0 0 (0308010C Global default library context, Algorithm (sha256 : 103), Properties (<null>))",
  " nope null 0 0 0 0 0 (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>))",
  "  null 0 0 0 0 0 (0308010C Global default library context, Algorithm ( : 0), Properties (<null>))",
  " 1 1 (0308010C Global default library context, Algorithm (HMAC : 187), Properties (provider=other))",
  " SHA3-512 1 1 64 1 64 100c0c7863081495d1eabadf37b3b8e11826bb1a768fecf02e90c20bc72c173252f73e581dee74fad4b7c8a4681328ab417d06c5e5b4b4a46b5389fd888d7213 1 1 0 1 64 1 64 100c0c7863081495d1eabadf37b3b8e11826bb1a768fecf02e90c20bc72c173252f73e581dee74fad4b7c8a4681328ab417d06c5e5b4b4a46b5389fd888d7213",
  " 1 1 64 1 64 5912e7b90ac85552ca3735e7a45abba793446edf91b9370695ebfb9f8f0bd251ef066a978c20d259bd5041e4be2101fb2042c015ac0b358e04c936dd56e1643e 1 1 0 1 64 1 64 5912e7b90ac85552ca3735e7a45abba793446edf91b9370695ebfb9f8f0bd251ef066a978c20d259bd5041e4be2101fb2042c015ac0b358e04c936dd56e1643e",
  " 1 1 64 1 64 a34e8363768082c6525a70a08ec2a6aaea53f224593117eecb91955c7a3478ba68c4b6fb1a3d34ffdc4294eeb7d09cfe730ef2bd94be68256fdbcc463bf40a9f 1 1 0 1 64 1 64 a34e8363768082c6525a70a08ec2a6aaea53f224593117eecb91955c7a3478ba68c4b6fb1a3d34ffdc4294eeb7d09cfe730ef2bd94be68256fdbcc463bf40a9f",
  " 1 1 64 1 64 dd52a8f293e421b4f9f12c6a4202d5d9bf39f4c06dbe820dfe6346f8582d1ac93889db2fb102ccb461794d184d484f7a285ab3065d14e4486061226fd50b9c26 1 1 0 1 64 1 64 dd52a8f293e421b4f9f12c6a4202d5d9bf39f4c06dbe820dfe6346f8582d1ac93889db2fb102ccb461794d184d484f7a285ab3065d14e4486061226fd50b9c26",
  " 1 1 64 1 64 8f89d2a525ecef2ea8eed2ed6185a1c6872d199059ed878401477d4dddcafff72570a52e6e79386ff036e0c1e11988980ab3463c6f783b1e6825d93f429c87ad 1 1 0 1 64 1 64 8f89d2a525ecef2ea8eed2ed6185a1c6872d199059ed878401477d4dddcafff72570a52e6e79386ff036e0c1e11988980ab3463c6f783b1e6825d93f429c87ad",
  " 1 1 64 1 64 0781b105f27887b10628fadc3151c801ce8dea7cb84a12a014a88de3be495dd91a6e715531fffcfdb3c969abc35ab995e21b8b73fea00fff6af7fc26e345bf07 1 1 0 1 64 1 64 0781b105f27887b10628fadc3151c801ce8dea7cb84a12a014a88de3be495dd91a6e715531fffcfdb3c969abc35ab995e21b8b73fea00fff6af7fc26e345bf07",
  " SHA2-512/256 1 1 32 1 32 e7f2d732c64dd4283175af44ad1726325fe4fd0d8243ee3ddaf1ab707069360c 1 1 0 1 32 1 32 e7f2d732c64dd4283175af44ad1726325fe4fd0d8243ee3ddaf1ab707069360c",
  " 1 1 32 1 32 1db54af7c4dce8bc21bf009318f098b3347c0812d84810e11e8c471a22ecfd36 1 1 0 1 32 1 32 1db54af7c4dce8bc21bf009318f098b3347c0812d84810e11e8c471a22ecfd36",
  " 1 1 32 1 32 78bcac56f1a8b73643f607273b3e72a078ff6e49ede5f11b7e60ebb5d054cf3f 1 1 0 1 32 1 32 78bcac56f1a8b73643f607273b3e72a078ff6e49ede5f11b7e60ebb5d054cf3f",
  " 1 1 32 1 32 73accb5dca9c3fa59e6cc6853ada1a97ec68d116eaad1ac09a5942c22043b5d9 1 1 0 1 32 1 32 73accb5dca9c3fa59e6cc6853ada1a97ec68d116eaad1ac09a5942c22043b5d9",
  " 1 1 32 1 32 ea76408e8ee0632683f1f2567c6449a973b542523f0b8c5daeb64c93f535b0fe 1 1 0 1 32 1 32 ea76408e8ee0632683f1f2567c6449a973b542523f0b8c5daeb64c93f535b0fe",
  " 1 1 32 1 32 fa320bc20c421b48e1d7460de250349ab5148014f25b7a85eb5cda19ba598201 1 1 0 1 32 1 32 fa320bc20c421b48e1d7460de250349ab5148014f25b7a85eb5cda19ba598201",
  " SHA2-224 1 1 28 1 28 96497fe842a5278954c3fde6634e7dcfd8419e80ea43b2496413a2c7 1 1 0 1 28 1 28 96497fe842a5278954c3fde6634e7dcfd8419e80ea43b2496413a2c7",
  " 1 1 28 1 28 43deae1204ade7ecce2dda667176ef8b575983dcf36ef1a9ad8fb5bf 1 1 0 1 28 1 28 43deae1204ade7ecce2dda667176ef8b575983dcf36ef1a9ad8fb5bf",
  " 1 1 28 1 28 bfa77b91f9fdb4bba2bc3aa4d863eec1817f53e7e45336c1c0bccd5e 1 1 0 1 28 1 28 bfa77b91f9fdb4bba2bc3aa4d863eec1817f53e7e45336c1c0bccd5e",
  " 1 1 28 1 28 a9e6aa50a3a089d3d444206d7acf1277d84f4c0ad005c1a1aa96eb13 1 1 0 1 28 1 28 a9e6aa50a3a089d3d444206d7acf1277d84f4c0ad005c1a1aa96eb13",
  " 1 1 28 1 28 4e6a15182934904789f627902a831af40bd1b934e186d3b5f7d6414b 1 1 0 1 28 1 28 4e6a15182934904789f627902a831af40bd1b934e186d3b5f7d6414b",
  " 1 1 28 1 28 7ecd1f5f8a943cd15cd914a031c4e5357b295a8c2f2e4fad93b492a7 1 1 0 1 28 1 28 7ecd1f5f8a943cd15cd914a031c4e5357b295a8c2f2e4fad93b492a7",
  " SHA1 1 1 20 1 20 a98255a91d2697d9942eb9c9dc0e7f289560c477 1 1 0 1 20 1 20 a98255a91d2697d9942eb9c9dc0e7f289560c477",
  " 1 1 20 1 20 5b19b0035f2c156af72abd74b17d5a1fe7bac50d 1 1 0 1 20 1 20 5b19b0035f2c156af72abd74b17d5a1fe7bac50d",
  " 1 1 20 1 20 75791bd6ad0233f2f57ee752edbea1e974ebc7a8 1 1 0 1 20 1 20 75791bd6ad0233f2f57ee752edbea1e974ebc7a8",
  " 1 1 20 1 20 a53e3dc41b4037e669da6f93ee3cc115e30a11f0 1 1 0 1 20 1 20 a53e3dc41b4037e669da6f93ee3cc115e30a11f0",
  " 1 1 20 1 20 9737d313e7d754e635dec7ca1adabb6dc5b6eeca 1 1 0 1 20 1 20 9737d313e7d754e635dec7ca1adabb6dc5b6eeca",
  " 1 1 20 1 20 878cb4fd4373fae768c7fa5274faefad39173e5c 1 1 0 1 20 1 20 878cb4fd4373fae768c7fa5274faefad39173e5c",
  " SHA3-224 1 1 28 1 28 e084e234aab3fe900ac7b21ce97473afa9f3dcf47d9dd5ad154c31a9 1 1 0 1 28 1 28 e084e234aab3fe900ac7b21ce97473afa9f3dcf47d9dd5ad154c31a9",
  " 1 1 28 1 28 afc5782166fee129216f38d19aa800110c73e6a54109a8fc3bbdd042 1 1 0 1 28 1 28 afc5782166fee129216f38d19aa800110c73e6a54109a8fc3bbdd042",
  " 1 1 28 1 28 d4beca7bd7cb71443ebac7ce031739331569434214ad4181e595c358 1 1 0 1 28 1 28 d4beca7bd7cb71443ebac7ce031739331569434214ad4181e595c358",
  " 1 1 28 1 28 99776342c51df29be42ac92e342d49dc94133d7c4d21a0f56e984e85 1 1 0 1 28 1 28 99776342c51df29be42ac92e342d49dc94133d7c4d21a0f56e984e85",
  " 1 1 28 1 28 3216065f7f01a35424ebd0d9d87a683386be18162d69fd032a9c05b7 1 1 0 1 28 1 28 3216065f7f01a35424ebd0d9d87a683386be18162d69fd032a9c05b7",
  " 1 1 28 1 28 01f3445f317bdfe7c8640bf0df31dbe0334a13147dc8d767be04bfd9 1 1 0 1 28 1 28 01f3445f317bdfe7c8640bf0df31dbe0334a13147dc8d767be04bfd9",
  " SHA3-384 1 1 48 1 48 49f366d2e4a7c36693b485b5c4fcc99f3226099033335821870051926532386936255d893cb3fdfb656a3dfaa8c32ea7 1 1 0 1 48 1 48 49f366d2e4a7c36693b485b5c4fcc99f3226099033335821870051926532386936255d893cb3fdfb656a3dfaa8c32ea7",
  " 1 1 48 1 48 3815e2039a10bbe8a617cfcbb4b8b2acfaeffc19c56f8780a17c94599179e95f2209da4189a5b7a9143f591a17be7e66 1 1 0 1 48 1 48 3815e2039a10bbe8a617cfcbb4b8b2acfaeffc19c56f8780a17c94599179e95f2209da4189a5b7a9143f591a17be7e66",
  " 1 1 48 1 48 6ccba2071f03b80e116a25f8374acf94832fc8cb7bd95b257a62d9603c2c2093bd96590841dbab75a670f2def06bd0b9 1 1 0 1 48 1 48 6ccba2071f03b80e116a25f8374acf94832fc8cb7bd95b257a62d9603c2c2093bd96590841dbab75a670f2def06bd0b9",
  " 1 1 48 1 48 84ebc1c8d8ac099c9978343261f056bbaf55afca8ccf544dd00d035c35eaa87eeff6d5705eaeb30003e1a024fe3045a2 1 1 0 1 48 1 48 84ebc1c8d8ac099c9978343261f056bbaf55afca8ccf544dd00d035c35eaa87eeff6d5705eaeb30003e1a024fe3045a2",
  " 1 1 48 1 48 2118089f5fccb119c463afbe226ab5cc58bb83e107a60e852f8e02dbaf6fbf5d0ee26dcb9da3c6a19b31c5aa6ae51b26 1 1 0 1 48 1 48 2118089f5fccb119c463afbe226ab5cc58bb83e107a60e852f8e02dbaf6fbf5d0ee26dcb9da3c6a19b31c5aa6ae51b26",
  " 1 1 48 1 48 da0961739805a5bde224a3d7858c0bd58263c123b74a044d36f8383bcc262b6c5c46c30e36e7d32ff02892d2e2904763 1 1 0 1 48 1 48 da0961739805a5bde224a3d7858c0bd58263c123b74a044d36f8383bcc262b6c5c46c30e36e7d32ff02892d2e2904763",
  " RIPEMD-160 1 1 20 1 20 e0efb6a0963aed78817b50171694612751ef4e38 1 1 0 1 20 1 20 e0efb6a0963aed78817b50171694612751ef4e38",
  " 1 1 20 1 20 17f542b3b824c29be5fd95a96463435c9ccb64fa 1 1 0 1 20 1 20 17f542b3b824c29be5fd95a96463435c9ccb64fa",
  " 1 1 20 1 20 f3d86ace314180aeb8a3e8f10cd866c7a98b72e4 1 1 0 1 20 1 20 f3d86ace314180aeb8a3e8f10cd866c7a98b72e4",
  " 1 1 20 1 20 ed0d30a1a8ed288496816684991336e87841d805 1 1 0 1 20 1 20 ed0d30a1a8ed288496816684991336e87841d805",
  " 1 1 20 1 20 07047f552410bd738a22d8721bc0d51a06de5b47 1 1 0 1 20 1 20 07047f552410bd738a22d8721bc0d51a06de5b47",
  " 1 1 20 1 20 6518d357770bde11baacce62c08332944fb52546 1 1 0 1 20 1 20 6518d357770bde11baacce62c08332944fb52546",
  " SHA2-512 1 1 64 1 64 38d0c0f830e7aa40a20d20808d0cc6391d001d62698743548e8ce111509f17942da82cccc579f744d85678a44d7d65c91891a7f56f717e58173c2572f32ba927 1 1 0 1 64 1 64 38d0c0f830e7aa40a20d20808d0cc6391d001d62698743548e8ce111509f17942da82cccc579f744d85678a44d7d65c91891a7f56f717e58173c2572f32ba927",
  " 1 1 64 1 64 fcd255db5fbb2cb7476d07940c555e8c3a41b012656aaaea7e320d66feb5e36ab2f05f3085d1c102ec322addb73dc4f4ce8bb23ac662c97b5c081baf0d4751ee 1 1 0 1 64 1 64 fcd255db5fbb2cb7476d07940c555e8c3a41b012656aaaea7e320d66feb5e36ab2f05f3085d1c102ec322addb73dc4f4ce8bb23ac662c97b5c081baf0d4751ee",
  " 1 1 64 1 64 eafd3570d562e9e6e62ef863ea9dedae95328f1e62b92a38b6935cba3bd1807a520e021a97b186cf1ae249423527d47cf0bc79b4b7d46c505ea332d2bdd82a45 1 1 0 1 64 1 64 eafd3570d562e9e6e62ef863ea9dedae95328f1e62b92a38b6935cba3bd1807a520e021a97b186cf1ae249423527d47cf0bc79b4b7d46c505ea332d2bdd82a45",
  " 1 1 64 1 64 60a1dad31674120da20439f5021e8290040566b8195805cb11a21bcae635f6a793e4ea6a6fecc3809a2ac7321fe0d1444d751a51b756909fef395e787c4cb1f2 1 1 0 1 64 1 64 60a1dad31674120da20439f5021e8290040566b8195805cb11a21bcae635f6a793e4ea6a6fecc3809a2ac7321fe0d1444d751a51b756909fef395e787c4cb1f2",
  " 1 1 64 1 64 efc6c4a97488814a41e5230ec79cc10ff147660cc0551a07b51299734a26bd406209eba4d1c72138236bd9d9bab8692cc051d22aa1e55143070129812e70e733 1 1 0 1 64 1 64 efc6c4a97488814a41e5230ec79cc10ff147660cc0551a07b51299734a26bd406209eba4d1c72138236bd9d9bab8692cc051d22aa1e55143070129812e70e733",
  " 1 1 64 1 64 fad94f679ed464e33307ef18db93380092dcd6865849225911909841c79eaf3a9b3fee7e996a8e722001751ad061a2c75bdec31c1ec5d32be59ff7db2406d010 1 1 0 1 64 1 64 fad94f679ed464e33307ef18db93380092dcd6865849225911909841c79eaf3a9b3fee7e996a8e722001751ad061a2c75bdec31c1ec5d32be59ff7db2406d010",
  " SHA2-512/224 1 1 28 1 28 8a68b65f71f3679d7ee4a80baf83378b52c62d48687ba08ed8ea8086 1 1 0 1 28 1 28 8a68b65f71f3679d7ee4a80baf83378b52c62d48687ba08ed8ea8086",
  " 1 1 28 1 28 1103853055edbb3fd76ee43044db2c54c4704b5a1a3395ef743c38a2 1 1 0 1 28 1 28 1103853055edbb3fd76ee43044db2c54c4704b5a1a3395ef743c38a2",
  " 1 1 28 1 28 ee58bfd500df995b9fb7d622e4ea0c910e857a4f4b8445cd47a859a9 1 1 0 1 28 1 28 ee58bfd500df995b9fb7d622e4ea0c910e857a4f4b8445cd47a859a9",
  " 1 1 28 1 28 6890aca61d6d6347a2c2c9b907645e02ef0b512064c4e059cf2754fe 1 1 0 1 28 1 28 6890aca61d6d6347a2c2c9b907645e02ef0b512064c4e059cf2754fe",
  " 1 1 28 1 28 82e420e1e3bd2910d8920b3d5e371682c43dd1ec9bf38964f3b016f3 1 1 0 1 28 1 28 82e420e1e3bd2910d8920b3d5e371682c43dd1ec9bf38964f3b016f3",
  " 1 1 28 1 28 544db17e72a94a80413e7ac7be39a657b2d316fbf94214cc4dfd24b2 1 1 0 1 28 1 28 544db17e72a94a80413e7ac7be39a657b2d316fbf94214cc4dfd24b2",
  " SHAKE-256 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " SHA2-384 1 1 48 1 48 bc66008ccc2247c1a94314d4efdf95072eec2603639d40c3aa6aadae22a28cdcc048e3f9d14646387d9eb3832b98067b 1 1 0 1 48 1 48 bc66008ccc2247c1a94314d4efdf95072eec2603639d40c3aa6aadae22a28cdcc048e3f9d14646387d9eb3832b98067b",
  " 1 1 48 1 48 c3b419e108a070228562e0e86832539e6d5436002d89fa6057bab80a4ee17869a476176f004b0f841873671d6bab8389 1 1 0 1 48 1 48 c3b419e108a070228562e0e86832539e6d5436002d89fa6057bab80a4ee17869a476176f004b0f841873671d6bab8389",
  " 1 1 48 1 48 f475c75ecf8baf1bdbfc339a5eac1b7aba562a5a2ce029f8df58650a021b701bf30249422429bae9d4187cbfc1143096 1 1 0 1 48 1 48 f475c75ecf8baf1bdbfc339a5eac1b7aba562a5a2ce029f8df58650a021b701bf30249422429bae9d4187cbfc1143096",
  " 1 1 48 1 48 0520f6d29ad451d68ea45c6237f4d22a6d059828ce505fe946e42af9d81ff14f2b8fa2864b6cb27c6983e6863f9c7db2 1 1 0 1 48 1 48 0520f6d29ad451d68ea45c6237f4d22a6d059828ce505fe946e42af9d81ff14f2b8fa2864b6cb27c6983e6863f9c7db2",
  " 1 1 48 1 48 98238c6653af12d235461ed900b4c731dd5961371fdcab71e32763baaeb5129a6fd313da9417acd4e27b04d7db525f4f 1 1 0 1 48 1 48 98238c6653af12d235461ed900b4c731dd5961371fdcab71e32763baaeb5129a6fd313da9417acd4e27b04d7db525f4f",
  " 1 1 48 1 48 bb76eb44cafdf2a3bf582e88d3d9dd7c7a0b73745eb8992de1016f370b7315f1981bd867573cd1c1b5146e4a35feed6a 1 1 0 1 48 1 48 bb76eb44cafdf2a3bf582e88d3d9dd7c7a0b73745eb8992de1016f370b7315f1981bd867573cd1c1b5146e4a35feed6a",
  " SM3 1 1 32 1 32 53e3015c398cf9e52a76e4ebb265e5b4eadcf687352806cb2db93304c04ba9b2 1 1 0 1 32 1 32 53e3015c398cf9e52a76e4ebb265e5b4eadcf687352806cb2db93304c04ba9b2",
  " 1 1 32 1 32 ad8937e33e854b727235d093f3a670a6090c8ae0055fe36b10f76c815852d7f9 1 1 0 1 32 1 32 ad8937e33e854b727235d093f3a670a6090c8ae0055fe36b10f76c815852d7f9",
  " 1 1 32 1 32 6399716c587381f53d9225d961e147bf412c4a883e04e397397a5c1555e3114d 1 1 0 1 32 1 32 6399716c587381f53d9225d961e147bf412c4a883e04e397397a5c1555e3114d",
  " 1 1 32 1 32 f5914c971cffa9e31ac653c4d02491b55d90ff9ea1e78f529004acae8b44d730 1 1 0 1 32 1 32 f5914c971cffa9e31ac653c4d02491b55d90ff9ea1e78f529004acae8b44d730",
  " 1 1 32 1 32 58220678482d27371cea31a5b534ab4b43887f40228c9099b49ab21202056407 1 1 0 1 32 1 32 58220678482d27371cea31a5b534ab4b43887f40228c9099b49ab21202056407",
  " 1 1 32 1 32 461f3cb0359c4971a7a0e120b08a8e273a5a15b983d921b7b167f6f3cccb792a 1 1 0 1 32 1 32 461f3cb0359c4971a7a0e120b08a8e273a5a15b983d921b7b167f6f3cccb792a",
  " SHA3-256 1 1 32 1 32 882ee4c400403c2ba4d8ad7c099d8923745d02179b767ee1e76093c53631e78c 1 1 0 1 32 1 32 882ee4c400403c2ba4d8ad7c099d8923745d02179b767ee1e76093c53631e78c",
  " 1 1 32 1 32 c81f4aba1ab06bfcca16f0a2ca22a1ffb10cecc445697c2e5a3a4b72ea70e677 1 1 0 1 32 1 32 c81f4aba1ab06bfcca16f0a2ca22a1ffb10cecc445697c2e5a3a4b72ea70e677",
  " 1 1 32 1 32 dc655b2e212ba9fa690737e4cf10e6e32cd3508f6af46bb7383a29a58b0c1faa 1 1 0 1 32 1 32 dc655b2e212ba9fa690737e4cf10e6e32cd3508f6af46bb7383a29a58b0c1faa",
  " 1 1 32 1 32 bc309022c6250064377badbb894029f8f8f698181230471badd18a5109ee3b07 1 1 0 1 32 1 32 bc309022c6250064377badbb894029f8f8f698181230471badd18a5109ee3b07",
  " 1 1 32 1 32 993baef2ff49e5d0068db61dfd241257b4b7117f4cb04a36f62637fffe5b0baf 1 1 0 1 32 1 32 993baef2ff49e5d0068db61dfd241257b4b7117f4cb04a36f62637fffe5b0baf",
  " 1 1 32 1 32 2c9261000a92bb73d26a3e4c39a8cc61029b97aae2fb7ca3abd93d8623a4c96b 1 1 0 1 32 1 32 2c9261000a92bb73d26a3e4c39a8cc61029b97aae2fb7ca3abd93d8623a4c96b",
  " MD5 1 1 16 1 16 f2375bbfc27ede089d9b53266269a02b 1 1 0 1 16 1 16 f2375bbfc27ede089d9b53266269a02b",
  " 1 1 16 1 16 72e3e93805f9da291fb14fff5e544832 1 1 0 1 16 1 16 72e3e93805f9da291fb14fff5e544832",
  " 1 1 16 1 16 d0e2f3069d10a9c9059e4cdd0a830756 1 1 0 1 16 1 16 d0e2f3069d10a9c9059e4cdd0a830756",
  " 1 1 16 1 16 27feb0feb1cc5ee454ac4d7bf3c8f994 1 1 0 1 16 1 16 27feb0feb1cc5ee454ac4d7bf3c8f994",
  " 1 1 16 1 16 37ce282df6f277de505d3cb4414bcb56 1 1 0 1 16 1 16 37ce282df6f277de505d3cb4414bcb56",
  " 1 1 16 1 16 3c6007c0c29fececcf4cdf9b79c0fa91 1 1 0 1 16 1 16 3c6007c0c29fececcf4cdf9b79c0fa91",
  " BLAKE2S-256 1 1 32 1 32 e966bde6d0824b4f930f7f5b6da006a0ebf077741376d73385dfd150efc1dc1c 1 1 0 1 32 1 32 e966bde6d0824b4f930f7f5b6da006a0ebf077741376d73385dfd150efc1dc1c",
  " 1 1 32 1 32 baa3662822d86c07c32f9976dfa696d02a163f764ed9eaf49ac0d59fbd38474c 1 1 0 1 32 1 32 baa3662822d86c07c32f9976dfa696d02a163f764ed9eaf49ac0d59fbd38474c",
  " 1 1 32 1 32 2275d567ebb24cf30ad36c0c918138032ac830076e424a2ffd8a69c02a491562 1 1 0 1 32 1 32 2275d567ebb24cf30ad36c0c918138032ac830076e424a2ffd8a69c02a491562",
  " 1 1 32 1 32 e22b7f03e95865ed444844157aee05bcb5b3d48002e29f25f332658b2c27086a 1 1 0 1 32 1 32 e22b7f03e95865ed444844157aee05bcb5b3d48002e29f25f332658b2c27086a",
  " 1 1 32 1 32 85090a97311e424754761f1e71f9859c2c23a03be315ab12c561e2c4bec45b6b 1 1 0 1 32 1 32 85090a97311e424754761f1e71f9859c2c23a03be315ab12c561e2c4bec45b6b",
  " 1 1 32 1 32 6a5fa4d73fa47da2c11bf722131cc7bed362ca4bf63d63e29ef0ec752f92c562 1 1 0 1 32 1 32 6a5fa4d73fa47da2c11bf722131cc7bed362ca4bf63d63e29ef0ec752f92c562",
  " SHA2-256 1 1 32 1 32 7e7ae3dc6219783e98783ea58a7a07226dc497f25057c90a6bf3cd310d0da2e7 1 1 0 1 32 1 32 7e7ae3dc6219783e98783ea58a7a07226dc497f25057c90a6bf3cd310d0da2e7",
  " 1 1 32 1 32 f8a12ba9d988d163bc161ef6e55276cef2a69a281f1a589a4384ec95c03f7c25 1 1 0 1 32 1 32 f8a12ba9d988d163bc161ef6e55276cef2a69a281f1a589a4384ec95c03f7c25",
  " 1 1 32 1 32 0a216042baa77e1853867da427a8dcf2894ed38d43ae2769bc4a1a09662aa3e0 1 1 0 1 32 1 32 0a216042baa77e1853867da427a8dcf2894ed38d43ae2769bc4a1a09662aa3e0",
  " 1 1 32 1 32 895003f5bb0d62d661852690825b04c89029ef308e1a65b488836e8aa7511c2b 1 1 0 1 32 1 32 895003f5bb0d62d661852690825b04c89029ef308e1a65b488836e8aa7511c2b",
  " 1 1 32 1 32 df2562fb2aa4826fcacdcf6ed12666fc673a89fe8887616c84ca164e90f1f39e 1 1 0 1 32 1 32 df2562fb2aa4826fcacdcf6ed12666fc673a89fe8887616c84ca164e90f1f39e",
  " 1 1 32 1 32 291af2bed90d3dfe02c5bddd0b864edaea722b28fa09f59efd9b18fa53eb0858 1 1 0 1 32 1 32 291af2bed90d3dfe02c5bddd0b864edaea722b28fa09f59efd9b18fa53eb0858",
  " BLAKE2B-512 1 1 64 1 64 e2e537ea8cd211792ab95e36847b8e6357c7b2f7eab5b80fbde6b24369152b8918290f76dd241db1833928132deb8a351dd24833ee096568a1324e302f2685da 1 1 0 1 64 1 64 e2e537ea8cd211792ab95e36847b8e6357c7b2f7eab5b80fbde6b24369152b8918290f76dd241db1833928132deb8a351dd24833ee096568a1324e302f2685da",
  " 1 1 64 1 64 b68942449f0691cc2cd64dc1410cfcba8285661b12045d809f2fe5cd0ddaabeeef74a1344b539e9822d720130b14dee12a97118baaf1ea69b0126a00a10b4063 1 1 0 1 64 1 64 b68942449f0691cc2cd64dc1410cfcba8285661b12045d809f2fe5cd0ddaabeeef74a1344b539e9822d720130b14dee12a97118baaf1ea69b0126a00a10b4063",
  " 1 1 64 1 64 d82a6cbb2b1a1c7f4ba2848473e16ef7afa4ec1c8fa127f4ec61f4f26ecc4fd86380ad8dedf3c05baaf022f552d73f4bb2ade37408d2deab32146a80f2504a16 1 1 0 1 64 1 64 d82a6cbb2b1a1c7f4ba2848473e16ef7afa4ec1c8fa127f4ec61f4f26ecc4fd86380ad8dedf3c05baaf022f552d73f4bb2ade37408d2deab32146a80f2504a16",
  " 1 1 64 1 64 2e2c9a4c5ffb12c8d8d434f63fd3973547cabf50bb4462f0ed9013a7fe6dbe1ed6eda8371d544618fe65ecbef551464883ea37f3cdaec010d2539e4468bad91c 1 1 0 1 64 1 64 2e2c9a4c5ffb12c8d8d434f63fd3973547cabf50bb4462f0ed9013a7fe6dbe1ed6eda8371d544618fe65ecbef551464883ea37f3cdaec010d2539e4468bad91c",
  " 1 1 64 1 64 ff8f2dfabbd01d5ee97ac0eadca88b8cc0c5d70304bf5a59a0889a6b719f732d628ad469d669a6b5600fb81b41a52aab68f9b32522df70846812b4961afd0feb 1 1 0 1 64 1 64 ff8f2dfabbd01d5ee97ac0eadca88b8cc0c5d70304bf5a59a0889a6b719f732d628ad469d669a6b5600fb81b41a52aab68f9b32522df70846812b4961afd0feb",
  " 1 1 64 1 64 f3f27ebffc40e04a89021019c72e03017dec3b6f717a26fbdc103fb611aba5a0c06bcbcbfa098f2bf83c2b29623339a3ad45c627d91518157694b48dd457f08c 1 1 0 1 64 1 64 f3f27ebffc40e04a89021019c72e03017dec3b6f717a26fbdc103fb611aba5a0c06bcbcbfa098f2bf83c2b29623339a3ad45c627d91518157694b48dd457f08c",
  " MD5-SHA1 1 1 36 1 36 632dbb199cf3b24967447b446ab439b63b6ed00de3eb75b612b97b83c48e6493a8a6fd44 1 1 0 1 36 1 36 632dbb199cf3b24967447b446ab439b63b6ed00de3eb75b612b97b83c48e6493a8a6fd44",
  " 1 1 36 1 36 e740a155d06ea2bdb40e3f96008be80359990bc1505eb7b3d8e59212ef5bb8839ee26957 1 1 0 1 36 1 36 e740a155d06ea2bdb40e3f96008be80359990bc1505eb7b3d8e59212ef5bb8839ee26957",
  " 1 1 36 1 36 cd467c76b1832f09ed88508d973e3e81a128f8a18c1dd2505bd91afff3f4700886888f4f 1 1 0 1 36 1 36 cd467c76b1832f09ed88508d973e3e81a128f8a18c1dd2505bd91afff3f4700886888f4f",
  " 1 1 36 1 36 1f306ea5f2069d5810ff1f432a2f8df18561c33e7d4cda50483d305e668627e0d94fd1aa 1 1 0 1 36 1 36 1f306ea5f2069d5810ff1f432a2f8df18561c33e7d4cda50483d305e668627e0d94fd1aa",
  " 1 1 36 1 36 a162a3dd54e94c67cad6384f6bbe7696dc0815b3fb679287dfb92f26d1f89107b308d2c1 1 1 0 1 36 1 36 a162a3dd54e94c67cad6384f6bbe7696dc0815b3fb679287dfb92f26d1f89107b308d2c1",
  " 1 1 36 1 36 87c8b27ff9e33eada5eac6a792ec802b39f57cdec3d8c8eecd777f09400e7b16619e2d13 1 1 0 1 36 1 36 87c8b27ff9e33eada5eac6a792ec802b39f57cdec3d8c8eecd777f09400e7b16619e2d13",
  " SHAKE-128 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " NULL 1 1 0 1 0  1 1 0 1 0 1 0 ",
  " 1 1 0 1 0  1 1 0 1 0 1 0 ",
  " 1 1 0 1 0  1 1 0 1 0 1 0 ",
  " 1 1 0 1 0  1 1 0 1 0 1 0 ",
  " 1 1 0 1 0  1 1 0 1 0 1 0 ",
  " 1 1 0 1 0  1 1 0 1 0 1 0 ",
  " SHA2-256/192 1 1 24 1 24 934d60456a5e1f711246699c396177571d68ade920c291e0 1 1 0 1 24 1 24 934d60456a5e1f711246699c396177571d68ade920c291e0",
  " 1 1 24 1 24 56ac2992ebd9096af49b662a4c5ee9ee4f47fd847a4e89e8 1 1 0 1 24 1 24 56ac2992ebd9096af49b662a4c5ee9ee4f47fd847a4e89e8",
  " 1 1 24 1 24 8243fd104c33577cb2624b4353deb0dc4537fc7dcee54646 1 1 0 1 24 1 24 8243fd104c33577cb2624b4353deb0dc4537fc7dcee54646",
  " 1 1 24 1 24 6177bfebfba0485662e9cfe7c0bd8cb7dfabe575caed3519 1 1 0 1 24 1 24 6177bfebfba0485662e9cfe7c0bd8cb7dfabe575caed3519",
  " 1 1 24 1 24 dd5b890af9334707f8a9468521c83a097754f7d84a4698af 1 1 0 1 24 1 24 dd5b890af9334707f8a9468521c83a097754f7d84a4698af",
  " 1 1 24 1 24 188bb44d330adf9601b6b96d526f832e6e884f37a77f9bed 1 1 0 1 24 1 24 188bb44d330adf9601b6b96d526f832e6e884f37a77f9bed",
  " KECCAK-224 1 1 28 1 28 f0be060a73dcad24f6fc690c82639bb9f9cf6bdd52d364d507acb213 1 1 0 1 28 1 28 f0be060a73dcad24f6fc690c82639bb9f9cf6bdd52d364d507acb213",
  " 1 1 28 1 28 3a173fa910ac13c1fba9d2f23845142691f168f61d614a6e3bdc0d70 1 1 0 1 28 1 28 3a173fa910ac13c1fba9d2f23845142691f168f61d614a6e3bdc0d70",
  " 1 1 28 1 28 8b454f6fcbbb8767153226a7ab72e2b79e00ff884d591aa7f6507779 1 1 0 1 28 1 28 8b454f6fcbbb8767153226a7ab72e2b79e00ff884d591aa7f6507779",
  " 1 1 28 1 28 c7ea3cff4ed5466ecf8f7429fec5029e4666f84a2e93de2172789ca8 1 1 0 1 28 1 28 c7ea3cff4ed5466ecf8f7429fec5029e4666f84a2e93de2172789ca8",
  " 1 1 28 1 28 d283f090bf5f278af0c606738a55dc18ab59731175a6b60a80031af4 1 1 0 1 28 1 28 d283f090bf5f278af0c606738a55dc18ab59731175a6b60a80031af4",
  " 1 1 28 1 28 73365743870021add44532ab78b8f680a3865f58bb2c6c8e5d988a53 1 1 0 1 28 1 28 73365743870021add44532ab78b8f680a3865f58bb2c6c8e5d988a53",
  " KECCAK-256 1 1 32 1 32 c4447021816fcfad60fea821a0e5c4a0d73aa63e4c7a6c7d09f47e857f9cbb8c 1 1 0 1 32 1 32 c4447021816fcfad60fea821a0e5c4a0d73aa63e4c7a6c7d09f47e857f9cbb8c",
  " 1 1 32 1 32 febf9b9ef54ac80df6252fca077ce7d87e3b4f26d0e9258282ed0ec5e8256fcc 1 1 0 1 32 1 32 febf9b9ef54ac80df6252fca077ce7d87e3b4f26d0e9258282ed0ec5e8256fcc",
  " 1 1 32 1 32 7f4677b468ac5716e3f0d0514d6c106861eaa01737ba52fd92de6e1708db2645 1 1 0 1 32 1 32 7f4677b468ac5716e3f0d0514d6c106861eaa01737ba52fd92de6e1708db2645",
  " 1 1 32 1 32 27282525b59af8a5d3ee20790000abd67ca21f25d3a1b4cc3ce68d5d77c63575 1 1 0 1 32 1 32 27282525b59af8a5d3ee20790000abd67ca21f25d3a1b4cc3ce68d5d77c63575",
  " 1 1 32 1 32 bf5c6df507f0dfc1731b2487ba46923c34bf0ed27ce774fe2b6a207cb05a5a2e 1 1 0 1 32 1 32 bf5c6df507f0dfc1731b2487ba46923c34bf0ed27ce774fe2b6a207cb05a5a2e",
  " 1 1 32 1 32 1eacb14584f9701f69eeb5760fee0e027f5ae19e4de9cf81b3aec6006edd2000 1 1 0 1 32 1 32 1eacb14584f9701f69eeb5760fee0e027f5ae19e4de9cf81b3aec6006edd2000",
  " KECCAK-384 1 1 48 1 48 50f304bc6081e746c596bc7b878ee7c6d0ea7cb5586e11919714a80272fbac684addf750eb36a3f1bd18c15d713882ee 1 1 0 1 48 1 48 50f304bc6081e746c596bc7b878ee7c6d0ea7cb5586e11919714a80272fbac684addf750eb36a3f1bd18c15d713882ee",
  " 1 1 48 1 48 b3249e5ad0cf2c56a83ee845886005b25371853d2032e4025fa186fd1e338d6247cb1336185aef52b90df7d8ed1ea7c7 1 1 0 1 48 1 48 b3249e5ad0cf2c56a83ee845886005b25371853d2032e4025fa186fd1e338d6247cb1336185aef52b90df7d8ed1ea7c7",
  " 1 1 48 1 48 3b662f402d5762046afdc602567b23b49bdaf8df2f92599a5c3c4ee521d35cb54964ee507f4137da3eaed584269a165b 1 1 0 1 48 1 48 3b662f402d5762046afdc602567b23b49bdaf8df2f92599a5c3c4ee521d35cb54964ee507f4137da3eaed584269a165b",
  " 1 1 48 1 48 d167cc5eabf0ce80b3b9dbda5c68da998f4a2e26cf990cc848d71ae116778394ecf3e843c291042d6cb6efd9e5837ffa 1 1 0 1 48 1 48 d167cc5eabf0ce80b3b9dbda5c68da998f4a2e26cf990cc848d71ae116778394ecf3e843c291042d6cb6efd9e5837ffa",
  " 1 1 48 1 48 3db47bc0647c5e9833f94656a95bf485a1e6cae980bed78bd0c1995afad648bf9bfc2f9c5291b4cd1025b8cf74c0ec0a 1 1 0 1 48 1 48 3db47bc0647c5e9833f94656a95bf485a1e6cae980bed78bd0c1995afad648bf9bfc2f9c5291b4cd1025b8cf74c0ec0a",
  " 1 1 48 1 48 3cffa777a01e05d4863da94202264ac6c3c79170fe0404873f0436c688402833134ff854ac722e0d5f08986ce3a3a4de 1 1 0 1 48 1 48 3cffa777a01e05d4863da94202264ac6c3c79170fe0404873f0436c688402833134ff854ac722e0d5f08986ce3a3a4de",
  " KECCAK-512 1 1 64 1 64 71457a99371a093f4555add23b7a97409e0528d4b367a226559d3f46ce15794abce65762c11be9350853223d1e82e4f1297af768b4741d73ecaae04ab10467dd 1 1 0 1 64 1 64 71457a99371a093f4555add23b7a97409e0528d4b367a226559d3f46ce15794abce65762c11be9350853223d1e82e4f1297af768b4741d73ecaae04ab10467dd",
  " 1 1 64 1 64 446d37f792ea43233790dfeec6314e46c6a33e5d59c9aedf02bcfa5f0b92802e20920cd87f7059e082aca90a8e3c8b05ad8fe665b25c903892b4eaa4dc524973 1 1 0 1 64 1 64 446d37f792ea43233790dfeec6314e46c6a33e5d59c9aedf02bcfa5f0b92802e20920cd87f7059e082aca90a8e3c8b05ad8fe665b25c903892b4eaa4dc524973",
  " 1 1 64 1 64 92fef96ef40a644f7adf451e7d642bcc71580b19e3b54ff5f4334a47ee1128e173eed95d4b20fbc7beb4acfe52858bae544e668885e79e8a312889630c91b6b7 1 1 0 1 64 1 64 92fef96ef40a644f7adf451e7d642bcc71580b19e3b54ff5f4334a47ee1128e173eed95d4b20fbc7beb4acfe52858bae544e668885e79e8a312889630c91b6b7",
  " 1 1 64 1 64 e3ef1295415bb4512ecaa4d4db2ec1b19849f4fc9c3d74f292fe413a69a2db31aebd10c3507b6b32f20e2f9150c464d1d98ab72c6a003ce1556754fc7e2377e6 1 1 0 1 64 1 64 e3ef1295415bb4512ecaa4d4db2ec1b19849f4fc9c3d74f292fe413a69a2db31aebd10c3507b6b32f20e2f9150c464d1d98ab72c6a003ce1556754fc7e2377e6",
  " 1 1 64 1 64 ab6895689fc5cde5d32a1e9de91e7821c6936381bc3d631e20e6bfda57081370dbb540fada1c5b9c1ce081ed4673a3379bbe7cd51880e027615048c6b325f702 1 1 0 1 64 1 64 ab6895689fc5cde5d32a1e9de91e7821c6936381bc3d631e20e6bfda57081370dbb540fada1c5b9c1ce081ed4673a3379bbe7cd51880e027615048c6b325f702",
  " 1 1 64 1 64 a8eb71e8619bd652cb77dd3699dad6e018582219764a97860729a0f0519f7b21afd5960ee8e9110fe85d84803c2c50a9f79f2b10b2b0d9defdbe5893715b563d 1 1 0 1 64 1 64 a8eb71e8619bd652cb77dd3699dad6e018582219764a97860729a0f0519f7b21afd5960ee8e9110fe85d84803c2c50a9f79f2b10b2b0d9defdbe5893715b563d",
  " KECCAK-KMAC-128 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " KECCAK-KMAC-256 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " digests by other names sha256 1 1 32 1 32 3759ce7e6ad8c97840c7b1d091f3a6ea758cb2c5e9fb134c9a7958e0006ffdc0 1 1 0 1 32 1 32 3759ce7e6ad8c97840c7b1d091f3a6ea758cb2c5e9fb134c9a7958e0006ffdc0",
  " RSA-SHA256 0 (0308010C Global default library context, Algorithm (RSA-SHA256 : 0), Properties (<null>))",
  " dss1 0 (0308010C Global default library context, Algorithm (dss1 : 0), Properties (<null>))",
  " 2.16.840.1.101.3.4.2.1 1 1 32 1 32 3759ce7e6ad8c97840c7b1d091f3a6ea758cb2c5e9fb134c9a7958e0006ffdc0 1 1 0 1 32 1 32 3759ce7e6ad8c97840c7b1d091f3a6ea758cb2c5e9fb134c9a7958e0006ffdc0",
  " nope 0 (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>))",
  "  0 (0308010C Global default library context, Algorithm ( : 0), Properties (<null>))",
  " ARIA-256-CBC 1 1 16 1 16 b45038230d584092a898d9f709260dbf 1 1 0 1 16 1 16 b45038230d584092a898d9f709260dbf",
  " 1 1 16 1 16 293f0cc0178f4093147db6ff753925cf 1 1 0 1 16 1 16 293f0cc0178f4093147db6ff753925cf",
  " 1 1 16 1 16 efabd48437344f1431ec14af68096be5 1 1 0 1 16 1 16 efabd48437344f1431ec14af68096be5",
  " 1 1 16 1 16 ae46c47dce9b04f4962aad8d9287b038 1 1 0 1 16 1 16 ae46c47dce9b04f4962aad8d9287b038",
  " 1 1 16 1 16 2df89394ad310502420fd287aea11373 1 1 0 1 16 1 16 2df89394ad310502420fd287aea11373",
  " 1 1 16 1 16 548f2d145763d053620e153b157baa3e 1 1 0 1 16 1 16 548f2d145763d053620e153b157baa3e",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-CBC 1 1 16 1 16 8ee79bc6f7bcc3dd19a3fdaf436ab199 1 1 0 1 16 1 16 8ee79bc6f7bcc3dd19a3fdaf436ab199",
  " 1 1 16 1 16 f6cf2839c45fd38c8642c32b61123442 1 1 0 1 16 1 16 f6cf2839c45fd38c8642c32b61123442",
  " 1 1 16 1 16 841eca9f4642e54b17f5325ee7e00e2e 1 1 0 1 16 1 16 841eca9f4642e54b17f5325ee7e00e2e",
  " 1 1 16 1 16 60658a762bd30cc3893976c667b0e5cf 1 1 0 1 16 1 16 60658a762bd30cc3893976c667b0e5cf",
  " 1 1 16 1 16 c1615bd6bdeb0870ea0ed895bbd35a2e 1 1 0 1 16 1 16 c1615bd6bdeb0870ea0ed895bbd35a2e",
  " 1 1 16 1 16 c59750ee8abba3db78d984b26d50e771 1 1 0 1 16 1 16 c59750ee8abba3db78d984b26d50e771",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-192-CCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-128-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES-EDE3-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-CBC 1 1 16 1 16 2996f4b975d4410886c01350a510256f 1 1 0 1 16 1 16 2996f4b975d4410886c01350a510256f",
  " 1 1 16 1 16 0c3a43e3e27024d63fd5f0dcc64b08bd 1 1 0 1 16 1 16 0c3a43e3e27024d63fd5f0dcc64b08bd",
  " 1 1 16 1 16 7afddaa284f1b1dc420ca750d17724de 1 1 0 1 16 1 16 7afddaa284f1b1dc420ca750d17724de",
  " 1 1 16 1 16 c31efd4de3adacd137bee50f9f3483d3 1 1 0 1 16 1 16 c31efd4de3adacd137bee50f9f3483d3",
  " 1 1 16 1 16 c3f663f228b60b43c13cbfb52359c3b0 1 1 0 1 16 1 16 c3f663f228b60b43c13cbfb52359c3b0",
  " 1 1 16 1 16 6dc6244a38589b397c469276a1f0bfeb 1 1 0 1 16 1 16 6dc6244a38589b397c469276a1f0bfeb",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-128-CBC 1 1 16 1 16 b2be1e0f161f626ad70f15652092ff5e 1 1 0 1 16 1 16 b2be1e0f161f626ad70f15652092ff5e",
  " 1 1 16 1 16 b11e486fec182b4e5e168417341e401d 1 1 0 1 16 1 16 b11e486fec182b4e5e168417341e401d",
  " 1 1 16 1 16 336d9f9fb6d1db9e9fe08d50d0b493d3 1 1 0 1 16 1 16 336d9f9fb6d1db9e9fe08d50d0b493d3",
  " 1 1 16 1 16 c1a71436cc491ac583cb87313556d05b 1 1 0 1 16 1 16 c1a71436cc491ac583cb87313556d05b",
  " 1 1 16 1 16 d8ed53366624bc5995949c5d3850dd01 1 1 0 1 16 1 16 d8ed53366624bc5995949c5d3850dd01",
  " 1 1 16 1 16 b00d573da01627630845af4652d56427 1 1 0 1 16 1 16 b00d573da01627630845af4652d56427",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-256-CBC 1 1 16 1 16 c00f463b5b24ad796b68c704b086f884 1 1 0 1 16 1 16 c00f463b5b24ad796b68c704b086f884",
  " 1 1 16 1 16 ef5de22d82ba5645cda03561984ef1cc 1 1 0 1 16 1 16 ef5de22d82ba5645cda03561984ef1cc",
  " 1 1 16 1 16 8f0a4007f113e5fdc118a4184ed75e7b 1 1 0 1 16 1 16 8f0a4007f113e5fdc118a4184ed75e7b",
  " 1 1 16 1 16 5e59da2526c96f57d62e25f03ff1214c 1 1 0 1 16 1 16 5e59da2526c96f57d62e25f03ff1214c",
  " 1 1 16 1 16 f289f7c93bf3183c49db4bb51b7299c4 1 1 0 1 16 1 16 f289f7c93bf3183c49db4bb51b7299c4",
  " 1 1 16 1 16 f4fcdaf99c32c0715c8b847f4f2d4135 1 1 0 1 16 1 16 f4fcdaf99c32c0715c8b847f4f2d4135",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-192-GCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 1 1 16 1 16 72b96f2af0543b51f40a3ae4f895a345 1 1 0 1 16 0",
  " 1 1 16 1 16 66a491915e562cf6ef514b91e6eb18ce 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 acdff6370db79b475f6d5279559c04c2 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 96789a023c42974583aeb5b0b3405439 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 dccfa2e172e3593dbcfa8a34ad125ec1 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 2d64ef10968a07cb7d18a83f9526fee2 1 0 0 0 16 0 (1C800066) (1C800066)",
  " AES-256-CBC 1 1 16 1 16 287b8be7e9e1374f77ea5521ea49f14e 1 1 0 1 16 1 16 287b8be7e9e1374f77ea5521ea49f14e",
  " 1 1 16 1 16 c95dc08ced23b99993fbb242fa8f9b52 1 1 0 1 16 1 16 c95dc08ced23b99993fbb242fa8f9b52",
  " 1 1 16 1 16 2480ef28da9c24d6b57e0a5cfffc3c4c 1 1 0 1 16 1 16 2480ef28da9c24d6b57e0a5cfffc3c4c",
  " 1 1 16 1 16 bab8fa5d34ae04516d7a8686761bb67f 1 1 0 1 16 1 16 bab8fa5d34ae04516d7a8686761bb67f",
  " 1 1 16 1 16 b6d806766d3f89fa5cf66d87706e4a00 1 1 0 1 16 1 16 b6d806766d3f89fa5cf66d87706e4a00",
  " 1 1 16 1 16 4485e10a2fa898b36008d57996cc3415 1 1 0 1 16 1 16 4485e10a2fa898b36008d57996cc3415",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-WRAP-PAD 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-256-GCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 1 1 16 1 16 b7008867213bb41783b5fb3d5664ed8e 1 1 0 1 16 0",
  " 1 1 16 1 16 6f3ad63e0601bd735bea49a7abe29a3f 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 cdd4d838319c1cfd3ddc3fb2262281a4 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 54878bc865ba69df7a770790e24ecfdd 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 08369876be8280788d0e6fc9145f4437 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 6f60464d48bfbe9782831a91ecbe7ac0 1 0 0 0 16 0 (1C800066) (1C800066)",
  " AES-256-XTS 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-WRAP-PAD 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES3-WRAP 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-WRAP-PAD 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " SM4-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-WRAP 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-256-CTR 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-128-CBC 1 1 16 1 16 cc0cb13627d4819521e83dcf36e14235 1 1 0 1 16 1 16 cc0cb13627d4819521e83dcf36e14235",
  " 1 1 16 1 16 2f4519b16de89c80d815dd4258ad8f0c 1 1 0 1 16 1 16 2f4519b16de89c80d815dd4258ad8f0c",
  " 1 1 16 1 16 eafd98bab22ae471afa718560abdf5fc 1 1 0 1 16 1 16 eafd98bab22ae471afa718560abdf5fc",
  " 1 1 16 1 16 3b86781db762661953ab0834902110e0 1 1 0 1 16 1 16 3b86781db762661953ab0834902110e0",
  " 1 1 16 1 16 f563d8c49cf367e5f95b196b57f6e408 1 1 0 1 16 1 16 f563d8c49cf367e5f95b196b57f6e408",
  " 1 1 16 1 16 71229639a639e009f3fcc022e363485e 1 1 0 1 16 1 16 71229639a639e009f3fcc022e363485e",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-GCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 1 1 16 1 16 8e83ef771ce1879f6abb4fae8ca77872 1 1 0 1 16 0",
  " 1 1 16 1 16 e6047d147c6d7dc1818ba2af1c7f139f 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 1da64fd21b442630976c10cb9d14921b 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 9a3c532488193a4f401c01b252f8d548 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 8abf1651058153e82321e10514e876a5 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 893c9196bb5141ad6fc7d495f472bba8 1 0 0 0 16 0 (1C800066) (1C800066)",
  " CAMELLIA-256-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " SM4-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-128-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-256-CCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-256-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-GCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 1 1 16 1 16 044cc40ff142e96c13bf3992ee7a3689 1 1 0 1 16 0",
  " 1 1 16 1 16 b830b70982517bf20f4fc3a4dd62729e 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 a7fb12eb057edcdd23b8f2d5a36213e6 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 66de5100bcc56c6ad385b748912433cd 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 da8c9ed87f3112ddc684fcab15033592 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 41ebfda7c0f159dfdac5fcc69b5a0a2c 1 0 0 0 16 0 (1C800066) (1C800066)",
  " CAMELLIA-128-CTR 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " SM4-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-CCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-CCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-192-CBC 1 1 16 1 16 f9005a170b554484480d601e3413518b 1 1 0 1 16 1 16 f9005a170b554484480d601e3413518b",
  " 1 1 16 1 16 4ca124816b3e68fb94ca4865844429fb 1 1 0 1 16 1 16 4ca124816b3e68fb94ca4865844429fb",
  " 1 1 16 1 16 c81ebf90e45747cfb6e725a334a83b6e 1 1 0 1 16 1 16 c81ebf90e45747cfb6e725a334a83b6e",
  " 1 1 16 1 16 e020d084f69bc8d09cf9483b7fdf1d27 1 1 0 1 16 1 16 e020d084f69bc8d09cf9483b7fdf1d27",
  " 1 1 16 1 16 514b68d3a3b79eb4d16118b2b710b025 1 1 0 1 16 1 16 514b68d3a3b79eb4d16118b2b710b025",
  " 1 1 16 1 16 f2c93794b4cc34e0f6aaefda3e97173a 1 1 0 1 16 1 16 f2c93794b4cc34e0f6aaefda3e97173a",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-WRAP 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-256-CTR 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-128-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-128-GCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 1 1 16 1 16 99e39cacd056d4cf86334497dc0b1bff 1 1 0 1 16 0",
  " 1 1 16 1 16 c4434e1ff5a3419cd7af6c03e71c6922 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 1d59754926c77572293134f0be7ae899 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 67d4c05355cf90e75b8845db605bce3c 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 8800ea3e4c5e74995866997204ae2be8 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 7e34851cb8cb3c9bde99c751a19ad080 1 0 0 0 16 0 (1C800066) (1C800066)",
  " ARIA-192-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-GCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 1 1 16 1 16 0ac2bc50a81b9d16038b1c669dbca540 1 1 0 1 16 0",
  " 1 1 16 1 16 a80431695227130aa696db183ea989a1 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 8d26d4e4c72913e4c2f8692812e298b9 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 81491c19a0504de9349817637e85d57e 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 0c8dc0129566f9cfa7b24aec171c825a 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 41dae94522577935ec115b5791ba6c46 1 0 0 0 16 0 (1C800066) (1C800066)",
  " CAMELLIA-192-CTR 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-256-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " SM4-CBC 1 1 16 1 16 e7134c280129ef4e91011b26253e780c 1 1 0 1 16 1 16 e7134c280129ef4e91011b26253e780c",
  " 1 1 16 1 16 d5a3f41c4572f10629a4ea91ed1d1485 1 1 0 1 16 1 16 d5a3f41c4572f10629a4ea91ed1d1485",
  " 1 1 16 1 16 cf9484e2e7f40000e7978d1dbe9359f4 1 1 0 1 16 1 16 cf9484e2e7f40000e7978d1dbe9359f4",
  " 1 1 16 1 16 3c279847f1503e49a9017f64a29c472e 1 1 0 1 16 1 16 3c279847f1503e49a9017f64a29c472e",
  " 1 1 16 1 16 e1d007eea2975bc6a34228a92c931f70 1 1 0 1 16 1 16 e1d007eea2975bc6a34228a92c931f70",
  " 1 1 16 1 16 87fdb43583aa6a69d0c7662c69e986b3 1 1 0 1 16 1 16 87fdb43583aa6a69d0c7662c69e986b3",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-128-CCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-CCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES-EDE-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-256-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-XTS 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-WRAP 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-128-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-128-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES-EDE3-CBC 1 1 8 1 8 2f1a4411060e0155 1 1 0 1 8 1 8 2f1a4411060e0155",
  " 1 1 8 1 8 8c9e5972ba334448 1 1 0 1 8 1 8 8c9e5972ba334448",
  " 1 1 8 1 8 e46a5f2ccb6cc8cd 1 1 0 1 8 1 8 e46a5f2ccb6cc8cd",
  " 1 1 8 1 8 bc9190775f2a732e 1 1 0 1 8 1 8 bc9190775f2a732e",
  " 1 1 8 1 8 2ecf5331b242d06b 1 1 0 1 8 1 8 2ecf5331b242d06b",
  " 1 1 8 1 8 4e768d54ce255df4 1 1 0 1 8 1 8 4e768d54ce255df4",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-256-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-192-CTR 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-192-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-192-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-192-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-256-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-192-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " SM4-CTR 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-128-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-192-CBC 1 1 16 1 16 80da84581722ac94580926908f59958b 1 1 0 1 16 1 16 80da84581722ac94580926908f59958b",
  " 1 1 16 1 16 f78b6d10f76eaac030eb9c2b74b57d67 1 1 0 1 16 1 16 f78b6d10f76eaac030eb9c2b74b57d67",
  " 1 1 16 1 16 5b8c096bf885a51370e23361296c99e0 1 1 0 1 16 1 16 5b8c096bf885a51370e23361296c99e0",
  " 1 1 16 1 16 386c9e2645d0ea36aadadf7d3ca4a11f 1 1 0 1 16 1 16 386c9e2645d0ea36aadadf7d3ca4a11f",
  " 1 1 16 1 16 15c9417b69ebca5f19f33553aac94ef4 1 1 0 1 16 1 16 15c9417b69ebca5f19f33553aac94ef4",
  " 1 1 16 1 16 8fd60f333d49b3e91b39b96cb3092551 1 1 0 1 16 1 16 8fd60f333d49b3e91b39b96cb3092551",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-192-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-128-CTR 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " NULL 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-CBC-CTS 1 1 16 1 16 2996f4b975d4410886c01350a510256f 1 1 0 1 16 1 16 2996f4b975d4410886c01350a510256f",
  " 1 1 16 1 16 0c3a43e3e27024d63fd5f0dcc64b08bd 1 1 0 1 16 1 16 0c3a43e3e27024d63fd5f0dcc64b08bd",
  " 1 1 16 1 16 7afddaa284f1b1dc420ca750d17724de 1 1 0 1 16 1 16 7afddaa284f1b1dc420ca750d17724de",
  " 1 1 16 1 16 c31efd4de3adacd137bee50f9f3483d3 1 1 0 1 16 1 16 c31efd4de3adacd137bee50f9f3483d3",
  " 1 1 16 1 16 c3f663f228b60b43c13cbfb52359c3b0 1 1 0 1 16 1 16 c3f663f228b60b43c13cbfb52359c3b0",
  " 1 1 16 1 16 6dc6244a38589b397c469276a1f0bfeb 1 1 0 1 16 1 16 6dc6244a38589b397c469276a1f0bfeb",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-CBC-CTS 1 1 16 1 16 8ee79bc6f7bcc3dd19a3fdaf436ab199 1 1 0 1 16 1 16 8ee79bc6f7bcc3dd19a3fdaf436ab199",
  " 1 1 16 1 16 f6cf2839c45fd38c8642c32b61123442 1 1 0 1 16 1 16 f6cf2839c45fd38c8642c32b61123442",
  " 1 1 16 1 16 841eca9f4642e54b17f5325ee7e00e2e 1 1 0 1 16 1 16 841eca9f4642e54b17f5325ee7e00e2e",
  " 1 1 16 1 16 60658a762bd30cc3893976c667b0e5cf 1 1 0 1 16 1 16 60658a762bd30cc3893976c667b0e5cf",
  " 1 1 16 1 16 c1615bd6bdeb0870ea0ed895bbd35a2e 1 1 0 1 16 1 16 c1615bd6bdeb0870ea0ed895bbd35a2e",
  " 1 1 16 1 16 c59750ee8abba3db78d984b26d50e771 1 1 0 1 16 1 16 c59750ee8abba3db78d984b26d50e771",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-CBC-CTS 1 1 16 1 16 287b8be7e9e1374f77ea5521ea49f14e 1 1 0 1 16 1 16 287b8be7e9e1374f77ea5521ea49f14e",
  " 1 1 16 1 16 c95dc08ced23b99993fbb242fa8f9b52 1 1 0 1 16 1 16 c95dc08ced23b99993fbb242fa8f9b52",
  " 1 1 16 1 16 2480ef28da9c24d6b57e0a5cfffc3c4c 1 1 0 1 16 1 16 2480ef28da9c24d6b57e0a5cfffc3c4c",
  " 1 1 16 1 16 bab8fa5d34ae04516d7a8686761bb67f 1 1 0 1 16 1 16 bab8fa5d34ae04516d7a8686761bb67f",
  " 1 1 16 1 16 b6d806766d3f89fa5cf66d87706e4a00 1 1 0 1 16 1 16 b6d806766d3f89fa5cf66d87706e4a00",
  " 1 1 16 1 16 4485e10a2fa898b36008d57996cc3415 1 1 0 1 16 1 16 4485e10a2fa898b36008d57996cc3415",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-CFB1 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-CFB1 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-CFB1 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-CFB8 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-CFB8 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-CFB8 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-CTR 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-CTR 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-CTR 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-OCB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-OCB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-OCB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-SIV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-SIV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-SIV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-GCM-SIV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-GCM-SIV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-GCM-SIV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-WRAP-INV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-WRAP-INV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-WRAP-INV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-256-WRAP-PAD-INV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-192-WRAP-PAD-INV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " AES-128-WRAP-PAD-INV 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-256-CFB1 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-192-CFB1 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-128-CFB1 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-256-CFB8 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-192-CFB8 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ARIA-128-CFB8 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-128-CBC-CTS 1 1 16 1 16 b2be1e0f161f626ad70f15652092ff5e 1 1 0 1 16 1 16 b2be1e0f161f626ad70f15652092ff5e",
  " 1 1 16 1 16 b11e486fec182b4e5e168417341e401d 1 1 0 1 16 1 16 b11e486fec182b4e5e168417341e401d",
  " 1 1 16 1 16 336d9f9fb6d1db9e9fe08d50d0b493d3 1 1 0 1 16 1 16 336d9f9fb6d1db9e9fe08d50d0b493d3",
  " 1 1 16 1 16 c1a71436cc491ac583cb87313556d05b 1 1 0 1 16 1 16 c1a71436cc491ac583cb87313556d05b",
  " 1 1 16 1 16 d8ed53366624bc5995949c5d3850dd01 1 1 0 1 16 1 16 d8ed53366624bc5995949c5d3850dd01",
  " 1 1 16 1 16 b00d573da01627630845af4652d56427 1 1 0 1 16 1 16 b00d573da01627630845af4652d56427",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-192-CBC-CTS 1 1 16 1 16 80da84581722ac94580926908f59958b 1 1 0 1 16 1 16 80da84581722ac94580926908f59958b",
  " 1 1 16 1 16 f78b6d10f76eaac030eb9c2b74b57d67 1 1 0 1 16 1 16 f78b6d10f76eaac030eb9c2b74b57d67",
  " 1 1 16 1 16 5b8c096bf885a51370e23361296c99e0 1 1 0 1 16 1 16 5b8c096bf885a51370e23361296c99e0",
  " 1 1 16 1 16 386c9e2645d0ea36aadadf7d3ca4a11f 1 1 0 1 16 1 16 386c9e2645d0ea36aadadf7d3ca4a11f",
  " 1 1 16 1 16 15c9417b69ebca5f19f33553aac94ef4 1 1 0 1 16 1 16 15c9417b69ebca5f19f33553aac94ef4",
  " 1 1 16 1 16 8fd60f333d49b3e91b39b96cb3092551 1 1 0 1 16 1 16 8fd60f333d49b3e91b39b96cb3092551",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-256-CBC-CTS 1 1 16 1 16 c00f463b5b24ad796b68c704b086f884 1 1 0 1 16 1 16 c00f463b5b24ad796b68c704b086f884",
  " 1 1 16 1 16 ef5de22d82ba5645cda03561984ef1cc 1 1 0 1 16 1 16 ef5de22d82ba5645cda03561984ef1cc",
  " 1 1 16 1 16 8f0a4007f113e5fdc118a4184ed75e7b 1 1 0 1 16 1 16 8f0a4007f113e5fdc118a4184ed75e7b",
  " 1 1 16 1 16 5e59da2526c96f57d62e25f03ff1214c 1 1 0 1 16 1 16 5e59da2526c96f57d62e25f03ff1214c",
  " 1 1 16 1 16 f289f7c93bf3183c49db4bb51b7299c4 1 1 0 1 16 1 16 f289f7c93bf3183c49db4bb51b7299c4",
  " 1 1 16 1 16 f4fcdaf99c32c0715c8b847f4f2d4135 1 1 0 1 16 1 16 f4fcdaf99c32c0715c8b847f4f2d4135",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-256-CFB1 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-192-CFB1 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-128-CFB1 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-256-CFB8 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-192-CFB8 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " CAMELLIA-128-CFB8 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES-EDE3-ECB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES-EDE3-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES-EDE3-CFB8 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES-EDE3-CFB1 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES-EDE-CBC 1 1 8 1 8 45f453e0b743f1e1 1 1 0 1 8 1 8 45f453e0b743f1e1",
  " 1 1 8 1 8 6a8697082f4c2776 1 1 0 1 8 1 8 6a8697082f4c2776",
  " 1 1 8 1 8 884e572122973270 1 1 0 1 8 1 8 884e572122973270",
  " 1 1 8 1 8 9224349feac13c4c 1 1 0 1 8 1 8 9224349feac13c4c",
  " 1 1 8 1 8 51bba4ff05c7c04c 1 1 0 1 8 1 8 51bba4ff05c7c04c",
  " 1 1 8 1 8 fddc69234e9e9aea 1 1 0 1 8 1 8 fddc69234e9e9aea",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES-EDE-OFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " DES-EDE-CFB 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " SM4-GCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 1 1 16 1 16 72fd4db8d837cd7108416bfcbb535f38 1 1 0 1 16 0",
  " 1 1 16 1 16 4863cf1b2a2c7c538f255dc05e943a7a 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 271ab4b28935d63a81f5bfcc58779658 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 dee8ef8bf819e1217f6f8dd6b10b7988 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 48d41e8292f660766ddfc20f7a6ec84d 1 0 0 0 16 0 (1C800066) (1C800066)",
  " 1 1 16 1 16 d579f23d4f533846e402511d0bb85860 1 0 0 0 16 0 (1C800066) (1C800066)",
  " SM4-CCM 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " SM4-XTS 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ChaCha20 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " ChaCha20-Poly1305 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " 0 (1C80007D)",
  " HMAC 1 0 0 0 0 0 0 0 0 (0300009F) (0300009F) (0300009F) (0300009F)",
  " 0 0 0 0 0 0 0 0 0 (0300009F) (0300009F) (0300009F) (0300009F)",
  " 1 0 0 0 0 0 0 0 0 (0300009F) (0300009F)",
  " 0 0 0 0 0 0 0 0 0 (0300009F) (0300009F) (0300009F) (0300009F)",
  " 0 0 0 0 0 0 0 0 0 (0300009F) (0300009F) (0300009F) (0300009F)",
  " 0 0 0 0 0 0 0 0 0 (0308010C Global default library context, Algorithm (sha1 : 88), Properties (provider=other)) (0300009F) (0300009F) (0300009F) (0300009F)",
  " 0 0 0 0 0 0 0 0 0 (0300009F) (0300009F) (0300009F) (0300009F)",
  " 1 0 0 0 0 1 1 20 1 20 eec8f330a0ec49c0df7e92952d84466cec4bdd0d (0300009F) (0300009F)",
  " 0 0 0 0 0 1 1 20 1 20 eec8f330a0ec49c0df7e92952d84466cec4bdd0d (0300009F) (0300009F)",
  " 1 1 1 16 1 16 7752749f8458e10c9ab664fe1a607e4a 16 0 0 1 1 1 16 1 16 7752749f8458e10c9ab664fe1a607e4a 16 0 (030000BC) (030000BD) (0300009B)",
  " 0 0 1 0 0 1 1 16 16 0 16 1 16 896f41828b2c14ae7881899d69633dbb (030000BD) (030C0102) (0300009B)",
  " CMAC 0 1 1 0 0 0 0 0 1 1 16 1 16 502f45406e41fbe7fc419022ecec476a 1 1 16 1 16 712307c683accffc67084d931207c15e 1 0 0 (03000082)",
  " 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0",
  " 0 1 0 0 0 0 0 0 (1C80007D)",
  " 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>))",
  " 0 1 1 0 0 0 0 0 0 0 16 0 0 0 16 0 0 0 0 (03000082) (03000082) (03000082)",
  " 0 1 1 16 1 16 1 16 c2b4375d8e38ddaa44cd10f3fa640cfb 1 1 1 16 1 16 502f45406e41fbe7fc419022ecec476a 1 1 16 1 16 712307c683accffc67084d931207c15e 1 0 0 (03000082)",
  " 0 1 0 0 0 0 0 0 1 1 16 1 16 502f45406e41fbe7fc419022ecec476a 1 1 16 1 16 712307c683accffc67084d931207c15e 1 0 0 (03000082)",
  " 0 1 1 0 0 0 0 0 1 1 16 1 16 502f45406e41fbe7fc419022ecec476a 1 1 16 1 16 712307c683accffc67084d931207c15e 1 0 0 (03000082)",
  " GMAC 1 1 1 0 1 1 1 1 16 1 16 36f7410da652345f3d5aac54e3953a6e 16 0 1 0 1 1 16 1 16 36f7410da652345f3d5aac54e3953a6e (0300006F) (1C800066) (1C800066)",
  " 1 1 1 0 0 0 0 0 16 0 16 0 0 0 0 0 16 0 (0300006F) (03000094) (03000083) (1C800069) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083)",
  " 1 0 1 0 0 0 0 0 16 0 16 0 0 0 0 0 16 0 (0300006F) (1C80007D) (03000094) (03000083) (1C800069) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083)",
  " 1 0 1 0 0 0 0 0 16 0 16 0 0 0 0 0 16 0 (0300006F) (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>)) (03000094) (03000083) (1C800069) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083) (03000083)",
  " 1 1 1 0 1 0 1 0 16 0 16 0 1 0 1 0 16 0 (0300006F) (1C800066) (1C800069) (1C800066) (1C800066) (1C800066)",
  " 1 1 1 1 1 1 1 1 16 1 16 36f7410da652345f3d5aac54e3953a6e 16 0 1 0 1 1 16 1 16 36f7410da652345f3d5aac54e3953a6e (0300006F) (1C800066)",
  " 1 0 1 0 1 1 1 1 16 1 16 36f7410da652345f3d5aac54e3953a6e 16 0 1 0 1 1 16 1 16 36f7410da652345f3d5aac54e3953a6e (0300006F) (1C800069) (1C800066) (1C800066)",
  " 1 0 1 0 1 1 1 1 16 1 16 36f7410da652345f3d5aac54e3953a6e 16 0 1 0 1 1 16 1 16 36f7410da652345f3d5aac54e3953a6e (0300006F) (1C80006D) (1C800066) (1C800066)",
  " 1 1 1 0 1 1 1 1 16 1 16 36f7410da652345f3d5aac54e3953a6e 16 0 1 0 1 1 16 1 16 36f7410da652345f3d5aac54e3953a6e (0300006F) (1C800066) (1C800066)",
  " KMAC-128 0 (1C800069)",
  " 0 (1C800069)",
  " 1 1 32 1 32 af98113bc3c6cc0af4769450d5375b5e711bb097c477a9cbffbced1704b723b5 1 1 0 1 32 1 32 af98113bc3c6cc0af4769450d5375b5e711bb097c477a9cbffbced1704b723b5",
  " 1 1 0 1 0  1 1 0 1 0 1 0 ",
  " 1 1 7 1 7 e9613e04ec80ab 1 1 0 1 7 1 7 e9613e04ec80ab",
  " 1 1 200 1 200 331385547e0539354886e176d7266506ed771ed491559f9652100c3532792073e19eec02a3ffcac3448bf11ea3a431ae931ee58b8c8173c9be76900dba4ac898a9b0a33bc46bafac3d757b80f806e5aabb90f1224073678d0c09dca07fff84c7480ad5381d66f0a3f8d5c2e34622e74813f56e7e66c3d61173c15fa48bbf52eb190890847550bb9e797d114112f83de1ede6b96956ac70d921cc75e879a90eef46ee51700234ae067dd823f0a2a8e83a9a613bf22a075151c2e834671a6616f05db6c3e2e06d4042 1 1 0 1 200 1 200 331385547e0539354886e176d7266506ed771ed491559f9652100c3532792073e19eec02a3ffcac3448bf11ea3a431ae931ee58b8c8173c9be76900dba4ac898a9b0a33bc46bafac3d757b80f806e5aabb90f1224073678d0c09dca07fff84c7480ad5381d66f0a3f8d5c2e34622e74813f56e7e66c3d61173c15fa48bbf52eb190890847550bb9e797d114112f83de1ede6b96956ac70d921cc75e879a90eef46ee51700234ae067dd823f0a2a8e83a9a613bf22a075151c2e834671a6616f05db6c3e2e06d4042",
  " 0 (1C8000D9)",
  " 1 1 32 1 32 8dc799afed1ef4478170c60dc273ee1727a775d103793c2cbc5748114f7b9478 1 1 0 1 32 1 32 8dc799afed1ef4478170c60dc273ee1727a775d103793c2cbc5748114f7b9478",
  " 1 1 32 1 32 af98113bc3c6cc0af4769450d5375b5e711bb097c477a9cbffbced1704b723b5 1 1 0 1 32 1 32 af98113bc3c6cc0af4769450d5375b5e711bb097c477a9cbffbced1704b723b5",
  " 1 1 32 1 32 84e1181a805bae5747863b2d8206aa6c0320d6cbbe89db9d03181fe6d92a0e21 1 1 0 1 32 1 32 84e1181a805bae5747863b2d8206aa6c0320d6cbbe89db9d03181fe6d92a0e21",
  " 0 (1C80006F)",
  " 1 1 32 1 32 d03dd4afa30983c1b0d6b7e341236850a8febdc33a274d4474069760fbc8be76 1 1 0 1 32 1 32 d03dd4afa30983c1b0d6b7e341236850a8febdc33a274d4474069760fbc8be76",
  " 1 1 32 1 32 2f15f83e5c384eb8a5917d5083110f8ea96d0e5cb4cbf8f3c683c08fac051c83 1 1 0 1 32 1 32 2f15f83e5c384eb8a5917d5083110f8ea96d0e5cb4cbf8f3c683c08fac051c83",
  " 1 1 32 1 32 1d9a59f957de6f82594c51602376085a41bfd62e65b2d3e1ecc67d335e4613bf 1 1 0 1 32 1 32 1d9a59f957de6f82594c51602376085a41bfd62e65b2d3e1ecc67d335e4613bf",
  " 0 (1C800069)",
  " 0 1 32 0 0 1 1 1 9 1 9 4d3bd2c1fc7313cf3f 9 0 0 1 1 9 1 9 4d3bd2c1fc7313cf3f 0 0 (1C800072) (030000BD) (030000BD) (07800081) (0780007E)",
  " KMAC-256 0 (1C800069)",
  " 0 (1C800069)",
  " 1 1 64 1 64 af5ebb84f0eb997bd71157efecce2840a96b0f392a361eed77c394ab311f28b45de8e554eb0ff8c76571d6300ed4e2b01c875f4ab74623d8e4af12731b7f635d 1 1 0 1 64 1 64 af5ebb84f0eb997bd71157efecce2840a96b0f392a361eed77c394ab311f28b45de8e554eb0ff8c76571d6300ed4e2b01c875f4ab74623d8e4af12731b7f635d",
  " 1 1 0 1 0  1 1 0 1 0 1 0 ",
  " 1 1 7 1 7 b3e579a8ec9c41 1 1 0 1 7 1 7 b3e579a8ec9c41",
  " 1 1 200 1 200 bcbd2beca47195e53363ecbbe22c6b945c0dca0583bb9dcfa257df5cd3a7f0ab375c2f8ef96b118b7d84db8f67cb487353f6ecc5402894360fdda6d777397fface5c3a376684730e2a492b43fab8752f841e80d4e8e6a60bf36809839b323c6ce4c03ebcc7b2b52e48634412ce09f2286e6bf4a0446a8e0e21fef3f4cc1ebc7fa95a5bb682343883f2118aa12f09feadba135e55904bc6641ac962573c9f9c3b20b1cd945f6eef4e40257b75a5e2605a0173981bc7a12a891c5a5d8adbf5677a9666b07814e027a9 1 1 0 1 200 1 200 bcbd2beca47195e53363ecbbe22c6b945c0dca0583bb9dcfa257df5cd3a7f0ab375c2f8ef96b118b7d84db8f67cb487353f6ecc5402894360fdda6d777397fface5c3a376684730e2a492b43fab8752f841e80d4e8e6a60bf36809839b323c6ce4c03ebcc7b2b52e48634412ce09f2286e6bf4a0446a8e0e21fef3f4cc1ebc7fa95a5bb682343883f2118aa12f09feadba135e55904bc6641ac962573c9f9c3b20b1cd945f6eef4e40257b75a5e2605a0173981bc7a12a891c5a5d8adbf5677a9666b07814e027a9",
  " 0 (1C8000D9)",
  " 1 1 64 1 64 0436f18a4ca7a2f174080714b2158ee7cf0990e41c0205e3562025f43a45192d489f2062d6c9d5f5578a7a8c8823aa2f59486e0ad2622168131f98097930d4f2 1 1 0 1 64 1 64 0436f18a4ca7a2f174080714b2158ee7cf0990e41c0205e3562025f43a45192d489f2062d6c9d5f5578a7a8c8823aa2f59486e0ad2622168131f98097930d4f2",
  " 1 1 64 1 64 af5ebb84f0eb997bd71157efecce2840a96b0f392a361eed77c394ab311f28b45de8e554eb0ff8c76571d6300ed4e2b01c875f4ab74623d8e4af12731b7f635d 1 1 0 1 64 1 64 af5ebb84f0eb997bd71157efecce2840a96b0f392a361eed77c394ab311f28b45de8e554eb0ff8c76571d6300ed4e2b01c875f4ab74623d8e4af12731b7f635d",
  " 1 1 64 1 64 0d771772e6ffd5ed59f22297940421e5041755a4a8ac70ea6e439740ae8f28fc471bb914cdea0a85ea1a28c3685dd875af1e4c671a033e37733d0c456badecf4 1 1 0 1 64 1 64 0d771772e6ffd5ed59f22297940421e5041755a4a8ac70ea6e439740ae8f28fc471bb914cdea0a85ea1a28c3685dd875af1e4c671a033e37733d0c456badecf4",
  " 0 (1C80006F)",
  " 1 1 64 1 64 a2ac56537c65af20ea04e463c91e92089161a22345b84913523ad729cfa860cae74c8abe20603434916a12077e24c32b63e9cd60bcb673d287a4eb0c476c8ebe 1 1 0 1 64 1 64 a2ac56537c65af20ea04e463c91e92089161a22345b84913523ad729cfa860cae74c8abe20603434916a12077e24c32b63e9cd60bcb673d287a4eb0c476c8ebe",
  " 1 1 64 1 64 39911ee4c92d02daa4ee16ea9fb10f8a8a7f0d39fd84a6f30ab3dd54e1acd2bb1f71f2049fe18136108f480b9be3335c827e40e5e0e64888a2fc188f7da72909 1 1 0 1 64 1 64 39911ee4c92d02daa4ee16ea9fb10f8a8a7f0d39fd84a6f30ab3dd54e1acd2bb1f71f2049fe18136108f480b9be3335c827e40e5e0e64888a2fc188f7da72909",
  " 1 1 64 1 64 1064ffd16bc6671e0321e61be270a9818b82549f8a330c2cf6fac006ab433f665f30b34b24401ef56eb73410b90d6e46e762cac2c9a575af5583f3fc454900df 1 1 0 1 64 1 64 1064ffd16bc6671e0321e61be270a9818b82549f8a330c2cf6fac006ab433f665f30b34b24401ef56eb73410b90d6e46e762cac2c9a575af5583f3fc454900df",
  " 0 (1C800069)",
  " 0 1 64 0 0 1 1 1 9 1 9 621f6cc7d0b31dc45a 9 0 0 1 1 9 1 9 621f6cc7d0b31dc45a 0 0 (1C800072) (030000BD) (030000BD) (07800081) (0780007E)",
  " BLAKE2BMAC 0 (1C800069)",
  " 1 1 64 1 64 64ba1a1401f4d8efbd720da7f57914d4fc7b4792b817993a968287b0d38df645f4f93c186cafb946c2eb2817024aa8919f8a940e26d7213b0703f1075c11e83d 1 1 0 1 64 1 64 64ba1a1401f4d8efbd720da7f57914d4fc7b4792b817993a968287b0d38df645f4f93c186cafb946c2eb2817024aa8919f8a940e26d7213b0703f1075c11e83d",
  " 0 (1C800071)",
  " 1 1 1 1 1 f5 1 1 0 1 1 1 1 f5",
  " 1 1 20 1 20 2294dde05cae67121fbd6797ac47d6eaa09011b0 1 1 0 1 20 1 20 2294dde05cae67121fbd6797ac47d6eaa09011b0",
  " 1 1 32 1 32 0bf2add0d3558b97d4cd2e0d59e18ad4ee2809f7b9d6eb00f6cce89174b0e069 1 1 0 1 32 1 32 0bf2add0d3558b97d4cd2e0d59e18ad4ee2809f7b9d6eb00f6cce89174b0e069",
  " 0 (1C800071)",
  " 1 1 64 1 64 3e3e5dd0998024c21ae87e1be8e890ebec204221b4db07f904e95c65a6e8843c1fb1df09b697791035eb9b413cc54ea1eddb6d87950575072d5c0521ecdad06d 1 1 0 1 64 1 64 3e3e5dd0998024c21ae87e1be8e890ebec204221b4db07f904e95c65a6e8843c1fb1df09b697791035eb9b413cc54ea1eddb6d87950575072d5c0521ecdad06d",
  " 1 1 64 1 64 795d460012e034ed3918d271e9347575e930c212228f2eb1579ae3fd80a82d46d4e64a8b0461b8183a5227153a62f4c87bcfef62d814638c5a6e3b33e752e041 1 1 0 1 64 1 64 795d460012e034ed3918d271e9347575e930c212228f2eb1579ae3fd80a82d46d4e64a8b0461b8183a5227153a62f4c87bcfef62d814638c5a6e3b33e752e041",
  " 1 1 64 1 64 11c93f7fb22789031dc7090f122d77cdb59e62e45b9d9f599cc1f16279e031ebd8d536e5e5a8fc2aca95df98c4987436c388bd093c07eee1e6d3862ba4fb1dcc 1 1 0 1 64 1 64 11c93f7fb22789031dc7090f122d77cdb59e62e45b9d9f599cc1f16279e031ebd8d536e5e5a8fc2aca95df98c4987436c388bd093c07eee1e6d3862ba4fb1dcc",
  " 0 (1C800070)",
  " 0 (1C80006F)",
  " 0 (07800081) (1C800071)",
  " 1 1 64 1 64 6c8182adc20ad685fff05ebab4b6770ef3321fc71b0328ec92cb6449008ad15a3e6b23df77b563c21fb929e32cc94c8712ad55491bebf74f1e3271015e5215f8 1 1 0 1 64 1 64 6c8182adc20ad685fff05ebab4b6770ef3321fc71b0328ec92cb6449008ad15a3e6b23df77b563c21fb929e32cc94c8712ad55491bebf74f1e3271015e5215f8",
  " 1 1 64 1 64 abde5d70e9584e81561d18f3f1f6ef071ae056ba8293dc220551615c513a8279de26a583daf5e949de34075a8d30d511aee2132a7119aece299bbe5a759f988b 1 1 0 1 64 1 64 abde5d70e9584e81561d18f3f1f6ef071ae056ba8293dc220551615c513a8279de26a583daf5e949de34075a8d30d511aee2132a7119aece299bbe5a759f988b",
  " 1 1 64 1 64 44ec07939abff4e3fea437f6001dd9875ced1ba9c8c10c6f40719258e34db00d73a405d66f7286f345f06ed076d3cd043f58cc0a0da7b4ec30577fff87824a0d 1 1 0 1 64 1 64 44ec07939abff4e3fea437f6001dd9875ced1ba9c8c10c6f40719258e34db00d73a405d66f7286f345f06ed076d3cd043f58cc0a0da7b4ec30577fff87824a0d",
  " 0 (1C800069)",
  " 1 0 1 1 1 1 64 1 64 eb9262538613b4a767fb60542924beeaf78f6d0e1b95f40282198e60551425143cd027d99fa0da10678d958dc49b8c4ba5532c4d27ba886e25a0a7aa35c8af29 1 1 64 1 64 a6fe1b08d4bba1cf961cb1cb89ab1b94fb0c0f2044b4276ae028fe78fc5f902587c8986f51d9725b1e5ed4a68b1a945273005839d64476d561c2e72c4cda37f4 (1C800072)",
  " BLAKE2SMAC 0 (1C800069)",
  " 1 1 32 1 32 84afd43d6a45b8e884d8e0700609d136f8daafa2ce3604f52586d968ccb04c07 1 1 0 1 32 1 32 84afd43d6a45b8e884d8e0700609d136f8daafa2ce3604f52586d968ccb04c07",
  " 0 (1C800071)",
  " 1 1 1 1 1 04 1 1 0 1 1 1 1 04",
  " 1 1 20 1 20 bbb0ec003d9904d5b5113a5b167244077877fe3c 1 1 0 1 20 1 20 bbb0ec003d9904d5b5113a5b167244077877fe3c",
  " 1 1 32 1 32 84afd43d6a45b8e884d8e0700609d136f8daafa2ce3604f52586d968ccb04c07 1 1 0 1 32 1 32 84afd43d6a45b8e884d8e0700609d136f8daafa2ce3604f52586d968ccb04c07",
  " 0 (1C800071)",
  " 1 1 32 1 32 97c3498aab52da29f1f6f13465b8221e81d8d55539df44b7fcfded36a38b0beb 1 1 0 1 32 1 32 97c3498aab52da29f1f6f13465b8221e81d8d55539df44b7fcfded36a38b0beb",
  " 1 1 32 1 32 8e8511524e9e5237a0a9f98616e1e5de3114eefece1c0b99aab41d89de21c3c3 1 1 0 1 32 1 32 8e8511524e9e5237a0a9f98616e1e5de3114eefece1c0b99aab41d89de21c3c3",
  " 0 (1C800070)",
  " 0 (1C800070)",
  " 0 (1C80006F)",
  " 0 (07800081) (1C800071)",
  " 1 1 32 1 32 d5d20e86389553d1bea8f67f1a3eed8fa34b71346f0f8dd76a4cd2c7c87a4469 1 1 0 1 32 1 32 d5d20e86389553d1bea8f67f1a3eed8fa34b71346f0f8dd76a4cd2c7c87a4469",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 1 0 1 1 1 1 32 1 32 9bf562b1c289296183e194bdceda201d0d6e082eb527ad47720096f08f64792d 1 1 32 1 32 195d89c39b61554e96dd3c0c073a626e95f25c01901c441b72fc956b7cea31d9 (1C800072)",
  " POLY1305 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 1 1 16 1 16 70777e858c939aa1a8afb6bdc4cbd2d9 1 1 0 1 16 1 16 70777e858c939aa1a8afb6bdc4cbd2d9",
  " 1 1 16 1 16 7a0aacfddd9032e44117b91ab79d3f01 1 1 0 1 16 1 16 7a0aacfddd9032e44117b91ab79d3f01",
  " 1 1 16 1 16 57bfa18447dd44a73b730f0bc9f9e547 1 1 0 1 16 1 16 57bfa18447dd44a73b730f0bc9f9e547",
  " 1 1 16 1 16 d917096518816f975762c12830345b59 1 1 0 1 16 1 16 d917096518816f975762c12830345b59",
  " 1 1 16 1 16 70e40596d0228b49ff760e34ed89bcef 1 1 0 1 16 1 16 70e40596d0228b49ff760e34ed89bcef",
  " 1 1 16 1 16 77f37e628e451a1898a6ed4d0751a38b 1 1 0 1 16 1 16 77f37e628e451a1898a6ed4d0751a38b",
  " 1 1 16 1 16 06ce027193f98cdaae7e6546abd33baf 1 1 0 1 16 1 16 06ce027193f98cdaae7e6546abd33baf",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 (1C800069)",
  " 0 1 16 0 1 1 1 0 1 16 1 16 5b8a4f53229ad564ff650a7db67ca9b2 0 (1C800072) (1C800072)",
  " SIPHASH 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0 (0780007D)",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0 (0780007D)",
  " 1 1 16 1 16 b1e9ce66340094f65322b330604ff2cd 1 1 0 1 16 1 16 b1e9ce66340094f65322b330604ff2cd",
  " 1 1 8 1 8 2c738911159b9d49 1 1 0 1 8 1 8 2c738911159b9d49",
  " 1 1 16 1 16 e6ade7790d67fa8ea89e6f01af71754c 1 1 0 1 16 1 16 e6ade7790d67fa8ea89e6f01af71754c",
  " 1 1 16 1 16 04e9b6ad6e28475e88a45b55294837b4 1 1 0 1 16 1 16 04e9b6ad6e28475e88a45b55294837b4",
  " 0",
  " 1 1 16 1 16 d34a272b20db8551fc38215bd0a7e8b7 1 1 0 1 16 1 16 d34a272b20db8551fc38215bd0a7e8b7",
  " 1 1 16 1 16 cf9e378a70f6cc038cb3491af1efb721 1 1 0 1 16 1 16 cf9e378a70f6cc038cb3491af1efb721",
  " 0 (0780007D)",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0",
  " 0 (0780007D)",
  " 1 0 0 1 1 0 0 1 8 0 1 1 8 1 8 751f1d1d34e3f24d 8 1 8 751f1d1d34e3f24d 1 8 1 8 6d4d994329efc1a6 1 1 16 1 16 5114df997710f3a2e22cdb3906b85b19",
  " HMAC /6 0",
  " /6 0",
  " /2 0",
  " /6 0",
  " /3 0 0 (0300009F) (0300009F)",
  " /2 0",
  " /4 0",
  " /0 1",
  " /4 0",
  " /5 1",
  " /6 1",
  " /0 1",
  " /7 1",
  " /5 1",
  " HMAC /2 0",
  " /2 0",
  " /4 0",
  " /5 0",
  " /2 0",
  " /0 1",
  " /5 1",
  " /2 1",
  " /0 1",
  " /6 1",
  " /6 1",
  " /4 0",
  " /5 1",
  " /3 32 1 32 5be4b529fb65d8116b08ea9d296e5086608f955cf5897929fd0d98bd17ffa60b",
  " HMAC /0 1",
  " /1 1",
  " /6 1",
  " /1 1",
  " /2 1",
  " /1 1",
  " /6 1",
  " /6 1",
  " /5 1",
  " /0 1",
  " /2 1",
  " /6 1",
  " /3 32 1 32 e5845eb5824487824a346095ae9ca012e1c3cf4bcf838de52c44b3c8263ed5e1",
  " /6 0 (030000BD)",
  " HMAC /0 1",
  " /1 1",
  " /0 1",
  " /3 32 1 32 53a6a29f840f4ab6e3a1175f748a006ce281eb66a12f28153ec240a6fe88cccd",
  " /1 1",
  " /4 0",
  " /5 1",
  " /6 1",
  " /3 32 1 32 a06c14bc17ce0b7add2c2b7e43277fbc2f3157b1455761cea6e47c8eb89c04bf",
  " /7 0 (030000BD)",
  " /4 0",
  " /6 0 (030000BD)",
  " /5 0 (030000BD)",
  " /7 0 (030000BD)",
  " HMAC /1 1",
  " /1 1",
  " /7 1",
  " /2 1",
  " /6 1",
  " /2 1",
  " /3 32 1 32 cc516651330edce4cc9ed44d80c5d8f12ade4422c5b443e6efb47d213c5463c5",
  " /1 1",
  " /0 1",
  " /5 1",
  " /5 1",
  " /1 1",
  " /1 1",
  " /6 1",
  " HMAC /4 0",
  " /1 1",
  " /2 1",
  " /6 1",
  " /6 1",
  " /4 0",
  " /0 1",
  " /6 1",
  " /5 1",
  " /4 0",
  " /1 1",
  " /1 1",
  " /2 1",
  " /5 1",
  " HMAC /4 0",
  " /3 0 0 (0300009F) (0300009F)",
  " /7 0",
  " /2 0",
  " /2 0",
  " /1 1",
  " /7 1",
  " /1 1",
  " /3 32 1 32 886f325bf5586249324e586764264d1dc8ae3103e747092a1444f0644bb107e2",
  " /6 0 (030000BD)",
  " /5 0 (030000BD)",
  " /4 0",
  " /2 1",
  " /7 1",
  " HMAC /5 0",
  " /1 1",
  " /5 1",
  " /2 1",
  " /4 0",
  " /3 32 1 32 1c2da4810a8d33aeb8cf631ca5cee271ebd6b7c7d950eb8c3085dbce64ae5e3a",
  " /4 0",
  " /0 1",
  " /5 1",
  " /7 1",
  " /4 0",
  " /1 1",
  " /6 1",
  " /6 1",
  " HMAC /3 0 0 (0300009F) (0300009F)",
  " /5 0",
  " /7 0",
  " /1 1",
  " /1 1",
  " /2 1",
  " /2 1",
  " /7 1",
  " /7 1",
  " /5 1",
  " /7 1",
  " /0 1",
  " /1 1",
  " /2 1",
  " HMAC /7 0",
  " /3 0 0 (0300009F) (0300009F)",
  " /7 0",
  " /5 0",
  " /7 0",
  " /3 0 0 (0300009F) (0300009F)",
  " /7 0",
  " /6 0",
  " /7 0",
  " /1 1",
  " /2 1",
  " /3 32 1 32 a802adb728c8474b1794db1c5cd56b39e637566f2c54951472c776885a710e52",
  " /0 1",
  " /3 32 1 32 84ec450f5ab81571bd2ffcb010a60d3e30eca1e719d74be31c46e3df99bea573",
  " HMAC /3 0 0 (0300009F) (0300009F)",
  " /7 0",
  " /1 1",
  " /3 32 1 32 d02a48ebc96a1dc34206328101f509c4a8915b3e450bcf2200c5139bc2f7984f",
  " /6 0 (030000BD)",
  " /6 0 (030000BD)",
  " /4 0",
  " /2 1",
  " /6 1",
  " /1 1",
  " /4 0",
  " /4 0",
  " /5 1",
  " /5 1",
  " HMAC /7 0",
  " /1 1",
  " /2 1",
  " /2 1",
  " /5 1",
  " /4 0",
  " /3 32 1 32 fb14249897a888c3afbea5d33f7dcd0ecc13e05038ff5ab3b0e1907d30b061f2",
  " /1 1",
  " /7 1",
  " /5 1",
  " /1 1",
  " /7 1",
  " /1 1",
  " /6 1",
  " CMAC /4 1",
  " /6 0",
  " /2 0",
  " /2 0",
  " /3 0 0",
  " /0 0 (03000082)",
  " /5",
  " /3",
  " /5",
  " /7",
  " /5",
  " /6",
  " /1 0 (03000082)",
  " /0 0 (03000082)",
  " CMAC /6 0",
  " /0 0 (03000082)",
  " /1 0 (03000082)",
  " /7 0",
  " /1 0 (03000082)",
  " /4 1",
  " /7 0",
  " /1 0 (03000082)",
  " /2 0",
  " /7 0",
  " /1 0 (03000082)",
  " /7 0",
  " /2 0",
  " /1 0 (03000082)",
  " CMAC /3 0 0",
  " /6",
  " /6",
  " /7",
  " /4 1",
  " /7",
  " /6",
  " /4 1",
  " /1 1",
  " /7 1",
  " /7 1",
  " /1 0 (03000082)",
  " /1 1",
  " /7 1",
  " CMAC /6 0",
  " /0 0 (03000082)",
  " /2 0",
  " /4 1",
  " /1 1",
  " /0 0 (03000082)",
  " /2 0",
  " /0 1",
  " /7 1",
  " /2 1",
  " /3 16 1 16 8ff0fa3262bfc2a42fc736be96a11053",
  " /4 0",
  " /2 1",
  " /1 1",
  " CMAC /4 1",
  " /1 1",
  " /7 1",
  " /6 1",
  " /6 1",
  " /5 1",
  " /0 1",
  " /0 1",
  " /6 1",
  " /6 1",
  " /5 1",
  " /7 1",
  " /6 1",
  " /0 0 (03000082)",
  " CMAC /4 1",
  " /1 1",
  " /2 1",
  " /4 0",
  " /1 1",
  " /2 1",
  " /7 1",
  " /6 1",
  " /4 0",
  " /4 0",
  " /7 1",
  " /4 0",
  " /3 16 1 16 0a896bb0fdfa165c0ac63a9b740b62c6",
  " /3",
  " CMAC /3 0 0",
  " /3",
  " /1 1",
  " /5 1",
  " /2 1",
  " /5 1",
  " /3 16 1 16 a65f8a8c96e8e69bc742212943156a3a",
  " /1 1",
  " /3 16 1 16 71b63982f4b7f7257ebb06620c9cfdb2",
  " /0 1",
  " /0 1",
  " /1 1",
  " /1 1",
  " /3 16 1 16 903c2c8bae2ab520a1386aaa3a954eb4",
  " CMAC /4 1",
  " /7 0",
  " /7 0",
  " /0 1",
  " /7 1",
  " /4 0",
  " /2 1",
  " /2 1",
  " /6 1",
  " /3 16 1 16 ca46b0fffb7d311f2521821f657bf687",
  " /1 1",
  " /2 1",
  " /6 1",
  " /5 1",
  " CMAC /1 1",
  " /6 1",
  " /0 1",
  " /0 1",
  " /7 1",
  " /7 1",
  " /1 1",
  " /4 0",
  " /4 0",
  " /5 1",
  " /6 1",
  " /0 1",
  " /1 1",
  " /1 0 (03000082)",
  " CMAC /1 1",
  " /0 0 (03000082)",
  " /6 0",
  " /1 1",
  " /1 1",
  " /0 1",
  " /3 16 1 16 773b75c29bd274e1f1aad481ebaa7893",
  " /5",
  " /2 1",
  " /3 16 1 16 773b75c29bd274e1f1aad481ebaa7893",
  " /2 1",
  " /1 1",
  " /6 1",
  " /7 1",
  " CMAC /1 1",
  " /4 0",
  " /7 1",
  " /2 1",
  " /2 1",
  " /1 0 (03000082)",
  " /3 16 0",
  " /6",
  " /4 1",
  " /0 1",
  " /0 1",
  " /1 0 (03000082)",
  " /5 0",
  " /2 0",
  " CMAC /5 0",
  " /1 1",
  " /2 1",
  " /1 1",
  " /0 1",
  " /6 1",
  " /0 1",
  " /6 1",
  " /5 1",
  " /5 1",
  " /1 1",
  " /1 1",
  " /4 0",
  " /6 1",
  " CMAC /6 0",
  " /3 0 0",
  " /4 1",
  " /6",
  " /3",
  " /2 0",
  " /1 0 (03000082)",
  " /7",
  " /5",
  " /1 1",
  " /7 1",
  " /6 1",
  " /6 1",
  " /2 1",
  " CMAC /2 0",
  " /7 0",
  " /3 0 0",
  " /1 1",
  " /5 1",
  " /6 1",
  " /2 1",
  " /3 16 1 16 af0b3136e26acbb294ac8a9e566315da",
  " /7",
  " /7",
  " /1 1",
  " /2 1",
  " /6 1",
  " /6 1",
  " GMAC /2 0 (03000083)",
  " /2 0 (03000083)",
  " /3 16 0 (03000083)",
  " /3 16 0 (03000083)",
  " /1 0 (1C800069)",
  " /2 1",
  " /0 1",
  " /5 1",
  " /0 1",
  " /3 16 1 16 3d8fb89bf9e3d9a90379a4d0b80d3a7a",
  " /1 1",
  " /5 1",
  " /0 1",
  " /7 1",
  " GMAC /2 0 (03000083)",
  " /6 0 (03000083)",
  " /5 0 (03000083)",
  " /7 0 (03000083)",
  " /7 0 (03000083)",
  " /7 0 (03000083)",
  " /3 16 0 (03000083)",
  " /6 1",
  " /0 1",
  " /7 1",
  " /0 1",
  " /5 1",
  " /1 1",
  " /1 0 (1C800069)",
  " GMAC /0 1",
  " /6 1",
  " /2 1",
  " /7 1",
  " /2 1",
  " /3 16 1 16 7d2d48c91ed218d0c6bb6151cc1749df",
  " /4 0",
  " /2 1",
  " /4 0",
  " /3 16 0",
  " /0 1",
  " /1 0 (1C800069)",
  " /0 1",
  " /7 1",
  " GMAC /3 16 0 (03000094)",
  " /0 1",
  " /0 0 (1C800069)",
  " /7 0 (1C800066)",
  " /2 1",
  " /0 1",
  " /1 1",
  " /2 1",
  " /1 1",
  " /7 1",
  " /1 1",
  " /2 1",
  " /3 16 1 16 abb61980eabef064d413d364af6a1858",
  " /0 1",
  " GMAC /0 1",
  " /7 1",
  " /0 0 (1C800069)",
  " /3 16 0",
  " /1 1",
  " /0 1",
  " /1 1",
  " /4 0",
  " /1 1",
  " /7 1",
  " /1 1",
  " /1 1",
  " /0 1",
  " /5 1",
  " GMAC /5 0 (03000094)",
  " /0 1",
  " /0 1",
  " /3 16 1 16 c0ddc5d45927a5f5b574dbec10f86888",
  " /2 1",
  " /0 1",
  " /0 0 (1C800069)",
  " /4 0",
  " /1 1",
  " /6 1",
  " /6 1",
  " /7 1",
  " /5 1",
  " /4 0",
  " GMAC /2 0 (03000083)",
  " /4 1 (0300006F)",
  " /4 1 (0300006F)",
  " /2 0 (03000083)",
  " /3 16 0 (03000083)",
  " /5 0 (03000083)",
  " /6 0 (03000083)",
  " /1 1",
  " /2 1",
  " /3 16 1 16 b3949caf4dc288b86b3b60e4b3b09ab3",
  " /4 0",
  " /5 0 (1C800066)",
  " /0 1",
  " /5 1",
  " GMAC /4 1 (0300006F)",
  " /6 0 (03000094)",
  " /0 1",
  " /6 1",
  " /2 1",
  " /5 1",
  " /0 1",
  " /5 1",
  " /3 16 1 16 538b30f60aa7e67c8eed612438943b1c",
  " /7 0 (1C800066)",
  " /1 1",
  " /6 1",
  " /0 1",
  " /3 16 1 16 5d2d1fee8ad85268fce4f3651ed9fea9",
  " GMAC /3 16 0 (03000094)",
  " /6 1",
  " /7 0 (03000094)",
  " /6 0 (03000094)",
  " /3 16 0 (03000094)",
  " /6 0 (03000094)",
  " /2 0 (03000083)",
  " /4 1 (0300006F)",
  " /3 16 0 (03000083)",
  " /3 16 0 (03000083)",
  " /1 1",
  " /3 16 1 16 3717bb22ffa73add6e35b86864ac354e",
  " /0 1",
  " /5 1",
  " GMAC /7 0 (03000094)",
  " /3 16 0 (03000094)",
  " /4 1 (0300006F)",
  " /0 0 (1C800069)",
  " /7 0 (1C800066)",
  " /5 0 (1C800066)",
  " /3 16 0",
  " /6 0 (1C800066)",
  " /5 0 (1C800066)",
  " /0 0 (1C800069)",
  " /7 0 (1C800066)",
  " /1 1",
  " /2 1",
  " /1 1",
  " GMAC /0 0 (1C800069)",
  " /1 0 (1C800069)",
  " /1 1",
  " /5 1",
  " /2 1",
  " /0 1",
  " /2 1",
  " /0 1",
  " /6 1",
  " /2 1",
  " /4 0",
  " /2 1",
  " /0 1",
  " /0 1",
  " GMAC /6 0 (03000094)",
  " /4 1 (0300006F)",
  " /7 0 (03000094)",
  " /3 16 0 (03000094)",
  " /0 1",
  " /5 1",
  " /6 1",
  " /6 1",
  " /6 1",
  " /7 1",
  " /7 1",
  " /4 0",
  " /4 0",
  " /7 1",
  " KMAC-256 /2 0 (1C800072)",
  " /3 64 0",
  " /7 0",
  " /0 1",
  " /1 1",
  " /4 0",
  " /3 64 1 64 dad75a3b4d2bdf1cad619679b6788d9d40a271c6638b992978dedb1945197bf6e0633f09b441fbdc172472aa2e47f7627b92e81c30f7027ea2f058d3ca788c30",
  " /4 0",
  " /2 1",
  " /5 1",
  " /7 1",
  " /4 0",
  " /1 1",
  " /1 1",
  " KMAC-256 /6 0",
  " /0 1",
  " /0 1",
  " /7 1",
  " /7 1",
  " /3 64 1 64 5a38a44f84ce82675e96ba1dd9c8784550a14ac68b5c4dd4174a935a0b70ee0029d9b7ac6baba9d792b2bc7fb454dd7c6499217a8f5947130c802fe2ebedcc18",
  " /4 0",
  " /4 0",
  " /5 0 (030000BD)",
  " /7 0 (030000BD)",
  " /5 0 (030000BD)",
  " /1 1",
  " /1 1",
  " /4 0",
  " KMAC-256 /7 0",
  " /7 0",
  " /5 0",
  " /3 64 0",
  " /7 0",
  " /6 0",
  " /7 0",
  " /0 1",
  " /2 1",
  " /1 1",
  " /2 1",
  " /1 1",
  " /0 1",
  " /6 1",
  " KMAC-256 /2 0 (1C800072)",
  " /7 0",
  " /7 0",
  " /5 0",
  " /6 0",
  " /5 0",
  " /5 0",
  " /6 0",
  " /4 0",
  " /4 0",
  " /4 0",
  " /3 64 0",
  " /7 0",
  " /6 0",
  " KMAC-256 /2 0 (1C800072)",
  " /7 0",
  " /4 0",
  " /5 0",
  " /5 0",
  " /4 0",
  " /3 64 0",
  " /6 0",
  " /7 0",
  " /5 0",
  " /7 0",
  " /6 0",
  " /3 64 0",
  " /6 0",
  " KMAC-256 /0 1",
  " /4 0",
  " /5 1",
  " /6 1",
  " /1 1",
  " /0 1",
  " /0 1",
  " /1 1",
  " /2 1",
  " /6 1",
  " /6 1",
  " /2 1",
  " /3 64 1 64 8bf60c27798edd2002762f4f3e7ab206205b855696c2608e3aa01d3d49b4817d269ae178402e4a877d3b2f138ec87c52a6e67cc1c465de2e9632f9db1f9fbfc7",
  " /6 0 (030000BD)",
  " KMAC-256 /7 0",
  " /7 0",
  " /7 0",
  " /0 1",
  " /1 1",
  " /6 1",
  " /7 1",
  " /2 1",
  " /1 1",
  " /7 1",
  " /1 1",
  " /4 0",
  " /2 1",
  " /1 1",
  " KMAC-256 /0 1",
  " /2 1",
  " /2 1",
  " /3 64 1 64 4d33d06247615866a365fa04fa82a74325be22a39ca4cae1b19ad3fe530f86b3a4080514d09f6695ecd80fa5d358325613a177fefdb3233560a3e82f5560eb6c",
  " /5 0 (030000BD)",
  " /5 0 (030000BD)",
  " /0 1",
  " /2 1",
  " /1 1",
  " /3 64 1 64 6055299b720778fcaccfef19b5de7aff4fe7a01eb25ae9357bf6d7da3acaf531fcf5e4e5d6abc935b8ff80f1cd4cf3a55c22aa0bdd1d73b3fabcaa0b36126ea4",
  " /6 0 (030000BD)",
  " /3 64 0 (030000BD)",
  " /5 0 (030000BD)",
  " /2 1",
  " BLAKE2SMAC /6 1",
  " /4 0",
  " /4 0",
  " /1 1",
  " /4 0",
  " /4 0",
  " /1 1",
  " /5 1",
  " /4 0",
  " /2 1",
  " /6 1",
  " /6 1",
  " /5 1",
  " /6 1",
  " BLAKE2SMAC /3 32 1 32 0000000000000000000000000000000000000000000000000000000000000000",
  " /4 0",
  " /2 0 (1C800072)",
  " /0 1",
  " /5 1",
  " /1 1",
  " /1 1",
  " /5 1",
  " /3 32 1 32 5f2b20e9fa909765642e3c52d7b58e4b1e785c40b7038dcbb33d7cc8b99f6cae",
  " /0 1",
  " /1 1",
  " /1 1",
  " /1 1",
  " /7 1",
  " BLAKE2SMAC /2 0 (1C800072)",
  " /6 1",
  " /7 1",
  " /2 0 (1C800072)",
  " /4 0",
  " /6 1",
  " /5 1",
  " /5 1",
  " /3 32 1 32 0000000000000000000000000000000000000000000000000000000000000000",
  " /4 0",
  " /2 0 (1C800072)",
  " /5 1",
  " /1 1",
  " /3 32 1 32 c8572c11a65749d92cbdf9f09bc4f81f6414a3a1a0ffecda10c28871bb65dfd3",
  " BLAKE2SMAC /2 0 (1C800072)",
  " /5 1",
  " /3 32 1 32 0000000000000000000000000000000000000000000000000000000000000000",
  " /4 0",
  " /1 1",
  " /5 1",
  " /5 1",
  " /1 1",
  " /6 1",
  " /0 1",
  " /5 1",
  " /2 1",
  " /1 1",
  " /7 1",
  " BLAKE2SMAC /4 0",
  " /2 0 (1C800072)",
  " /5 1",
  " /4 0",
  " /6 1",
  " /2 0 (1C800072)",
  " /7 1",
  " /7 1",
  " /4 0",
  " /4 0",
  " /1 1",
  " /7 1",
  " /2 1",
  " /1 1",
  " BLAKE2SMAC /6 1",
  " /0 1",
  " /2 1",
  " /2 1",
  " /1 1",
  " /0 1",
  " /5 1",
  " /5 1",
  " /3 32 1 32 f4fc708fe1db538269fdeb7d76ee352eeb3893b305a523ec330fe2d349919149",
  " /3 32 1 32 0000000000000000000000000000000000000000000000000000000000000000",
  " /5 1",
  " /0 1",
  " /6 1",
  " /1 1",
  " BLAKE2SMAC /2 0 (1C800072)",
  " /6 1",
  " /6 1",
  " /4 0",
  " /6 1",
  " /5 1",
  " /0 1",
  " /0 1",
  " /4 0",
  " /1 1",
  " /1 1",
  " /7 1",
  " /6 1",
  " /2 1",
  " BLAKE2SMAC /2 0 (1C800072)",
  " /0 1",
  " /1 1",
  " /0 1",
  " /5 1",
  " /7 1",
  " /3 32 1 32 4773a116dccb21876549c70e3b7a0f9c803292bde7157fa6ef1c9fac3d8b8c27",
  " /6 1",
  " /0 1",
  " /4 0",
  " /5 1",
  " /1 1",
  " /1 1",
  " /2 1",
  " POLY1305 /0 1",
  " /2 1",
  " /7 1",
  " /2 0",
  " /4 0",
  " /5 1",
  " /7 1",
  " /1 1",
  " /6 1",
  " /0 1",
  " /3 16 1 16 e0e7eef5fc030a11181f262d343b4249",
  " /0 1",
  " /2 1",
  " /4 0",
  " POLY1305 /3 16 0 (1C800072)",
  " /1 1",
  " /1 0 (1C800069)",
  " /7 1",
  " /5 1",
  " /6 1",
  " /0 1",
  " /4 0",
  " /3 16 1 16 656c737a81888f969da4abb2b9c0c7ce",
  " /5",
  " /6",
  " /7",
  " /3",
  " /3",
  " POLY1305 /5 0 (1C800072)",
  " /6 0 (1C800072)",
  " /0 1",
  " /7 1",
  " /1 1",
  " /7 1",
  " /2 0",
  " /1 1",
  " /3 16 1 16 81888f969da4abb2b9c0c7ced5dce3ea",
  " /3",
  " /2 0",
  " /2 0",
  " /1 1",
  " /2 1",
  " POLY1305 /5 0 (1C800072)",
  " /3 16 0 (1C800072)",
  " /5",
  " /4 0",
  " /1 1",
  " /0 1",
  " /0 0 (1C800069)",
  " /7 1",
  " /2 0",
  " /6 1",
  " /3 16 1 16 66a9c394a52ef3d9e42ae8cbb521c24f",
  " /0 0 (1C800069)",
  " /0 1",
  " /0 1",
  " POLY1305 /4 0",
  " /6 0 (1C800072)",
  " /2 1",
  " /3 16 0 (1C800072)",
  " /0 1",
  " /0 1",
  " /3 16 1 16 888f969da4abb2b9c0c7ced5dce3eaf1",
  " /1 1",
  " /6 1",
  " /5 1",
  " /2 0",
  " /4 0",
  " /5 1",
  " /4 0",
  " POLY1305 /7 0 (1C800072)",
  " /6 0 (1C800072)",
  " /3 16 0 (1C800072)",
  " /2 1",
  " /3 16 0 (1C800072)",
  " /7",
  " /0 1",
  " /4 0",
  " /0 1",
  " /0 1",
  " /5 1",
  " /1 0 (1C800069)",
  " /3 16 1 16 e5d4d1a253658684f71c90ecc93fa93f",
  " /5",
  " POLY1305 /5 0 (1C800072)",
  " /1 1",
  " /4 0",
  " /7 1",
  " /4 0",
  " /2 0",
  " /0 1",
  " /0 1",
  " /1 1",
  " /4 0",
  " /0 1",
  " /3 16 1 16 a1a8afb6bdc4cbd2d9e0e7eef5fc030a",
  " /3",
  " /4 0",
  " POLY1305 /0 1",
  " /7 1",
  " /5 1",
  " /2 0",
  " /2 0",
  " /5 1",
  " /5 1",
  " /7 1",
  " /5 1",
  " /7 1",
  " /4 0",
  " /6 1",
  " /2 0",
  " /5 1",
  " SIPHASH /4 0",
  " /6 1",
  " /6 1",
  " /1 1",
  " /1 0",
  " /3 16 1 16 728bc582c6b89889a3f852de6748c0c7",
  " /3 16 1 16 728bc582c6b89889a3f852de6748c0c7",
  " /5 1",
  " /0 1",
  " /1 0",
  " /0 0",
  " /5 1",
  " /5 1",
  " /2 1",
  " SIPHASH /0 1",
  " /1 1",
  " /1 0",
  " /2 1",
  " /3 16 1 16 d94f9d7a6606d6a038ea45fc41d90224",
  " /2 1",
  " /3 16 1 16 d94f9d7a6606d6a038ea45fc41d90224",
  " /3 16 1 16 d94f9d7a6606d6a038ea45fc41d90224",
  " /0 1",
  " /6 1",
  " /4 0",
  " /6 1",
  " /4 0",
  " /3 16 1 16 97b3932a8a8ed4963248dbc4533e60b1",
  " SIPHASH /5 1",
  " /5 1",
  " /1 1",
  " /2 1",
  " /7 1",
  " /4 0",
  " /7 1",
  " /6 1",
  " /2 1",
  " /6 1",
  " /7 1",
  " /5 1",
  " /1 1",
  " /7 1",
  " SIPHASH /1 0",
  " /3 0 0",
  " /2 1",
  " /7 1",
  " /2 1",
  " /0 1",
  " /5 1",
  " /5 1",
  " /4 0",
  " /0 1",
  " /7 1",
  " /6 1",
  " /3 16 1 16 efc937bb72f78ae3d8c610c070e6c765",
  " /7 1",
  " SIPHASH /4 0",
  " /2 1",
  " /3 0 0",
  " /3 0 0",
  " /3 0 0",
  " /5 1",
  " /7 1",
  " /2 1",
  " /1 1",
  " /0 1",
  " /5 1",
  " /3 16 1 16 c115cbe5770f50b8c6940d71aace2bc3",
  " /6 1",
  " /7 1",
  " SIPHASH /3 0 0",
  " /2 1",
  " /0 1",
  " /0 1",
  " /5 1",
  " /1 1",
  " /2 1",
  " /3 16 1 16 cb5241e33ba1e87858673f9ffd41f461",
  " /6 1",
  " /1 1",
  " /7 1",
  " /4 0",
  " /0 1",
  " /1 1",
  " SIPHASH /1 1",
  " /1 1",
  " /0 0",
  " /3 16 1 16 5df124a6e195a4027889206e9c079cae",
  " /2 1",
  " /6 1",
  " /6 1",
  " /3 16 1 16 eca9e97dfcf1c1579b820e7dfabbed2b",
  " /7 1",
  " /4 0",
  " /5 1",
  " /7 1",
  " /0 0",
  " /4 0",
  " SIPHASH /6 1",
  " /5 1",
  " /3 0 0",
  " /7 1",
  " /1 1",
  " /3 16 1 16 63d1c046bd391b0e706168fc83a6495f",
  " /3 16 1 16 63d1c046bd391b0e706168fc83a6495f",
  " /0 1",
  " /2 1",
  " /5 1",
  " /2 1",
  " /7 1",
  " /6 1",
  " /6 1"]

/-- spec 021 FR25: what the same calls print here is what they print in the release. -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.CodesTest
