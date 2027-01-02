import NodeHost.Printed

/-! `crates/node-source/tests/openssl/digests.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.DigestsTest

open Node.Cpp

section
variable [Surroundings]

/-- How many bytes a `std::initializer_list<const char *>` has. -/
@[simp] abbrev size_of_std_initializer_list : Nat := 16

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- How many bytes a `std::initializer_list<unsigned long>` has. -/
@[simp] abbrev size_of_std_initializer_list_unsigned_long : Nat := 16

/-- How many bytes a `(anonymous namespace)::Lists::` has. -/
@[simp] abbrev size_of_unnamed_Lists : Nat := 1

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
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit
  /-- `EVP_Digest` -/
  EVP_Digest : Ptr → UInt64 → Ptr → Ptr → Ptr → Ptr → M Int32
  /-- `EVP_DigestFinalXOF` -/
  EVP_DigestFinalXOF : Ptr → Ptr → UInt64 → M Int32
  /-- `EVP_DigestFinal_ex` -/
  EVP_DigestFinal_ex : Ptr → Ptr → Ptr → M Int32
  /-- `EVP_DigestInit_ex` -/
  EVP_DigestInit_ex : Ptr → Ptr → Ptr → M Int32
  /-- `EVP_DigestUpdate` -/
  EVP_DigestUpdate : Ptr → Ptr → UInt64 → M Int32
  /-- `EVP_MD_CTX_copy` -/
  EVP_MD_CTX_copy : Ptr → Ptr → M Int32
  /-- `EVP_MD_CTX_free` -/
  EVP_MD_CTX_free : Ptr → M Unit
  /-- `EVP_MD_CTX_get0_md` -/
  EVP_MD_CTX_get0_md : Ptr → M Ptr
  /-- `EVP_MD_CTX_get_size_ex` -/
  EVP_MD_CTX_get_size_ex : Ptr → M Int32
  /-- `EVP_MD_CTX_new` -/
  EVP_MD_CTX_new : M Ptr
  /-- `EVP_MD_do_all_provided` -/
  EVP_MD_do_all_provided : Ptr → Ptr → Ptr → M Unit
  /-- `EVP_MD_do_all_sorted` -/
  EVP_MD_do_all_sorted : Ptr → Ptr → M Unit
  /-- `EVP_MD_fetch` -/
  EVP_MD_fetch : Ptr → Ptr → Ptr → M Ptr
  /-- `EVP_MD_free` -/
  EVP_MD_free : Ptr → M Unit
  /-- `EVP_MD_get0_name` -/
  EVP_MD_get0_name : Ptr → M Ptr
  /-- `EVP_MD_get0_provider` -/
  EVP_MD_get0_provider : Ptr → M Ptr
  /-- `EVP_MD_get_flags` -/
  EVP_MD_get_flags : Ptr → M UInt64
  /-- `EVP_MD_get_size` -/
  EVP_MD_get_size : Ptr → M Int32
  /-- `EVP_MD_get_type` -/
  EVP_MD_get_type : Ptr → M Int32
  /-- `EVP_MD_is_a` -/
  EVP_MD_is_a : Ptr → Ptr → M Int32
  /-- `EVP_MD_names_do_all` -/
  EVP_MD_names_do_all : Ptr → Ptr → Ptr → M Int32
  /-- `EVP_MD_up_ref` -/
  EVP_MD_up_ref : Ptr → M Int32
  /-- `EVP_default_properties_enable_fips` -/
  EVP_default_properties_enable_fips : Ptr → Int32 → M Int32
  /-- `EVP_default_properties_is_fips_enabled` -/
  EVP_default_properties_is_fips_enabled : Ptr → M Int32
  /-- `EVP_get_digestbyname` -/
  EVP_get_digestbyname : Ptr → M Ptr
  /-- `EVP_md5` -/
  EVP_md5 : M Ptr
  /-- `EVP_md_null` -/
  EVP_md_null : M Ptr
  /-- `EVP_sha1` -/
  EVP_sha1 : M Ptr
  /-- `EVP_sha256` -/
  EVP_sha256 : M Ptr
  /-- `HMAC` -/
  HMAC : Ptr → Ptr → Int32 → Ptr → UInt64 → Ptr → Ptr → M Ptr
  /-- `RAND_status` -/
  RAND_status : M Int32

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
  Node.Cpp.zeros 200,
  Node.Cpp.text 1 "sha256",
  Node.Cpp.text 1 "shake128",
  Node.Cpp.text 1 "SHA2-512/256",
  Node.Cpp.text 1 "nope",
  Node.Cpp.text 1 "keccak-kmac-128",
  Node.Cpp.text 1 "BLAKE2B-512",
  Node.Cpp.text 1 "blake2s-256",
  Node.Cpp.text 1 "null",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 "md4",
  Node.Cpp.text 1 "RSA-SHA256",
  Node.Cpp.text 1 "sha-256",
  Node.Cpp.text 1 "2.16.840.1.101.3.4.2.1",
  Node.Cpp.text 1 "lengths",
  Node.Cpp.text 1 "FIPS",
  Node.Cpp.text 1 "HMAC",
  Node.Cpp.text 1 "key",
  Node.Cpp.text 1 "sha3-256",
  Node.Cpp.text 1 "blake2b512",
  Node.Cpp.text 1 "sm3",
  Node.Cpp.text 1 "KECCAK-KMAC-128",
  Node.Cpp.text 1 "one object",
  Node.Cpp.text 1 "SHA2-256",
  Node.Cpp.text 1 "RSA-SHA1",
  Node.Cpp.text 1 "sizes",
  Node.Cpp.text 1 "NULL",
  Node.Cpp.text 1 "nothing",
  Node.Cpp.text 1 "no digest",
  Node.Cpp.text 1 "a",
  Node.Cpp.text 1 "another",
  Node.Cpp.text 1 "abc",
  Node.Cpp.text 1 "a failed beginning",
  Node.Cpp.text 1 "lengths again",
  Node.Cpp.text 1 "SHAKE128",
  Node.Cpp.text 1 "digest",
  Node.Cpp.text 1 "fetched",
  Node.Cpp.text 1 "MD4",
  Node.Cpp.text 1 "1.2.840.113549.2.4",
  Node.Cpp.text 1 "RSA-MD4",
  Node.Cpp.text 1 "md4WithRSAEncryption",
  Node.Cpp.text 1 "SHAKE-128",
  Node.Cpp.text 1 "is",
  Node.Cpp.text 1 "SHA2-256/192",
  Node.Cpp.text 1 "ssl3-md5",
  Node.Cpp.text 1 "SSL3-MD5",
  Node.Cpp.text 1 "SHA1-2",
  Node.Cpp.text 1 "whirlpool",
  Node.Cpp.text 1 "1.0.10118.3.0.55",
  Node.Cpp.text 1 "UNDEF",
  Node.Cpp.text 1 "Md5-Sha1",
  Node.Cpp.text 1 "RSA-SHA512/256",
  Node.Cpp.text 1 "RSA-SHA2-256",
  Node.Cpp.text 1 "RSA-SHA1-2",
  Node.Cpp.text 1 "name",
  Node.Cpp.text 1 "|%s",
  Node.Cpp.text 1 " init",
  Node.Cpp.text 1 "  update",
  Node.Cpp.text 1 "  final",
  Node.Cpp.text 1 "  again",
  Node.Cpp.text 1 "  at once",
  Node.Cpp.text 1 "  xof",
  Node.Cpp.text 1 "   then",
  Node.Cpp.text 1 "\n",
  Node.Cpp.text 1 ":error:",
  Node.Cpp.text 1 " (%.8s",
  Node.Cpp.text 1 "%s%.*s)",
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

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_unsigned_long.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "UInt64") this)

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

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 70 0) t1

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 8 0) else text')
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
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 9 0) else (Ptr.to 67 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 66 0) t15
  return (1 : Int32) -- :27

/-- `calls`, openssl/digests.cc:293 :294 -/
def calls_2.loop_294 (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :294
    if !(decide (i < (200 : Int32))) then
      break
    let t1 : Ptr ← forward (Ptr.to 0 0) (toInt i) 1
    let t2 : UInt8 := (cast UInt8 i)
    store t1 t2
    let t3 : Int32 := i
    let t4 : Int32 ← add t3 (1 : Int32)
    let t5 : Int32 := t4
    i := t5
  return i

/-- `(anonymous namespace)::Xof`, openssl/digests.cc:14 :23 -/
def unnamed.Xof.loop_23 (out : Ptr) (written₀ : UInt64) : M UInt64 := do
  let mut written : UInt64 := written₀
  for _ in Rounds.mk do -- :23
    let mut t7 : Bool := (decide (written > (cast UInt64 (0 : Int32))))
    if t7 then
      let t5 : Ptr ← forward out (toInt (written - (cast UInt64 (1 : Int32)))) 1
      let t6 : UInt8 ← load UInt8 t5
      t7 := ((cast Int32 t6) == (238 : Int32))
    let t8 : Bool := t7
    if !t8 then
      break
    let t9 : UInt64 := written
    let t10 : UInt64 := (t9 - (1 : UInt64))
    written := t10
  return written

/-- `(anonymous namespace)::Xof`, openssl/digests.cc:14 -/
def unnamed.Xof (outside : Outside) (from_ : Ptr) (n : UInt64) : M Unit := do
  let mut from_' : Ptr := from_
  let mut n' : UInt64 := n
  let t1 : Ptr ← outside.openssl.EVP_MD_CTX_new -- :15
  let mut own : Ptr := t1
  let t2 : Int32 ← outside.openssl.EVP_MD_CTX_copy own from_' -- :16
  let out : Ptr ← alloc 200 -- :17
  let t3 : Ptr ← Library.memset out (238 : Int32) (200 : UInt64) -- :18
  unnamed.S outside (Ptr.to 61 0) -- :19
  unnamed.N outside (cast Int64 n') -- :20
  let t4 : Int32 ← outside.openssl.EVP_DigestFinalXOF own out n' -- :21
  unnamed.N outside (cast Int64 t4)
  let mut written : UInt64 := (200 : UInt64) -- :22
  let loop_23 : UInt64 ← unnamed.Xof.loop_23 out written -- :23
  written := loop_23
  unnamed.Bytes outside out written -- :24
  unnamed.End outside -- :25
  let size : Ptr ← alloc 4 -- :26
  store size (cast UInt32 (77 : Int32))
  unnamed.S outside (Ptr.to 62 0) -- :27
  let t11 : Int32 ← outside.openssl.EVP_MD_CTX_get_size_ex own -- :28
  unnamed.N outside (cast Int64 t11)
  let t12 : Int32 ← outside.openssl.EVP_DigestUpdate own (Ptr.to 0 0) (cast UInt64 (1 : Int32)) -- :29
  unnamed.N outside (cast Int64 t12)
  let t13 : Int32 ← outside.openssl.EVP_DigestFinal_ex own out size -- :30
  unnamed.N outside (cast Int64 t13)
  let t14 : UInt32 ← load UInt32 size -- :31
  unnamed.N outside (cast Int64 t14)
  let t15 : Int32 ← outside.openssl.EVP_DigestInit_ex own Ptr.null Ptr.null -- :32
  unnamed.N outside (cast Int64 t15)
  let t16 : Int32 ← outside.openssl.EVP_MD_CTX_get_size_ex own -- :33
  unnamed.N outside (cast Int64 t16)
  let t17 : Ptr ← outside.openssl.EVP_MD_CTX_get0_md own -- :34
  let t18 : Int32 ← outside.openssl.EVP_DigestInit_ex own t17 Ptr.null
  unnamed.N outside (cast Int64 t18)
  let t19 : Int32 ← outside.openssl.EVP_MD_CTX_get_size_ex own -- :35
  unnamed.N outside (cast Int64 t19)
  unnamed.End outside -- :36
  outside.openssl.EVP_MD_CTX_free own -- :37

/-- `(anonymous namespace)::Digest`, openssl/digests.cc:40 :73 -/
def unnamed.Digest.loop_73 (outside : Outside) (copy_ : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :73
    if !(begin2 != end2) then
      break
    let t26 : Int32 ← load Int32 begin2
    let mut n : UInt64 := (cast UInt64 t26)
    unnamed.Xof outside copy_ n
    let t27 : Ptr := begin2
    let t28 : Ptr ← forward t27 1 4
    let t29 : Ptr := t28
    begin2 := t29
  return begin2

/-- `(anonymous namespace)::Digest`, openssl/digests.cc:40 :52 -/
def unnamed.Digest.part_52 (outside : Outside) (context : Ptr) (out : Ptr) (size : Ptr) : M Unit := do
  unnamed.S outside (Ptr.to 57 0) -- :52
  let t6 : Int32 ← outside.openssl.EVP_MD_CTX_get_size_ex context -- :53
  unnamed.N outside (cast Int64 t6)
  let t7 : Int32 ← outside.openssl.EVP_DigestUpdate context (Ptr.to 0 0) (cast UInt64 (150 : Int32)) -- :54
  unnamed.N outside (cast Int64 t7)
  let t8 : Ptr ← outside.openssl.EVP_MD_CTX_new -- :55
  let mut copy_ : Ptr := t8
  let t9 : Int32 ← outside.openssl.EVP_MD_CTX_copy copy_ context -- :56
  unnamed.N outside (cast Int64 t9)
  let t10 : Int32 ← outside.openssl.EVP_DigestUpdate context (Ptr.to 0 0) (cast UInt64 (0 : Int32)) -- :57
  unnamed.N outside (cast Int64 t10)
  unnamed.End outside -- :58
  unnamed.S outside (Ptr.to 58 0) -- :59
  let t11 : Int32 ← outside.openssl.EVP_DigestFinal_ex context out size -- :60
  let mut ended : Int32 := t11
  unnamed.N outside (cast Int64 ended) -- :61
  let t12 : UInt32 ← load UInt32 size -- :62
  unnamed.N outside (cast Int64 t12)
  let mut t13 : UInt32 := (default : UInt32) -- :63
  if (ended == (1 : Int32)) then
    let t14 : UInt32 ← load UInt32 size
    t13 := t14
  else
    t13 := (cast UInt32 (0 : Int32))
  let t15 : UInt32 := t13
  unnamed.Bytes outside out (cast UInt64 t15)
  unnamed.End outside -- :64
  unnamed.S outside (Ptr.to 59 0) -- :65
  let t16 : Int32 ← outside.openssl.EVP_DigestFinal_ex context out size -- :66
  unnamed.N outside (cast Int64 t16)
  let t17 : Int32 ← outside.openssl.EVP_DigestUpdate context (Ptr.to 0 0) (cast UInt64 (3 : Int32)) -- :67
  unnamed.N outside (cast Int64 t17)
  let t18 : Int32 ← outside.openssl.EVP_DigestUpdate context (Ptr.to 0 0) (cast UInt64 (0 : Int32)) -- :68
  unnamed.N outside (cast Int64 t18)
  let t19 : Int32 ← outside.openssl.EVP_DigestFinalXOF context out (cast UInt64 (16 : Int32)) -- :69
  unnamed.N outside (cast Int64 t19)
  let t20 : Int32 ← outside.openssl.EVP_DigestInit_ex context Ptr.null Ptr.null -- :70
  unnamed.N outside (cast Int64 t20)
  let t21 : Int32 ← outside.openssl.EVP_MD_CTX_get_size_ex context -- :71
  unnamed.N outside (cast Int64 t21)
  unnamed.End outside -- :72
  let t22 : Ptr ← alloc size_of_std_initializer_list_int -- :73
  let t23 : Ptr ← alloc 28
  store t23 (0 : Int32)
  store (t23 +ₚ 4) (1 : Int32)
  store (t23 +ₚ 8) (32 : Int32)
  store (t23 +ₚ 12) (33 : Int32)
  store (t23 +ₚ 16) (63 : Int32)
  store (t23 +ₚ 20) (64 : Int32)
  store (t23 +ₚ 24) (200 : Int32)
  store t22 t23
  store (t22 +ₚ 8) (7 : UInt64)
  let range2 : Ptr := t22
  let t24 : Ptr ← std.initializer_list.begin range2
  let mut begin2 : Ptr := t24
  let t25 : Ptr ← std.initializer_list_int.end_ range2
  let mut end2 : Ptr := t25
  let loop_73 : Ptr ← unnamed.Digest.loop_73 outside copy_ begin2 end2 -- :73
  begin2 := loop_73
  outside.openssl.EVP_MD_CTX_free copy_ -- :74
  return ()

/-- `(anonymous namespace)::Digest`, openssl/digests.cc:40 -/
def unnamed.Digest (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Ptr ← outside.openssl.EVP_MD_CTX_new -- :41
  let mut context : Ptr := t1
  let out : Ptr ← alloc 200 -- :42
  let size : Ptr ← alloc 4 -- :43
  store size (cast UInt32 (77 : Int32))
  unnamed.S outside (Ptr.to 56 0) -- :44
  let t2 : Ptr ← outside.openssl.EVP_MD_CTX_get0_md context -- :45
  unnamed.N outside (cast Int64 (t2 == Ptr.null))
  let t3 : Int32 ← outside.openssl.EVP_MD_CTX_get_size_ex context -- :46
  unnamed.N outside (cast Int64 t3)
  let t4 : Int32 ← outside.openssl.EVP_DigestInit_ex context own' Ptr.null -- :47
  let mut began : Int32 := t4
  unnamed.N outside (cast Int64 began) -- :48
  let t5 : Ptr ← outside.openssl.EVP_MD_CTX_get0_md context -- :49
  unnamed.N outside (cast Int64 (t5 == own'))
  unnamed.End outside -- :50
  if (began == (1 : Int32)) then -- :51
    unnamed.Digest.part_52 outside context out size -- :52
  outside.openssl.EVP_MD_CTX_free context -- :76
  let t30 : UInt32 := (cast UInt32 (77 : Int32)) -- :77
  store size t30
  unnamed.S outside (Ptr.to 60 0) -- :78
  let t31 : Int32 ← outside.openssl.EVP_Digest (Ptr.to 0 0) (cast UInt64 (3 : Int32)) out size own' Ptr.null -- :79
  let mut once : Int32 := t31
  unnamed.N outside (cast Int64 once) -- :80
  let t32 : UInt32 ← load UInt32 size -- :81
  unnamed.N outside (cast Int64 t32)
  let mut t33 : UInt32 := (default : UInt32) -- :82
  if (once == (1 : Int32)) then
    let t34 : UInt32 ← load UInt32 size
    t33 := t34
  else
    t33 := (cast UInt32 (0 : Int32))
  let t35 : UInt32 := t33
  unnamed.Bytes outside out (cast UInt64 t35)
  unnamed.End outside -- :83
  return ()

/-- `(anonymous namespace)::calls_by_name`, openssl/digests.cc:109 :126 -/
def unnamed.calls_by_name.loop_126 (outside : Outside) (one : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :126
    if !(begin2 != end2) then
      break
    let t21 : Ptr ← load Ptr begin2
    let mut other : Ptr := t21
    let t22 : Int32 ← outside.openssl.EVP_MD_is_a one other
    unnamed.N outside (cast Int64 t22)
    let t23 : Ptr := begin2
    let t24 : Ptr ← forward t23 1 8
    let t25 : Ptr := t24
    begin2 := t25
  return begin2

/-- `(anonymous namespace)::calls_by_name`, openssl/digests.cc:109 :119 -/
def unnamed.calls_by_name.loop_119 (outside : Outside) (own : Ptr) (fetched : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :119
    if !(decide (i < (2 : Int32))) then
      break
    let mut one : Ptr := (if (i == (0 : Int32)) then own else fetched) -- :120
    if (one == Ptr.null) then -- :121
      let t10 : Int32 := i
      let t11 : Int32 ← add t10 (1 : Int32)
      let t12 : Int32 := t11
      i := t12
      continue
    let t13 : Int32 ← outside.openssl.EVP_MD_get_type one -- :122
    unnamed.N outside (cast Int64 t13)
    let t14 : Int32 ← outside.openssl.EVP_MD_get_size one -- :123
    unnamed.N outside (cast Int64 t14)
    let t15 : UInt64 ← outside.openssl.EVP_MD_get_flags one -- :124
    unnamed.N outside (cast Int64 t15)
    let t16 : Ptr ← outside.openssl.EVP_MD_get0_provider one -- :125
    unnamed.N outside (cast Int64 (t16 == Ptr.null))
    let t17 : Ptr ← alloc size_of_std_initializer_list -- :126
    let t18 : Ptr ← alloc 104
    store t18 (Ptr.to 1 0)
    store (t18 +ₚ 8) (Ptr.to 23 0)
    store (t18 +ₚ 16) (Ptr.to 13 0)
    store (t18 +ₚ 24) (Ptr.to 11 0)
    store (t18 +ₚ 32) (Ptr.to 10 0)
    store (t18 +ₚ 40) (Ptr.to 37 0)
    store (t18 +ₚ 48) (Ptr.to 38 0)
    store (t18 +ₚ 56) (Ptr.to 39 0)
    store (t18 +ₚ 64) (Ptr.to 40 0)
    store (t18 +ₚ 72) (Ptr.to 41 0)
    store (t18 +ₚ 80) (Ptr.to 26 0)
    store (t18 +ₚ 88) (Ptr.to 4 0)
    store (t18 +ₚ 96) (Ptr.to 9 0)
    store t17 t18
    store (t17 +ₚ 8) (13 : UInt64)
    let range2 : Ptr := t17
    let t19 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t19
    let t20 : Ptr ← std.initializer_list.end_ range2
    let mut end2 : Ptr := t20
    let loop_126 : Ptr ← unnamed.calls_by_name.loop_126 outside one begin2 end2 -- :126
    begin2 := loop_126
    let t26 : Int32 ← outside.openssl.EVP_MD_names_do_all one (Ptr.code 3) Ptr.null -- :127
    unnamed.N outside (cast Int64 t26)
    unnamed.End outside -- :128
    let t27 : Int32 := i
    let t28 : Int32 ← add t27 (1 : Int32)
    let t29 : Int32 := t28
    i := t29
  return i

/-- `(anonymous namespace)::calls_by_name`, openssl/digests.cc:109 -/
def unnamed.calls_by_name (outside : Outside) (name : Ptr) : M Unit := do
  let mut name' : Ptr := name
  unnamed.S outside (Ptr.to 35 0) -- :110
  unnamed.S outside name' -- :111
  let t1 : Ptr ← outside.openssl.EVP_get_digestbyname name' -- :112
  let mut own : Ptr := t1
  let mut t2 : Ptr := (default : Ptr) -- :113
  if (own == Ptr.null) then
    t2 := Ptr.null
  else
    let t3 : Ptr ← outside.openssl.EVP_MD_get0_name own
    t2 := t3
  let t4 : Ptr := t2
  unnamed.S outside t4
  unnamed.End outside -- :114
  unnamed.S outside (Ptr.to 36 0) -- :115
  let t5 : Ptr ← outside.openssl.EVP_MD_fetch Ptr.null name' Ptr.null -- :116
  let mut fetched : Ptr := t5
  let mut t6 : Ptr := (default : Ptr) -- :117
  if (fetched == Ptr.null) then
    t6 := Ptr.null
  else
    let t7 : Ptr ← outside.openssl.EVP_MD_get0_name fetched
    t6 := t7
  let t8 : Ptr := t6
  unnamed.S outside t8
  unnamed.End outside -- :118
  let mut i : Int32 := (0 : Int32) -- :119
  let loop_119 : Int32 ← unnamed.calls_by_name.loop_119 outside own fetched i -- :119
  i := loop_119
  if (own != Ptr.null) then -- :130
    unnamed.Digest outside own
  if ((fetched != Ptr.null) && (own == Ptr.null)) then -- :131
    unnamed.Digest outside fetched
  outside.openssl.EVP_MD_free fetched -- :132

/-- `calls`, openssl/digests.cc:293 :298 -/
def calls_2.loop_298 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :298
    if !(begin1 != end1) then
      break
    let t11 : Ptr ← load Ptr begin1
    let mut name : Ptr := t11
    unnamed.calls_by_name outside name
    let t12 : Ptr := begin1
    let t13 : Ptr ← forward t12 1 8
    let t14 : Ptr := t13
    begin1 := t14
  return begin1

/-- `(anonymous namespace)::Codes`, openssl/digests.cc:235 :251 -/
def unnamed.Codes.loop_251 (outside : Outside) (out : Ptr) (size : Ptr) (name : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :251
    if !(decide (i < (2 : Int32))) then
      break
    let t15 : UInt32 := (cast UInt32 (9 : Int32)) -- :252
    store size t15
    let mut t16 : Ptr := (default : Ptr) -- :253
    if (i == (0 : Int32)) then
      let t17 : Ptr ← outside.openssl.EVP_get_digestbyname name
      t16 := t17
    else
      let t18 : Ptr ← outside.openssl.EVP_MD_fetch Ptr.null name Ptr.null
      t16 := t18
    let t19 : Ptr := t16
    let mut own : Ptr := t19
    let t20 : Ptr ← outside.openssl.HMAC own (Ptr.to 17 0) (3 : Int32) (Ptr.to 0 0) (cast UInt64 (100 : Int32)) out size -- :254
    unnamed.N outside (cast Int64 (t20 == Ptr.null))
    let t21 : UInt32 ← load UInt32 size -- :255
    unnamed.N outside (cast Int64 t21)
    let t22 : UInt32 ← load UInt32 size -- :256
    if (decide (t22 > (cast UInt32 (9 : Int32)))) then
      let t23 : UInt32 ← load UInt32 size
      unnamed.Bytes outside out (cast UInt64 t23)
    let t24 : Int32 := i
    let t25 : Int32 ← add t24 (1 : Int32)
    let t26 : Int32 := t25
    i := t26
  return i

/-- `(anonymous namespace)::Codes`, openssl/digests.cc:235 :249 -/
def unnamed.Codes.loop_249 (outside : Outside) (out : Ptr) (size : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :249
    if !(begin1 != end1) then
      break
    let t14 : Ptr ← load Ptr begin1
    let mut name : Ptr := t14
    unnamed.S outside name -- :250
    let mut i : Int32 := (0 : Int32) -- :251
    let loop_251 : Int32 ← unnamed.Codes.loop_251 outside out size name i -- :251
    i := loop_251
    unnamed.End outside -- :258
    let t27 : Ptr := begin1
    let t28 : Ptr ← forward t27 1 8
    let t29 : Ptr := t28
    begin1 := t29
  return begin1

/-- `(anonymous namespace)::Codes`, openssl/digests.cc:235 -/
def unnamed.Codes (outside : Outside) : M Unit := do
  let out : Ptr ← alloc 64 -- :236
  let size : Ptr ← alloc 4 -- :237
  store size (cast UInt32 (9 : Int32))
  unnamed.S outside (Ptr.to 16 0) -- :238
  let t1 : Ptr ← outside.openssl.EVP_sha256 -- :239
  let t2 : Ptr ← outside.openssl.HMAC t1 (Ptr.to 17 0) (3 : Int32) (Ptr.to 0 0) (cast UInt64 (100 : Int32)) out size
  let mut code : Ptr := t2
  let t3 : UInt32 ← load UInt32 size -- :240
  unnamed.N outside (cast Int64 t3)
  let t4 : UInt32 ← load UInt32 size -- :241
  unnamed.Bytes outside code (cast UInt64 t4)
  unnamed.N outside (cast Int64 (code == out)) -- :242
  unnamed.End outside -- :243
  let t5 : Ptr ← outside.openssl.EVP_sha256 -- :244
  let t6 : Ptr ← outside.openssl.HMAC t5 (Ptr.to 0 0) (200 : Int32) (Ptr.to 0 0) (cast UInt64 (0 : Int32)) Ptr.null Ptr.null
  let t7 : Ptr := t6
  code := t7
  unnamed.Bytes outside code (cast UInt64 (32 : Int32)) -- :245
  let t8 : Ptr ← outside.openssl.EVP_sha1 -- :246
  let t9 : Ptr ← outside.openssl.HMAC t8 (Ptr.to 0 0) (64 : Int32) (Ptr.to 0 0) (cast UInt64 (65 : Int32)) Ptr.null Ptr.null
  unnamed.N outside (cast Int64 (code == t9))
  unnamed.Bytes outside code (cast UInt64 (20 : Int32)) -- :247
  unnamed.End outside -- :248
  let t10 : Ptr ← alloc size_of_std_initializer_list -- :249
  let t11 : Ptr ← alloc 56
  store t11 (Ptr.to 2 0)
  store (t11 +ₚ 8) (Ptr.to 10 0)
  store (t11 +ₚ 16) (Ptr.to 8 0)
  store (t11 +ₚ 24) (Ptr.to 18 0)
  store (t11 +ₚ 32) (Ptr.to 19 0)
  store (t11 +ₚ 40) (Ptr.to 20 0)
  store (t11 +ₚ 48) (Ptr.to 21 0)
  store t10 t11
  store (t10 +ₚ 8) (7 : UInt64)
  let range1 : Ptr := t10
  let t12 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t12
  let t13 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t13
  let loop_249 : Ptr ← unnamed.Codes.loop_249 outside out size begin1 end1 -- :249
  begin1 := loop_249

/-- `(anonymous namespace)::Contexts`, openssl/digests.cc:156 :218 -/
def unnamed.Contexts.loop_218 (outside : Outside) (other : Ptr) (out : Ptr) (shake : Ptr) (older : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :218
    if !(decide (i < (4 : Int32))) then
      break
    let t48 : Int32 ← remainder i (2 : Int32) -- :219
    let mut then_ : Ptr := (if (t48 == (0 : Int32)) then older else shake)
    let t51 : Int32 ← outside.openssl.EVP_DigestInit_ex other (if (decide (i < (2 : Int32))) then older else shake) Ptr.null -- :220
    unnamed.N outside (cast Int64 t51)
    let t52 : Int32 ← outside.openssl.EVP_DigestFinalXOF other out (cast UInt64 (3 : Int32)) -- :221
    unnamed.N outside (cast Int64 t52)
    let t53 : Int32 ← outside.openssl.EVP_DigestInit_ex other then_ Ptr.null -- :222
    unnamed.N outside (cast Int64 t53)
    let t54 : Int32 ← outside.openssl.EVP_MD_CTX_get_size_ex other -- :223
    unnamed.N outside (cast Int64 t54)
    let size : Ptr ← alloc 4 -- :224
    store size (cast UInt32 (77 : Int32))
    let t55 : Int32 ← outside.openssl.EVP_DigestFinal_ex other out size -- :225
    unnamed.N outside (cast Int64 t55)
    let t56 : UInt32 ← load UInt32 size -- :226
    unnamed.N outside (cast Int64 t56)
    let t57 : Ptr ← outside.openssl.EVP_MD_CTX_get0_md other -- :227
    unnamed.N outside (cast Int64 (t57 == then_))
    let t58 : Int32 := i
    let t59 : Int32 ← add t58 (1 : Int32)
    let t60 : Int32 := t59
    i := t60
  return i

/-- `(anonymous namespace)::Contexts`, openssl/digests.cc:156 :193 -/
def unnamed.Contexts.from_193 (outside : Outside) (empty : Ptr) (other : Ptr) (out : Ptr) : M Unit := do
  let t28 : Int32 ← outside.openssl.EVP_DigestUpdate other (Ptr.to 31 0) (cast UInt64 (3 : Int32)) -- :193
  unnamed.N outside (cast Int64 t28)
  let t29 : Ptr ← outside.openssl.EVP_sha1 -- :194
  let t30 : Int32 ← outside.openssl.EVP_DigestInit_ex other t29 Ptr.null
  unnamed.N outside (cast Int64 t30)
  let t31 : Int32 ← outside.openssl.EVP_MD_CTX_get_size_ex other -- :195
  unnamed.N outside (cast Int64 t31)
  let t32 : Int32 ← outside.openssl.EVP_DigestUpdate other (Ptr.to 31 0) (cast UInt64 (3 : Int32)) -- :196
  unnamed.N outside (cast Int64 t32)
  let t33 : Int32 ← outside.openssl.EVP_DigestFinal_ex other out Ptr.null -- :197
  unnamed.N outside (cast Int64 t33)
  unnamed.Bytes outside out (cast UInt64 (20 : Int32)) -- :198
  let t34 : Int32 ← outside.openssl.EVP_MD_CTX_copy other empty -- :199
  unnamed.N outside (cast Int64 t34)
  let t35 : Ptr ← outside.openssl.EVP_MD_CTX_get0_md other -- :200
  unnamed.N outside (cast Int64 (t35 == Ptr.null))
  unnamed.End outside -- :201
  let t36 : Ptr ← outside.openssl.EVP_get_digestbyname (Ptr.to 10 0) -- :203
  let mut md4 : Ptr := t36
  unnamed.S outside (Ptr.to 32 0) -- :204
  let t37 : Ptr ← outside.openssl.EVP_sha256 -- :205
  let t38 : Int32 ← outside.openssl.EVP_DigestInit_ex other t37 Ptr.null
  unnamed.N outside (cast Int64 t38)
  let t39 : Int32 ← outside.openssl.EVP_DigestInit_ex other md4 Ptr.null -- :206
  unnamed.N outside (cast Int64 t39)
  let t40 : Ptr ← outside.openssl.EVP_MD_CTX_get0_md other -- :207
  unnamed.N outside (cast Int64 (t40 == md4))
  let t41 : Int32 ← outside.openssl.EVP_MD_CTX_get_size_ex other -- :208
  unnamed.N outside (cast Int64 t41)
  let t42 : Ptr ← outside.openssl.EVP_sha256 -- :209
  let t43 : Int32 ← outside.openssl.EVP_DigestInit_ex other t42 Ptr.null
  unnamed.N outside (cast Int64 t43)
  let t44 : Int32 ← outside.openssl.EVP_DigestUpdate other (Ptr.to 31 0) (cast UInt64 (3 : Int32)) -- :210
  unnamed.N outside (cast Int64 t44)
  let t45 : Int32 ← outside.openssl.EVP_DigestFinal_ex other out Ptr.null -- :211
  unnamed.N outside (cast Int64 t45)
  unnamed.Bytes outside out (cast UInt64 (32 : Int32)) -- :212
  unnamed.End outside -- :213
  unnamed.S outside (Ptr.to 33 0) -- :215
  let t46 : Ptr ← outside.openssl.EVP_MD_fetch Ptr.null (Ptr.to 34 0) Ptr.null -- :216
  let mut shake : Ptr := t46
  let t47 : Ptr ← outside.openssl.EVP_get_digestbyname (Ptr.to 2 0) -- :217
  let mut older : Ptr := t47
  let mut i : Int32 := (0 : Int32) -- :218
  let loop_218 : Int32 ← unnamed.Contexts.loop_218 outside other out shake older i -- :218
  i := loop_218
  unnamed.End outside -- :229
  outside.openssl.EVP_MD_CTX_free empty -- :230
  outside.openssl.EVP_MD_CTX_free other -- :231
  outside.openssl.EVP_MD_CTX_free Ptr.null -- :232
  return ()

/-- `(anonymous namespace)::Contexts`, openssl/digests.cc:156 -/
def unnamed.Contexts (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 22 0) -- :157
  let t1 : Ptr ← outside.openssl.EVP_MD_fetch Ptr.null (Ptr.to 1 0) Ptr.null -- :158
  let mut one : Ptr := t1
  let t2 : Ptr ← outside.openssl.EVP_MD_fetch Ptr.null (Ptr.to 23 0) Ptr.null -- :159
  unnamed.N outside (cast Int64 (one == t2))
  let t3 : Int32 ← outside.openssl.EVP_MD_up_ref one -- :160
  unnamed.N outside (cast Int64 t3)
  let t4 : Ptr ← outside.openssl.EVP_get_digestbyname (Ptr.to 1 0) -- :161
  let t5 : Ptr ← outside.openssl.EVP_sha256
  unnamed.N outside (cast Int64 (t4 == t5))
  let t6 : Ptr ← outside.openssl.EVP_get_digestbyname (Ptr.to 24 0) -- :162
  let t7 : Ptr ← outside.openssl.EVP_sha1
  unnamed.N outside (cast Int64 (t6 == t7))
  let t8 : Ptr ← outside.openssl.EVP_sha1 -- :163
  unnamed.N outside (cast Int64 (t8 == one))
  unnamed.End outside -- :164
  unnamed.S outside (Ptr.to 25 0) -- :165
  let t9 : Int32 ← outside.openssl.EVP_MD_get_size Ptr.null -- :166
  unnamed.N outside (cast Int64 t9)
  let t10 : Ptr ← outside.openssl.EVP_md_null -- :167
  let t11 : Int32 ← outside.openssl.EVP_MD_get_size t10
  unnamed.N outside (cast Int64 t11)
  let t12 : Ptr ← outside.openssl.EVP_md_null -- :168
  let t13 : Int32 ← outside.openssl.EVP_MD_is_a t12 (Ptr.to 26 0)
  unnamed.N outside (cast Int64 t13)
  let t14 : Int32 ← outside.openssl.EVP_MD_is_a Ptr.null (Ptr.to 26 0) -- :169
  unnamed.N outside (cast Int64 t14)
  let t15 : Ptr ← outside.openssl.EVP_MD_get0_name Ptr.null -- :170
  unnamed.S outside t15
  unnamed.End outside -- :171
  unnamed.S outside (Ptr.to 27 0) -- :172
  unnamed.End outside -- :173
  let t16 : Ptr ← outside.openssl.EVP_md_null -- :174
  unnamed.Digest outside t16
  let t17 : Ptr ← outside.openssl.EVP_MD_CTX_new -- :175
  let mut empty : Ptr := t17
  let t18 : Ptr ← outside.openssl.EVP_MD_CTX_new -- :176
  let mut other : Ptr := t18
  let out : Ptr ← alloc 64 -- :177
  unnamed.S outside (Ptr.to 28 0) -- :178
  let t19 : Int32 ← outside.openssl.EVP_DigestInit_ex empty Ptr.null Ptr.null -- :179
  unnamed.N outside (cast Int64 t19)
  unnamed.End outside -- :180
  let t20 : Int32 ← outside.openssl.EVP_DigestUpdate empty (Ptr.to 29 0) (cast UInt64 (1 : Int32)) -- :181
  unnamed.N outside (cast Int64 t20)
  let t21 : Int32 ← outside.openssl.EVP_DigestUpdate empty (Ptr.to 29 0) (cast UInt64 (0 : Int32)) -- :182
  unnamed.N outside (cast Int64 t21)
  let t22 : Int32 ← outside.openssl.EVP_DigestFinal_ex empty out Ptr.null -- :183
  unnamed.N outside (cast Int64 t22)
  unnamed.End outside -- :184
  let t23 : Int32 ← outside.openssl.EVP_DigestFinalXOF empty out (cast UInt64 (3 : Int32)) -- :185
  unnamed.N outside (cast Int64 t23)
  unnamed.End outside -- :186
  let t24 : Int32 ← outside.openssl.EVP_MD_CTX_copy other empty -- :187
  unnamed.N outside (cast Int64 t24)
  let t25 : Ptr ← outside.openssl.EVP_MD_CTX_get0_md other -- :188
  unnamed.N outside (cast Int64 (t25 == Ptr.null))
  unnamed.End outside -- :189
  unnamed.S outside (Ptr.to 30 0) -- :191
  let t26 : Ptr ← outside.openssl.EVP_sha256 -- :192
  let t27 : Int32 ← outside.openssl.EVP_DigestInit_ex other t26 Ptr.null
  unnamed.N outside (cast Int64 t27)
  let from_193 : Unit ← unnamed.Contexts.from_193 outside empty other out -- :193
  return from_193

/-- `(anonymous namespace)::Fips`, openssl/digests.cc:277 -/
def unnamed.Fips (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 15 0) -- :278
  let t1 : Int32 ← outside.openssl.EVP_default_properties_is_fips_enabled Ptr.null -- :279
  unnamed.N outside (cast Int64 t1)
  let t2 : Int32 ← outside.openssl.EVP_default_properties_enable_fips Ptr.null (1 : Int32) -- :280
  unnamed.N outside (cast Int64 t2)
  let t3 : Int32 ← outside.openssl.EVP_default_properties_is_fips_enabled Ptr.null -- :281
  unnamed.N outside (cast Int64 t3)
  let t4 : Ptr ← outside.openssl.EVP_MD_fetch Ptr.null (Ptr.to 1 0) Ptr.null -- :282
  unnamed.N outside (cast Int64 (t4 == Ptr.null))
  let t5 : Ptr ← outside.openssl.EVP_MD_CTX_new -- :283
  let mut own : Ptr := t5
  let t6 : Ptr ← outside.openssl.EVP_sha256 -- :284
  let t7 : Int32 ← outside.openssl.EVP_DigestInit_ex own t6 Ptr.null
  unnamed.N outside (cast Int64 t7)
  let t8 : Int32 ← outside.openssl.EVP_default_properties_enable_fips Ptr.null (0 : Int32) -- :285
  unnamed.N outside (cast Int64 t8)
  let t9 : Ptr ← outside.openssl.EVP_sha256 -- :286
  let t10 : Int32 ← outside.openssl.EVP_DigestInit_ex own t9 Ptr.null
  unnamed.N outside (cast Int64 t10)
  outside.openssl.EVP_MD_CTX_free own -- :287
  unnamed.End outside -- :288

/-- `(anonymous namespace)::Lists::::operator void (*)(const evp_md_st *, const char *, const char *, void *)`, openssl/digests.cc:265 -/
def unnamed.Lists.operator_void_CallStarCallconst_evp_md_st_Star__const_char_Star__const_char_Star__void_Star (this : Ptr) : M Ptr := do
  return (Ptr.code 2) -- :265

/-- `(anonymous namespace)::Lists::::operator void (*)(evp_md_st *, void *)`, openssl/digests.cc:272 -/
def unnamed.Lists.operator_void_CallStarCallevp_md_st_Star__void_Star (this : Ptr) : M Ptr := do
  return (Ptr.code 1) -- :272

/-- `(anonymous namespace)::Lists`, openssl/digests.cc:263 -/
def unnamed.Lists (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_unnamed_Lists -- :264
  let t2 : Ptr ← unnamed.Lists.operator_void_CallStarCallconst_evp_md_st_Star__const_char_Star__const_char_Star__void_Star t1
  outside.openssl.EVP_MD_do_all_sorted t2 Ptr.null
  unnamed.End outside -- :271
  let t3 : Ptr ← alloc size_of_unnamed_Lists -- :272
  let t4 : Ptr ← unnamed.Lists.operator_void_CallStarCallevp_md_st_Star__void_Star t3
  outside.openssl.EVP_MD_do_all_provided Ptr.null t4 (Ptr.to 0 0)
  unnamed.End outside -- :273

/-- `(anonymous namespace)::Names`, openssl/digests.cc:89 :90 -/
def unnamed.Names.loop_90 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :90
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut name : Ptr := t5
    unnamed.S outside (Ptr.to 42 0) -- :91
    let t6 : Ptr ← outside.openssl.EVP_sha256 -- :92
    let t7 : Int32 ← outside.openssl.EVP_MD_is_a t6 name
    unnamed.N outside (cast Int64 t7)
    let t8 : Ptr ← outside.openssl.EVP_md_null -- :93
    let t9 : Int32 ← outside.openssl.EVP_MD_is_a t8 name
    unnamed.N outside (cast Int64 t9)
    let t10 : Ptr ← outside.openssl.EVP_get_digestbyname name -- :94
    let t11 : Ptr ← outside.openssl.EVP_MD_get0_name t10
    unnamed.S outside t11
    let t12 : Ptr ← outside.openssl.EVP_sha256 -- :95
    let t13 : Int32 ← outside.openssl.EVP_MD_is_a t12 (Ptr.to 23 0)
    unnamed.N outside (cast Int64 t13)
    unnamed.End outside -- :96
    let t14 : Ptr := begin1
    let t15 : Ptr ← forward t14 1 8
    let t16 : Ptr := t15
    begin1 := t16
  return begin1

/-- `(anonymous namespace)::Names`, openssl/digests.cc:89 :98 -/
def unnamed.Names.loop_98 (outside : Outside) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :98
    if !(begin1' != end1') then
      break
    let t21 : Ptr ← load Ptr begin1'
    let mut name' : Ptr := t21
    unnamed.S outside (Ptr.to 54 0) -- :99
    unnamed.S outside name' -- :100
    let t22 : Ptr ← outside.openssl.EVP_get_digestbyname name' -- :101
    let mut own : Ptr := t22
    let mut t23 : Int32 := (default : Int32) -- :102
    if (own == Ptr.null) then
      let t24 : Int32 ← negate (1 : Int32)
      t23 := t24
    else
      let t25 : Int32 ← outside.openssl.EVP_MD_get_type own
      t23 := t25
    let t26 : Int32 := t23
    unnamed.N outside (cast Int64 t26)
    let t27 : Int32 ← outside.openssl.EVP_MD_is_a own name' -- :103
    unnamed.N outside (cast Int64 t27)
    let t28 : Ptr ← outside.openssl.EVP_md5 -- :104
    unnamed.N outside (cast Int64 (own == t28))
    unnamed.End outside -- :105
    let t29 : Ptr := begin1'
    let t30 : Ptr ← forward t29 1 8
    let t31 : Ptr := t30
    begin1' := t31
  return begin1'

/-- `(anonymous namespace)::Names`, openssl/digests.cc:89 -/
def unnamed.Names (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :90
  let t2 : Ptr ← alloc 16
  store t2 (Ptr.to 23 0)
  store (t2 +ₚ 8) (Ptr.to 1 0)
  store t1 t2
  store (t1 +ₚ 8) (2 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_90 : Ptr ← unnamed.Names.loop_90 outside begin1 end1 -- :90
  begin1 := loop_90
  let t17 : Ptr ← alloc size_of_std_initializer_list -- :98
  let t18 : Ptr ← alloc 96
  store t18 (Ptr.to 43 0)
  store (t18 +ₚ 8) (Ptr.to 38 0)
  store (t18 +ₚ 16) (Ptr.to 44 0)
  store (t18 +ₚ 24) (Ptr.to 45 0)
  store (t18 +ₚ 32) (Ptr.to 46 0)
  store (t18 +ₚ 40) (Ptr.to 47 0)
  store (t18 +ₚ 48) (Ptr.to 48 0)
  store (t18 +ₚ 56) (Ptr.to 49 0)
  store (t18 +ₚ 64) (Ptr.to 50 0)
  store (t18 +ₚ 72) (Ptr.to 51 0)
  store (t18 +ₚ 80) (Ptr.to 52 0)
  store (t18 +ₚ 88) (Ptr.to 53 0)
  store t17 t18
  store (t17 +ₚ 8) (12 : UInt64)
  let range1' : Ptr := t17
  let t19 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t19
  let t20 : Ptr ← std.initializer_list.end_ range1'
  let mut end1' : Ptr := t20
  let loop_98 : Ptr ← unnamed.Names.loop_98 outside begin1' end1' -- :98
  begin1' := loop_98

/-- `calls`, openssl/digests.cc:293 -/
def calls_2 (outside : Outside) : M Unit := do
  let mut i : Int32 := (0 : Int32) -- :294
  let loop_294 : Int32 ← calls_2.loop_294 i -- :294
  i := loop_294
  let t6 : Int32 ← outside.openssl.RAND_status -- :296
  unnamed.Names outside -- :297
  let t7 : Ptr ← alloc size_of_std_initializer_list -- :298
  let t8 : Ptr ← alloc 104
  store t8 (Ptr.to 1 0)
  store (t8 +ₚ 8) (Ptr.to 2 0)
  store (t8 +ₚ 16) (Ptr.to 3 0)
  store (t8 +ₚ 24) (Ptr.to 4 0)
  store (t8 +ₚ 32) (Ptr.to 5 0)
  store (t8 +ₚ 40) (Ptr.to 6 0)
  store (t8 +ₚ 48) (Ptr.to 7 0)
  store (t8 +ₚ 56) (Ptr.to 8 0)
  store (t8 +ₚ 64) (Ptr.to 9 0)
  store (t8 +ₚ 72) (Ptr.to 10 0)
  store (t8 +ₚ 80) (Ptr.to 11 0)
  store (t8 +ₚ 88) (Ptr.to 12 0)
  store (t8 +ₚ 96) (Ptr.to 13 0)
  store t7 t8
  store (t7 +ₚ 8) (13 : UInt64)
  let range1 : Ptr := t7
  let t9 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t9
  let t10 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t10
  let loop_298 : Ptr ← calls_2.loop_298 outside begin1 end1 -- :298
  begin1 := loop_298
  unnamed.S outside (Ptr.to 14 0) -- :299
  unnamed.End outside -- :300
  outside.openssl.EVP_MD_do_all_provided Ptr.null (Ptr.code 0) Ptr.null -- :301
  unnamed.Contexts outside -- :302
  unnamed.Codes outside -- :303
  unnamed.Lists outside -- :304
  unnamed.Fips outside -- :305

/-- `(anonymous namespace)::Lists::::operator()`, openssl/digests.cc:272 -/
def unnamed.Lists.operatorCall (outside : Outside) (this : Ptr) (own : Ptr) (data : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let mut data' : Ptr := data
  let t1 : Ptr ← outside.openssl.EVP_MD_get0_name own' -- :272
  unnamed.S outside t1
  unnamed.N outside (cast Int64 (data' == (Ptr.to 0 0)))

/-- `(anonymous namespace)::Lists::::__invoke`, openssl/digests.cc:272 -/
def unnamed.Lists.invoke (outside : Outside) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  let t1 : Ptr ← alloc size_of_unnamed_Lists
  unnamed.Lists.operatorCall outside t1 a0 a1

/-- `(anonymous namespace)::Lists::::operator()`, openssl/digests.cc:265 -/
def unnamed.Lists.operatorCall_2 (outside : Outside) (this : Ptr) (own : Ptr) (from_ : Ptr) (to : Ptr) (unnamed' : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let mut from_' : Ptr := from_
  let mut to' : Ptr := to
  let mut unnamed'2 : Ptr := unnamed'
  unnamed.S outside from_' -- :266
  unnamed.S outside to' -- :267
  let mut t1 : Ptr := (default : Ptr) -- :268
  if (own' == Ptr.null) then
    t1 := Ptr.null
  else
    let t2 : Ptr ← outside.openssl.EVP_MD_get0_name own'
    t1 := t2
  let t3 : Ptr := t1
  unnamed.S outside t3

/-- `(anonymous namespace)::Lists::::__invoke`, openssl/digests.cc:265 -/
def unnamed.Lists.invoke_2 (outside : Outside) (a0 : Ptr) (a1 : Ptr) (a2 : Ptr) (a3 : Ptr) : M Unit := do
  let t1 : Ptr ← alloc size_of_unnamed_Lists
  unnamed.Lists.operatorCall_2 outside t1 a0 a1 a2 a3

/-- `(anonymous namespace)::Lengths`, openssl/digests.cc:136 :148 -/
def unnamed.Lengths.loop_148 (out' : Ptr) (written₀ : UInt64) : M UInt64 := do
  let mut written : UInt64 := written₀
  for _ in Rounds.mk do -- :148
    let mut t18 : Bool := (decide (written > (cast UInt64 (0 : Int32))))
    if t18 then
      let t16 : Ptr ← forward out' (toInt (written - (cast UInt64 (1 : Int32)))) 1
      let t17 : UInt8 ← load UInt8 t16
      t18 := ((cast Int32 t17) == (238 : Int32))
    let t19 : Bool := t18
    if !t19 then
      break
    let t20 : UInt64 := written
    let t21 : UInt64 := (t20 - (1 : UInt64))
    written := t21
  return written

/-- `(anonymous namespace)::Lengths`, openssl/digests.cc:136 :139 -/
def unnamed.Lengths.loop_139 (outside : Outside) (own' : Ptr) (size : UInt64) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :139
    if !(begin1 != end1) then
      break
    let t7 : UInt64 ← load UInt64 begin1
    let mut n : UInt64 := t7
    if (decide (n > (cast UInt64 (200 : Int32)))) then -- :140
      let t8 : Ptr := begin1
      let t9 : Ptr ← forward t8 1 8
      let t10 : Ptr := t9
      begin1 := t10
      continue
    let t11 : Ptr ← outside.openssl.EVP_MD_CTX_new -- :141
    let mut context : Ptr := t11
    let out' : Ptr ← alloc 200 -- :142
    let t12 : Ptr ← Library.memset out' (238 : Int32) (200 : UInt64) -- :143
    let t13 : Int32 ← outside.openssl.EVP_DigestInit_ex context own' Ptr.null -- :144
    let t14 : Int32 ← outside.openssl.EVP_DigestUpdate context (Ptr.to 0 0) (cast UInt64 (3 : Int32)) -- :145
    let t15 : Int32 ← outside.openssl.EVP_DigestFinalXOF context out' n -- :146
    unnamed.N outside (cast Int64 t15)
    let mut written : UInt64 := (200 : UInt64) -- :147
    let loop_148 : UInt64 ← unnamed.Lengths.loop_148 out' written -- :148
    written := loop_148
    unnamed.N outside (cast Int64 written) -- :149
    if (n == size) then -- :150
      unnamed.Bytes outside out' written
    outside.openssl.EVP_MD_CTX_free context -- :151
    let t22 : Ptr := begin1
    let t23 : Ptr ← forward t22 1 8
    let t24 : Ptr := t23
    begin1 := t24
  return begin1

/-- `(anonymous namespace)::Lengths`, openssl/digests.cc:136 -/
def unnamed.Lengths (outside : Outside) (own : Ptr) (unnamed' : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let mut unnamed'2 : Ptr := unnamed'
  let t1 : Ptr ← outside.openssl.EVP_MD_get0_name own' -- :137
  unnamed.S outside t1
  let t2 : Int32 ← outside.openssl.EVP_MD_get_size own' -- :138
  let mut size : UInt64 := (cast UInt64 t2)
  let t3 : Ptr ← alloc size_of_std_initializer_list_unsigned_long -- :139
  let t4 : Ptr ← alloc 40
  store t4 (cast UInt64 (0 : Int32))
  store (t4 +ₚ 8) (cast UInt64 (1 : Int32))
  store (t4 +ₚ 16) (size - (cast UInt64 (1 : Int32)))
  store (t4 +ₚ 24) size
  store (t4 +ₚ 32) (size + (cast UInt64 (1 : Int32)))
  store t3 t4
  store (t3 +ₚ 8) (5 : UInt64)
  let range1 : Ptr := t3
  let t5 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t5
  let t6 : Ptr ← std.initializer_list_unsigned_long.end_ range1
  let mut end1 : Ptr := t6
  let loop_139 : Ptr ← unnamed.Lengths.loop_139 outside own' size begin1 end1 -- :139
  begin1 := loop_139
  unnamed.End outside -- :153

/-- `(anonymous namespace)::AddName`, openssl/digests.cc:86 -/
def unnamed.AddName (outside : Outside) (name : Ptr) (unnamed' : Ptr) : M Unit := do
  let mut name' : Ptr := name
  let mut unnamed'2 : Ptr := unnamed'
  let t1 : Ptr ← alloc 8 -- :86
  store t1 name'
  let t2 : Int32 ← outside.c.printf (Ptr.to 55 0) t1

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
def called.byPointer_Ptr_Ptr_Ptr_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) (a2 : Ptr) (a3 : Ptr) : M Unit := do
  if f == Ptr.code 2 then
    return (← unnamed.Lists.invoke_2 outside a0 a1 a2 a3)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Ptr_Ptr_Unit f a0 a1 a2 a3)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  if f == Ptr.code 0 then
    return (← unnamed.Lengths outside a0 a1)
  if f == Ptr.code 1 then
    return (← unnamed.Lists.invoke outside a0 a1)
  if f == Ptr.code 3 then
    return (← unnamed.AddName outside a0 a1)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Unit f a0 a1)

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
    ERR_print_errors_cb := openssl.ERR_print_errors_cb
    EVP_Digest := openssl.EVP_Digest
    EVP_DigestFinalXOF := openssl.EVP_DigestFinalXOF
    EVP_DigestFinal_ex := openssl.EVP_DigestFinal_ex
    EVP_DigestInit_ex := openssl.EVP_DigestInit_ex
    EVP_DigestUpdate := openssl.EVP_DigestUpdate
    EVP_MD_CTX_copy := openssl.EVP_MD_CTX_copy
    EVP_MD_CTX_free := openssl.EVP_MD_CTX_free
    EVP_MD_CTX_get0_md := openssl.EVP_MD_CTX_get0_md
    EVP_MD_CTX_get_size_ex := openssl.EVP_MD_CTX_get_size_ex
    EVP_MD_CTX_new := openssl.EVP_MD_CTX_new
    EVP_MD_do_all_provided := openssl.EVP_MD_do_all_provided
    EVP_MD_do_all_sorted := openssl.EVP_MD_do_all_sorted
    EVP_MD_fetch := openssl.EVP_MD_fetch
    EVP_MD_free := openssl.EVP_MD_free
    EVP_MD_get0_name := openssl.EVP_MD_get0_name
    EVP_MD_get0_provider := openssl.EVP_MD_get0_provider
    EVP_MD_get_flags := openssl.EVP_MD_get_flags
    EVP_MD_get_size := openssl.EVP_MD_get_size
    EVP_MD_get_type := openssl.EVP_MD_get_type
    EVP_MD_is_a := openssl.EVP_MD_is_a
    EVP_MD_names_do_all := openssl.EVP_MD_names_do_all
    EVP_MD_up_ref := openssl.EVP_MD_up_ref
    EVP_default_properties_enable_fips := openssl.EVP_default_properties_enable_fips
    EVP_default_properties_is_fips_enabled := openssl.EVP_default_properties_is_fips_enabled
    EVP_get_digestbyname := openssl.EVP_get_digestbyname
    EVP_md5 := openssl.EVP_md5
    EVP_md_null := openssl.EVP_md_null
    EVP_sha1 := openssl.EVP_sha1
    EVP_sha256 := openssl.EVP_sha256
    HMAC := openssl.HMAC
    RAND_status := openssl.RAND_status }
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
  " is 0 1 SHA256 1",
  " is 1 0 SHA256 1",
  " name SHA2-256/192 -1 0 0",
  " name 1.2.840.113549.2.4 257 1 0",
  " name ssl3-md5 4 1 1",
  " name SSL3-MD5 4 1 1",
  " name SHA1-2 -1 0 0",
  " name whirlpool 804 1 0",
  " name 1.0.10118.3.0.55 804 1 0",
  " name UNDEF -1 0 0",
  " name Md5-Sha1 114 1 0",
  " name RSA-SHA512/256 1095 0 0",
  " name RSA-SHA2-256 -1 0 0",
  " name RSA-SHA1-2 64 0 0",
  " digest sha256 SHA256",
  " fetched SHA2-256",
  " 672 32 8 1 1 1 1 0 0 0 0 0 0 0 0 0 0 1",
  " 672 32 8 0 1 1 1 0 0 0 0 0 0 0 0 0 0|SHA256|2.16.840.1.101.3.4.2.1|SHA2-256|SHA-256 1",
  "  init 1 -1 1 1 (0300009F)",
  "   update 32 1 1 1",
  "   final 1 32 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "   again 0 0 1 0 1 32 (030000BC) (030000BD) (030000BC)",
  "   xof 0 0 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 1 0 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 32 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 33 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 63 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 64 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 200 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   at once 1 32 ae4b3280e56e2faf83f414a6e3dabe9d5fbe18976544c05fed121accb85b53fc",
  " digest shake128 SHAKE128",
  " fetched SHAKE-128",
  " 1100 16 10 1 0 0 0 0 0 0 0 0 0 1 0 0 0 1",
  " 1100 0 10 0 0 0 0 0 0 0 0 0 0 1 0 0 0|SHAKE128|2.16.840.1.101.3.4.2.11|SHAKE-128 1",
  "  init 1 -1 1 1 (0300009F)",
  "   update -1 1 1 1",
  "   final 0 77 ",
  "   again 0 1 1 1 1 16",
  "   xof 0 1 ",
  "    then -1 0 0 77 1 -1 1 -1 (030000BD)",
  "   xof 1 1 9c",
  "    then 1 0 0 77 1 1 1 -1 (030000BD) (030000BC)",
  "   xof 32 1 9ccefddd96c264fefe56041dee342c48a2c00f6e26dcc74dfdf9bc1b24dc5d83",
  "    then 32 0 0 77 1 32 1 -1 (030000BD) (030000BC)",
  "   xof 33 1 9ccefddd96c264fefe56041dee342c48a2c00f6e26dcc74dfdf9bc1b24dc5d8300",
  "    then 33 0 0 77 1 33 1 -1 (030000BD) (030000BC)",
  "   xof 63 1 9ccefddd96c264fefe56041dee342c48a2c00f6e26dcc74dfdf9bc1b24dc5d8300e9f949a87248d790753a78aa2dc13e9f835377b69806e95b52dd123429f2",
  "    then 63 0 0 77 1 63 1 -1 (030000BD) (030000BC)",
  "   xof 64 1 9ccefddd96c264fefe56041dee342c48a2c00f6e26dcc74dfdf9bc1b24dc5d8300e9f949a87248d790753a78aa2dc13e9f835377b69806e95b52dd123429f247",
  "    then 64 0 0 77 1 64 1 -1 (030000BD) (030000BC)",
  "   xof 200 1 9ccefddd96c264fefe56041dee342c48a2c00f6e26dcc74dfdf9bc1b24dc5d8300e9f949a87248d790753a78aa2dc13e9f835377b69806e95b52dd123429f247606898745f3dca21989b4572d82e456adbd2e3f118f685d13216564ad3d51b1ad68225c1d24a24842971394b5115de252e43b01093330014372e89b7b188e86e9189016cedcf3adf8c882d914fe6a3542b2322929e1122b4fa23075541411b87aa148e28d106e1c96857474f6410408b1b46474df0d86107547bd23cf67f3e3547f001b44327b18f",
  "    then 200 0 0 77 1 200 1 -1 (030000BD) (030000BC)",
  "   at once 0 77 ",
  " digest SHA2-512/256 SHA512-256",
  " fetched SHA2-512/256",
  " 1095 32 8 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1",
  " 1095 32 8 0 0 0 0 0 0 0 0 0 0 0 0 0 0|SHA512-256|2.16.840.1.101.3.4.2.6|SHA2-512/256|SHA-512/256 1",
  "  init 1 -1 1 1 (0300009F)",
  "   update 32 1 1 1",
  "   final 1 32 251cffd321cf37d9b80090ec1ae296a450b05b8dd151d60ba1c9cd63e0c5edca",
  "   again 0 0 1 0 1 32 (030000BC) (030000BD) (030000BC)",
  "   xof 0 0 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 1 0 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 32 1 251cffd321cf37d9b80090ec1ae296a450b05b8dd151d60ba1c9cd63e0c5edca",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 33 1 251cffd321cf37d9b80090ec1ae296a450b05b8dd151d60ba1c9cd63e0c5edca",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 63 1 251cffd321cf37d9b80090ec1ae296a450b05b8dd151d60ba1c9cd63e0c5edca",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 64 1 251cffd321cf37d9b80090ec1ae296a450b05b8dd151d60ba1c9cd63e0c5edca",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 200 1 251cffd321cf37d9b80090ec1ae296a450b05b8dd151d60ba1c9cd63e0c5edca",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   at once 1 32 daca0762a6678e4e26cb8a893d71d72cf3239e29cc837629590b84625dec14af",
  " digest nope null",
  " fetched null (0308010C Global default library context, Algorithm (nope : 0), Properties (<null>))",
  " digest keccak-kmac-128 null",
  " fetched KECCAK-KMAC-128",
  " 0 32 2 0 0 0 0 0 0 0 0 0 0 0 0 0 0|KECCAK-KMAC-128|KECCAK-KMAC128 1",
  "  init 1 -1 1 1 (0300009F)",
  "   update 32 1 1 1",
  "   final 1 32 2980cff5885671a18533599f1b8b4b7091d9fde661d6fda516222a1330498c61",
  "   again 0 0 1 0 1 32 (030000BC) (030000BD) (030000BC)",
  "   xof 0 1 ",
  "    then -1 0 0 77 1 -1 1 -1 (030000BD)",
  "   xof 1 1 29",
  "    then 1 0 0 77 1 1 1 1 (030000BD) (030000BC)",
  "   xof 32 1 2980cff5885671a18533599f1b8b4b7091d9fde661d6fda516222a1330498c61",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 33 1 2980cff5885671a18533599f1b8b4b7091d9fde661d6fda516222a1330498c615d",
  "    then 33 0 0 77 1 33 1 33 (030000BD) (030000BC)",
  "   xof 63 1 2980cff5885671a18533599f1b8b4b7091d9fde661d6fda516222a1330498c615d0ecda18d5a342dfedc086f414fa38c709ed6fb0f08789518f89804faa3d7",
  "    then 63 0 0 77 1 63 1 63 (030000BD) (030000BC)",
  "   xof 64 1 2980cff5885671a18533599f1b8b4b7091d9fde661d6fda516222a1330498c615d0ecda18d5a342dfedc086f414fa38c709ed6fb0f08789518f89804faa3d7b7",
  "    then 64 0 0 77 1 64 1 64 (030000BD) (030000BC)",
  "   xof 200 1 2980cff5885671a18533599f1b8b4b7091d9fde661d6fda516222a1330498c615d0ecda18d5a342dfedc086f414fa38c709ed6fb0f08789518f89804faa3d7b737d421fd61b4d636d179803240bfc6739eaaf2001c0843961899148badd171f44bc0de19067568f4e7d288c2d8a5ad61186f511e95fee5356c9849efe4294b57a1551f6b2a8668eb02ac8f1d445450a6d84883cae00bd39bff5cb9fc65ee22538abd9c923b440028aa9f07dfb4abc47e8a6e1353fa92208e68ca65b160b8a5222d40a5267dcd1118",
  "    then 200 0 0 77 1 200 1 200 (030000BD) (030000BC)",
  "   at once 1 32 0c18462f5bce9c744ec2b4efc4484ab2e88cc039139b3c0a68e65cc041d94005",
  " digest BLAKE2B-512 BLAKE2b512",
  " fetched BLAKE2B-512",
  " 1056 64 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1",
  " 1056 64 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0|BLAKE2b512|1.3.6.1.4.1.1722.12.2.1.16|BLAKE2B-512 1",
  "  init 1 -1 1 1 (0300009F)",
  "   update 64 1 1 1",
  "   final 1 64 02d261ad56a526331b643dd2186de9a82e72a58223cd1e723686c53d869b83b94632b7b647ab2afc0d522e29da3a5615b741d82852e0df41b66007dbcba90543",
  "   again 0 0 1 0 1 64 (030000BC) (030000BD) (030000BC)",
  "   xof 0 1 ",
  "    then 64 0 0 77 1 64 1 64 (030000BD) (030000BC)",
  "   xof 1 0  (1C8000DA)",
  "    then 64 0 0 77 1 64 1 64 (030000BD) (030000BC)",
  "   xof 32 0  (1C8000DA)",
  "    then 64 0 0 77 1 64 1 64 (030000BD) (030000BC)",
  "   xof 33 0  (1C8000DA)",
  "    then 64 0 0 77 1 64 1 64 (030000BD) (030000BC)",
  "   xof 63 0  (1C8000DA)",
  "    then 64 0 0 77 1 64 1 64 (030000BD) (030000BC)",
  "   xof 64 1 02d261ad56a526331b643dd2186de9a82e72a58223cd1e723686c53d869b83b94632b7b647ab2afc0d522e29da3a5615b741d82852e0df41b66007dbcba90543",
  "    then 64 0 0 77 1 64 1 64 (030000BD) (030000BC)",
  "   xof 200 1 02d261ad56a526331b643dd2186de9a82e72a58223cd1e723686c53d869b83b94632b7b647ab2afc0d522e29da3a5615b741d82852e0df41b66007dbcba90543",
  "    then 64 0 0 77 1 64 1 64 (030000BD) (030000BC)",
  "   at once 1 64 40a374727302d9a4769c17b5f409ff32f58aa24ff122d7603e4fda1509e919d4107a52c57570a6d94e50967aea573b11f86f473f537565c66f7039830a85d186",
  " digest blake2s-256 BLAKE2s256",
  " fetched BLAKE2S-256",
  " 1057 32 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1",
  " 1057 32 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0|BLAKE2s256|1.3.6.1.4.1.1722.12.2.2.8|BLAKE2S-256 1",
  "  init 1 -1 1 1 (0300009F)",
  "   update 32 1 1 1",
  "   final 1 32 4ab8a3dd1ddf8ad43dab13a27f66a6544f290597fa96040e0e1db9263aa479f8",
  "   again 0 0 1 0 1 32 (030000BC) (030000BD) (030000BC)",
  "   xof 0 1 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 1 0  (1C8000DA)",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 32 1 4ab8a3dd1ddf8ad43dab13a27f66a6544f290597fa96040e0e1db9263aa479f8",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 33 1 4ab8a3dd1ddf8ad43dab13a27f66a6544f290597fa96040e0e1db9263aa479f8",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 63 1 4ab8a3dd1ddf8ad43dab13a27f66a6544f290597fa96040e0e1db9263aa479f8",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 64 1 4ab8a3dd1ddf8ad43dab13a27f66a6544f290597fa96040e0e1db9263aa479f8",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 200 1 4ab8a3dd1ddf8ad43dab13a27f66a6544f290597fa96040e0e1db9263aa479f8",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   at once 1 32 e8f91c6ef232a041452ab0e149070cdd7dd1769e75b3a5921be37876c45c9900",
  " digest null null",
  " fetched NULL",
  " 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0|NULL 1",
  "  init 1 -1 1 1 (0300009F)",
  "   update 0 1 1 1",
  "   final 1 0 ",
  "   again 0 0 1 0 1 0 (030000BC) (030000BD) (030000BC)",
  "   xof 0 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 1 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 32 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 33 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 63 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 64 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 200 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   at once 1 0 ",
  " digest  null",
  " fetched null (0308010C Global default library context, Algorithm ( : 0), Properties (<null>))",
  " digest md4 MD4",
  " fetched null (0308010C Global default library context, Algorithm (md4 : 100), Properties (<null>))",
  " 257 16 0 1 0 0 0 0 1 1 1 0 0 0 0 0 0 1",
  "  init 1 -1 0 1 (0300009F) (0308010C Global default library context, Algorithm (MD4 : 100), Properties ()) (03000086)",
  "   at once 0 77  (0308010C Global default library context, Algorithm (MD4 : 100), Properties ()) (03000086)",
  " digest RSA-SHA256 SHA256",
  " fetched null (0308010C Global default library context, Algorithm (RSA-SHA256 : 0), Properties (<null>))",
  " 672 32 8 1 1 1 1 0 0 0 0 0 0 0 0 0 0 1",
  "  init 1 -1 1 1 (0300009F)",
  "   update 32 1 1 1",
  "   final 1 32 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "   again 0 0 1 0 1 32 (030000BC) (030000BD) (030000BC)",
  "   xof 0 0 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 1 0 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 32 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 33 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 63 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 64 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 200 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   at once 1 32 ae4b3280e56e2faf83f414a6e3dabe9d5fbe18976544c05fed121accb85b53fc",
  " digest sha-256 SHA256",
  " fetched SHA2-256",
  " 672 32 8 1 1 1 1 0 0 0 0 0 0 0 0 0 0 1",
  " 672 32 8 0 1 1 1 0 0 0 0 0 0 0 0 0 0|SHA256|2.16.840.1.101.3.4.2.1|SHA2-256|SHA-256 1",
  "  init 1 -1 1 1 (0300009F)",
  "   update 32 1 1 1",
  "   final 1 32 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "   again 0 0 1 0 1 32 (030000BC) (030000BD) (030000BC)",
  "   xof 0 0 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 1 0 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 32 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 33 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 63 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 64 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 200 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   at once 1 32 ae4b3280e56e2faf83f414a6e3dabe9d5fbe18976544c05fed121accb85b53fc",
  " digest 2.16.840.1.101.3.4.2.1 SHA256",
  " fetched SHA2-256",
  " 672 32 8 1 1 1 1 0 0 0 0 0 0 0 0 0 0 1",
  " 672 32 8 0 1 1 1 0 0 0 0 0 0 0 0 0 0|SHA256|2.16.840.1.101.3.4.2.1|SHA2-256|SHA-256 1",
  "  init 1 -1 1 1 (0300009F)",
  "   update 32 1 1 1",
  "   final 1 32 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "   again 0 0 1 0 1 32 (030000BC) (030000BD) (030000BC)",
  "   xof 0 0 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 1 0 ",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 32 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 33 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 63 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 64 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   xof 200 1 f22b2e614e92d6453612b707385038300293d2cc292b148bc5335754b5ea30fd",
  "    then 32 0 0 77 1 32 1 32 (030000BD) (030000BC)",
  "   at once 1 32 ae4b3280e56e2faf83f414a6e3dabe9d5fbe18976544c05fed121accb85b53fc",
  " lengths",
  " SHA3-512 1 0 1 64 1 64 1 64 123119ad1d6e168e0f20a3af1fb2e29c76bc3f83711cf3ee3122ae37ef6a1c2e094bd4bc53b7f9a45c9db1f900f87a3759327a659de341ef1a7b1787afbe9ebc 1 64",
  " SHA2-512/256 0 0 0 0 0 0 1 32 daca0762a6678e4e26cb8a893d71d72cf3239e29cc837629590b84625dec14af 1 32",
  " SHA2-224 0 0 0 0 0 0 1 28 e615202185aabe2aca924bec29e5a12384f8339eae4e64c9cba9f1da 1 28",
  " SHA1 0 0 0 0 0 0 1 20 0c7a623fd2bbc05b06423be359e4021d36e721ad 1 20",
  " SHA3-224 1 0 1 28 1 28 1 28 5fb2b598ee40ef6f46e82cb8264984aaee891c680d89af5c3c36ed45 1 28",
  " SHA3-384 1 0 1 48 1 48 1 48 427eb9311db30f28bc248174a913c1e5a7948abf0859e522d5b99e29672b3dbbc45fb0f538ee3c98b728cc47396f6998 1 48",
  " RIPEMD-160 0 0 0 0 0 0 1 20 6d8d360567ac2cc8c4ec11deede0adcacdda388a 1 20",
  " SHA2-512 0 0 0 0 0 0 1 64 8081da5f9c1e3d0e1aa16f604d5e5064543cff5d7bace2bb312252461e151b3fe0f034ea8dc1dacff3361a892d625fbe1b614cda265f87a473c24b0fa1d91dfd 1 64",
  " SHA2-512/224 0 0 0 0 0 0 1 28 00fec611d324972280d5b8d125bd43dd6ea2515ce38c3b888e613a07 1 28",
  " SHAKE-256 1 0  1 1 1 0  1 1",
  " SHA2-384 0 0 0 0 0 0 1 48 4f895854c1a4fc5aa2e0456eaf8d0ecaa70c196bd901153861d76b8fa3cd95ceea29eab6a279f8b08437703ce0b4b91a 1 48",
  " SM3 0 0 0 0 0 0 1 32 d18c17ef9f985ba361f06b599a1ec3cae9bd5de6967cac33944e5f8b67b6dcc2 1 32",
  " SHA3-256 1 0 1 32 1 32 1 32 1186d49a4ad620618f760f29da2c593b2ec2cc2ced69dc16817390d861e62253 1 32",
  " MD5 0 0 0 0 0 0 1 16 b95f67f61ebb03619622d798f45fc2d3 1 16",
  " BLAKE2S-256 1 0 0 0 0 0 1 32 e8f91c6ef232a041452ab0e149070cdd7dd1769e75b3a5921be37876c45c9900 1 32 (1C8000DA) (1C8000DA)",
  " SHA2-256 0 0 0 0 0 0 1 32 ae4b3280e56e2faf83f414a6e3dabe9d5fbe18976544c05fed121accb85b53fc 1 32",
  " BLAKE2B-512 1 0 0 0 0 0 1 64 40a374727302d9a4769c17b5f409ff32f58aa24ff122d7603e4fda1509e919d4107a52c57570a6d94e50967aea573b11f86f473f537565c66f7039830a85d186 1 64 (1C8000DA) (1C8000DA)",
  " MD5-SHA1 0 0 0 0 0 0 1 36 b95f67f61ebb03619622d798f45fc2d30c7a623fd2bbc05b06423be359e4021d36e721ad 1 36",
  " SHAKE-128 1 0  1 1 1 0  1 1",
  " NULL 1 0  1 0 1 0  1 0",
  " SHA2-256/192 0 0 0 0 0 0 1 24 ae4b3280e56e2faf83f414a6e3dabe9d5fbe18976544c05f 1 24",
  " KECCAK-224 1 0 1 28 1 28 1 28 2d0099dfb7a1f00f1795e0b805ec0c020cf36f8dc9977aaf974344fb 1 28",
  " KECCAK-256 1 0 1 32 1 32 1 32 f84a97f1f0a956e738abd85c2e0a5026f8874e3ec09c8f012159dfeeaab2b156 1 32",
  " KECCAK-384 1 0 1 48 1 48 1 48 e899080be7ee51cc543627dfbf771852107a14f0b8106ba238ca8ef8fa68211b4d635877a30d691818d465264f6c2019 1 48",
  " KECCAK-512 1 0 1 64 1 64 1 64 b914cef4c879a4099d8b8ad040cb12738f03d481c35323e03c6a886cacf225e34e5cddac704a97a8358c09d74fd78d5aac7f44154a1c58be9feef59b47063cbf 1 64",
  " KECCAK-KMAC-128 1 0 1 1 1 31 1 32 0c18462f5bce9c744ec2b4efc4484ab2e88cc039139b3c0a68e65cc041d94005 1 33",
  " KECCAK-KMAC-256 1 0 1 1 1 63 1 64 989379708ec2eaad7ffc9edc112484ba7ea6ba612df745720487fb2392f6f0c09eaac4fcc28b0901f749246a470384bc9a84a71ca329b311c2baa8886f224bbb 1 65",
  " one object 1 1 1 1 0",
  " sizes -1 0 0 0 null (0300009F)",
  " nothing",
  "  init 1 -1 1 1 (0300009F)",
  "   update 0 1 1 1",
  "   final 1 0 ",
  "   again 0 0 1 0 1 0 (030000BC) (030000BD) (030000BC)",
  "   xof 0 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 1 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 32 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 33 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 63 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 64 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   xof 200 1 ",
  "    then 0 0 0 77 1 0 1 0 (030000BD) (030000BC)",
  "   at once 1 0 ",
  " no digest 0 (0300008B)",
  " 0 1 0",
  " 0 (030000DA)",
  " 1 1",
  " another 1 1 1 20 1 1 a9993e364706816aba3e25717850c26c9cd0d89d 1 1",
  " a failed beginning 1 0 1 16 1 1 1 ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad (0308010C Global default library context, Algorithm (MD4 : 100), Properties ()) (03000086)",
  " lengths again 1 1 1 -1 0 77 1 1 1 1 3 1 3 1 1 1 1 -1 0 77 1 1 1 1 3 1 3 1",
  " HMAC 32 0c5389122d452b6785038c3ce64a1076b7e119f75ab1ec5401ab04a9824eaf8e 1",
  " 8ab2b9951b2fff3cadb976cab63dc36e32b5884d87fb4c5faf33be61f6e531f2 1 f4a06037e2678bbb55f2d9e41892cbf5121d24dd",
  " shake128 1 0 1 9",
  " md4 1 0 1 9 (0308010C Global default library context, Algorithm (MD4 : 100), Properties (<null>)) (0308010C Global default library context, Algorithm (md4 : 100), Properties (<null>)) (0300009F)",
  " null 1 9 1 9 (0300009F)",
  " sha3-256 0 32 17258979e39c950aac717e21bba2071c65a4be8ca13ca58f4c4f8ae9c7d31459 0 32 17258979e39c950aac717e21bba2071c65a4be8ca13ca58f4c4f8ae9c7d31459",
  " blake2b512 0 64 751a1d3f95de31ad6557a0b759f73ab4d2c713f8e33cd549afae58aab376a97be9d468f0409f38e66b1a104ba217be47f8fb10d9c8176e55c4f1d2d399d39de9 0 64 751a1d3f95de31ad6557a0b759f73ab4d2c713f8e33cd549afae58aab376a97be9d468f0409f38e66b1a104ba217be47f8fb10d9c8176e55c4f1d2d399d39de9",
  " sm3 0 32 b0e510338e9f63527bc4f658d1514e6af058b29fb043816281393810b1ec1328 0 32 b0e510338e9f63527bc4f658d1514e6af058b29fb043816281393810b1ec1328",
  " KECCAK-KMAC-128 1 9 1 0 (0300009F)",
  " RSA-MD4 MD4 null RSA-MD5 MD5 null RSA-MDC2 MDC2 null RSA-RIPEMD160 RIPEMD160 null RSA-SHA1 SHA1 null RSA-SHA1-2 RSA-SHA1 null RSA-SHA224 SHA224 null RSA-SHA256 SHA256 null RSA-SHA3-224 SHA3-224 null RSA-SHA3-256 SHA3-256 null RSA-SHA3-384 SHA3-384 null RSA-SHA3-512 SHA3-512 null RSA-SHA384 SHA384 null RSA-SHA512 SHA512 null RSA-SHA512/224 SHA512-224 null RSA-SHA512/256 SHA512-256 null RSA-SM3 SM3 null blake2b512 null BLAKE2b512 blake2s256 null BLAKE2s256 id-rsassa-pkcs1-v1_5-with-sha3-224 SHA3-224 null id-rsassa-pkcs1-v1_5-with-sha3-256 SHA3-256 null id-rsassa-pkcs1-v1_5-with-sha3-384 SHA3-384 null id-rsassa-pkcs1-v1_5-with-sha3-512 SHA3-512 null md4 null MD4 md4WithRSAEncryption MD4 null md5 null MD5 md5-sha1 null MD5-SHA1 md5WithRSAEncryption MD5 null mdc2 null MDC2 mdc2WithRSA MDC2 null ripemd RIPEMD160 null ripemd160 null RIPEMD160 ripemd160WithRSA RIPEMD160 null rmd160 RIPEMD160 null sha1 null SHA1 sha1WithRSAEncryption SHA1 null sha224 null SHA224 sha224WithRSAEncryption SHA224 null sha256 null SHA256 sha256WithRSAEncryption SHA256 null sha3-224 null SHA3-224 sha3-256 null SHA3-256 sha3-384 null SHA3-384 sha3-512 null SHA3-512 sha384 null SHA384 sha384WithRSAEncryption SHA384 null sha512 null SHA512 sha512-224 null SHA512-224 sha512-224WithRSAEncryption SHA512-224 null sha512-256 null SHA512-256 sha512-256WithRSAEncryption SHA512-256 null sha512WithRSAEncryption SHA512 null shake128 null SHAKE128 shake256 null SHAKE256 sm3 null SM3 sm3WithRSAEncryption SM3 null ssl3-md5 MD5 null ssl3-sha1 SHA1 null whirlpool null whirlpool",
  " SHA3-512 1 SHA2-512/256 1 SHA2-224 1 SHA1 1 SHA3-224 1 SHA3-384 1 RIPEMD-160 1 SHA2-512 1 SHA2-512/224 1 SHAKE-256 1 SHA2-384 1 SM3 1 SHA3-256 1 MD5 1 BLAKE2S-256 1 SHA2-256 1 BLAKE2B-512 1 MD5-SHA1 1 SHAKE-128 1 NULL 1 SHA2-256/192 1 KECCAK-224 1 KECCAK-256 1 KECCAK-384 1 KECCAK-512 1 KECCAK-KMAC-128 1 KECCAK-KMAC-256 1",
  " FIPS 0 1 1 1 0 1 1 (0308010C Global default library context, Algorithm (sha256 : 103), Properties (<null>)) (0308010C Global default library context, Algorithm (SHA256 : 103), Properties ()) (03000086)"]

/-- spec 021 FR25: what the same calls print here is what they print in the release. -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.DigestsTest
