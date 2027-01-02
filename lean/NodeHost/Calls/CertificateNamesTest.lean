import NodeHost.Printed

/-! `crates/node-source/tests/openssl/certificate_names.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.CertificateNamesTest

open Node.Cpp

section
variable [Surroundings]

/-- The place of `(anonymous namespace)::Fields::extensions`. -/
@[simp] abbrev at_unnamed_Fields_extensions : Nat := 64

/-- The place of `(anonymous namespace)::Fields::identifiers`. -/
@[simp] abbrev at_unnamed_Fields_identifiers : Nat := 56

/-- The place of `(anonymous namespace)::Fields::inner`. -/
@[simp] abbrev at_unnamed_Fields_inner : Nat := 16

/-- The place of `(anonymous namespace)::Fields::inside`. -/
@[simp] abbrev at_unnamed_Fields_inside : Nat := 72

/-- The place of `(anonymous namespace)::Fields::issuer`. -/
@[simp] abbrev at_unnamed_Fields_issuer : Nat := 24

/-- The place of `(anonymous namespace)::Fields::key`. -/
@[simp] abbrev at_unnamed_Fields_key : Nat := 48

/-- The place of `(anonymous namespace)::Fields::more`. -/
@[simp] abbrev at_unnamed_Fields_more : Nat := 96

/-- The place of `(anonymous namespace)::Fields::outer`. -/
@[simp] abbrev at_unnamed_Fields_outer : Nat := 80

/-- The place of `(anonymous namespace)::Fields::serial`. -/
@[simp] abbrev at_unnamed_Fields_serial : Nat := 8

/-- The place of `(anonymous namespace)::Fields::signature`. -/
@[simp] abbrev at_unnamed_Fields_signature : Nat := 88

/-- The place of `(anonymous namespace)::Fields::subject`. -/
@[simp] abbrev at_unnamed_Fields_subject : Nat := 40

/-- The place of `(anonymous namespace)::Fields::validity`. -/
@[simp] abbrev at_unnamed_Fields_validity : Nat := 32

/-- The place of `(anonymous namespace)::Fields::version`. -/
@[simp] abbrev at_unnamed_Fields_version : Nat := 0

/-- How many bytes a `std::initializer_list<const char *>` has. -/
@[simp] abbrev size_of_std_initializer_list : Nat := 16

/-- How many bytes a `std::initializer_list<unsigned int>` has. -/
@[simp] abbrev size_of_std_initializer_list_unsigned_int : Nat := 16

/-- How many bytes a `(anonymous namespace)::Fields` has. -/
@[simp] abbrev size_of_unnamed_Fields : Nat := 104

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
  /-- `BIO_ctrl` -/
  BIO_ctrl : Ptr → Int32 → Int64 → Ptr → M Int64
  /-- `BIO_free_all` -/
  BIO_free_all : Ptr → M Unit
  /-- `BIO_new` -/
  BIO_new : Ptr → M Ptr
  /-- `BIO_s_mem` -/
  BIO_s_mem : M Ptr
  /-- `CRYPTO_free` -/
  CRYPTO_free : Ptr → Ptr → Int32 → M Unit
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit
  /-- `X509_NAME_print_ex` -/
  X509_NAME_print_ex : Ptr → Ptr → Int32 → UInt64 → M Int32
  /-- `X509_check_email` -/
  X509_check_email : Ptr → Ptr → UInt64 → UInt32 → M Int32
  /-- `X509_check_host` -/
  X509_check_host : Ptr → Ptr → UInt64 → UInt32 → Ptr → M Int32
  /-- `X509_check_ip` -/
  X509_check_ip : Ptr → Ptr → UInt64 → UInt32 → M Int32
  /-- `X509_free` -/
  X509_free : Ptr → M Unit
  /-- `X509_get_subject_name` -/
  X509_get_subject_name : Ptr → M Ptr
  /-- `d2i_X509` -/
  d2i_X509 : Ptr → Ptr → Int64 → M Ptr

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
  Node.Cpp.zeros 3000,
  Node.Cpp.zeros 4,
  Node.Cpp.zeros 6000,
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 85 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 86 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 60 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 87 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 88 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 89 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 90 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 91 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 92 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 93 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 33 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 44 0))],
  Node.Cpp.text 1 "310b3009060355040613025345310e300c060355040a0c054f7267c3a9310f300d0603550403130661206e616d65",
  Node.Cpp.text 1 "311830160603550403130f612c622b6322645c653c663e673b68",
  Node.Cpp.text 1 "310c300a060355040313032078203109300706035504031300310b3009060355040313022378310a30080603550403130120",
  Node.Cpp.text 1 "310b3009060355040c0c020a78310d300b060355040c0c04f09f9880",
  Node.Cpp.text 1 "31143008060355040b13016130080603550403130162310a300806035504031401e9310a300806032a03040c0178310d300b06035504031e0400e9263a",
  Node.Cpp.text 1 "310b3009060355040303020061",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 " ",
  Node.Cpp.text 1 "%.1s",
  Node.Cpp.text 1 "[%02x]",
  Node.Cpp.text 1 "7f000001",
  Node.Cpp.text 1 "7f000002",
  Node.Cpp.text 1 "00000000000000000000000000000001",
  Node.Cpp.text 1 "00000000000000000000ffff7f000001",
  Node.Cpp.text 1 "87047f000001",
  Node.Cpp.text 1 "871000000000000000000000000000000001",
  Node.Cpp.text 1 "127.0.0.1",
  Node.Cpp.text 1 "82093132372e302e302e31",
  Node.Cpp.text 1 "0603550403",
  Node.Cpp.text 1 "a@example.com",
  Node.Cpp.text 1 "a@EXAMPLE.COM",
  Node.Cpp.text 1 "A@example.com",
  Node.Cpp.text 1 "b@example.com",
  Node.Cpp.text 1 "a@example.org",
  Node.Cpp.text 1 "example.com",
  Node.Cpp.text 1 "81",
  Node.Cpp.text 1 "s@example.com",
  Node.Cpp.text 1 "82",
  Node.Cpp.text 1 "www.example.com",
  Node.Cpp.text 1 "06092a864886f70d010901",
  Node.Cpp.text 1 "*.example.com",
  Node.Cpp.text 1 "w*.example.com",
  Node.Cpp.text 1 "a.www.example.com",
  Node.Cpp.text 1 "wa.www.example.com",
  Node.Cpp.text 1 ".example.com",
  Node.Cpp.text 1 "www.sub.example.com",
  Node.Cpp.text 1 "cn.example.com",
  Node.Cpp.numbers 18 1 [119, 119, 119, 46, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 0, 120, 0],
  Node.Cpp.text 1 "*w.example.com",
  Node.Cpp.text 1 "WWW.EXAMPLE.COM",
  Node.Cpp.text 1 "w.example.com",
  Node.Cpp.text 1 "xw.example.com",
  Node.Cpp.text 1 "www.example.org",
  Node.Cpp.text 1 "crates/node-source/tests/openssl/certificate_names.cc",
  Node.Cpp.text 1 "30",
  Node.Cpp.text 1 "0603551d11",
  Node.Cpp.text 1 "16",
  Node.Cpp.text 1 "%s%s",
  Node.Cpp.text 1 "31",
  Node.Cpp.text 1 "04",
  Node.Cpp.text 1 "%s%s%s",
  Node.Cpp.text 1 "%02x",
  Node.Cpp.text 1 "%s%02x%s",
  Node.Cpp.text 1 "%s81%02x%s",
  Node.Cpp.text 1 "%s82%04x%s",
  Node.Cpp.text 1 "a003020102",
  Node.Cpp.text 1 "020101",
  Node.Cpp.text 1 "300d06092a864886f70d01010b0500",
  Node.Cpp.text 1 "170d3236303130323033303430355a170d3336303130323033303430355a",
  Node.Cpp.text 1 "310b3009060355040613025345",
  Node.Cpp.text 1 "3059301306072a8648ce3d020106082a8648ce3d030107034200046b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5",
  Node.Cpp.text 1 "300f0603551d130101ff040530030101ff",
  Node.Cpp.text 1 "03050000112233",
  Node.Cpp.text 1 "\n",
  Node.Cpp.text 1 ":error:",
  Node.Cpp.text 1 " (%.8s",
  Node.Cpp.text 1 "%s%.*s)",
  Node.Cpp.text 1 " %s",
  Node.Cpp.text 1 "null",
  Node.Cpp.text 1 " %ld",
  Node.Cpp.text 1 "0603551d0e",
  Node.Cpp.text 1 "0603551d0f",
  Node.Cpp.text 1 "0603551d12",
  Node.Cpp.text 1 "0603551d13",
  Node.Cpp.text 1 "0603551d1e",
  Node.Cpp.text 1 "0603551d23",
  Node.Cpp.text 1 "0603551d25",
  Node.Cpp.text 1 "06082b06010505070101",
  Node.Cpp.text 1 "0101ff"]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0]).toArray

/-- `std::initializer_list::begin`, initializer_list:83 -/
def std.initializer_list.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Ptr") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_unsigned_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "UInt32") this)

/-- `(anonymous namespace)::Digit`, openssl/certificates.h:17 -/
def unnamed.Digit (c : Int8) : M Int32 := do
  let mut c' : Int8 := c
  let mut t1 : Int32 := (default : Int32) -- :17
  if (decide ((cast Int32 c') ≤ (cast Int32 (57 : Int8)))) then
    let t2 : Int32 ← sub (cast Int32 c') (cast Int32 (48 : Int8))
    t1 := t2
  else
    let t3 : Int32 ← sub (cast Int32 c') (cast Int32 (97 : Int8))
    let t4 : Int32 ← add t3 (10 : Int32)
    t1 := t4
  let t5 : Int32 := t1
  return t5

/-- `kSubjectNames`, openssl/certificates.h:121 -/
def k.kSubjectNames : M Ptr := do
  return (Ptr.to 60 0)

/-- `(anonymous namespace)::Word`, openssl/certificates.h:100 :103 -/
def unnamed.Word.loop_103 (text' : Ptr) (digits : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :103
    let t3 : Ptr ← forward text' (toInt i) 1
    let t4 : Int8 ← load Int8 t3
    if !((cast Int32 t4) != (0 : Int32)) then
      break
    let t5 : Int32 ← mul (2 : Int32) i
    let t6 : Ptr ← forward digits (toInt t5) 1
    let t7 : Ptr ← forward text' (toInt i) 1
    let t8 : Int8 ← load Int8 t7
    let t9 : Ptr ← alloc 8
    store t9 (cast Int32 (cast UInt8 t8))
    let t10 : Int32 ← Library.snprintf t6 (cast UInt64 (3 : Int32)) (Ptr.to 66 0) t9
    let t11 : Int32 := i
    let t12 : Int32 ← add t11 (1 : Int32)
    let t13 : Int32 := t12
    i := t13
  return i

/-- `(anonymous namespace)::Wrap`, openssl/certificates.h:92 -/
def unnamed.Wrap (to : Ptr) (size : UInt64) (tag : Ptr) (inside : Ptr) : M Unit := do
  let mut to' : Ptr := to
  let mut size' : UInt64 := size
  let mut tag' : Ptr := tag
  let mut inside' : Ptr := inside
  let t1 : UInt64 ← Library.strlen inside' -- :93
  let t2 : Int32 ← quotient (cast Int32 t1) (2 : Int32)
  let mut n : Int32 := t2
  if (decide (n < (128 : Int32))) then -- :94
    let t3 : Ptr ← alloc 24
    store t3 tag'
    store (t3 +ₚ 8) n
    store (t3 +ₚ 16) inside'
    let t4 : Int32 ← Library.snprintf to' size' (Ptr.to 67 0) t3
  if ((decide (n ≥ (128 : Int32))) && (decide (n < (256 : Int32)))) then -- :95
    let t5 : Ptr ← alloc 24
    store t5 tag'
    store (t5 +ₚ 8) n
    store (t5 +ₚ 16) inside'
    let t6 : Int32 ← Library.snprintf to' size' (Ptr.to 68 0) t5
  if (decide (n ≥ (256 : Int32))) then -- :96
    let t7 : Ptr ← alloc 24
    store t7 tag'
    store (t7 +ₚ 8) n
    store (t7 +ₚ 16) inside'
    let t8 : Int32 ← Library.snprintf to' size' (Ptr.to 69 0) t7

/-- `(anonymous namespace)::Word`, openssl/certificates.h:100 -/
def unnamed.Word (to : Ptr) (size : UInt64) (tag : Ptr) (text : Ptr) : M Unit := do
  let mut to' : Ptr := to
  let mut size' : UInt64 := size
  let mut tag' : Ptr := tag
  let mut text' : Ptr := text
  let digits : Ptr ← alloc 1000 -- :101
  let t1 : Ptr ← forward digits (toInt (0 : Int32)) 1 -- :102
  let t2 : Int8 := (cast Int8 (0 : Int32))
  store t1 t2
  let mut i : Int32 := (0 : Int32) -- :103
  let loop_103 : Int32 ← unnamed.Word.loop_103 text' digits i -- :103
  i := loop_103
  unnamed.Wrap to' size' tag' digits -- :104

/-- `(anonymous namespace)::Fields::Fields`, openssl/certificates.h:43 -/
def unnamed.Fields.Fields_43 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_version)
  store (this +ₚ at_unnamed_Fields_version) t1
  let t2 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_serial)
  store (this +ₚ at_unnamed_Fields_serial) t2
  let t3 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_inner)
  store (this +ₚ at_unnamed_Fields_inner) t3
  let t4 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_issuer)
  store (this +ₚ at_unnamed_Fields_issuer) t4
  let t5 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_validity)
  store (this +ₚ at_unnamed_Fields_validity) t5
  let t6 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_subject)
  store (this +ₚ at_unnamed_Fields_subject) t6
  let t7 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_key)
  store (this +ₚ at_unnamed_Fields_key) t7
  let t8 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_identifiers)
  store (this +ₚ at_unnamed_Fields_identifiers) t8
  let t9 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_extensions)
  store (this +ₚ at_unnamed_Fields_extensions) t9
  let t10 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_inside)
  store (this +ₚ at_unnamed_Fields_inside) t10
  let t11 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_outer)
  store (this +ₚ at_unnamed_Fields_outer) t11
  let t12 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_signature)
  store (this +ₚ at_unnamed_Fields_signature) t12
  let t13 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_more)
  store (this +ₚ at_unnamed_Fields_more) t13

/-- `(anonymous namespace)::Close`, openssl/certificates.h:29 :32 -/
def unnamed.Close.loop_32 (from_' : Int32) (more : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :32
    if !(decide (i ≥ from_')) then
      break
    let t7 : Ptr ← forward (Ptr.to 0 0) (toInt i) 1
    let t8 : UInt8 ← load UInt8 t7
    let t9 : Int32 ← add i more
    let t10 : Ptr ← forward (Ptr.to 0 0) (toInt t9) 1
    let t11 : UInt8 := t8
    store t10 t11
    let t12 : Int32 := i
    let t13 : Int32 ← sub t12 (1 : Int32)
    let t14 : Int32 := t13
    i := t14
  return i

/-- `(anonymous namespace)::Close`, openssl/certificates.h:29 -/
def unnamed.Close (from_ : Int32) : M Unit := do
  let mut from_' : Int32 := from_
  let t1 : Int32 ← load Int32 (Ptr.to 1 0) -- :30
  let t2 : Int32 ← sub t1 from_'
  let mut n : Int32 := t2
  let mut more : Int32 := (if (decide (n < (128 : Int32))) then (1 : Int32) else (if (decide (n < (256 : Int32))) then (2 : Int32) else (3 : Int32))) -- :31
  let t5 : Int32 ← load Int32 (Ptr.to 1 0) -- :32
  let t6 : Int32 ← sub t5 (1 : Int32)
  let mut i : Int32 := t6
  let loop_32 : Int32 ← unnamed.Close.loop_32 from_' more i -- :32
  i := loop_32
  let t15 : Int32 ← load Int32 (Ptr.to 1 0) -- :33
  let t16 : Int32 ← add t15 more
  let t17 : Int32 := t16
  store (Ptr.to 1 0) t17
  if (more == (1 : Int32)) then -- :34
    let t18 : Ptr ← forward (Ptr.to 0 0) (toInt from_') 1
    let t19 : UInt8 := (cast UInt8 n)
    store t18 t19
  if (more == (2 : Int32)) then -- :35
    let t20 : Ptr ← forward (Ptr.to 0 0) (toInt from_') 1
    let t21 : UInt8 := (cast UInt8 (129 : Int32))
    store t20 t21
  if (more == (2 : Int32)) then -- :36
    let t22 : Int32 ← add from_' (1 : Int32)
    let t23 : Ptr ← forward (Ptr.to 0 0) (toInt t22) 1
    let t24 : UInt8 := (cast UInt8 n)
    store t23 t24
  if (more == (3 : Int32)) then -- :37
    let t25 : Ptr ← forward (Ptr.to 0 0) (toInt from_') 1
    let t26 : UInt8 := (cast UInt8 (130 : Int32))
    store t25 t26
  if (more == (3 : Int32)) then -- :38
    let t27 : Int32 ← shiftRight n (8 : Int32)
    let t28 : Int32 ← add from_' (1 : Int32)
    let t29 : Ptr ← forward (Ptr.to 0 0) (toInt t28) 1
    let t30 : UInt8 := (cast UInt8 t27)
    store t29 t30
  if (more == (3 : Int32)) then -- :39
    let t31 : Int32 ← add from_' (2 : Int32)
    let t32 : Ptr ← forward (Ptr.to 0 0) (toInt t31) 1
    let t33 : UInt8 := (cast UInt8 (n &&& (255 : Int32)))
    store t32 t33

/-- `(anonymous namespace)::Open`, openssl/certificates.h:25 -/
def unnamed.Open (tag : Int32) : M Int32 := do
  let mut tag' : Int32 := tag
  let t1 : Int32 ← load Int32 (Ptr.to 1 0) -- :26
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 1 0) t3
  let t4 : Ptr ← forward (Ptr.to 0 0) (toInt t1) 1
  let t5 : UInt8 := (cast UInt8 tag')
  store t4 t5
  let t6 : Int32 ← load Int32 (Ptr.to 1 0) -- :27
  return t6

/-- `(anonymous namespace)::Put`, openssl/certificates.h:20 :21 -/
def unnamed.Put.loop_21 (digits' : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :21
    let t1 : Ptr ← forward digits' (toInt i) 1
    let t2 : Int8 ← load Int8 t1
    if !((cast Int32 t2) != (0 : Int32)) then
      break
    let t3 : Ptr ← forward digits' (toInt i) 1
    let t4 : Int8 ← load Int8 t3
    let t5 : Int32 ← unnamed.Digit t4
    let t6 : Int32 ← mul t5 (16 : Int32)
    let t7 : Int32 ← add i (1 : Int32)
    let t8 : Ptr ← forward digits' (toInt t7) 1
    let t9 : Int8 ← load Int8 t8
    let t10 : Int32 ← unnamed.Digit t9
    let t11 : Int32 ← add t6 t10
    let t12 : Int32 ← load Int32 (Ptr.to 1 0)
    let t13 : Int32 ← add t12 (1 : Int32)
    let t14 : Int32 := t13
    store (Ptr.to 1 0) t14
    let t15 : Ptr ← forward (Ptr.to 0 0) (toInt t12) 1
    let t16 : UInt8 := (cast UInt8 t11)
    store t15 t16
    let t17 : Int32 ← add i (2 : Int32)
    let t18 : Int32 := t17
    i := t18
  return i

/-- `(anonymous namespace)::Put`, openssl/certificates.h:20 -/
def unnamed.Put (digits : Ptr) : M Unit := do
  let mut digits' : Ptr := digits
  let mut i : Int32 := (0 : Int32) -- :21
  let loop_21 : Int32 ← unnamed.Put.loop_21 digits' i -- :21
  i := loop_21

/-- `(anonymous namespace)::Make`, openssl/certificates.h:62 :69 -/
def unnamed.Make.loop_69 (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :69
    if !(begin1 != end1) then
      break
    let t14 : Ptr ← load Ptr begin1
    let mut name : Ptr := t14
    let t15 : Int32 ← unnamed.Open (48 : Int32) -- :70
    let mut from_ : Int32 := t15
    unnamed.Put name -- :71
    unnamed.Close from_ -- :72
    let t16 : Ptr := begin1
    let t17 : Ptr ← forward t16 1 8
    let t18 : Ptr := t17
    begin1 := t18
  return begin1

/-- `(anonymous namespace)::Extend`, openssl/certificates.h:109 -/
def unnamed.Extend (id : Ptr) (critical : Ptr) (value : Ptr) : M Unit := do
  let mut id' : Ptr := id
  let mut critical' : Ptr := critical
  let mut value' : Ptr := value
  let wrapped : Ptr ← alloc 3000 -- :110
  let both : Ptr ← alloc 3000 -- :111
  unnamed.Wrap wrapped (3000 : UInt64) (Ptr.to 64 0) value' -- :112
  let t1 : Ptr ← alloc 24 -- :113
  store t1 id'
  store (t1 +ₚ 8) critical'
  store (t1 +ₚ 16) wrapped
  let t2 : Int32 ← Library.snprintf both (3000 : UInt64) (Ptr.to 65 0) t1
  let t3 : UInt64 ← Library.strlen (Ptr.to 2 0) -- :114
  let mut at_ : UInt64 := t3
  let t4 : Ptr ← forward (Ptr.to 2 0) (toInt at_) 1 -- :115
  unnamed.Wrap t4 ((6000 : UInt64) - at_) (Ptr.to 59 0) both

/-- `(anonymous namespace)::Fields::Fields`, openssl/certificates.h:43 -/
def unnamed.Fields.Fields_43_2 (this : Ptr) : M Unit := do
  store (this +ₚ at_unnamed_Fields_version) (Ptr.to 70 0)
  store (this +ₚ at_unnamed_Fields_serial) (Ptr.to 71 0)
  store (this +ₚ at_unnamed_Fields_inner) (Ptr.to 72 0)
  store (this +ₚ at_unnamed_Fields_issuer) (Ptr.to 15 0)
  store (this +ₚ at_unnamed_Fields_validity) (Ptr.to 73 0)
  store (this +ₚ at_unnamed_Fields_subject) (Ptr.to 74 0)
  store (this +ₚ at_unnamed_Fields_key) (Ptr.to 75 0)
  store (this +ₚ at_unnamed_Fields_identifiers) (Ptr.to 21 0)
  store (this +ₚ at_unnamed_Fields_extensions) (Ptr.to 76 0)
  store (this +ₚ at_unnamed_Fields_inside) (Ptr.to 21 0)
  store (this +ₚ at_unnamed_Fields_outer) (Ptr.to 72 0)
  store (this +ₚ at_unnamed_Fields_signature) (Ptr.to 77 0)
  store (this +ₚ at_unnamed_Fields_more) (Ptr.to 21 0)

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 0) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 78 0) t1
  let t3 : Ptr ← outside.c.place_of_stdout -- :34
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← outside.c.fflush t4

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 84 0) t1

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 83 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 82 0) t2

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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 79 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 80 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 21 0) else (Ptr.to 22 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 81 0) t15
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
    let t6 : Int32 ← outside.c.printf (Ptr.to 66 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 22 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

/-- `kCommon`, openssl/certificate_names.cc:17 -/
def k.kCommon : M Ptr := do
  return (Ptr.to 33 0)

/-- `(anonymous namespace)::Address`, openssl/certificate_names.cc:116 :120 -/
def unnamed.Address.loop_120 (digits' : Ptr) (address : Ptr) (n : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :120
    if !(decide (i < n)) then
      break
    let t5 : Int32 ← mul (2 : Int32) i
    let t6 : Ptr ← forward digits' (toInt t5) 1
    let t7 : Int8 ← load Int8 t6
    let t8 : Int32 ← unnamed.Digit t7
    let t9 : Int32 ← mul t8 (16 : Int32)
    let t10 : Int32 ← mul (2 : Int32) i
    let t11 : Int32 ← add t10 (1 : Int32)
    let t12 : Ptr ← forward digits' (toInt t11) 1
    let t13 : Int8 ← load Int8 t12
    let t14 : Int32 ← unnamed.Digit t13
    let t15 : Int32 ← add t9 t14
    let t16 : Ptr ← forward address (toInt i) 1
    let t17 : UInt8 := (cast UInt8 t15)
    store t16 t17
    let t18 : Int32 := i
    let t19 : Int32 ← add t18 (1 : Int32)
    let t20 : Int32 := t19
    i := t20
  return i

/-- `(anonymous namespace)::Attribute`, openssl/certificate_names.cc:7 -/
def unnamed.Attribute (to : Ptr) (size : UInt64) (type : Ptr) (tag : Ptr) (text : Ptr) : M Unit := do
  let mut to' : Ptr := to
  let mut size' : UInt64 := size
  let mut type' : Ptr := type
  let mut tag' : Ptr := tag
  let mut text' : Ptr := text
  let value : Ptr ← alloc 1000 -- :8
  let both : Ptr ← alloc 1000 -- :9
  let pair : Ptr ← alloc 1000 -- :10
  unnamed.Word value (1000 : UInt64) tag' text' -- :11
  let t1 : Ptr ← alloc 16 -- :12
  store t1 type'
  store (t1 +ₚ 8) value
  let t2 : Int32 ← Library.snprintf both (1000 : UInt64) (Ptr.to 62 0) t1
  unnamed.Wrap pair (1000 : UInt64) (Ptr.to 59 0) both -- :13
  unnamed.Wrap to' size' (Ptr.to 63 0) pair -- :14

/-- `(anonymous namespace)::Host`, openssl/certificate_names.cc:36 -/
def unnamed.Host (outside : Outside) (own : Ptr) (name : Ptr) (size : UInt64) (flags : UInt32) : M Unit := do
  let mut own' : Ptr := own
  let mut name' : Ptr := name
  let mut size' : UInt64 := size
  let mut flags' : UInt32 := flags
  unnamed.S outside name' -- :37
  unnamed.N outside (cast Int64 flags') -- :38
  let peer : Ptr ← alloc 8 -- :39
  store peer Ptr.null
  let t1 : Int32 ← outside.openssl.X509_check_host own' name' size' flags' peer -- :40
  unnamed.N outside (cast Int64 t1)
  let t2 : Ptr ← load Ptr peer -- :41
  unnamed.S outside t2
  let t3 : Ptr ← load Ptr peer -- :42
  outside.openssl.CRYPTO_free t3 (Ptr.to 58 0) (42 : Int32)
  unnamed.End outside -- :43

/-- `(anonymous namespace)::Hosts`, openssl/certificate_names.cc:47 :52 -/
def unnamed.Hosts.loop_52 (outside : Outside) (pattern : Ptr) (own : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :52
    if !(begin2 != end2) then
      break
    let t12 : Ptr ← load Ptr begin2
    let mut host : Ptr := t12
    unnamed.S outside pattern -- :53
    let t13 : UInt64 ← Library.strlen host -- :54
    unnamed.Host outside own host t13 (cast UInt32 (0 : Int32))
    let t14 : Ptr := begin2
    let t15 : Ptr ← forward t14 1 8
    let t16 : Ptr := t15
    begin2 := t16
  return begin2

/-- `kMail`, openssl/certificate_names.cc:18 -/
def k.kMail : M Ptr := do
  return (Ptr.to 44 0)

/-- `(anonymous namespace)::Printed`, openssl/certificate_names.cc:136 :146 -/
def unnamed.Printed.loop_146 (outside : Outside) (text : Ptr) (n : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :146
    if !(decide (i < n)) then
      break
    let t12 : Ptr ← load Ptr text -- :147
    let t13 : Ptr ← forward t12 (toInt i) 1
    let t14 : Int8 ← load Int8 t13
    let mut t18 : Bool := (decide ((cast Int32 t14) ≥ (32 : Int32)))
    if t18 then
      let t15 : Ptr ← load Ptr text
      let t16 : Ptr ← forward t15 (toInt i) 1
      let t17 : Int8 ← load Int8 t16
      t18 := (decide ((cast Int32 t17) < (127 : Int32)))
    let t19 : Bool := t18
    if t19 then
      let t20 : Ptr ← load Ptr text -- :148
      let t21 : Ptr ← forward t20 (toInt i) 1
      let t22 : Ptr ← alloc 8
      store t22 t21
      let t23 : Int32 ← outside.c.printf (Ptr.to 23 0) t22
    else
      let t24 : Ptr ← load Ptr text -- :150
      let t25 : Ptr ← forward t24 (toInt i) 1
      let t26 : Int8 ← load Int8 t25
      let t27 : Ptr ← alloc 8
      store t27 (cast Int32 (cast UInt8 t26))
      let t28 : Int32 ← outside.c.printf (Ptr.to 24 0) t27
    let t29 : Int32 := i
    let t30 : Int32 ← add t29 (1 : Int32)
    let t31 : Int32 := t30
    i := t31
  return i

/-- `(anonymous namespace)::Make`, openssl/certificates.h:62 -/
def unnamed.Make (own : Ptr) : M Unit := do
  let t1 : Int32 := (0 : Int32) -- :63
  store (Ptr.to 1 0) t1
  let t2 : Int32 ← unnamed.Open (48 : Int32) -- :64
  let mut whole : Int32 := t2
  let t3 : Int32 ← unnamed.Open (48 : Int32) -- :65
  let mut inside : Int32 := t3
  let t4 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_version) -- :66
  unnamed.Put t4
  let t5 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_serial) -- :67
  unnamed.Put t5
  let t6 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_inner) -- :68
  unnamed.Put t6
  let t7 : Ptr ← alloc size_of_std_initializer_list -- :69
  let t8 : Ptr ← alloc 24
  let t9 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_issuer)
  store t8 t9
  let t10 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_validity)
  store (t8 +ₚ 8) t10
  let t11 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_subject)
  store (t8 +ₚ 16) t11
  store t7 t8
  store (t7 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t7
  let t12 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t12
  let t13 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t13
  let loop_69 : Ptr ← unnamed.Make.loop_69 begin1 end1 -- :69
  begin1 := loop_69
  let t19 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_key) -- :74
  unnamed.Put t19
  let t20 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_identifiers) -- :75
  unnamed.Put t20
  let t21 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_extensions) -- :76
  if (t21 != Ptr.null) then
    let t22 : Int32 ← unnamed.Open (163 : Int32) -- :77
    let mut outside' : Int32 := t22
    let t23 : Int32 ← unnamed.Open (48 : Int32) -- :78
    let mut from_' : Int32 := t23
    let t24 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_extensions) -- :79
    unnamed.Put t24
    unnamed.Close from_' -- :80
    unnamed.Close outside' -- :81
  let t25 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_inside) -- :83
  unnamed.Put t25
  unnamed.Close inside -- :84
  let t26 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_outer) -- :85
  unnamed.Put t26
  let t27 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_signature) -- :86
  unnamed.Put t27
  let t28 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_more) -- :87
  unnamed.Put t28
  unnamed.Close whole -- :88

/-- `(anonymous namespace)::Certificate`, openssl/certificates.h:131 -/
def unnamed.Certificate (outside : Outside) (own : Ptr) : M Ptr := do
  let with_ : Ptr ← alloc size_of_unnamed_Fields -- :132
  unnamed.Fields.Fields_43 with_ own
  let t1 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :133
  let t2 : Int8 ← load Int8 t1
  let t4 : Ptr := (if ((cast Int32 t2) == (0 : Int32)) then Ptr.null else (Ptr.to 2 0))
  store (with_ +ₚ at_unnamed_Fields_extensions) t4
  unnamed.Make with_ -- :134
  let p : Ptr ← alloc 8 -- :135
  store p (Ptr.to 0 0)
  let t5 : Int32 ← load Int32 (Ptr.to 1 0) -- :136
  let t6 : Ptr ← outside.openssl.d2i_X509 Ptr.null p (cast Int64 t5)
  return t6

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
def called.byPointer_Ptr_UInt64_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : UInt64) (a2 : Ptr) : M Int32 := do
  if f == Ptr.code 0 then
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

/-- `(anonymous namespace)::Named`, openssl/certificate_names.cc:21 -/
def unnamed.Named (outside : Outside) (name : Ptr) (type : Ptr) (text : Ptr) : M Ptr := do
  let mut name' : Ptr := name
  let mut type' : Ptr := type
  let mut text' : Ptr := text
  let t1 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :22
  let t2 : Int8 := (cast Int8 (0 : Int32))
  store t1 t2
  if (name' != Ptr.null) then -- :23
    let names : Ptr ← alloc 1000 -- :24
    unnamed.Wrap names (1000 : UInt64) (Ptr.to 59 0) name' -- :25
    let t3 : Ptr ← k.kSubjectNames -- :26
    unnamed.Extend t3 (Ptr.to 21 0) names
  let own : Ptr ← alloc size_of_unnamed_Fields -- :28
  unnamed.Fields.Fields_43_2 own
  let subject : Ptr ← alloc 1000 -- :29
  let t4 : Ptr ← forward subject (toInt (0 : Int32)) 1 -- :30
  let t5 : Int8 := (cast Int8 (0 : Int32))
  store t4 t5
  if (text' != Ptr.null) then -- :31
    unnamed.Attribute subject (1000 : UInt64) type' (Ptr.to 61 0) text'
  let t6 : Ptr := subject -- :32
  store (own +ₚ at_unnamed_Fields_subject) t6
  let t7 : Ptr ← unnamed.Certificate outside own -- :33
  return t7

/-- `(anonymous namespace)::Address`, openssl/certificate_names.cc:116 -/
def unnamed.Address (outside : Outside) (name : Ptr) (common : Ptr) (digits : Ptr) : M Unit := do
  let mut name' : Ptr := name
  let mut common' : Ptr := common
  let mut digits' : Ptr := digits
  let t1 : Ptr ← k.kCommon -- :117
  let t2 : Ptr ← unnamed.Named outside name' t1 common'
  let mut own : Ptr := t2
  let address : Ptr ← alloc 32 -- :118
  let t3 : UInt64 ← Library.strlen digits' -- :119
  let t4 : Int32 ← quotient (cast Int32 t3) (2 : Int32)
  let mut n : Int32 := t4
  let mut i : Int32 := (0 : Int32) -- :120
  let loop_120 : Int32 ← unnamed.Address.loop_120 digits' address n i -- :120
  i := loop_120
  unnamed.S outside name' -- :121
  unnamed.S outside common' -- :122
  unnamed.S outside digits' -- :123
  let t21 : Int32 ← outside.openssl.X509_check_ip own address (cast UInt64 n) (cast UInt32 (0 : Int32)) -- :124
  unnamed.N outside (cast Int64 t21)
  unnamed.End outside -- :125
  outside.openssl.X509_free own -- :126

/-- `(anonymous namespace)::Addresses`, openssl/certificate_names.cc:128 :129 -/
def unnamed.Addresses.loop_129 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :129
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut digits : Ptr := t5
    unnamed.Address outside (Ptr.to 29 0) Ptr.null digits
    let t6 : Ptr := begin1
    let t7 : Ptr ← forward t6 1 8
    let t8 : Ptr := t7
    begin1 := t8
  return begin1

/-- `(anonymous namespace)::Addresses`, openssl/certificate_names.cc:128 -/
def unnamed.Addresses (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :129
  let t2 : Ptr ← alloc 32
  store t2 (Ptr.to 25 0)
  store (t2 +ₚ 8) (Ptr.to 26 0)
  store (t2 +ₚ 16) (Ptr.to 27 0)
  store (t2 +ₚ 24) (Ptr.to 28 0)
  store t1 t2
  store (t1 +ₚ 8) (4 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_129 : Ptr ← unnamed.Addresses.loop_129 outside begin1 end1 -- :129
  begin1 := loop_129
  unnamed.Address outside (Ptr.to 30 0) Ptr.null (Ptr.to 27 0) -- :130
  unnamed.Address outside Ptr.null (Ptr.to 31 0) (Ptr.to 25 0) -- :131
  unnamed.Address outside (Ptr.to 32 0) Ptr.null (Ptr.to 25 0) -- :132

/-- `(anonymous namespace)::Flagged`, openssl/certificate_names.cc:61 -/
def unnamed.Flagged (outside : Outside) (tag : Ptr) (pattern : Ptr) (common : Ptr) (host : Ptr) (flags : UInt32) : M Unit := do
  let mut tag' : Ptr := tag
  let mut pattern' : Ptr := pattern
  let mut common' : Ptr := common
  let mut host' : Ptr := host
  let mut flags' : UInt32 := flags
  let name : Ptr ← alloc 1000 -- :62
  if (pattern' != Ptr.null) then -- :63
    unnamed.Word name (1000 : UInt64) tag' pattern'
  let t2 : Ptr ← k.kCommon -- :64
  let t3 : Ptr ← unnamed.Named outside (if (pattern' == Ptr.null) then Ptr.null else name) t2 common'
  let mut own : Ptr := t3
  unnamed.S outside pattern' -- :65
  let t4 : UInt64 ← Library.strlen host' -- :66
  unnamed.Host outside own host' t4 flags'
  outside.openssl.X509_free own -- :67

/-- `(anonymous namespace)::Flags`, openssl/certificate_names.cc:69 :79 -/
def unnamed.Flags.loop_79 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :79
    if !(begin1 != end1) then
      break
    let t5 : UInt32 ← load UInt32 begin1
    let mut flags : UInt32 := t5
    unnamed.Flagged outside (Ptr.to 42 0) (Ptr.to 43 0) (Ptr.to 51 0) (Ptr.to 51 0) flags -- :80
    let t6 : Ptr := begin1
    let t7 : Ptr ← forward t6 1 4
    let t8 : Ptr := t7
    begin1 := t8
  return begin1

/-- `(anonymous namespace)::Flags`, openssl/certificate_names.cc:69 -/
def unnamed.Flags (outside : Outside) : M Unit := do
  unnamed.Flagged outside (Ptr.to 42 0) (Ptr.to 45 0) Ptr.null (Ptr.to 43 0) (cast UInt32 (2 : Int32)) -- :70
  unnamed.Flagged outside (Ptr.to 42 0) (Ptr.to 43 0) Ptr.null (Ptr.to 43 0) (cast UInt32 (2 : Int32)) -- :71
  unnamed.Flagged outside (Ptr.to 42 0) (Ptr.to 46 0) Ptr.null (Ptr.to 43 0) (cast UInt32 (4 : Int32)) -- :72
  unnamed.Flagged outside (Ptr.to 42 0) (Ptr.to 45 0) Ptr.null (Ptr.to 43 0) (cast UInt32 (4 : Int32)) -- :73
  unnamed.Flagged outside (Ptr.to 42 0) (Ptr.to 45 0) Ptr.null (Ptr.to 47 0) (cast UInt32 (8 : Int32)) -- :74
  unnamed.Flagged outside (Ptr.to 42 0) (Ptr.to 46 0) Ptr.null (Ptr.to 48 0) (cast UInt32 (8 : Int32)) -- :75
  unnamed.Flagged outside (Ptr.to 42 0) (Ptr.to 43 0) Ptr.null (Ptr.to 49 0) (cast UInt32 (16 : Int32)) -- :76
  unnamed.Flagged outside (Ptr.to 42 0) (Ptr.to 50 0) Ptr.null (Ptr.to 49 0) (cast UInt32 (16 : Int32)) -- :77
  unnamed.Flagged outside (Ptr.to 42 0) (Ptr.to 50 0) Ptr.null (Ptr.to 49 0) (cast UInt32 (0 : Int32)) -- :78
  let t1 : Ptr ← alloc size_of_std_initializer_list_unsigned_int -- :79
  let t2 : Ptr ← alloc 12
  store t2 (0 : UInt32)
  store (t2 +ₚ 4) (cast UInt32 (1 : Int32))
  store (t2 +ₚ 8) (cast UInt32 ((1 : Int32) ||| (32 : Int32)))
  store t1 t2
  store (t1 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list_unsigned_int.end_ range1
  let mut end1 : Ptr := t4
  let loop_79 : Ptr ← unnamed.Flags.loop_79 outside begin1 end1 -- :79
  begin1 := loop_79
  unnamed.Flagged outside (Ptr.to 42 0) Ptr.null (Ptr.to 51 0) (Ptr.to 51 0) (cast UInt32 (0 : Int32)) -- :81
  unnamed.Flagged outside (Ptr.to 42 0) Ptr.null (Ptr.to 51 0) (Ptr.to 51 0) (cast UInt32 (32 : Int32)) -- :82
  unnamed.Flagged outside (Ptr.to 40 0) (Ptr.to 34 0) (Ptr.to 51 0) (Ptr.to 51 0) (cast UInt32 (0 : Int32)) -- :83
  let name : Ptr ← alloc 1000 -- :85
  unnamed.Word name (1000 : UInt64) (Ptr.to 42 0) (Ptr.to 43 0) -- :86
  let t9 : Ptr ← k.kCommon -- :87
  let t10 : Ptr ← unnamed.Named outside name t9 Ptr.null
  let mut own : Ptr := t10
  unnamed.Host outside own (Ptr.to 43 0) (cast UInt64 (0 : Int32)) (cast UInt32 (0 : Int32)) -- :88
  unnamed.Host outside own (Ptr.to 52 0) (cast UInt64 (17 : Int32)) (cast UInt32 (0 : Int32)) -- :89
  outside.openssl.X509_free own -- :90

/-- `(anonymous namespace)::Hosts`, openssl/certificate_names.cc:47 :48 -/
def unnamed.Hosts.loop_48 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :48
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut pattern : Ptr := t5
    let name : Ptr ← alloc 1000 -- :49
    unnamed.Word name (1000 : UInt64) (Ptr.to 42 0) pattern -- :50
    let t6 : Ptr ← k.kCommon -- :51
    let t7 : Ptr ← unnamed.Named outside name t6 (Ptr.to 51 0)
    let mut own : Ptr := t7
    let t8 : Ptr ← alloc size_of_std_initializer_list -- :52
    let t9 : Ptr ← alloc 64
    store t9 (Ptr.to 43 0)
    store (t9 +ₚ 8) (Ptr.to 54 0)
    store (t9 +ₚ 16) (Ptr.to 39 0)
    store (t9 +ₚ 24) (Ptr.to 47 0)
    store (t9 +ₚ 32) (Ptr.to 49 0)
    store (t9 +ₚ 40) (Ptr.to 55 0)
    store (t9 +ₚ 48) (Ptr.to 56 0)
    store (t9 +ₚ 56) (Ptr.to 57 0)
    store t8 t9
    store (t8 +ₚ 8) (8 : UInt64)
    let range2 : Ptr := t8
    let t10 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t10
    let t11 : Ptr ← std.initializer_list.end_ range2
    let mut end2 : Ptr := t11
    let loop_52 : Ptr ← unnamed.Hosts.loop_52 outside pattern own begin2 end2 -- :52
    begin2 := loop_52
    outside.openssl.X509_free own -- :56
    let t17 : Ptr := begin1
    let t18 : Ptr ← forward t17 1 8
    let t19 : Ptr := t18
    begin1 := t19
  return begin1

/-- `(anonymous namespace)::Hosts`, openssl/certificate_names.cc:47 -/
def unnamed.Hosts (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :48
  let t2 : Ptr ← alloc 32
  store t2 (Ptr.to 43 0)
  store (t2 +ₚ 8) (Ptr.to 45 0)
  store (t2 +ₚ 16) (Ptr.to 46 0)
  store (t2 +ₚ 24) (Ptr.to 53 0)
  store t1 t2
  store (t1 +ₚ 8) (4 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_48 : Ptr ← unnamed.Hosts.loop_48 outside begin1 end1 -- :48
  begin1 := loop_48

/-- `(anonymous namespace)::Mail`, openssl/certificate_names.cc:94 -/
def unnamed.Mail (outside : Outside) (tag : Ptr) (name : Ptr) (subject : Ptr) (address : Ptr) (flags : UInt32) : M Unit := do
  let mut tag' : Ptr := tag
  let mut name' : Ptr := name
  let mut subject' : Ptr := subject
  let mut address' : Ptr := address
  let mut flags' : UInt32 := flags
  let value : Ptr ← alloc 1000 -- :95
  if (name' != Ptr.null) then -- :96
    unnamed.Word value (1000 : UInt64) tag' name'
  let t2 : Ptr ← k.kMail -- :97
  let t3 : Ptr ← unnamed.Named outside (if (name' == Ptr.null) then Ptr.null else value) t2 subject'
  let mut own : Ptr := t3
  unnamed.S outside name' -- :98
  unnamed.S outside subject' -- :99
  unnamed.S outside address' -- :100
  unnamed.N outside (cast Int64 flags') -- :101
  let t4 : UInt64 ← Library.strlen address' -- :102
  let t5 : Int32 ← outside.openssl.X509_check_email own address' t4 flags'
  unnamed.N outside (cast Int64 t5)
  unnamed.End outside -- :103
  outside.openssl.X509_free own -- :104

/-- `(anonymous namespace)::Mails`, openssl/certificate_names.cc:106 :107 -/
def unnamed.Mails.loop_107 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :107
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut address : Ptr := t5
    unnamed.Mail outside (Ptr.to 40 0) (Ptr.to 34 0) Ptr.null address (cast UInt32 (0 : Int32))
    let t6 : Ptr := begin1
    let t7 : Ptr ← forward t6 1 8
    let t8 : Ptr := t7
    begin1 := t8
  return begin1

/-- `(anonymous namespace)::Mails`, openssl/certificate_names.cc:106 -/
def unnamed.Mails (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :107
  let t2 : Ptr ← alloc 48
  store t2 (Ptr.to 34 0)
  store (t2 +ₚ 8) (Ptr.to 35 0)
  store (t2 +ₚ 16) (Ptr.to 36 0)
  store (t2 +ₚ 24) (Ptr.to 37 0)
  store (t2 +ₚ 32) (Ptr.to 38 0)
  store (t2 +ₚ 40) (Ptr.to 39 0)
  store t1 t2
  store (t1 +ₚ 8) (6 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_107 : Ptr ← unnamed.Mails.loop_107 outside begin1 end1 -- :107
  begin1 := loop_107
  unnamed.Mail outside (Ptr.to 40 0) Ptr.null (Ptr.to 41 0) (Ptr.to 41 0) (cast UInt32 (0 : Int32)) -- :108
  unnamed.Mail outside (Ptr.to 40 0) Ptr.null (Ptr.to 41 0) (Ptr.to 41 0) (cast UInt32 (32 : Int32)) -- :109
  unnamed.Mail outside (Ptr.to 40 0) (Ptr.to 34 0) (Ptr.to 41 0) (Ptr.to 41 0) (cast UInt32 (0 : Int32)) -- :110
  unnamed.Mail outside (Ptr.to 40 0) (Ptr.to 34 0) (Ptr.to 41 0) (Ptr.to 41 0) (cast UInt32 (1 : Int32)) -- :111
  unnamed.Mail outside (Ptr.to 42 0) (Ptr.to 43 0) (Ptr.to 41 0) (Ptr.to 41 0) (cast UInt32 (0 : Int32)) -- :112

/-- `(anonymous namespace)::Printed`, openssl/certificate_names.cc:136 -/
def unnamed.Printed (outside : Outside) (subject : Ptr) (flags : UInt64) : M Unit := do
  let mut subject' : Ptr := subject
  let mut flags' : UInt64 := flags
  let own : Ptr ← alloc size_of_unnamed_Fields -- :137
  unnamed.Fields.Fields_43_2 own
  let t1 : Ptr := subject' -- :138
  store (own +ₚ at_unnamed_Fields_subject) t1
  let t2 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :139
  let t3 : Int8 := (cast Int8 (0 : Int32))
  store t2 t3
  let t4 : Ptr ← unnamed.Certificate outside own -- :140
  let mut certificate : Ptr := t4
  let t5 : Ptr ← outside.openssl.BIO_s_mem -- :141
  let t6 : Ptr ← outside.openssl.BIO_new t5
  let mut bio : Ptr := t6
  let t7 : Ptr ← outside.openssl.X509_get_subject_name certificate -- :142
  let t8 : Int32 ← outside.openssl.X509_NAME_print_ex bio t7 (0 : Int32) flags'
  unnamed.N outside (cast Int64 (decide (t8 ≥ (0 : Int32))))
  let text : Ptr ← alloc 8 -- :143
  store text Ptr.null
  let t9 : Int64 ← outside.openssl.BIO_ctrl bio (3 : Int32) (cast Int64 (0 : Int32)) text -- :144
  let mut n : Int32 := (cast Int32 t9)
  let t10 : Ptr ← alloc 0 -- :145
  let t11 : Int32 ← outside.c.printf (Ptr.to 22 0) t10
  let mut i : Int32 := (0 : Int32) -- :146
  let loop_146 : Int32 ← unnamed.Printed.loop_146 outside text n i -- :146
  i := loop_146
  unnamed.End outside -- :153
  outside.openssl.BIO_free_all bio -- :154
  outside.openssl.X509_free certificate -- :155

/-- `(anonymous namespace)::Names`, openssl/certificate_names.cc:158 :161 -/
def unnamed.Names.loop_161 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :161
    if !(begin1 != end1) then
      break
    let t15 : UInt64 ← load UInt64 begin1
    let mut one : UInt64 := t15
    unnamed.Printed outside (Ptr.to 15 0) one -- :163
    unnamed.Printed outside (Ptr.to 16 0) one -- :165
    unnamed.Printed outside (Ptr.to 17 0) one -- :166
    unnamed.Printed outside (Ptr.to 18 0) one -- :168
    unnamed.Printed outside (Ptr.to 19 0) one -- :170
    unnamed.Printed outside (Ptr.to 20 0) one -- :171
    unnamed.Printed outside (Ptr.to 21 0) one -- :172
    let t16 : Ptr := begin1
    let t17 : Ptr ← forward t16 1 8
    let t18 : Ptr := t17
    begin1 := t18
  return begin1

/-- `(anonymous namespace)::Names`, openssl/certificate_names.cc:158 -/
def unnamed.Names (outside : Outside) : M Unit := do
  let flags : Ptr ← alloc 40 -- :159
  let t1 : Int32 ← shiftLeft (1 : Int32) (16 : Int32)
  let t2 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  let t3 : Int32 ← shiftLeft (1 : Int32) (24 : Int32)
  store flags (cast UInt64 ((((((((((1 : Int32) ||| (2 : Int32)) ||| (4 : Int32)) ||| (16 : Int32)) ||| (256 : Int32)) ||| (512 : Int32)) ||| t1) ||| t2) ||| (0 : Int32)) ||| t3))
  let t4 : Int32 ← shiftLeft (1 : Int32) (16 : Int32)
  let t5 : Int32 ← shiftLeft (1 : Int32) (20 : Int32)
  let t6 : Int32 ← shiftLeft (1 : Int32) (24 : Int32)
  store (flags +ₚ 8) (cast UInt64 ((((((((((((1 : Int32) ||| (2 : Int32)) ||| (4 : Int32)) ||| (16 : Int32)) ||| (256 : Int32)) ||| (512 : Int32)) ||| t4) ||| t5) ||| (0 : Int32)) ||| t6) &&& (~~~(4 : Int32))) &&& (~~~(2 : Int32))))
  let t7 : Int32 ← shiftLeft (4 : Int32) (16 : Int32)
  store (flags +ₚ 16) (cast UInt64 (((((1 : Int32) ||| (2 : Int32)) ||| (16 : Int32)) ||| t7) ||| (0 : Int32)))
  let t8 : Int32 ← shiftLeft (2 : Int32) (16 : Int32)
  let t9 : Int32 ← shiftLeft (1 : Int32) (23 : Int32)
  store (flags +ₚ 24) (cast UInt64 ((((((((((1 : Int32) ||| (2 : Int32)) ||| (4 : Int32)) ||| (16 : Int32)) ||| (256 : Int32)) ||| (512 : Int32)) ||| (8 : Int32)) ||| t8) ||| t9) ||| (0 : Int32)))
  let t10 : Int32 ← shiftLeft (4 : Int32) (16 : Int32)
  let t11 : Int32 ← shiftLeft (1 : Int32) (23 : Int32)
  let t12 : Int32 ← shiftLeft (1 : Int32) (21 : Int32)
  let t13 : Int32 ← shiftLeft (1 : Int32) (25 : Int32)
  store (flags +ₚ 32) (cast UInt64 ((((((2 : Int32) ||| (4 : Int32)) ||| t10) ||| t11) ||| t12) ||| t13))
  let range1 : Ptr := flags -- :161
  let mut begin1 : Ptr := range1
  let t14 : Ptr ← forward range1 (toInt (5 : Int64)) 8
  let mut end1 : Ptr := t14
  let loop_161 : Ptr ← unnamed.Names.loop_161 outside begin1 end1 -- :161
  begin1 := loop_161

/-- `calls`, openssl/certificate_names.cc:178 -/
def calls_2 (outside : Outside) : M Unit := do
  unnamed.Hosts outside -- :179
  unnamed.Flags outside -- :180
  unnamed.Mails outside -- :181
  unnamed.Addresses outside -- :182
  unnamed.Names outside -- :183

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
    BIO_ctrl := openssl.BIO_ctrl
    BIO_free_all := openssl.BIO_free_all
    BIO_new := openssl.BIO_new
    BIO_s_mem := openssl.BIO_s_mem
    CRYPTO_free := openssl.CRYPTO_free
    ERR_print_errors_cb := openssl.ERR_print_errors_cb
    X509_NAME_print_ex := openssl.X509_NAME_print_ex
    X509_check_email := openssl.X509_check_email
    X509_check_host := openssl.X509_check_host
    X509_check_ip := openssl.X509_check_ip
    X509_free := openssl.X509_free
    X509_get_subject_name := openssl.X509_get_subject_name
    d2i_X509 := openssl.d2i_X509 }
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
def released : List String := [
  " www.example.com www.example.com 0 1 www.example.com",
  " www.example.com WWW.EXAMPLE.COM 0 1 www.example.com",
  " www.example.com example.com 0 0 null",
  " www.example.com a.www.example.com 0 0 null",
  " www.example.com .example.com 0 1 www.example.com",
  " www.example.com w.example.com 0 0 null",
  " www.example.com xw.example.com 0 0 null",
  " www.example.com www.example.org 0 0 null",
  " *.example.com www.example.com 0 1 *.example.com",
  " *.example.com WWW.EXAMPLE.COM 0 1 *.example.com",
  " *.example.com example.com 0 0 null",
  " *.example.com a.www.example.com 0 0 null",
  " *.example.com .example.com 0 1 *.example.com",
  " *.example.com w.example.com 0 1 *.example.com",
  " *.example.com xw.example.com 0 1 *.example.com",
  " *.example.com www.example.org 0 0 null",
  " w*.example.com www.example.com 0 1 w*.example.com",
  " w*.example.com WWW.EXAMPLE.COM 0 1 w*.example.com",
  " w*.example.com example.com 0 0 null",
  " w*.example.com a.www.example.com 0 0 null",
  " w*.example.com .example.com 0 1 w*.example.com",
  " w*.example.com w.example.com 0 1 w*.example.com",
  " w*.example.com xw.example.com 0 0 null",
  " w*.example.com www.example.org 0 0 null",
  " *w.example.com www.example.com 0 1 *w.example.com",
  " *w.example.com WWW.EXAMPLE.COM 0 1 *w.example.com",
  " *w.example.com example.com 0 0 null",
  " *w.example.com a.www.example.com 0 0 null",
  " *w.example.com .example.com 0 1 *w.example.com",
  " *w.example.com w.example.com 0 1 *w.example.com",
  " *w.example.com xw.example.com 0 1 *w.example.com",
  " *w.example.com www.example.org 0 0 null",
  " *.example.com www.example.com 2 0 null",
  " www.example.com www.example.com 2 1 www.example.com",
  " w*.example.com www.example.com 4 0 null",
  " *.example.com www.example.com 4 1 *.example.com",
  " *.example.com a.www.example.com 8 1 *.example.com",
  " w*.example.com wa.www.example.com 8 0 null",
  " www.example.com .example.com 16 1 www.example.com",
  " www.sub.example.com .example.com 16 0 null",
  " www.sub.example.com .example.com 0 1 www.sub.example.com",
  " www.example.com cn.example.com 0 0 null",
  " www.example.com cn.example.com 1 1 cn.example.com",
  " www.example.com cn.example.com 33 0 null",
  " null cn.example.com 0 1 cn.example.com",
  " null cn.example.com 32 0 null",
  " a@example.com cn.example.com 0 1 cn.example.com",
  " www.example.com 0 1 www.example.com",
  " www.example.com 0 -2 null",
  " a@example.com null a@example.com 0 1",
  " a@example.com null a@EXAMPLE.COM 0 1",
  " a@example.com null A@example.com 0 0",
  " a@example.com null b@example.com 0 0",
  " a@example.com null a@example.org 0 0",
  " a@example.com null example.com 0 0",
  " null s@example.com s@example.com 0 1",
  " null s@example.com s@example.com 32 0",
  " a@example.com s@example.com s@example.com 0 0",
  " a@example.com s@example.com s@example.com 1 1",
  " www.example.com s@example.com s@example.com 0 1",
  " 87047f000001 null 7f000001 1",
  " 87047f000001 null 7f000002 0",
  " 87047f000001 null 00000000000000000000000000000001 0",
  " 87047f000001 null 00000000000000000000ffff7f000001 0",
  " 871000000000000000000000000000000001 null 00000000000000000000000000000001 1",
  " null 127.0.0.1 7f000001 0",
  " 82093132372e302e302e31 null 7f000001 0",
  " 1 CN=a name,O=Org\\C3\\A9,C=SE",
  " 1 CN=a\\,b\\+c\\\"d\\\\e\\<f\\>g\\;h",
  " 1 CN=\\ ,CN=\\#x,CN=,CN=\\ x\\ ",
  " 1 title=\\F0\\9F\\98\\80,title=\\0Ax",
  " 1 CN=\\C3\\A9\\E2\\98\\BA,1.2.3.4=#0C0178,CN=\\C3\\A9,CN=b+OU=a",
  " 1 CN=#03020061",
  " 1 ",
  " 1 CN=a name,O=Org[c3][a9],C=SE",
  " 1 CN=a\\,b\\+c\\\"d\\\\e\\<f\\>g\\;h",
  " 1 CN=\\ ,CN=\\#x,CN=,CN=\\ x\\ ",
  " 1 title=[f0][9f][98][80],title=[0a]x",
  " 1 CN=[c3][a9][e2][98][ba],1.2.3.4=#0C0178,CN=[c3][a9],CN=b+OU=a",
  " 1 CN=#03020061",
  " 1 ",
  " 1 C=SE[0a]O=Org[c3][a9][0a]CN=a name",
  " 1 CN=a\\,b\\+c\\\"d\\\\e\\<f\\>g\\;h",
  " 1 CN=\\ x\\ [0a]CN=[0a]CN=\\#x[0a]CN=\\ ",
  " 1 title=\\0Ax[0a]title=[f0][9f][98][80]",
  " 1 OU=a + CN=b[0a]CN=[c3][a9][0a]1.2.3.4=x[0a]CN=[c3][a9][e2][98][ba]",
  " 1 CN=a",
  " 1 ",
  " 1 C = SE, O = Org\\C3\\A9, CN = a name",
  " 1 CN = \"a,b+c\\\"d\\\\e<f>g;h\"",
  " 1 CN = \" x \", CN = , CN = \"#x\", CN = \" \"",
  " 1 title = \\0Ax, title = \\F0\\9F\\98\\80",
  " 1 OU = a + CN = b, CN = \\C3\\A9, 1.2.3.4 = x, CN = \\C3\\A9\\E2\\98\\BA",
  " 1 CN = #03020061",
  " 1 ",
  " 1 countryName               = SE[0a]organizationName          = Org\\E9[0a]commonName                = a name",
  " 1 commonName                = a,b+c\"d\\\\e<f>g;h",
  " 1 commonName                =  x [0a]commonName                = [0a]commonName                = #x[0a]commonName                =  ",
  " 1 title                     = \\0Ax[0a]title                     = \\W0001F600",
  " 1 organizationalUnitName    = a + commonName                = b[0a]commonName                = \\E9[0a]1.2.3.4 = x[0a]commonName                = \\E9\\U263A",
  " 1 commonName                = a",
  " 1 "]

/-- What a text gives for some calls, by the number of the line that they print (`crates/node-source/tests/openssl/certificate_names.text`). -/
def by_text : List (Nat × String) := [
  (1, " www.example.com www.example.com 0 1 www.example.com"),
  (2, " www.example.com WWW.EXAMPLE.COM 0 1 www.example.com"),
  (3, " www.example.com example.com 0 0 null"),
  (4, " www.example.com a.www.example.com 0 0 null"),
  (5, " www.example.com .example.com 0 1 www.example.com"),
  (6, " www.example.com w.example.com 0 0 null"),
  (7, " www.example.com xw.example.com 0 0 null"),
  (8, " www.example.com www.example.org 0 0 null"),
  (9, " *.example.com www.example.com 0 1 *.example.com"),
  (10, " *.example.com WWW.EXAMPLE.COM 0 1 *.example.com"),
  (11, " *.example.com example.com 0 0 null"),
  (12, " *.example.com a.www.example.com 0 0 null"),
  (13, " *.example.com .example.com 0 1 *.example.com"),
  (14, " *.example.com w.example.com 0 1 *.example.com"),
  (15, " *.example.com xw.example.com 0 1 *.example.com"),
  (16, " *.example.com www.example.org 0 0 null"),
  (17, " w*.example.com www.example.com 0 1 w*.example.com"),
  (18, " w*.example.com WWW.EXAMPLE.COM 0 1 w*.example.com"),
  (19, " w*.example.com example.com 0 0 null"),
  (20, " w*.example.com a.www.example.com 0 0 null"),
  (21, " w*.example.com .example.com 0 1 w*.example.com"),
  (23, " w*.example.com xw.example.com 0 0 null"),
  (24, " w*.example.com www.example.org 0 0 null"),
  (25, " *w.example.com www.example.com 0 1 *w.example.com"),
  (26, " *w.example.com WWW.EXAMPLE.COM 0 1 *w.example.com"),
  (27, " *w.example.com example.com 0 0 null"),
  (28, " *w.example.com a.www.example.com 0 0 null"),
  (29, " *w.example.com .example.com 0 1 *w.example.com"),
  (31, " *w.example.com xw.example.com 0 1 *w.example.com"),
  (32, " *w.example.com www.example.org 0 0 null"),
  (33, " *.example.com www.example.com 2 0 null"),
  (34, " www.example.com www.example.com 2 1 www.example.com"),
  (35, " w*.example.com www.example.com 4 0 null"),
  (36, " *.example.com www.example.com 4 1 *.example.com"),
  (37, " *.example.com a.www.example.com 8 1 *.example.com"),
  (38, " w*.example.com wa.www.example.com 8 0 null"),
  (39, " www.example.com .example.com 16 1 www.example.com"),
  (40, " www.sub.example.com .example.com 16 0 null"),
  (41, " www.sub.example.com .example.com 0 1 www.sub.example.com"),
  (42, " www.example.com cn.example.com 0 0 null"),
  (43, " www.example.com cn.example.com 1 1 cn.example.com"),
  (44, " www.example.com cn.example.com 33 0 null"),
  (45, " null cn.example.com 0 1 cn.example.com"),
  (46, " null cn.example.com 32 0 null"),
  (47, " a@example.com cn.example.com 0 1 cn.example.com"),
  (48, " www.example.com 0 1 www.example.com"),
  (49, " www.example.com 0 -2 null"),
  (50, " a@example.com null a@example.com 0 1"),
  (51, " a@example.com null a@EXAMPLE.COM 0 1"),
  (52, " a@example.com null A@example.com 0 0"),
  (53, " a@example.com null b@example.com 0 0"),
  (54, " a@example.com null a@example.org 0 0"),
  (55, " a@example.com null example.com 0 0"),
  (56, " null s@example.com s@example.com 0 1"),
  (57, " null s@example.com s@example.com 32 0"),
  (58, " a@example.com s@example.com s@example.com 0 0"),
  (59, " a@example.com s@example.com s@example.com 1 1"),
  (60, " www.example.com s@example.com s@example.com 0 1"),
  (61, " 87047f000001 null 7f000001 1"),
  (62, " 87047f000001 null 7f000002 0"),
  (63, " 87047f000001 null 00000000000000000000000000000001 0"),
  (64, " 87047f000001 null 00000000000000000000ffff7f000001 0"),
  (65, " 871000000000000000000000000000000001 null 00000000000000000000000000000001 1"),
  (66, " null 127.0.0.1 7f000001 0"),
  (67, " 82093132372e302e302e31 null 7f000001 0"),
  (68, " 1 CN=a name,O=Org\\C3\\A9,C=SE"),
  (69, " 1 CN=a\\,b\\+c\\\"d\\\\e\\<f\\>g\\;h"),
  (70, " 1 CN=\\ ,CN=\\#x,CN=,CN=\\ x\\ "),
  (71, " 1 title=\\F0\\9F\\98\\80,title=\\0Ax"),
  (73, " 1 CN=#03020061"),
  (74, " 1 "),
  (75, " 1 CN=a name,O=Org[c3][a9],C=SE"),
  (76, " 1 CN=a\\,b\\+c\\\"d\\\\e\\<f\\>g\\;h"),
  (77, " 1 CN=\\ ,CN=\\#x,CN=,CN=\\ x\\ "),
  (78, " 1 title=[f0][9f][98][80],title=[0a]x"),
  (80, " 1 CN=#03020061"),
  (81, " 1 "),
  (88, " 1 "),
  (89, " 1 C = SE, O = Org\\C3\\A9, CN = a name"),
  (95, " 1 "),
  (102, " 1 ")]

def wanted : List String := released.mapIdx fun i line => (by_text.lookup (i + 1)).getD line

/-- spec 021 FR25: what the same calls print here is what they print in the release, but for the lines that a text gives otherwise (DEC-15). -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.CertificateNamesTest
