import NodeHost.Printed

/-! `crates/node-source/tests/openssl/certificates.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.CertificatesTest

open Node.Cpp

section
variable [Surroundings]

/-- The place of `tm::tm_hour`. -/
@[simp] abbrev at_tm_tm_hour : Nat := 8

/-- The place of `tm::tm_mday`. -/
@[simp] abbrev at_tm_tm_mday : Nat := 12

/-- The place of `tm::tm_min`. -/
@[simp] abbrev at_tm_tm_min : Nat := 4

/-- The place of `tm::tm_mon`. -/
@[simp] abbrev at_tm_tm_mon : Nat := 16

/-- The place of `tm::tm_sec`. -/
@[simp] abbrev at_tm_tm_sec : Nat := 0

/-- The place of `tm::tm_wday`. -/
@[simp] abbrev at_tm_tm_wday : Nat := 24

/-- The place of `tm::tm_yday`. -/
@[simp] abbrev at_tm_tm_yday : Nat := 28

/-- The place of `tm::tm_year`. -/
@[simp] abbrev at_tm_tm_year : Nat := 20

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

/-- How many bytes a `std::initializer_list<x509_st *>` has. -/
@[simp] abbrev size_of_std_initializer_list : Nat := 16

/-- How many bytes a `std::initializer_list<const char *>` has. -/
@[simp] abbrev size_of_std_initializer_list_2 : Nat := 16

/-- How many bytes a `std::initializer_list<bool>` has. -/
@[simp] abbrev size_of_std_initializer_list_bool : Nat := 16

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- How many bytes a `tm` has. -/
@[simp] abbrev size_of_tm : Nat := 56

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
  /-- `ASN1_INTEGER_to_BN` -/
  ASN1_INTEGER_to_BN : Ptr → Ptr → M Ptr
  /-- `ASN1_STRING_get0_data` -/
  ASN1_STRING_get0_data : Ptr → M Ptr
  /-- `ASN1_STRING_length` -/
  ASN1_STRING_length : Ptr → M Int32
  /-- `ASN1_STRING_to_UTF8` -/
  ASN1_STRING_to_UTF8 : Ptr → Ptr → M Int32
  /-- `ASN1_STRING_type` -/
  ASN1_STRING_type : Ptr → M Int32
  /-- `ASN1_TIME_check` -/
  ASN1_TIME_check : Ptr → M Int32
  /-- `ASN1_TIME_print` -/
  ASN1_TIME_print : Ptr → Ptr → M Int32
  /-- `ASN1_TIME_to_tm` -/
  ASN1_TIME_to_tm : Ptr → Ptr → M Int32
  /-- `BIO_ctrl` -/
  BIO_ctrl : Ptr → Int32 → Int64 → Ptr → M Int64
  /-- `BIO_free_all` -/
  BIO_free_all : Ptr → M Unit
  /-- `BIO_new` -/
  BIO_new : Ptr → M Ptr
  /-- `BIO_s_mem` -/
  BIO_s_mem : M Ptr
  /-- `BN_bn2hex` -/
  BN_bn2hex : Ptr → M Ptr
  /-- `BN_free` -/
  BN_free : Ptr → M Unit
  /-- `CRYPTO_free` -/
  CRYPTO_free : Ptr → Ptr → Int32 → M Unit
  /-- `ERR_clear_error` -/
  ERR_clear_error : M Unit
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit
  /-- `EVP_sha256` -/
  EVP_sha256 : M Ptr
  /-- `OBJ_obj2txt` -/
  OBJ_obj2txt : Ptr → Int32 → Ptr → Int32 → M Int32
  /-- `X509_ALGOR_get0` -/
  X509_ALGOR_get0 : Ptr → Ptr → Ptr → Ptr → M Unit
  /-- `X509_EXTENSION_get_critical` -/
  X509_EXTENSION_get_critical : Ptr → M Int32
  /-- `X509_EXTENSION_get_data` -/
  X509_EXTENSION_get_data : Ptr → M Ptr
  /-- `X509_EXTENSION_get_object` -/
  X509_EXTENSION_get_object : Ptr → M Ptr
  /-- `X509_NAME_ENTRY_get_data` -/
  X509_NAME_ENTRY_get_data : Ptr → M Ptr
  /-- `X509_NAME_ENTRY_get_object` -/
  X509_NAME_ENTRY_get_object : Ptr → M Ptr
  /-- `X509_NAME_ENTRY_set` -/
  X509_NAME_ENTRY_set : Ptr → M Int32
  /-- `X509_NAME_entry_count` -/
  X509_NAME_entry_count : Ptr → M Int32
  /-- `X509_NAME_get0_der` -/
  X509_NAME_get0_der : Ptr → Ptr → Ptr → M Int32
  /-- `X509_NAME_get_entry` -/
  X509_NAME_get_entry : Ptr → Int32 → M Ptr
  /-- `X509_check_issued` -/
  X509_check_issued : Ptr → Ptr → M Int32
  /-- `X509_cmp` -/
  X509_cmp : Ptr → Ptr → M Int32
  /-- `X509_digest` -/
  X509_digest : Ptr → Ptr → Ptr → Ptr → M Int32
  /-- `X509_dup` -/
  X509_dup : Ptr → M Ptr
  /-- `X509_free` -/
  X509_free : Ptr → M Unit
  /-- `X509_get0_notAfter` -/
  X509_get0_notAfter : Ptr → M Ptr
  /-- `X509_get0_notBefore` -/
  X509_get0_notBefore : Ptr → M Ptr
  /-- `X509_get0_signature` -/
  X509_get0_signature : Ptr → Ptr → Ptr → M Unit
  /-- `X509_get_ext` -/
  X509_get_ext : Ptr → Int32 → M Ptr
  /-- `X509_get_ext_by_NID` -/
  X509_get_ext_by_NID : Ptr → Int32 → Int32 → M Int32
  /-- `X509_get_ext_count` -/
  X509_get_ext_count : Ptr → M Int32
  /-- `X509_get_issuer_name` -/
  X509_get_issuer_name : Ptr → M Ptr
  /-- `X509_get_serialNumber` -/
  X509_get_serialNumber : Ptr → M Ptr
  /-- `X509_get_signature_nid` -/
  X509_get_signature_nid : Ptr → M Int32
  /-- `X509_get_subject_name` -/
  X509_get_subject_name : Ptr → M Ptr
  /-- `X509_get_version` -/
  X509_get_version : Ptr → M Int64
  /-- `X509_up_ref` -/
  X509_up_ref : Ptr → M Int32
  /-- `d2i_X509` -/
  d2i_X509 : Ptr → Ptr → Int64 → M Ptr
  /-- `i2d_X509` -/
  i2d_X509 : Ptr → Ptr → M Int32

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
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 120 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 121 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 122 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 123 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 124 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 125 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 126 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 127 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 128 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 129 0))],
  Node.Cpp.numbers 1 1 [1],
  Node.Cpp.text 1 "020102",
  Node.Cpp.text 1 "cut",
  Node.Cpp.text 1 "something-behind-it",
  Node.Cpp.text 1 "another-tag",
  Node.Cpp.text 1 "810200aa820204b0",
  Node.Cpp.text 1 "no-length",
  Node.Cpp.text 1 "a-long-length",
  Node.Cpp.text 1 "020101",
  Node.Cpp.text 1 "one-more",
  Node.Cpp.text 1 "one-more-inside",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 "no-key",
  Node.Cpp.text 1 "030100",
  Node.Cpp.text 1 "0300",
  Node.Cpp.text 1 "0303040010",
  Node.Cpp.text 1 "0303090010",
  Node.Cpp.text 1 "030304001f",
  Node.Cpp.text 1 "040400112233",
  Node.Cpp.text 1 "no-signature",
  Node.Cpp.text 1 "identifiers",
  Node.Cpp.text 1 "300b06032a03040101ff040178300f0603551d130101ff040530030101ff",
  Node.Cpp.text 1 "300f0603551d130101ff040530030101ff300f0603551d130101ff040530030101ff",
  Node.Cpp.text 1 "300c0603551d1301010004023000",
  Node.Cpp.text 1 "300b0603551d130101ff040178",
  Node.Cpp.text 1 "300f0603551d13010101040530030101ff",
  Node.Cpp.text 1 "30090603551d1304023000",
  Node.Cpp.text 1 "30080603551d130101ff",
  Node.Cpp.text 1 "30050603551d13",
  Node.Cpp.text 1 "3006040230000500",
  Node.Cpp.text 1 "31143008060355040b13016130080603550403130162310a30080603550403140163",
  Node.Cpp.text 1 "310d300b06035504031e0400610062",
  Node.Cpp.text 1 "310d300b06035504031c0400000061",
  Node.Cpp.text 1 "3112301006092a864886f70d0109011603614062",
  Node.Cpp.text 1 "310a300806032a03040c0178",
  Node.Cpp.text 1 "310b3009060355040303020061",
  Node.Cpp.text 1 "3100",
  Node.Cpp.text 1 "310730050603550403",
  Node.Cpp.text 1 "310a300806035504031301ff",
  Node.Cpp.text 1 "3009060355040613025345",
  Node.Cpp.text 1 "310a30080603550403020105",
  Node.Cpp.text 1 "310c300a06035504030c03ffc3a9",
  Node.Cpp.text 1 "no-subject",
  Node.Cpp.text 1 "170d3439313233313233353935395a180f32303530303130313030303030305a",
  Node.Cpp.text 1 "170d3530303130313030303030305a180f39393939313233313233353935395a",
  Node.Cpp.text 1 "170b323630313032303330345a170d3336303130323033303430355a",
  Node.Cpp.text 1 "17113236303130323033303430352b30313030170d3336303130323033303430355a",
  Node.Cpp.text 1 "181132303236303130323033303430352e355a170d3336303130323033303430355a",
  Node.Cpp.text 1 "130d3236303130323033303430355a170d3336303130323033303430355a",
  Node.Cpp.text 1 "1700170133",
  Node.Cpp.text 1 "170d3236313330323033303430355a170d3236303233303033303430355a",
  Node.Cpp.text 1 "170d3234303232393233353936305a170d3233303232393233353935395a",
  Node.Cpp.text 1 "170d3236303130323033303430355a",
  Node.Cpp.text 1 "no-validity",
  Node.Cpp.text 1 "300d06092a864886f70d01010c0500",
  Node.Cpp.text 1 "two-algorithms",
  Node.Cpp.text 1 "300506032a0304",
  Node.Cpp.text 1 "unknown-algorithm",
  Node.Cpp.text 1 "3000",
  Node.Cpp.text 1 "no-algorithm",
  Node.Cpp.text 1 "020100",
  Node.Cpp.text 1 "020180",
  Node.Cpp.text 1 "0201ff",
  Node.Cpp.text 1 "0202ff7f",
  Node.Cpp.text 1 "02020001",
  Node.Cpp.text 1 "0200",
  Node.Cpp.text 1 "02147fababababababababababababababababababab",
  Node.Cpp.text 1 "021501abababababababababababababababababababab",
  Node.Cpp.text 1 "0a0101",
  Node.Cpp.text 1 "as-it-is",
  Node.Cpp.text 1 "a003020100",
  Node.Cpp.text 1 "a003020101",
  Node.Cpp.text 1 "a003020103",
  Node.Cpp.text 1 "a0030201ff",
  Node.Cpp.text 1 "a00402020002",
  Node.Cpp.text 1 "a0020200",
  Node.Cpp.text 1 "a00402010200",
  Node.Cpp.text 1 "no-version",
  Node.Cpp.text 1 "version-1",
  Node.Cpp.text 1 "a003020102",
  Node.Cpp.text 1 "no-extensions",
  Node.Cpp.text 1 "extensions-with-nothing",
  Node.Cpp.text 1 "crates/node-source/tests/openssl/certificates.cc",
  Node.Cpp.text 1 " %d-%d-%d %d:%d:%d %d %d",
  Node.Cpp.text 1 " [%.*s]",
  Node.Cpp.text 1 "04",
  Node.Cpp.text 1 "%s%s%s",
  Node.Cpp.text 1 "30",
  Node.Cpp.text 1 "%02x",
  Node.Cpp.text 1 "%s%02x%s",
  Node.Cpp.text 1 "%s81%02x%s",
  Node.Cpp.text 1 "%s82%04x%s",
  Node.Cpp.text 1 "300d06092a864886f70d01010b0500",
  Node.Cpp.text 1 "310b3009060355040613025345310e300c060355040a0c054f7267c3a9310f300d0603550403130661206e616d65",
  Node.Cpp.text 1 "170d3236303130323033303430355a170d3336303130323033303430355a",
  Node.Cpp.text 1 "310b3009060355040613025345",
  Node.Cpp.text 1 "3059301306072a8648ce3d020106082a8648ce3d030107034200046b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5",
  Node.Cpp.text 1 "300f0603551d130101ff040530030101ff",
  Node.Cpp.text 1 "03050000112233",
  Node.Cpp.text 1 "\n",
  Node.Cpp.text 1 ":error:",
  Node.Cpp.text 1 " (%.8s",
  Node.Cpp.text 1 "%s%.*s)",
  Node.Cpp.text 1 " ",
  Node.Cpp.text 1 " %s",
  Node.Cpp.text 1 "null",
  Node.Cpp.text 1 " %ld",
  Node.Cpp.text 1 "0603551d0e",
  Node.Cpp.text 1 "0603551d0f",
  Node.Cpp.text 1 "0603551d11",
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
def std.initializer_list_bool.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_bool.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 1 "Bool") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Ptr") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `(anonymous namespace)::Fields::Fields`, openssl/certificates.h:43 -/
def unnamed.Fields.Fields_43_2 (this : Ptr) : M Unit := do
  store (this +ₚ at_unnamed_Fields_version) (Ptr.to 92 0)
  store (this +ₚ at_unnamed_Fields_serial) (Ptr.to 21 0)
  store (this +ₚ at_unnamed_Fields_inner) (Ptr.to 105 0)
  store (this +ₚ at_unnamed_Fields_issuer) (Ptr.to 106 0)
  store (this +ₚ at_unnamed_Fields_validity) (Ptr.to 107 0)
  store (this +ₚ at_unnamed_Fields_subject) (Ptr.to 108 0)
  store (this +ₚ at_unnamed_Fields_key) (Ptr.to 109 0)
  store (this +ₚ at_unnamed_Fields_identifiers) (Ptr.to 24 0)
  store (this +ₚ at_unnamed_Fields_extensions) (Ptr.to 110 0)
  store (this +ₚ at_unnamed_Fields_inside) (Ptr.to 24 0)
  store (this +ₚ at_unnamed_Fields_outer) (Ptr.to 105 0)
  store (this +ₚ at_unnamed_Fields_signature) (Ptr.to 111 0)
  store (this +ₚ at_unnamed_Fields_more) (Ptr.to 24 0)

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

/-- `(anonymous namespace)::Fields::operator=`, openssl/certificates.h:43 -/
def unnamed.Fields.operatorIs_43 (this : Ptr) (unnamed' : Ptr) : M Ptr := do
  let t1 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_version) -- :43
  let t2 : Ptr := t1
  store (this +ₚ at_unnamed_Fields_version) t2
  let t3 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_serial)
  let t4 : Ptr := t3
  store (this +ₚ at_unnamed_Fields_serial) t4
  let t5 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_inner)
  let t6 : Ptr := t5
  store (this +ₚ at_unnamed_Fields_inner) t6
  let t7 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_issuer)
  let t8 : Ptr := t7
  store (this +ₚ at_unnamed_Fields_issuer) t8
  let t9 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_validity)
  let t10 : Ptr := t9
  store (this +ₚ at_unnamed_Fields_validity) t10
  let t11 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_subject)
  let t12 : Ptr := t11
  store (this +ₚ at_unnamed_Fields_subject) t12
  let t13 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_key)
  let t14 : Ptr := t13
  store (this +ₚ at_unnamed_Fields_key) t14
  let t15 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_identifiers)
  let t16 : Ptr := t15
  store (this +ₚ at_unnamed_Fields_identifiers) t16
  let t17 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_extensions)
  let t18 : Ptr := t17
  store (this +ₚ at_unnamed_Fields_extensions) t18
  let t19 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_inside)
  let t20 : Ptr := t19
  store (this +ₚ at_unnamed_Fields_inside) t20
  let t21 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_outer)
  let t22 : Ptr := t21
  store (this +ₚ at_unnamed_Fields_outer) t22
  let t23 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_signature)
  let t24 : Ptr := t23
  store (this +ₚ at_unnamed_Fields_signature) t24
  let t25 : Ptr ← load Ptr (unnamed' +ₚ at_unnamed_Fields_more)
  let t26 : Ptr := t25
  store (this +ₚ at_unnamed_Fields_more) t26
  return this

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
    let t4 : Int32 ← Library.snprintf to' size' (Ptr.to 102 0) t3
  if ((decide (n ≥ (128 : Int32))) && (decide (n < (256 : Int32)))) then -- :95
    let t5 : Ptr ← alloc 24
    store t5 tag'
    store (t5 +ₚ 8) n
    store (t5 +ₚ 16) inside'
    let t6 : Int32 ← Library.snprintf to' size' (Ptr.to 103 0) t5
  if (decide (n ≥ (256 : Int32))) then -- :96
    let t7 : Ptr ← alloc 24
    store t7 tag'
    store (t7 +ₚ 8) n
    store (t7 +ₚ 16) inside'
    let t8 : Int32 ← Library.snprintf to' size' (Ptr.to 104 0) t7

/-- `(anonymous namespace)::Extend`, openssl/certificates.h:109 -/
def unnamed.Extend (id : Ptr) (critical : Ptr) (value : Ptr) : M Unit := do
  let mut id' : Ptr := id
  let mut critical' : Ptr := critical
  let mut value' : Ptr := value
  let wrapped : Ptr ← alloc 3000 -- :110
  let both : Ptr ← alloc 3000 -- :111
  unnamed.Wrap wrapped (3000 : UInt64) (Ptr.to 98 0) value' -- :112
  let t1 : Ptr ← alloc 24 -- :113
  store t1 id'
  store (t1 +ₚ 8) critical'
  store (t1 +ₚ 16) wrapped
  let t2 : Int32 ← Library.snprintf both (3000 : UInt64) (Ptr.to 99 0) t1
  let t3 : UInt64 ← Library.strlen (Ptr.to 2 0) -- :114
  let mut at_ : UInt64 := t3
  let t4 : Ptr ← forward (Ptr.to 2 0) (toInt at_) 1 -- :115
  unnamed.Wrap t4 ((6000 : UInt64) - at_) (Ptr.to 100 0) both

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
    let t10 : Int32 ← Library.snprintf t6 (cast UInt64 (3 : Int32)) (Ptr.to 101 0) t9
    let t11 : Int32 := i
    let t12 : Int32 ← add t11 (1 : Int32)
    let t13 : Int32 := t12
    i := t13
  return i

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

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 0) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 112 0) t1
  let t3 : Ptr ← outside.c.place_of_stdout -- :34
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← outside.c.fflush t4

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 119 0) t1

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 118 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 117 0) t2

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
    let t6 : Int32 ← outside.c.printf (Ptr.to 101 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 116 0) t1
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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 113 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 114 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 24 0) else (Ptr.to 116 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 115 0) t15
  return (1 : Int32) -- :27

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
  let t7 : Ptr ← alloc size_of_std_initializer_list_2 -- :69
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
  let t12 : Ptr ← std.initializer_list_bool.begin range1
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

/-- `(anonymous namespace)::IsDisputed`, openssl/certificates.cc:102 :103 -/
def unnamed.IsDisputed.loop_103 (what' : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M (Option Bool × Ptr) := do
  let mut begin1 : Ptr := begin1₀
  let mut back : Option Bool := none
  for _ in Rounds.mk do -- :103
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut one : Ptr := t5
    let t6 : Int32 ← Library.strcmp one what' -- :104
    if (t6 == (0 : Int32)) then
      back := some true
      break
    let t7 : Ptr := begin1
    let t8 : Ptr ← forward t7 1 8
    let t9 : Ptr := t8
    begin1 := t9
  return (back, begin1)

/-- `(anonymous namespace)::IsDisputed`, openssl/certificates.cc:102 -/
def unnamed.IsDisputed (what : Ptr) : M Bool := do
  let mut what' : Ptr := what
  let t1 : Ptr ← alloc size_of_std_initializer_list_2 -- :103
  let t2 : Ptr ← alloc 48
  store t2 (Ptr.to 94 0)
  store (t2 +ₚ 8) (Ptr.to 58 0)
  store (t2 +ₚ 16) (Ptr.to 63 0)
  store (t2 +ₚ 24) (Ptr.to 64 0)
  store (t2 +ₚ 32) (Ptr.to 49 0)
  store (t2 +ₚ 40) (Ptr.to 53 0)
  store t1 t2
  store (t1 +ₚ 8) (6 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list_bool.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_103 : (Option Bool × Ptr) ← unnamed.IsDisputed.loop_103 what' begin1 end1 -- :103
  begin1 := loop_103.2
  if let some answer := loop_103.1 then
    return answer
  return false -- :106

/-- `(anonymous namespace)::Object`, openssl/certificates.cc:7 -/
def unnamed.Object (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let text : Ptr ← alloc 80 -- :8
  let t1 : Int32 ← outside.openssl.OBJ_obj2txt text (cast Int32 (80 : UInt64)) own' (1 : Int32) -- :9
  unnamed.N outside (cast Int64 t1)
  unnamed.S outside text -- :10

/-- `(anonymous namespace)::Text`, openssl/certificates.cc:12 -/
def unnamed.Text (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Int32 ← outside.openssl.ASN1_STRING_type own' -- :13
  unnamed.N outside (cast Int64 t1)
  let t2 : Int32 ← outside.openssl.ASN1_STRING_length own' -- :14
  let mut n : Int32 := t2
  unnamed.N outside (cast Int64 n) -- :15
  if (decide (n > (0 : Int32))) then -- :16
    let t3 : Ptr ← outside.openssl.ASN1_STRING_get0_data own'
    unnamed.Bytes outside t3 (cast UInt64 n)

/-- `(anonymous namespace)::Name`, openssl/certificates.cc:18 :21 -/
def unnamed.Name.loop_21 (outside : Outside) (own' : Ptr) (count : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :21
    if !(decide (i < count)) then
      break
    let t2 : Ptr ← outside.openssl.X509_NAME_get_entry own' i -- :22
    let mut entry : Ptr := t2
    let t3 : Int32 ← outside.openssl.X509_NAME_ENTRY_set entry -- :23
    unnamed.N outside (cast Int64 t3)
    let t4 : Ptr ← outside.openssl.X509_NAME_ENTRY_get_object entry -- :24
    unnamed.Object outside t4
    let t5 : Ptr ← outside.openssl.X509_NAME_ENTRY_get_data entry -- :25
    unnamed.Text outside t5
    let text : Ptr ← alloc 8 -- :26
    store text Ptr.null
    let t6 : Ptr ← outside.openssl.X509_NAME_ENTRY_get_data entry -- :27
    let t7 : Int32 ← outside.openssl.ASN1_STRING_to_UTF8 text t6
    let mut n : Int32 := t7
    unnamed.N outside (cast Int64 n) -- :28
    if (decide (n > (0 : Int32))) then -- :29
      let t8 : Ptr ← load Ptr text
      unnamed.Bytes outside t8 (cast UInt64 n)
    if (decide (n ≥ (0 : Int32))) then -- :30
      let t9 : Ptr ← load Ptr text
      outside.openssl.CRYPTO_free t9 (Ptr.to 95 0) (30 : Int32)
    let t10 : Int32 := i
    let t11 : Int32 ← add t10 (1 : Int32)
    let t12 : Int32 := t11
    i := t12
  return i

/-- `(anonymous namespace)::Name`, openssl/certificates.cc:18 -/
def unnamed.Name (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Int32 ← outside.openssl.X509_NAME_entry_count own' -- :19
  let mut count : Int32 := t1
  unnamed.N outside (cast Int64 count) -- :20
  let mut i : Int32 := (0 : Int32) -- :21
  let loop_21 : Int32 ← unnamed.Name.loop_21 outside own' count i -- :21
  i := loop_21
  let whole : Ptr ← alloc 8 -- :32
  store whole Ptr.null
  let size : Ptr ← alloc 8 -- :33
  store size (cast UInt64 (0 : Int32))
  let t13 : Int32 ← outside.openssl.X509_NAME_get0_der own' whole size -- :34
  unnamed.N outside (cast Int64 t13)
  let t14 : UInt64 ← load UInt64 size -- :35
  unnamed.N outside (cast Int64 t14)
  unnamed.End outside -- :36

/-- `(anonymous namespace)::Time`, openssl/certificates.cc:38 -/
def unnamed.Time (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Int32 ← outside.openssl.ASN1_TIME_check own' -- :39
  unnamed.N outside (cast Int64 t1)
  let parts : Ptr ← alloc size_of_tm -- :40
  let t2 : Ptr ← Library.memset parts (0 : Int32) (56 : UInt64) -- :41
  let t3 : Int32 ← outside.openssl.ASN1_TIME_to_tm own' parts -- :42
  let mut done : Int32 := t3
  unnamed.N outside (cast Int64 done) -- :43
  if (done == (1 : Int32)) then -- :44
    let t4 : Int32 ← load Int32 (parts +ₚ at_tm_tm_year)
    let t5 : Int32 ← load Int32 (parts +ₚ at_tm_tm_mon)
    let t6 : Int32 ← load Int32 (parts +ₚ at_tm_tm_mday)
    let t7 : Int32 ← load Int32 (parts +ₚ at_tm_tm_hour)
    let t8 : Int32 ← load Int32 (parts +ₚ at_tm_tm_min)
    let t9 : Int32 ← load Int32 (parts +ₚ at_tm_tm_sec)
    let t10 : Int32 ← load Int32 (parts +ₚ at_tm_tm_wday)
    let t11 : Int32 ← load Int32 (parts +ₚ at_tm_tm_yday)
    let t12 : Ptr ← alloc 64
    store t12 t4
    store (t12 +ₚ 8) t5
    store (t12 +ₚ 16) t6
    store (t12 +ₚ 24) t7
    store (t12 +ₚ 32) t8
    store (t12 +ₚ 40) t9
    store (t12 +ₚ 48) t10
    store (t12 +ₚ 56) t11
    let t13 : Int32 ← outside.c.printf (Ptr.to 96 0) t12
  let t14 : Ptr ← outside.openssl.BIO_s_mem -- :45
  let t15 : Ptr ← outside.openssl.BIO_new t14
  let mut bio : Ptr := t15
  let t16 : Int32 ← outside.openssl.ASN1_TIME_print bio own' -- :46
  unnamed.N outside (cast Int64 t16)
  let text : Ptr ← alloc 8 -- :47
  store text Ptr.null
  let t17 : Int64 ← outside.openssl.BIO_ctrl bio (3 : Int32) (cast Int64 (0 : Int32)) text -- :48
  let mut n : Int32 := (cast Int32 t17)
  let t18 : Ptr ← load Ptr text -- :49
  let t19 : Ptr ← alloc 16
  store t19 n
  store (t19 +ₚ 8) t18
  let t20 : Int32 ← outside.c.printf (Ptr.to 97 0) t19
  outside.openssl.BIO_free_all bio -- :50

/-- `(anonymous namespace)::Whole`, openssl/certificates.cc:54 :80 -/
def unnamed.Whole_.loop_80 (outside : Outside) (own' : Ptr) (count : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :80
    if !(decide (i < count)) then
      break
    let t15 : Ptr ← outside.openssl.X509_get_ext own' i -- :81
    let mut one : Ptr := t15
    let t16 : Ptr ← outside.openssl.X509_EXTENSION_get_object one -- :82
    unnamed.Object outside t16
    let t17 : Int32 ← outside.openssl.X509_EXTENSION_get_critical one -- :83
    unnamed.N outside (cast Int64 t17)
    let t18 : Ptr ← outside.openssl.X509_EXTENSION_get_data one -- :84
    unnamed.Text outside t18
    let t19 : Int32 := i
    let t20 : Int32 ← add t19 (1 : Int32)
    let t21 : Int32 := t20
    i := t21
  return i

/-- `(anonymous namespace)::Whole`, openssl/certificates.cc:54 -/
def unnamed.Whole_ (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Int64 ← outside.openssl.X509_get_version own' -- :55
  unnamed.N outside t1
  let t2 : Ptr ← outside.openssl.X509_get_serialNumber own' -- :56
  let t3 : Ptr ← outside.openssl.ASN1_INTEGER_to_BN t2 Ptr.null
  let mut serial : Ptr := t3
  let t4 : Ptr ← outside.openssl.BN_bn2hex serial -- :57
  let mut digits : Ptr := t4
  unnamed.S outside digits -- :58
  outside.openssl.CRYPTO_free digits (Ptr.to 95 0) (59 : Int32) -- :59
  outside.openssl.BN_free serial -- :60
  let t5 : Int32 ← outside.openssl.X509_get_signature_nid own' -- :61
  unnamed.N outside (cast Int64 t5)
  let signature : Ptr ← alloc 8 -- :62
  store signature Ptr.null
  let algorithm : Ptr ← alloc 8 -- :63
  store algorithm Ptr.null
  outside.openssl.X509_get0_signature signature algorithm own' -- :64
  let t6 : Ptr ← load Ptr signature -- :65
  unnamed.Text outside t6
  let object : Ptr ← alloc 8 -- :66
  store object Ptr.null
  let kind : Ptr ← alloc 4 -- :67
  store kind (0 : Int32)
  let value : Ptr ← alloc 8 -- :68
  store value Ptr.null
  let t7 : Ptr ← load Ptr algorithm -- :69
  outside.openssl.X509_ALGOR_get0 object kind value t7
  let t8 : Ptr ← load Ptr object -- :70
  unnamed.Object outside t8
  let t9 : Int32 ← load Int32 kind -- :71
  unnamed.N outside (cast Int64 t9)
  unnamed.End outside -- :72
  let t10 : Ptr ← outside.openssl.X509_get0_notBefore own' -- :73
  unnamed.Time outside t10
  let t11 : Ptr ← outside.openssl.X509_get0_notAfter own' -- :74
  unnamed.Time outside t11
  unnamed.End outside -- :75
  let t12 : Ptr ← outside.openssl.X509_get_issuer_name own' -- :76
  unnamed.Name outside t12
  let t13 : Ptr ← outside.openssl.X509_get_subject_name own' -- :77
  unnamed.Name outside t13
  let t14 : Int32 ← outside.openssl.X509_get_ext_count own' -- :78
  let mut count : Int32 := t14
  unnamed.N outside (cast Int64 count) -- :79
  let mut i : Int32 := (0 : Int32) -- :80
  let loop_80 : Int32 ← unnamed.Whole_.loop_80 outside own' count i -- :80
  i := loop_80
  let t22 : Ptr ← outside.openssl.X509_get_ext own' count -- :86
  unnamed.N outside (cast Int64 (t22 == Ptr.null))
  let t23 : Int32 ← negate (1 : Int32) -- :87
  let t24 : Int32 ← outside.openssl.X509_get_ext_by_NID own' (87 : Int32) t23
  unnamed.N outside (cast Int64 t24)
  let t25 : Int32 ← outside.openssl.X509_get_ext_by_NID own' (87 : Int32) (0 : Int32) -- :88
  unnamed.N outside (cast Int64 t25)
  unnamed.End outside -- :89
  let out' : Ptr ← alloc 8 -- :91
  store out' Ptr.null
  let t26 : Int32 ← outside.openssl.i2d_X509 own' out' -- :92
  let mut n : Int32 := t26
  unnamed.N outside (cast Int64 n) -- :93
  let t27 : Int32 ← load Int32 (Ptr.to 1 0) -- :94
  let mut t30 : Bool := (n == t27)
  if t30 then
    let t28 : Ptr ← load Ptr out'
    let t29 : Int32 ← Library.memcmp t28 (Ptr.to 0 0) (cast UInt64 n)
    t30 := (t29 == (0 : Int32))
  let t31 : Bool := t30
  unnamed.N outside (cast Int64 t31)
  let t32 : Ptr ← load Ptr out' -- :95
  outside.openssl.CRYPTO_free t32 (Ptr.to 95 0) (95 : Int32)
  unnamed.End outside -- :96

/-- `(anonymous namespace)::Read`, openssl/certificates.cc:108 -/
def unnamed.Read (outside : Outside) (what : Ptr) (size : Int32) : M Unit := do
  let mut what' : Ptr := what
  let mut size' : Int32 := size
  let t1 : Bool ← load Bool (Ptr.to 13 0) -- :109
  let mut t3 : Bool := (!t1)
  if t3 then
    let t2 : Bool ← unnamed.IsDisputed what'
    t3 := t2
  let t4 : Bool := t3
  if t4 then
    return ()
  unnamed.S outside what' -- :110
  let p : Ptr ← alloc 8 -- :111
  store p (Ptr.to 0 0)
  let t5 : Ptr ← outside.openssl.d2i_X509 Ptr.null p (cast Int64 size') -- :112
  let mut own : Ptr := t5
  unnamed.N outside (cast Int64 (own != Ptr.null)) -- :113
  let t6 : Bool ← load Bool (Ptr.to 13 0) -- :114
  if t6 then
    if (own != Ptr.null) then -- :115
      let t7 : Ptr ← load Ptr p
      let t8 : Int ← Node.Cpp.distance t7 (Ptr.to 0 0) 1
      let t9 : Int32 ← load Int32 (Ptr.to 1 0)
      let t10 : Int64 ← sub (ofInt t8 : Int64) (cast Int64 t9)
      unnamed.N outside t10
    outside.openssl.X509_free own -- :116
    outside.openssl.ERR_clear_error -- :117
    unnamed.End outside -- :118
    return () -- :119
  let t11 : Ptr ← load Ptr p -- :121
  let t12 : Int ← Node.Cpp.distance t11 (Ptr.to 0 0) 1
  unnamed.N outside (ofInt t12 : Int64)
  unnamed.End outside -- :122
  if (own != Ptr.null) then -- :123
    unnamed.Whole_ outside own
  outside.openssl.X509_free own -- :124

/-- `(anonymous namespace)::Forms`, openssl/certificates.cc:224 :242 -/
def unnamed.Forms.loop_242 (all : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :242
    let t25 : Int32 ← sub all (2 : Int32)
    if !(decide (i < t25)) then
      break
    let t26 : Int32 ← add i (2 : Int32)
    let t27 : Ptr ← forward (Ptr.to 0 0) (toInt t26) 1
    let t28 : UInt8 ← load UInt8 t27
    let t29 : Ptr ← forward (Ptr.to 0 0) (toInt i) 1
    let t30 : UInt8 := t28
    store t29 t30
    let t31 : Int32 := i
    let t32 : Int32 ← add t31 (1 : Int32)
    let t33 : Int32 := t32
    i := t33
  return i

/-- `(anonymous namespace)::Forms`, openssl/certificates.cc:224 :247 -/
def unnamed.Forms.loop_247 (i'₀ : Int32) : M Int32 := do
  let mut i' : Int32 := i'₀
  for _ in Rounds.mk do -- :247
    if !(decide (i' ≥ (4 : Int32))) then
      break
    let t41 : Ptr ← forward (Ptr.to 0 0) (toInt i') 1
    let t42 : UInt8 ← load UInt8 t41
    let t43 : Int32 ← add i' (1 : Int32)
    let t44 : Ptr ← forward (Ptr.to 0 0) (toInt t43) 1
    let t45 : UInt8 := t42
    store t44 t45
    let t46 : Int32 := i'
    let t47 : Int32 ← sub t46 (1 : Int32)
    let t48 : Int32 := t47
    i' := t48
  return i'

/-- `(anonymous namespace)::Forms`, openssl/certificates.cc:224 :228 -/
def unnamed.Forms.loop_228 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :228
    if !(begin1 != end1) then
      break
    let t7 : Int32 ← load Int32 begin1
    let mut size : Int32 := t7
    unnamed.Read outside (Ptr.to 15 0) size
    let t8 : Ptr := begin1
    let t9 : Ptr ← forward t8 1 4
    let t10 : Ptr := t9
    begin1 := t10
  return begin1

/-- `(anonymous namespace)::Several`, openssl/certificates.cc:256 :273 -/
def unnamed.Several.loop_273 (outside : Outside) (one : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :273
    if !(begin1 != end1) then
      break
    let t19 : Ptr ← load Ptr begin1
    let mut of : Ptr := t19
    let digest : Ptr ← alloc 64 -- :274
    let size : Ptr ← alloc 4 -- :275
    store size (cast UInt32 (0 : Int32))
    let t20 : Ptr ← outside.openssl.EVP_sha256 -- :276
    let t21 : Int32 ← outside.openssl.X509_digest of t20 digest size
    unnamed.N outside (cast Int64 t21)
    let t22 : UInt32 ← load UInt32 size -- :277
    unnamed.N outside (cast Int64 t22)
    let t23 : UInt32 ← load UInt32 size -- :278
    unnamed.Bytes outside digest (cast UInt64 t23)
    let t24 : Int32 ← outside.openssl.X509_check_issued one of -- :279
    unnamed.N outside (cast Int64 t24)
    unnamed.End outside -- :280
    let t25 : Ptr := begin1
    let t26 : Ptr ← forward t25 1 8
    let t27 : Ptr := t26
    begin1 := t27
  return begin1

/-- `(anonymous namespace)::Several`, openssl/certificates.cc:256 :282 -/
def unnamed.Several.loop_282 (outside : Outside) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :282
    if !(begin1' != end1') then
      break
    let t32 : Ptr ← load Ptr begin1'
    let mut of' : Ptr := t32
    outside.openssl.X509_free of'
    let t33 : Ptr := begin1'
    let t34 : Ptr ← forward t33 1 8
    let t35 : Ptr := t34
    begin1' := t35
  return begin1'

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

/-- `(anonymous namespace)::Of`, openssl/certificates.cc:126 -/
def unnamed.Of (outside : Outside) (what : Ptr) (own : Ptr) : M Unit := do
  let mut what' : Ptr := what
  unnamed.Make own -- :127
  let t1 : Int32 ← load Int32 (Ptr.to 1 0) -- :128
  unnamed.Read outside what' t1

/-- `(anonymous namespace)::Algorithms`, openssl/certificates.cc:158 -/
def unnamed.Algorithms (outside : Outside) : M Unit := do
  let own : Ptr ← alloc size_of_unnamed_Fields -- :159
  unnamed.Fields.Fields_43_2 own
  let t1 : Ptr := (Ptr.to 67 0) -- :160
  store (own +ₚ at_unnamed_Fields_outer) t1
  unnamed.Of outside (Ptr.to 68 0) own -- :161
  let t2 : Ptr := (Ptr.to 69 0) -- :162
  store (own +ₚ at_unnamed_Fields_inner) t2
  let t3 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_inner) -- :163
  let t4 : Ptr := t3
  store (own +ₚ at_unnamed_Fields_outer) t4
  unnamed.Of outside (Ptr.to 70 0) own -- :164
  let t5 : Ptr := (Ptr.to 71 0) -- :165
  store (own +ₚ at_unnamed_Fields_inner) t5
  let t6 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_inner) -- :166
  let t7 : Ptr := t6
  store (own +ₚ at_unnamed_Fields_outer) t7
  unnamed.Of outside (Ptr.to 72 0) own -- :167

/-- `(anonymous namespace)::Forms`, openssl/certificates.cc:224 :242 -/
def unnamed.Forms.from_242 (outside : Outside) (longer : Ptr) (all : Int32) : M Unit := do
  let mut i : Int32 := (2 : Int32) -- :242
  let loop_242 : Int32 ← unnamed.Forms.loop_242 all i -- :242
  i := loop_242
  let t34 : Int32 ← sub all (2 : Int32) -- :243
  let t35 : Ptr ← forward (Ptr.to 0 0) (toInt t34) 1
  let t36 : UInt8 := (cast UInt8 (0 : Int32))
  store t35 t36
  let t37 : Int32 ← sub all (1 : Int32) -- :244
  let t38 : Ptr ← forward (Ptr.to 0 0) (toInt t37) 1
  let t39 : UInt8 := (cast UInt8 (0 : Int32))
  store t38 t39
  unnamed.Read outside (Ptr.to 19 0) all -- :245
  unnamed.Make longer -- :246
  let t40 : Int32 ← sub all (1 : Int32) -- :247
  let mut i' : Int32 := t40
  let loop_247 : Int32 ← unnamed.Forms.loop_247 i' -- :247
  i' := loop_247
  let t49 : Ptr ← forward (Ptr.to 0 0) (toInt (1 : Int32)) 1 -- :248
  let t50 : UInt8 := (cast UInt8 (131 : Int32))
  store t49 t50
  let t51 : Ptr ← forward (Ptr.to 0 0) (toInt (3 : Int32)) 1 -- :249
  let t52 : UInt8 ← load UInt8 t51
  let t53 : Ptr ← forward (Ptr.to 0 0) (toInt (4 : Int32)) 1
  let t54 : UInt8 := t52
  store t53 t54
  let t55 : Ptr ← forward (Ptr.to 0 0) (toInt (2 : Int32)) 1 -- :250
  let t56 : UInt8 ← load UInt8 t55
  let t57 : Ptr ← forward (Ptr.to 0 0) (toInt (3 : Int32)) 1
  let t58 : UInt8 := t56
  store t57 t58
  let t59 : Ptr ← forward (Ptr.to 0 0) (toInt (2 : Int32)) 1 -- :251
  let t60 : UInt8 := (cast UInt8 (0 : Int32))
  store t59 t60
  let t61 : Int32 ← add all (1 : Int32) -- :252
  unnamed.Read outside (Ptr.to 20 0) t61
  return ()

/-- `(anonymous namespace)::Forms`, openssl/certificates.cc:224 -/
def unnamed.Forms (outside : Outside) : M Unit := do
  let own : Ptr ← alloc size_of_unnamed_Fields -- :225
  unnamed.Fields.Fields_43_2 own
  unnamed.Make own -- :226
  let t1 : Int32 ← load Int32 (Ptr.to 1 0) -- :227
  let mut whole : Int32 := t1
  let t2 : Ptr ← alloc size_of_std_initializer_list_int -- :228
  let t3 : Ptr ← alloc 32
  store t3 (0 : Int32)
  store (t3 +ₚ 4) (1 : Int32)
  store (t3 +ₚ 8) (2 : Int32)
  store (t3 +ₚ 12) (3 : Int32)
  store (t3 +ₚ 16) (4 : Int32)
  store (t3 +ₚ 20) (100 : Int32)
  let t4 : Int32 ← sub whole (1 : Int32)
  store (t3 +ₚ 24) t4
  store (t3 +ₚ 28) whole
  store t2 t3
  store (t2 +ₚ 8) (8 : UInt64)
  let range1 : Ptr := t2
  let t5 : Ptr ← std.initializer_list_bool.begin range1
  let mut begin1 : Ptr := t5
  let t6 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t6
  let loop_228 : Ptr ← unnamed.Forms.loop_228 outside begin1 end1 -- :228
  begin1 := loop_228
  let t11 : Ptr ← forward (Ptr.to 0 0) (toInt whole) 1 -- :229
  let t12 : UInt8 := (cast UInt8 (5 : Int32))
  store t11 t12
  let t13 : Int32 ← add whole (1 : Int32) -- :230
  let t14 : Ptr ← forward (Ptr.to 0 0) (toInt t13) 1
  let t15 : UInt8 := (cast UInt8 (0 : Int32))
  store t14 t15
  let t16 : Int32 ← add whole (2 : Int32) -- :231
  unnamed.Read outside (Ptr.to 16 0) t16
  let t17 : Ptr ← forward (Ptr.to 0 0) (toInt (0 : Int32)) 1 -- :232
  let t18 : UInt8 := (cast UInt8 (49 : Int32))
  store t17 t18
  unnamed.Read outside (Ptr.to 17 0) whole -- :233
  let longer : Ptr ← alloc size_of_unnamed_Fields -- :235
  unnamed.Fields.Fields_43_2 longer
  let t19 : Ptr := (Ptr.to 18 0) -- :236
  store (longer +ₚ at_unnamed_Fields_identifiers) t19
  unnamed.Make longer -- :237
  let t20 : Ptr ← forward (Ptr.to 0 0) (toInt (1 : Int32)) 1 -- :238
  let t21 : UInt8 ← load UInt8 t20
  unnamed.N outside (cast Int64 ((cast Int32 t21) == (130 : Int32)))
  unnamed.End outside -- :239
  let t22 : Int32 ← load Int32 (Ptr.to 1 0) -- :240
  let mut all : Int32 := t22
  let t23 : Ptr ← forward (Ptr.to 0 0) (toInt (1 : Int32)) 1 -- :241
  let t24 : UInt8 := (cast UInt8 (128 : Int32))
  store t23 t24
  let from_242 : Unit ← unnamed.Forms.from_242 outside longer all -- :242
  return from_242

/-- `(anonymous namespace)::Inside`, openssl/certificates.cc:192 :198 -/
def unnamed.Inside.loop_198 (outside : Outside) (own : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :198
    if !(begin1 != end1) then
      break
    let t8 : Ptr ← load Ptr begin1
    let mut extensions : Ptr := t8
    let t9 : Ptr := extensions -- :200
    store (own +ₚ at_unnamed_Fields_extensions) t9
    unnamed.Of outside extensions own -- :201
    let t10 : Ptr := begin1
    let t11 : Ptr ← forward t10 1 8
    let t12 : Ptr := t11
    begin1 := t12
  return begin1

/-- `(anonymous namespace)::Inside`, openssl/certificates.cc:192 -/
def unnamed.Inside (outside : Outside) : M Unit := do
  let own : Ptr ← alloc size_of_unnamed_Fields -- :193
  unnamed.Fields.Fields_43_2 own
  let t1 : Ptr := (Ptr.to 18 0) -- :195
  store (own +ₚ at_unnamed_Fields_identifiers) t1
  unnamed.Of outside (Ptr.to 33 0) own -- :196
  let t2 : Ptr ← alloc size_of_unnamed_Fields -- :197
  zero size_of_unnamed_Fields t2
  unnamed.Fields.Fields_43_2 t2
  let t3 : Ptr ← unnamed.Fields.operatorIs_43 own t2
  let t4 : Ptr ← alloc size_of_std_initializer_list_2 -- :198
  let t5 : Ptr ← alloc 72
  store t5 (Ptr.to 34 0)
  store (t5 +ₚ 8) (Ptr.to 35 0)
  store (t5 +ₚ 16) (Ptr.to 36 0)
  store (t5 +ₚ 24) (Ptr.to 37 0)
  store (t5 +ₚ 32) (Ptr.to 38 0)
  store (t5 +ₚ 40) (Ptr.to 39 0)
  store (t5 +ₚ 48) (Ptr.to 40 0)
  store (t5 +ₚ 56) (Ptr.to 41 0)
  store (t5 +ₚ 64) (Ptr.to 42 0)
  store t4 t5
  store (t4 +ₚ 8) (9 : UInt64)
  let range1 : Ptr := t4
  let t6 : Ptr ← std.initializer_list_bool.begin range1
  let mut begin1 : Ptr := t6
  let t7 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t7
  let loop_198 : Ptr ← unnamed.Inside.loop_198 outside own begin1 end1 -- :198
  begin1 := loop_198

/-- `(anonymous namespace)::Names`, openssl/certificates.cc:182 :183 -/
def unnamed.Names.loop_183 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :183
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut subject : Ptr := t5
    let own : Ptr ← alloc size_of_unnamed_Fields -- :185
    unnamed.Fields.Fields_43_2 own
    let t6 : Ptr := subject -- :186
    store (own +ₚ at_unnamed_Fields_subject) t6
    let t7 : Ptr ← forward subject (toInt (0 : Int32)) 1 -- :187
    let t8 : Int8 ← load Int8 t7
    unnamed.Of outside (if ((cast Int32 t8) == (0 : Int32)) then (Ptr.to 55 0) else subject) own
    let t10 : Ptr := begin1
    let t11 : Ptr ← forward t10 1 8
    let t12 : Ptr := t11
    begin1 := t12
  return begin1

/-- `(anonymous namespace)::Names`, openssl/certificates.cc:182 -/
def unnamed.Names (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list_2 -- :183
  let t2 : Ptr ← alloc 104
  store t2 (Ptr.to 24 0)
  store (t2 +ₚ 8) (Ptr.to 43 0)
  store (t2 +ₚ 16) (Ptr.to 44 0)
  store (t2 +ₚ 24) (Ptr.to 45 0)
  store (t2 +ₚ 32) (Ptr.to 46 0)
  store (t2 +ₚ 40) (Ptr.to 47 0)
  store (t2 +ₚ 48) (Ptr.to 48 0)
  store (t2 +ₚ 56) (Ptr.to 49 0)
  store (t2 +ₚ 64) (Ptr.to 50 0)
  store (t2 +ₚ 72) (Ptr.to 51 0)
  store (t2 +ₚ 80) (Ptr.to 52 0)
  store (t2 +ₚ 88) (Ptr.to 53 0)
  store (t2 +ₚ 96) (Ptr.to 54 0)
  store t1 t2
  store (t1 +ₚ 8) (13 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list_bool.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_183 : Ptr ← unnamed.Names.loop_183 outside begin1 end1 -- :183
  begin1 := loop_183

/-- `(anonymous namespace)::Serials`, openssl/certificates.cc:149 :150 -/
def unnamed.Serials.loop_150 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :150
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut serial : Ptr := t5
    let own : Ptr ← alloc size_of_unnamed_Fields -- :151
    unnamed.Fields.Fields_43_2 own
    let t6 : Ptr := serial -- :152
    store (own +ₚ at_unnamed_Fields_serial) t6
    unnamed.Of outside serial own -- :153
    let t7 : Ptr := begin1
    let t8 : Ptr ← forward t7 1 8
    let t9 : Ptr := t8
    begin1 := t9
  return begin1

/-- `(anonymous namespace)::Serials`, openssl/certificates.cc:149 -/
def unnamed.Serials (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list_2 -- :150
  let t2 : Ptr ← alloc 72
  store t2 (Ptr.to 73 0)
  store (t2 +ₚ 8) (Ptr.to 74 0)
  store (t2 +ₚ 16) (Ptr.to 75 0)
  store (t2 +ₚ 24) (Ptr.to 76 0)
  store (t2 +ₚ 32) (Ptr.to 77 0)
  store (t2 +ₚ 40) (Ptr.to 78 0)
  store (t2 +ₚ 48) (Ptr.to 79 0)
  store (t2 +ₚ 56) (Ptr.to 80 0)
  store (t2 +ₚ 64) (Ptr.to 81 0)
  store t1 t2
  store (t1 +ₚ 8) (9 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list_bool.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_150 : Ptr ← unnamed.Serials.loop_150 outside begin1 end1 -- :150
  begin1 := loop_150

/-- `(anonymous namespace)::Structure`, openssl/certificates.cc:206 :216 -/
def unnamed.Structure.loop_216 (outside : Outside) (own : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :216
    if !(begin1 != end1) then
      break
    let t12 : Ptr ← load Ptr begin1
    let mut signature : Ptr := t12
    let t13 : Ptr ← alloc size_of_unnamed_Fields -- :217
    zero size_of_unnamed_Fields t13
    unnamed.Fields.Fields_43_2 t13
    let t14 : Ptr ← unnamed.Fields.operatorIs_43 own t13
    let t15 : Ptr := signature -- :218
    store (own +ₚ at_unnamed_Fields_signature) t15
    let t16 : Ptr ← forward signature (toInt (0 : Int32)) 1 -- :219
    let t17 : Int8 ← load Int8 t16
    unnamed.Of outside (if ((cast Int32 t17) == (0 : Int32)) then (Ptr.to 32 0) else signature) own
    let t19 : Ptr := begin1
    let t20 : Ptr ← forward t19 1 8
    let t21 : Ptr := t20
    begin1 := t21
  return begin1

/-- `(anonymous namespace)::Structure`, openssl/certificates.cc:206 -/
def unnamed.Structure (outside : Outside) : M Unit := do
  let own : Ptr ← alloc size_of_unnamed_Fields -- :207
  unnamed.Fields.Fields_43_2 own
  let t1 : Ptr := (Ptr.to 21 0) -- :208
  store (own +ₚ at_unnamed_Fields_more) t1
  unnamed.Of outside (Ptr.to 22 0) own -- :209
  let t2 : Ptr ← alloc size_of_unnamed_Fields -- :210
  zero size_of_unnamed_Fields t2
  unnamed.Fields.Fields_43_2 t2
  let t3 : Ptr ← unnamed.Fields.operatorIs_43 own t2
  let t4 : Ptr := (Ptr.to 21 0) -- :211
  store (own +ₚ at_unnamed_Fields_inside) t4
  unnamed.Of outside (Ptr.to 23 0) own -- :212
  let t5 : Ptr ← alloc size_of_unnamed_Fields -- :213
  zero size_of_unnamed_Fields t5
  unnamed.Fields.Fields_43_2 t5
  let t6 : Ptr ← unnamed.Fields.operatorIs_43 own t5
  let t7 : Ptr := (Ptr.to 24 0) -- :214
  store (own +ₚ at_unnamed_Fields_key) t7
  unnamed.Of outside (Ptr.to 25 0) own -- :215
  let t8 : Ptr ← alloc size_of_std_initializer_list_2 -- :216
  let t9 : Ptr ← alloc 56
  store t9 (Ptr.to 24 0)
  store (t9 +ₚ 8) (Ptr.to 26 0)
  store (t9 +ₚ 16) (Ptr.to 27 0)
  store (t9 +ₚ 24) (Ptr.to 28 0)
  store (t9 +ₚ 32) (Ptr.to 29 0)
  store (t9 +ₚ 40) (Ptr.to 30 0)
  store (t9 +ₚ 48) (Ptr.to 31 0)
  store t8 t9
  store (t8 +ₚ 8) (7 : UInt64)
  let range1 : Ptr := t8
  let t10 : Ptr ← std.initializer_list_bool.begin range1
  let mut begin1 : Ptr := t10
  let t11 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t11
  let loop_216 : Ptr ← unnamed.Structure.loop_216 outside own begin1 end1 -- :216
  begin1 := loop_216

/-- `(anonymous namespace)::Times`, openssl/certificates.cc:171 :172 -/
def unnamed.Times.loop_172 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :172
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut validity : Ptr := t5
    let own : Ptr ← alloc size_of_unnamed_Fields -- :175
    unnamed.Fields.Fields_43_2 own
    let t6 : Ptr := validity -- :176
    store (own +ₚ at_unnamed_Fields_validity) t6
    let t7 : Ptr ← forward validity (toInt (0 : Int32)) 1 -- :177
    let t8 : Int8 ← load Int8 t7
    unnamed.Of outside (if ((cast Int32 t8) == (0 : Int32)) then (Ptr.to 66 0) else validity) own
    let t10 : Ptr := begin1
    let t11 : Ptr ← forward t10 1 8
    let t12 : Ptr := t11
    begin1 := t12
  return begin1

/-- `(anonymous namespace)::Times`, openssl/certificates.cc:171 -/
def unnamed.Times (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list_2 -- :172
  let t2 : Ptr ← alloc 88
  store t2 (Ptr.to 56 0)
  store (t2 +ₚ 8) (Ptr.to 57 0)
  store (t2 +ₚ 16) (Ptr.to 58 0)
  store (t2 +ₚ 24) (Ptr.to 59 0)
  store (t2 +ₚ 32) (Ptr.to 60 0)
  store (t2 +ₚ 40) (Ptr.to 61 0)
  store (t2 +ₚ 48) (Ptr.to 62 0)
  store (t2 +ₚ 56) (Ptr.to 63 0)
  store (t2 +ₚ 64) (Ptr.to 64 0)
  store (t2 +ₚ 72) (Ptr.to 65 0)
  store (t2 +ₚ 80) (Ptr.to 24 0)
  store t1 t2
  store (t1 +ₚ 8) (11 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list_bool.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_172 : Ptr ← unnamed.Times.loop_172 outside begin1 end1 -- :172
  begin1 := loop_172

/-- `(anonymous namespace)::Versions`, openssl/certificates.cc:132 :135 -/
def unnamed.Versions.loop_135 (outside : Outside) (own : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :135
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut version : Ptr := t5
    let t6 : Ptr := version -- :136
    store (own +ₚ at_unnamed_Fields_version) t6
    let t7 : Ptr ← forward version (toInt (0 : Int32)) 1 -- :137
    let t8 : Int8 ← load Int8 t7
    unnamed.Of outside (if ((cast Int32 t8) == (0 : Int32)) then (Ptr.to 90 0) else version) own
    let t10 : Ptr := begin1
    let t11 : Ptr ← forward t10 1 8
    let t12 : Ptr := t11
    begin1 := t12
  return begin1

/-- `(anonymous namespace)::Versions`, openssl/certificates.cc:132 -/
def unnamed.Versions (outside : Outside) : M Unit := do
  let own : Ptr ← alloc size_of_unnamed_Fields -- :133
  unnamed.Fields.Fields_43_2 own
  unnamed.Of outside (Ptr.to 82 0) own -- :134
  let t1 : Ptr ← alloc size_of_std_initializer_list_2 -- :135
  let t2 : Ptr ← alloc 72
  store t2 (Ptr.to 24 0)
  store (t2 +ₚ 8) (Ptr.to 83 0)
  store (t2 +ₚ 16) (Ptr.to 84 0)
  store (t2 +ₚ 24) (Ptr.to 85 0)
  store (t2 +ₚ 32) (Ptr.to 86 0)
  store (t2 +ₚ 40) (Ptr.to 87 0)
  store (t2 +ₚ 48) (Ptr.to 88 0)
  store (t2 +ₚ 56) (Ptr.to 89 0)
  store (t2 +ₚ 64) (Ptr.to 14 0)
  store t1 t2
  store (t1 +ₚ 8) (9 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list_bool.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_135 : Ptr ← unnamed.Versions.loop_135 outside own begin1 end1 -- :135
  begin1 := loop_135
  let t13 : Ptr := (Ptr.to 24 0) -- :139
  store (own +ₚ at_unnamed_Fields_version) t13
  let t14 : Ptr := Ptr.null -- :140
  store (own +ₚ at_unnamed_Fields_extensions) t14
  unnamed.Of outside (Ptr.to 91 0) own -- :141
  let t15 : Ptr := (Ptr.to 92 0) -- :142
  store (own +ₚ at_unnamed_Fields_version) t15
  unnamed.Of outside (Ptr.to 93 0) own -- :143
  let t16 : Ptr := (Ptr.to 24 0) -- :144
  store (own +ₚ at_unnamed_Fields_extensions) t16
  unnamed.Of outside (Ptr.to 94 0) own -- :145

/-- `calls`, openssl/certificates.cc:288 :289 -/
def calls_2.loop_289 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :289
    if !(begin1 != end1) then
      break
    let t5 : Bool ← load Bool begin1
    let mut is : Bool := t5
    let t6 : Bool := is -- :290
    store (Ptr.to 13 0) t6
    unnamed.Versions outside -- :291
    unnamed.Serials outside -- :292
    unnamed.Algorithms outside -- :293
    unnamed.Times outside -- :294
    unnamed.Names outside -- :295
    unnamed.Inside outside -- :296
    unnamed.Structure outside -- :297
    unnamed.Forms outside -- :298
    let t7 : Ptr := begin1
    let t8 : Ptr ← forward t7 1 1
    let t9 : Ptr := t8
    begin1 := t9
  return begin1

/-- `(anonymous namespace)::Several`, openssl/certificates.cc:256 -/
def unnamed.Several (outside : Outside) : M Unit := do
  let own : Ptr ← alloc size_of_unnamed_Fields -- :257
  unnamed.Fields.Fields_43_2 own
  unnamed.Make own -- :258
  let p : Ptr ← alloc 8 -- :259
  store p (Ptr.to 0 0)
  let t1 : Int32 ← load Int32 (Ptr.to 1 0) -- :260
  let t2 : Ptr ← outside.openssl.d2i_X509 Ptr.null p (cast Int64 t1)
  let mut one : Ptr := t2
  let t3 : Ptr ← outside.openssl.X509_dup one -- :261
  let mut other : Ptr := t3
  let t4 : Int32 ← outside.openssl.X509_up_ref one -- :262
  unnamed.N outside (cast Int64 t4)
  outside.openssl.X509_free one -- :263
  let t5 : Int32 ← outside.openssl.X509_cmp one other -- :264
  unnamed.N outside (cast Int64 t5)
  let t6 : Int32 ← outside.openssl.X509_cmp one one -- :265
  unnamed.N outside (cast Int64 t6)
  let t7 : Ptr := (Ptr.to 14 0) -- :266
  store (own +ₚ at_unnamed_Fields_serial) t7
  unnamed.Make own -- :267
  let t8 : Ptr := (Ptr.to 0 0) -- :268
  store p t8
  let t9 : Int32 ← load Int32 (Ptr.to 1 0) -- :269
  let t10 : Ptr ← outside.openssl.d2i_X509 Ptr.null p (cast Int64 t9)
  let mut third : Ptr := t10
  let t11 : Int32 ← outside.openssl.X509_cmp one third -- :270
  unnamed.N outside (cast Int64 (t11 != (0 : Int32)))
  let t12 : Int32 ← outside.openssl.X509_cmp one third -- :271
  let t13 : Int32 ← outside.openssl.X509_cmp third one
  let t14 : Int32 ← negate t13
  unnamed.N outside (cast Int64 (t12 == t14))
  unnamed.End outside -- :272
  let t15 : Ptr ← alloc size_of_std_initializer_list -- :273
  let t16 : Ptr ← alloc 24
  store t16 one
  store (t16 +ₚ 8) other
  store (t16 +ₚ 16) third
  store t15 t16
  store (t15 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t15
  let t17 : Ptr ← std.initializer_list_bool.begin range1
  let mut begin1 : Ptr := t17
  let t18 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t18
  let loop_273 : Ptr ← unnamed.Several.loop_273 outside one begin1 end1 -- :273
  begin1 := loop_273
  let t28 : Ptr ← alloc size_of_std_initializer_list -- :282
  let t29 : Ptr ← alloc 24
  store t29 one
  store (t29 +ₚ 8) other
  store (t29 +ₚ 16) third
  store t28 t29
  store (t28 +ₚ 8) (3 : UInt64)
  let range1' : Ptr := t28
  let t30 : Ptr ← std.initializer_list_bool.begin range1'
  let mut begin1' : Ptr := t30
  let t31 : Ptr ← std.initializer_list.end_ range1'
  let mut end1' : Ptr := t31
  let loop_282 : Ptr ← unnamed.Several.loop_282 outside begin1' end1' -- :282
  begin1' := loop_282
  outside.openssl.X509_free Ptr.null -- :283

/-- `calls`, openssl/certificates.cc:288 -/
def calls_2 (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list_bool -- :289
  let t2 : Ptr ← alloc 2
  store t2 true
  store (t2 +ₚ 1) false
  store t1 t2
  store (t1 +ₚ 8) (2 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list_bool.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list_bool.end_ range1
  let mut end1 : Ptr := t4
  let loop_289 : Ptr ← calls_2.loop_289 outside begin1 end1 -- :289
  begin1 := loop_289
  unnamed.Several outside -- :300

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
    ASN1_INTEGER_to_BN := openssl.ASN1_INTEGER_to_BN
    ASN1_STRING_get0_data := openssl.ASN1_STRING_get0_data
    ASN1_STRING_length := openssl.ASN1_STRING_length
    ASN1_STRING_to_UTF8 := openssl.ASN1_STRING_to_UTF8
    ASN1_STRING_type := openssl.ASN1_STRING_type
    ASN1_TIME_check := openssl.ASN1_TIME_check
    ASN1_TIME_print := openssl.ASN1_TIME_print
    ASN1_TIME_to_tm := openssl.ASN1_TIME_to_tm
    BIO_ctrl := openssl.BIO_ctrl
    BIO_free_all := openssl.BIO_free_all
    BIO_new := openssl.BIO_new
    BIO_s_mem := openssl.BIO_s_mem
    BN_bn2hex := openssl.BN_bn2hex
    BN_free := openssl.BN_free
    CRYPTO_free := openssl.CRYPTO_free
    ERR_clear_error := openssl.ERR_clear_error
    ERR_print_errors_cb := openssl.ERR_print_errors_cb
    EVP_sha256 := openssl.EVP_sha256
    OBJ_obj2txt := openssl.OBJ_obj2txt
    X509_ALGOR_get0 := openssl.X509_ALGOR_get0
    X509_EXTENSION_get_critical := openssl.X509_EXTENSION_get_critical
    X509_EXTENSION_get_data := openssl.X509_EXTENSION_get_data
    X509_EXTENSION_get_object := openssl.X509_EXTENSION_get_object
    X509_NAME_ENTRY_get_data := openssl.X509_NAME_ENTRY_get_data
    X509_NAME_ENTRY_get_object := openssl.X509_NAME_ENTRY_get_object
    X509_NAME_ENTRY_set := openssl.X509_NAME_ENTRY_set
    X509_NAME_entry_count := openssl.X509_NAME_entry_count
    X509_NAME_get0_der := openssl.X509_NAME_get0_der
    X509_NAME_get_entry := openssl.X509_NAME_get_entry
    X509_check_issued := openssl.X509_check_issued
    X509_cmp := openssl.X509_cmp
    X509_digest := openssl.X509_digest
    X509_dup := openssl.X509_dup
    X509_free := openssl.X509_free
    X509_get0_notAfter := openssl.X509_get0_notAfter
    X509_get0_notBefore := openssl.X509_get0_notBefore
    X509_get0_signature := openssl.X509_get0_signature
    X509_get_ext := openssl.X509_get_ext
    X509_get_ext_by_NID := openssl.X509_get_ext_by_NID
    X509_get_ext_count := openssl.X509_get_ext_count
    X509_get_issuer_name := openssl.X509_get_issuer_name
    X509_get_serialNumber := openssl.X509_get_serialNumber
    X509_get_signature_nid := openssl.X509_get_signature_nid
    X509_get_subject_name := openssl.X509_get_subject_name
    X509_get_version := openssl.X509_get_version
    X509_up_ref := openssl.X509_up_ref
    d2i_X509 := openssl.d2i_X509
    i2d_X509 := openssl.i2d_X509 }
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
  " as-it-is 1 0",
  " no-version 1 0",
  " a003020100 1 0",
  " a003020101 1 0",
  " a003020103 1 0",
  " a0030201ff 1 0",
  " a00402020002 0",
  " a0020200 0",
  " a00402010200 0",
  " 020102 0",
  " version-1 1 0",
  " no-extensions 1 0",
  " extensions-with-nothing 1 0",
  " 020100 1 0",
  " 020180 1 0",
  " 0201ff 1 0",
  " 0202ff7f 1 0",
  " 02020001 0",
  " 0200 0",
  " 02147fababababababababababababababababababab 1 0",
  " 021501abababababababababababababababababababab 1 0",
  " 0a0101 0",
  " two-algorithms 1 0",
  " unknown-algorithm 1 0",
  " no-algorithm 0",
  " 170d3439313233313233353935395a180f32303530303130313030303030305a 1 0",
  " 170d3530303130313030303030305a180f39393939313233313233353935395a 1 0",
  " 170b323630313032303330345a170d3336303130323033303430355a 0",
  " 17113236303130323033303430352b30313030170d3336303130323033303430355a 1 0",
  " 181132303236303130323033303430352e355a170d3336303130323033303430355a 1 0",
  " 130d3236303130323033303430355a170d3336303130323033303430355a 0",
  " 1700170133 0",
  " 170d3236313330323033303430355a170d3236303233303033303430355a 1 0",
  " 170d3234303232393233353936305a170d3233303232393233353935395a 1 0",
  " 170d3236303130323033303430355a 0",
  " no-validity 0",
  " no-subject 1 0",
  " 31143008060355040b13016130080603550403130162310a30080603550403140163 1 0",
  " 310d300b06035504031e0400610062 1 0",
  " 310d300b06035504031c0400000061 1 0",
  " 3112301006092a864886f70d0109011603614062 1 0",
  " 310a300806032a03040c0178 1 0",
  " 310b3009060355040303020061 1 0",
  " 3100 1 0",
  " 310730050603550403 0",
  " 310a300806035504031301ff 1 0",
  " 3009060355040613025345 0",
  " 310a30080603550403020105 0",
  " 310c300a06035504030c03ffc3a9 0",
  " identifiers 1 0",
  " 300b06032a03040101ff040178300f0603551d130101ff040530030101ff 1 0",
  " 300f0603551d130101ff040530030101ff300f0603551d130101ff040530030101ff 1 0",
  " 300c0603551d1301010004023000 1 0",
  " 300b0603551d130101ff040178 1 0",
  " 300f0603551d13010101040530030101ff 1 0",
  " 30090603551d1304023000 1 0",
  " 30080603551d130101ff 0",
  " 30050603551d13 0",
  " 3006040230000500 0",
  " one-more 0",
  " one-more-inside 0",
  " no-key 0",
  " no-signature 0",
  " 030100 1 0",
  " 0300 0",
  " 0303040010 1 0",
  " 0303090010 0",
  " 030304001f 1 0",
  " 040400112233 0",
  " cut 0",
  " cut 0",
  " cut 0",
  " cut 0",
  " cut 0",
  " cut 0",
  " cut 0",
  " cut 1 0",
  " something-behind-it 1 0",
  " another-tag 0",
  " 1",
  " no-length 1 0",
  " a-long-length 1 1",
  " as-it-is 1 258",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " no-version 1 253",
  " 0 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 253 1",
  " a003020100 1 258",
  " 0 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " a003020101 1 258",
  " 1 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " a003020103 1 258",
  " 3 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " a0030201ff 1 258",
  " -1 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " a00402020002 0 0 (068000DD) (0688010A) (0688010A Field=version, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " a0020200 0 0 (068000DE) (0688010A) (0688010A Field=version, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " a00402010200 0 0 (06800077 Field=version, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 020102 0 0 (068000A8) (0688010A Type=X509_ALGOR) (0688010A Field=signature, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " version-1 1 232",
  " 0 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 0 1 -1 -1",
  " 232 1",
  " no-extensions 1 237",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 0 1 -1 -1",
  " 237 1",
  " 020100 1 258",
  " 2 0 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " 020180 1 258",
  " 2 -80 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " 0201ff 1 258",
  " 2 -01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " 0202ff7f 1 260",
  " 2 -81 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 260 1",
  " 02020001 0 0 (068000DD) (0688010A Field=serialNumber, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 0200 0 0 (068000DE) (0688010A Field=serialNumber, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 02147fababababababababababababababababababab 1 278",
  " 2 7FABABABABABABABABABABABABABABABABABABAB 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 278 1",
  " 021501abababababababababababababababababababab 1 279",
  " 2 01ABABABABABABABABABABABABABABABABABABABAB 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 279 1",
  " 0a0101 0 0 (068000A8) (0688010A) (0688010A Field=serialNumber, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " two-algorithms 1 258",
  " 2 01 669 3 4 00112233 21 1.2.840.113549.1.1.12 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " unknown-algorithm 1 242",
  " 2 01 0 3 4 00112233 7 1.2.3.4 -1",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 242 1",
  " no-algorithm 0 0 (06800079 Field=algorithm, Type=X509_ALGOR) (0688010A Field=signature, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 170d3439313233313233353935395a180f32303530303130313030303030305a 1 261",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 149-11-31 23:59:59 5 364 1 [Dec 31 23:59:59 2049 GMT] 1 1 150-0-1 0:0:0 6 0 1 [Jan  1 00:00:00 2050 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 261 1",
  " 170d3530303130313030303030305a180f39393939313233313233353935395a 1 261",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 50-0-1 0:0:0 0 0 1 [Jan  1 00:00:00 1950 GMT] 1 1 8099-11-31 23:59:59 5 364 1 [Dec 31 23:59:59 9999 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 261 1",
  " 17113236303130323033303430352b30313030170d3336303130323033303430355a 1 263",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 2:4:5 5 1 1 [Jan  2 02:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 263 1",
  " 181132303236303130323033303430352e355a170d3336303130323033303430355a 1 263",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05.5 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 263 1",
  " 130d3236303130323033303430355a170d3336303130323033303430355a 0 0 (0680008C Type=ASN1_TIME) (0688010A Field=notBefore, Type=X509_VAL) (0688010A Field=validity, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 1700170133 0 0 (068000E9) (0688010A Field=notBefore, Type=X509_VAL) (0688010A Field=validity, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 170d3236303130323033303430355a 0 0 (06800079 Field=notAfter, Type=X509_VAL) (0688010A Field=validity, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " no-validity 0 0 (06800079 Field=notBefore, Type=X509_VAL) (0688010A Field=validity, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " no-subject 1 245",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 0 1 2",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 245 1",
  " 31143008060355040b13016130080603550403130162310a30080603550403140163 1 280",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 3 0 8 2.5.4.11 19 1 61 1 61 0 7 2.5.4.3 19 1 62 1 62 1 7 2.5.4.3 20 1 63 1 63 1 36",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 280 1",
  " 310d300b06035504031e0400610062 1 261",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.3 30 4 00610062 2 6162 1 17",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 261 1",
  " 310d300b06035504031c0400000061 1 261",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.3 28 4 00000061 1 61 1 17",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 261 1",
  " 3112301006092a864886f70d0109011603614062 1 266",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 20 1.2.840.113549.1.9.1 22 3 614062 3 614062 1 22",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 266 1",
  " 310a300806032a03040c0178 1 257",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 1.2.3.4 12 1 78 1 78 1 14",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 257 1",
  " 310b3009060355040303020061 1 258",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.3 3 1 61 -1 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " 310730050603550403 0 0 (06800079 Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 310a300806035504031301ff 1 257",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.3 19 1 ff 2 c3bf 1 14",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 257 1",
  " 3009060355040613025345 0 0 (068000A8) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 310c300a06035504030c03ffc3a9 0 0 (06800086) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " identifiers 1 267",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 267 1",
  " 300b06032a03040101ff040178300f0603551d130101ff040530030101ff 1 272",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 2 7 1.2.3.4 1 4 1 78 9 2.5.29.19 1 4 5 30030101ff 1 1 1",
  " 272 1",
  " 300f0603551d130101ff040530030101ff300f0603551d130101ff040530030101ff 1 276",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 2 9 2.5.29.19 1 4 5 30030101ff 9 2.5.29.19 1 4 5 30030101ff 1 0 1",
  " 276 1",
  " 300c0603551d1301010004023000 1 255",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 0 4 2 3000 1 0 -1",
  " 255 1",
  " 300b0603551d130101ff040178 1 254",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 1 78 1 0 -1",
  " 254 1",
  " 300f0603551d13010101040530030101ff 1 258",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " 30090603551d1304023000 1 252",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 0 4 2 3000 1 0 -1",
  " 252 1",
  " 30080603551d130101ff 0 0 (06800079 Field=value, Type=X509_EXTENSION) (0688010A) (0688010A Field=extensions, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 30050603551d13 0 0 (06800079 Field=value, Type=X509_EXTENSION) (0688010A) (0688010A Field=extensions, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 3006040230000500 0 0 (068000A8) (0688010A) (0688010A Field=object, Type=X509_EXTENSION) (0688010A) (0688010A Field=extensions, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " one-more 0 0 (06800094 Type=X509)",
  " one-more-inside 0 0 (06800094 Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " no-key 0 0 (068000A8) (0688010A Type=X509_PUBKEY) (0688010A Field=key, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " no-signature 0 0 (06800079 Field=signature, Type=X509)",
  " 030100 1 254",
  " 2 01 668 3 0 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 254 1",
  " 0300 0 0 (06800098) (0688010A Field=signature, Type=X509)",
  " 0303040010 1 256",
  " 2 01 668 3 2 0010 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 256 1",
  " 0303090010 0 0 (068000DC) (0688010A Field=signature, Type=X509)",
  " 030304001f 1 256",
  " 2 01 668 3 2 0010 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 256 0",
  " 040400112233 0 0 (068000A8) (0688010A) (0688010A Field=signature, Type=X509)",
  " cut 0 0 (068000E0)",
  " cut 0 0 (0680007B) (06800066) (0688010A Type=X509)",
  " cut 0 0 (0680007B) (06800066) (0688010A Type=X509)",
  " cut 0 0 (0680009B) (06800066) (0688010A Type=X509)",
  " cut 0 0 (0680009B) (06800066) (0688010A Type=X509)",
  " cut 0 0 (0680009B) (06800066) (0688010A Type=X509)",
  " cut 0 0 (0680009B) (06800066) (0688010A Type=X509)",
  " cut 1 258",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " something-behind-it 1 258",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 258 1",
  " another-tag 0 0 (068000A8) (0688010A Type=X509)",
  " 1",
  " no-length 1 267",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 267 0",
  " a-long-length 1 268",
  " 2 01 668 3 4 00112233 21 1.2.840.113549.1.1.11 5",
  " 1 1 126-0-2 3:4:5 5 1 1 [Jan  2 03:04:05 2026 GMT] 1 1 136-0-2 3:4:5 3 1 1 [Jan  2 03:04:05 2036 GMT]",
  " 3 0 7 2.5.4.6 19 2 5345 2 5345 1 8 2.5.4.10 12 5 4f7267c3a9 5 4f7267c3a9 2 7 2.5.4.3 19 6 61206e616d65 6 61206e616d65 1 48",
  " 1 0 7 2.5.4.6 19 2 5345 2 5345 1 15",
  " 1 9 2.5.29.19 1 4 5 30030101ff 1 0 -1",
  " 267 0",
  " 1 0 0 1 1",
  " 1 32 48e6df43295f2484fc90ab3c9a11fafc5f72b36d3e756fb8b1365705e441890c 29",
  " 1 32 48e6df43295f2484fc90ab3c9a11fafc5f72b36d3e756fb8b1365705e441890c 29",
  " 1 32 70366c61585b020e01985c4b1641d332537c1bb648a4b2a975730d70ff388fad 29"]

/-- What a text gives for some calls, by the number of the line that they print (`crates/node-source/tests/openssl/certificates.text`). -/
def by_text : List (Nat × String) := [
  (1, " as-it-is 1 0"),
  (2, " no-version 1 0"),
  (3, " a003020100 1 0"),
  (4, " a003020101 1 0"),
  (5, " a003020103 1 0"),
  (6, " a0030201ff 1 0"),
  (7, " a00402020002 0"),
  (8, " a0020200 0"),
  (9, " a00402010200 0"),
  (10, " 020102 0"),
  (11, " version-1 1 0"),
  (12, " no-extensions 1 0"),
  (13, " extensions-with-nothing 0"),
  (14, " 020100 1 0"),
  (15, " 020180 1 0"),
  (16, " 0201ff 1 0"),
  (17, " 0202ff7f 1 0"),
  (18, " 02020001 0"),
  (19, " 0200 0"),
  (20, " 02147fababababababababababababababababababab 1 0"),
  (21, " 021501abababababababababababababababababababab 1 0"),
  (22, " 0a0101 0"),
  (24, " unknown-algorithm 1 0"),
  (25, " no-algorithm 0"),
  (26, " 170d3439313233313233353935395a180f32303530303130313030303030305a 1 0"),
  (27, " 170d3530303130313030303030305a180f39393939313233313233353935395a 1 0"),
  (28, " 170b323630313032303330345a170d3336303130323033303430355a 1 0"),
  (29, " 17113236303130323033303430352b30313030170d3336303130323033303430355a 1 0"),
  (30, " 181132303236303130323033303430352e355a170d3336303130323033303430355a 1 0"),
  (31, " 130d3236303130323033303430355a170d3336303130323033303430355a 0"),
  (32, " 1700170133 0"),
  (33, " 170d3236313330323033303430355a170d3236303233303033303430355a 0"),
  (34, " 170d3234303232393233353936305a170d3233303232393233353935395a 0"),
  (35, " 170d3236303130323033303430355a 0"),
  (36, " no-validity 0"),
  (37, " no-subject 1 0"),
  (38, " 31143008060355040b13016130080603550403130162310a30080603550403140163 1 0"),
  (39, " 310d300b06035504031e0400610062 1 0"),
  (40, " 310d300b06035504031c0400000061 1 0"),
  (41, " 3112301006092a864886f70d0109011603614062 1 0"),
  (42, " 310a300806032a03040c0178 1 0"),
  (43, " 310b3009060355040303020061 1 0"),
  (44, " 3100 0"),
  (45, " 310730050603550403 0"),
  (47, " 3009060355040613025345 0"),
  (48, " 310a30080603550403020105 1 0"),
  (50, " identifiers 1 0"),
  (51, " 300b06032a03040101ff040178300f0603551d130101ff040530030101ff 1 0"),
  (53, " 300c0603551d1301010004023000 1 0"),
  (54, " 300b0603551d130101ff040178 1 0"),
  (55, " 300f0603551d13010101040530030101ff 1 0"),
  (56, " 30090603551d1304023000 1 0"),
  (57, " 30080603551d130101ff 0"),
  (58, " 30050603551d13 0"),
  (59, " 3006040230000500 0"),
  (60, " one-more 0"),
  (61, " one-more-inside 0"),
  (62, " no-key 0"),
  (63, " no-signature 0"),
  (64, " 030100 1 0"),
  (65, " 0300 0"),
  (66, " 0303040010 1 0"),
  (67, " 0303090010 0"),
  (68, " 030304001f 1 0"),
  (69, " 040400112233 0"),
  (70, " cut 0"),
  (71, " cut 0"),
  (72, " cut 0"),
  (73, " cut 0"),
  (74, " cut 0"),
  (75, " cut 0"),
  (76, " cut 0"),
  (77, " cut 1 0"),
  (78, " something-behind-it 1 0"),
  (79, " another-tag 0"),
  (81, " no-length 1 0"),
  (82, " a-long-length 1 1")]

def wanted : List String := released.mapIdx fun i line => (by_text.lookup (i + 1)).getD line

/-- spec 021 FR25: what the same calls print here is what they print in the release, but for the lines that a text gives otherwise (DEC-15). -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.CertificatesTest
