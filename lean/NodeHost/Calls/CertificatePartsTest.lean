import NodeHost.Printed

/-! `crates/node-source/tests/openssl/certificate_parts.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.CertificatePartsTest

open Node.Cpp

section
variable [Surroundings]

/-- The place of `ACCESS_DESCRIPTION_st::location`. -/
@[simp] abbrev at_ACCESS_DESCRIPTION_st_location : Nat := 8

/-- The place of `ACCESS_DESCRIPTION_st::method`. -/
@[simp] abbrev at_ACCESS_DESCRIPTION_st_method : Nat := 0

/-- The place of `GENERAL_NAME_st::d`. -/
@[simp] abbrev at_GENERAL_NAME_st_d : Nat := 8

/-- The place of `GENERAL_NAME_st::::dNSName`. -/
@[simp] abbrev at_GENERAL_NAME_st_dNSName : Nat := 0

/-- The place of `GENERAL_NAME_st::::dirn`. -/
@[simp] abbrev at_GENERAL_NAME_st_dirn : Nat := 0

/-- The place of `GENERAL_NAME_st::::ip`. -/
@[simp] abbrev at_GENERAL_NAME_st_ip : Nat := 0

/-- The place of `GENERAL_NAME_st::::otherName`. -/
@[simp] abbrev at_GENERAL_NAME_st_otherName : Nat := 0

/-- The place of `GENERAL_NAME_st::::rfc822Name`. -/
@[simp] abbrev at_GENERAL_NAME_st_rfc822Name : Nat := 0

/-- The place of `GENERAL_NAME_st::::rid`. -/
@[simp] abbrev at_GENERAL_NAME_st_rid : Nat := 0

/-- The place of `GENERAL_NAME_st::type`. -/
@[simp] abbrev at_GENERAL_NAME_st_type : Nat := 0

/-- The place of `GENERAL_NAME_st::::uniformResourceIdentifier`. -/
@[simp] abbrev at_GENERAL_NAME_st_uniformResourceIdentifier : Nat := 0

/-- The place of `asn1_type_st::::ia5string`. -/
@[simp] abbrev at_asn1_type_st_ia5string : Nat := 0

/-- The place of `asn1_type_st::type`. -/
@[simp] abbrev at_asn1_type_st_type : Nat := 0

/-- The place of `asn1_type_st::::utf8string`. -/
@[simp] abbrev at_asn1_type_st_utf8string : Nat := 0

/-- The place of `asn1_type_st::value`. -/
@[simp] abbrev at_asn1_type_st_value : Nat := 8

/-- The place of `otherName_st::type_id`. -/
@[simp] abbrev at_otherName_st_type_id : Nat := 0

/-- The place of `otherName_st::value`. -/
@[simp] abbrev at_otherName_st_value : Nat := 8

/-- The place of `rsa_pss_params_st::hashAlgorithm`. -/
@[simp] abbrev at_rsa_pss_params_st_hashAlgorithm : Nat := 0

/-- The place of `rsa_pss_params_st::maskGenAlgorithm`. -/
@[simp] abbrev at_rsa_pss_params_st_maskGenAlgorithm : Nat := 8

/-- The place of `rsa_pss_params_st::saltLength`. -/
@[simp] abbrev at_rsa_pss_params_st_saltLength : Nat := 16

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

/-- How many bytes a `ACCESS_DESCRIPTION_st` has. -/
@[simp] abbrev size_of_ACCESS_DESCRIPTION_st : Nat := 16

/-- How many bytes a `GENERAL_NAME_st` has. -/
@[simp] abbrev size_of_GENERAL_NAME_st : Nat := 16

/-- How many bytes a `GENERAL_NAME_st::` has. -/
@[simp] abbrev size_of_GENERAL_NAME_st_2 : Nat := 8

/-- How many bytes a `asn1_type_st` has. -/
@[simp] abbrev size_of_asn1_type_st : Nat := 16

/-- How many bytes a `asn1_type_st::` has. -/
@[simp] abbrev size_of_asn1_type_st_2 : Nat := 8

/-- How many bytes a `otherName_st` has. -/
@[simp] abbrev size_of_otherName_st : Nat := 16

/-- How many bytes a `rsa_pss_params_st` has. -/
@[simp] abbrev size_of_rsa_pss_params_st : Nat := 40

/-- How many bytes a `std::initializer_list<const char *>` has. -/
@[simp] abbrev size_of_std_initializer_list : Nat := 16

/-- How many bytes a `std::initializer_list<const evp_md_st *>` has. -/
@[simp] abbrev size_of_std_initializer_list_2 : Nat := 16

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- How many bytes a `std::initializer_list<long>` has. -/
@[simp] abbrev size_of_std_initializer_list_long : Nat := 16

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
  /-- `ACCESS_DESCRIPTION_free` -/
  ACCESS_DESCRIPTION_free : Ptr → M Unit
  /-- `ASN1_INTEGER_new` -/
  ASN1_INTEGER_new : M Ptr
  /-- `ASN1_INTEGER_set_int64` -/
  ASN1_INTEGER_set_int64 : Ptr → Int64 → M Int32
  /-- `ASN1_INTEGER_to_BN` -/
  ASN1_INTEGER_to_BN : Ptr → Ptr → M Ptr
  /-- `ASN1_OBJECT_free` -/
  ASN1_OBJECT_free : Ptr → M Unit
  /-- `ASN1_STRING_free` -/
  ASN1_STRING_free : Ptr → M Unit
  /-- `ASN1_STRING_get0_data` -/
  ASN1_STRING_get0_data : Ptr → M Ptr
  /-- `ASN1_STRING_length` -/
  ASN1_STRING_length : Ptr → M Int32
  /-- `ASN1_STRING_type` -/
  ASN1_STRING_type : Ptr → M Int32
  /-- `ASN1_TYPE_free` -/
  ASN1_TYPE_free : Ptr → M Unit
  /-- `ASN1_TYPE_get` -/
  ASN1_TYPE_get : Ptr → M Int32
  /-- `ASN1_TYPE_new` -/
  ASN1_TYPE_new : M Ptr
  /-- `ASN1_TYPE_set1` -/
  ASN1_TYPE_set1 : Ptr → Int32 → Ptr → M Int32
  /-- `ASN1_get_object` -/
  ASN1_get_object : Ptr → Ptr → Ptr → Ptr → Int64 → M Int32
  /-- `ASN1_item_pack` -/
  ASN1_item_pack : Ptr → Ptr → Ptr → M Ptr
  /-- `BIO_ctrl` -/
  BIO_ctrl : Ptr → Int32 → Int64 → Ptr → M Int64
  /-- `BIO_free_all` -/
  BIO_free_all : Ptr → M Unit
  /-- `BIO_new` -/
  BIO_new : Ptr → M Ptr
  /-- `BIO_s_mem` -/
  BIO_s_mem : M Ptr
  /-- `BIO_write` -/
  BIO_write : Ptr → Ptr → Int32 → M Int32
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
  /-- `EVP_sha1` -/
  EVP_sha1 : M Ptr
  /-- `EVP_sha256` -/
  EVP_sha256 : M Ptr
  /-- `EVP_sha512` -/
  EVP_sha512 : M Ptr
  /-- `GENERAL_NAME_free` -/
  GENERAL_NAME_free : Ptr → M Unit
  /-- `OBJ_length` -/
  OBJ_length : Ptr → M UInt64
  /-- `OBJ_nid2obj` -/
  OBJ_nid2obj : Int32 → M Ptr
  /-- `OBJ_obj2txt` -/
  OBJ_obj2txt : Ptr → Int32 → Ptr → Int32 → M Int32
  /-- `OPENSSL_sk_num` -/
  OPENSSL_sk_num : Ptr → M Int32
  /-- `OPENSSL_sk_pop_free` -/
  OPENSSL_sk_pop_free : Ptr → Ptr → M Unit
  /-- `OPENSSL_sk_value` -/
  OPENSSL_sk_value : Ptr → Int32 → M Ptr
  /-- `PEM_read_bio_X509` -/
  PEM_read_bio_X509 : Ptr → Ptr → Ptr → Ptr → M Ptr
  /-- `PEM_write_bio_X509` -/
  PEM_write_bio_X509 : Ptr → Ptr → M Int32
  /-- `RSA_PSS_PARAMS_free` -/
  RSA_PSS_PARAMS_free : Ptr → M Unit
  /-- `RSA_PSS_PARAMS_it` -/
  RSA_PSS_PARAMS_it : M Ptr
  /-- `RSA_PSS_PARAMS_new` -/
  RSA_PSS_PARAMS_new : M Ptr
  /-- `X509V3_EXT_d2i` -/
  X509V3_EXT_d2i : Ptr → M Ptr
  /-- `X509_ALGOR_free` -/
  X509_ALGOR_free : Ptr → M Unit
  /-- `X509_ALGOR_get0` -/
  X509_ALGOR_get0 : Ptr → Ptr → Ptr → Ptr → M Unit
  /-- `X509_ALGOR_it` -/
  X509_ALGOR_it : M Ptr
  /-- `X509_ALGOR_new` -/
  X509_ALGOR_new : M Ptr
  /-- `X509_ALGOR_set0` -/
  X509_ALGOR_set0 : Ptr → Ptr → Int32 → Ptr → M Int32
  /-- `X509_ALGOR_set_md` -/
  X509_ALGOR_set_md : Ptr → Ptr → M Unit
  /-- `X509_NAME_entry_count` -/
  X509_NAME_entry_count : Ptr → M Int32
  /-- `X509_check_ca` -/
  X509_check_ca : Ptr → M Int32
  /-- `X509_check_issued` -/
  X509_check_issued : Ptr → Ptr → M Int32
  /-- `X509_cmp` -/
  X509_cmp : Ptr → Ptr → M Int32
  /-- `X509_free` -/
  X509_free : Ptr → M Unit
  /-- `X509_get0_signature` -/
  X509_get0_signature : Ptr → Ptr → Ptr → M Unit
  /-- `X509_get_default_cert_dir` -/
  X509_get_default_cert_dir : M Ptr
  /-- `X509_get_default_cert_dir_env` -/
  X509_get_default_cert_dir_env : M Ptr
  /-- `X509_get_default_cert_file` -/
  X509_get_default_cert_file : M Ptr
  /-- `X509_get_default_cert_file_env` -/
  X509_get_default_cert_file_env : M Ptr
  /-- `X509_get_ext` -/
  X509_get_ext : Ptr → Int32 → M Ptr
  /-- `X509_get_ext_d2i` -/
  X509_get_ext_d2i : Ptr → Int32 → Ptr → Ptr → M Ptr
  /-- `X509_verify_cert_error_string` -/
  X509_verify_cert_error_string : Int64 → M Ptr
  /-- `d2i_ASN1_SEQUENCE_ANY` -/
  d2i_ASN1_SEQUENCE_ANY : Ptr → Ptr → Int64 → M Ptr
  /-- `d2i_X509` -/
  d2i_X509 : Ptr → Ptr → Int64 → M Ptr
  /-- `d2i_X509_bio` -/
  d2i_X509_bio : Ptr → Ptr → M Ptr
  /-- `i2d_ASN1_TYPE` -/
  i2d_ASN1_TYPE : Ptr → Ptr → M Int32
  /-- `i2d_X509_bio` -/
  i2d_X509_bio : Ptr → Ptr → M Int32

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
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 129 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 141 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 212 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 232 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 151 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 233 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 131 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 171 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 168 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 110 0))],
  Node.Cpp.made 8 [(0, Node.Cpp.bytesOf (Ptr.to 123 0))],
  Node.Cpp.text 1 "one-way",
  Node.Cpp.text 1 "3011300f06082b060105050730018603783a79",
  Node.Cpp.text 1 "two-ways",
  Node.Cpp.text 1 "301d300c06082b060105050730018600300d06082b06010505073002860178",
  Node.Cpp.text 1 "none",
  Node.Cpp.text 1 "3000",
  Node.Cpp.text 1 "no-sequence",
  Node.Cpp.text 1 "0500",
  Node.Cpp.text 1 "1f0100",
  Node.Cpp.text 1 "1f81010178",
  Node.Cpp.text 1 "1f8181818181810178",
  Node.Cpp.text 1 "04800000",
  Node.Cpp.text 1 "0489000000000000000001aa",
  Node.Cpp.text 1 "3080020101",
  Node.Cpp.text 1 "30800201010000ff",
  Node.Cpp.text 1 "0000",
  Node.Cpp.text 1 "300706032a03048000",
  Node.Cpp.zeros 1300,
  Node.Cpp.zeros 1400,
  Node.Cpp.zeros 1400,
  Node.Cpp.text 1 "0682024e2a",
  Node.Cpp.text 1 "81",
  Node.Cpp.text 1 "01",
  Node.Cpp.text 1 "30",
  Node.Cpp.text 1 "23080302001203020034",
  Node.Cpp.text 1 "0100",
  Node.Cpp.text 1 "01020101",
  Node.Cpp.text 1 "020a",
  Node.Cpp.text 1 "02020001",
  Node.Cpp.text 1 "0202ff80",
  Node.Cpp.text 1 "0200",
  Node.Cpp.text 1 "0a00",
  Node.Cpp.text 1 "050100",
  Node.Cpp.text 1 "0300",
  Node.Cpp.text 1 "03020861",
  Node.Cpp.text 1 "030104",
  Node.Cpp.text 1 "0600",
  Node.Cpp.text 1 "060180",
  Node.Cpp.text 1 "06022a80",
  Node.Cpp.text 1 "06032a8001",
  Node.Cpp.text 1 "1e0161",
  Node.Cpp.text 1 "1c03000061",
  Node.Cpp.text 1 "2403040178",
  Node.Cpp.text 1 "2c030c0178",
  Node.Cpp.text 1 "2c03040178",
  Node.Cpp.text 1 "23080302000103020002",
  Node.Cpp.text 1 "2303040178",
  Node.Cpp.text 1 "23080302070103020002",
  Node.Cpp.text 1 "28800000",
  Node.Cpp.text 1 "1f8f8f8f8f7f00",
  Node.Cpp.text 1 "2480248004017800000000",
  Node.Cpp.text 1 "06032a0304%s",
  Node.Cpp.text 1 "0603550403%s",
  Node.Cpp.text 1 "31",
  Node.Cpp.text 1 "310d300b06035504030c04e182a061",
  Node.Cpp.text 1 "310d300b06035504030c04e182a041",
  Node.Cpp.text 1 "310d300b06035504030c04efbfbd61",
  Node.Cpp.text 1 "310d300b06035504030c04efbfbd41",
  Node.Cpp.text 1 "310d300b06035504030c0461c2ad62",
  Node.Cpp.text 1 "310b300906035504030c026162",
  Node.Cpp.text 1 "3114300806035504030c01613008060355040b0c0162",
  Node.Cpp.text 1 "31143008060355040b0c0142300806035504030c0141",
  Node.Cpp.text 1 "3109300706035504030c00",
  Node.Cpp.text 1 "310a300806035504030c0120",
  Node.Cpp.text 1 "300a06082a8648ce3d040302",
  Node.Cpp.text 1 "020102",
  Node.Cpp.text 1 " %.27s %.64s %.25s",
  Node.Cpp.text 1 "300d310b3009060355040613025345",
  Node.Cpp.text 1 "3006020105020106",
  Node.Cpp.text 1 "31020500",
  Node.Cpp.text 1 "3003020105ff",
  Node.Cpp.text 1 "0c02c389 0c02c3a9",
  Node.Cpp.text 1 "0c02c3a9 1e0200e9",
  Node.Cpp.text 1 "0c03efac81 0c026669",
  Node.Cpp.text 1 "0c0365cc81 0c02c3a9",
  Node.Cpp.text 1 "0c0161 0c0162",
  Node.Cpp.text 1 " ",
  Node.Cpp.text 1 "%.*s",
  Node.Cpp.text 1 "%s",
  Node.Cpp.text 1 "crates/node-source/tests/openssl/certificate_parts.cc",
  Node.Cpp.text 1 "020105",
  Node.Cpp.text 1 "3003020105",
  Node.Cpp.text 1 "3080",
  Node.Cpp.text 1 "0280",
  Node.Cpp.text 1 "a10100",
  Node.Cpp.text 1 "81810178",
  Node.Cpp.text 1 "1f810100",
  Node.Cpp.text 1 "5f1f0100",
  Node.Cpp.text 1 "df7f0100",
  Node.Cpp.text 1 "3003",
  Node.Cpp.text 1 "04820001aa",
  Node.Cpp.text 1 "04850000000001aa",
  Node.Cpp.text 1 "0484ffffffff",
  Node.Cpp.text 1 "04ff",
  Node.Cpp.text 1 "1f",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 "0101ff",
  Node.Cpp.text 1 "010100",
  Node.Cpp.text 1 "0201ff",
  Node.Cpp.text 1 "02020080",
  Node.Cpp.text 1 "06032a0305",
  Node.Cpp.text 1 "0c0178",
  Node.Cpp.text 1 "040178",
  Node.Cpp.text 1 "0303040010",
  Node.Cpp.text 1 "3103020105",
  Node.Cpp.text 1 "a003020105",
  Node.Cpp.text 1 "800178",
  Node.Cpp.text 1 "0a0105",
  Node.Cpp.text 1 "1e0400610062",
  Node.Cpp.text 1 "310f300d0603550403130661206e616d65",
  Node.Cpp.text 1 "its-issuer",
  Node.Cpp.text 1 "310b3009060355040613025345",
  Node.Cpp.text 1 "another-name",
  Node.Cpp.text 1 "3111300f06035504030c084120204e616d6520",
  Node.Cpp.text 1 "the-same-name-otherwise",
  Node.Cpp.text 1 "0603551d0e",
  Node.Cpp.text 1 "04020102",
  Node.Cpp.text 1 "0603551d23",
  Node.Cpp.text 1 "300480020102",
  Node.Cpp.text 1 "300480020103",
  Node.Cpp.text 1 "the-same-key",
  Node.Cpp.text 1 "another-key",
  Node.Cpp.text 1 "a-key-that-the-issuer-has-not",
  Node.Cpp.text 1 "3003820101",
  Node.Cpp.text 1 "3003820102",
  Node.Cpp.text 1 "the-same-number",
  Node.Cpp.text 1 "another-number",
  Node.Cpp.text 1 "0603551d0f",
  Node.Cpp.text 1 "03020204",
  Node.Cpp.text 1 "03020780",
  Node.Cpp.text 1 "may-sign",
  Node.Cpp.text 1 "may-not-sign",
  Node.Cpp.text 1 "300d06092a864886f70d01010b0500",
  Node.Cpp.text 1 "another-algorithm",
  Node.Cpp.text 1 "300506032a0304",
  Node.Cpp.text 1 "an-algorithm-that-nobody-knows",
  Node.Cpp.text 1 "nothing",
  Node.Cpp.text 1 "0603551d13",
  Node.Cpp.text 1 "30030101ff",
  Node.Cpp.text 1 "ca",
  Node.Cpp.text 1 "ca-that-signs-no-certificates",
  Node.Cpp.text 1 "ca-that-signs-certificates",
  Node.Cpp.text 1 "no-ca",
  Node.Cpp.text 1 "usage-alone",
  Node.Cpp.text 1 "06096086480186f8420101",
  Node.Cpp.text 1 "netscape",
  Node.Cpp.text 1 "03020640",
  Node.Cpp.text 1 "netscape-client",
  Node.Cpp.text 1 "04",
  Node.Cpp.text 1 "broken",
  Node.Cpp.text 1 "030100",
  Node.Cpp.text 1 "usage-of-nothing",
  Node.Cpp.text 1 "version-1-of-another-issuer",
  Node.Cpp.text 1 "version-1-of-itself",
  Node.Cpp.text 1 "06082b06010505070101",
  Node.Cpp.text 1 "no-extensions",
  Node.Cpp.text 1 "another-one",
  Node.Cpp.text 1 "0603551d25",
  Node.Cpp.text 1 "300a06082b06010505070301",
  Node.Cpp.text 1 "one",
  Node.Cpp.text 1 "300a06082b06010505070302",
  Node.Cpp.text 1 "twice",
  Node.Cpp.text 1 "301306082b0601050507030106032a030406022a03",
  Node.Cpp.text 1 "critical",
  Node.Cpp.text 1 "other-name",
  Node.Cpp.text 1 "300ca00a06032a0304a0030c0178",
  Node.Cpp.text 1 "other-name-ia5",
  Node.Cpp.text 1 "300ca00a06032a0304a003160178",
  Node.Cpp.text 1 "other-name-octets",
  Node.Cpp.text 1 "300ca00a06032a0304a003040178",
  Node.Cpp.text 1 "mail",
  Node.Cpp.text 1 "300381016d",
  Node.Cpp.text 1 "host",
  Node.Cpp.text 1 "3003820168",
  Node.Cpp.text 1 "x400",
  Node.Cpp.text 1 "3004a3023000",
  Node.Cpp.text 1 "x400-without-anything",
  Node.Cpp.text 1 "3002a300",
  Node.Cpp.text 1 "directory",
  Node.Cpp.text 1 "3011a40f300d310b3009060355040613025345",
  Node.Cpp.text 1 "edi-party",
  Node.Cpp.text 1 "3007a505a1030c0178",
  Node.Cpp.text 1 "uri",
  Node.Cpp.text 1 "3003860175",
  Node.Cpp.text 1 "address",
  Node.Cpp.text 1 "300687047f000001"]

/-- The places from 200 on. -/
def cells_1 : List Object := [
  Node.Cpp.text 1 "registered",
  Node.Cpp.text 1 "300588032a0304",
  Node.Cpp.text 1 "several",
  Node.Cpp.text 1 "300982016882016987017f",
  Node.Cpp.text 1 "no-form",
  Node.Cpp.text 1 "3003890178",
  Node.Cpp.text 1 "no-ia5",
  Node.Cpp.text 1 "30038201e9",
  Node.Cpp.text 1 "cut",
  Node.Cpp.text 1 "30048201",
  Node.Cpp.text 1 "more-behind",
  Node.Cpp.text 1 "300382016800",
  Node.Cpp.text 1 "0603551d11",
  Node.Cpp.text 1 "\n",
  Node.Cpp.text 1 "%s%s%s",
  Node.Cpp.text 1 "%02x",
  Node.Cpp.text 1 "%s%02x%s",
  Node.Cpp.text 1 "%s81%02x%s",
  Node.Cpp.text 1 "%s82%04x%s",
  Node.Cpp.text 1 "a003020102",
  Node.Cpp.text 1 "020101",
  Node.Cpp.text 1 "310b3009060355040613025345310e300c060355040a0c054f7267c3a9310f300d0603550403130661206e616d65",
  Node.Cpp.text 1 "170d3236303130323033303430355a170d3336303130323033303430355a",
  Node.Cpp.text 1 "3059301306072a8648ce3d020106082a8648ce3d030107034200046b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5",
  Node.Cpp.text 1 "300f0603551d130101ff040530030101ff",
  Node.Cpp.text 1 "03050000112233",
  Node.Cpp.text 1 ":error:",
  Node.Cpp.text 1 " (%.8s",
  Node.Cpp.text 1 "%s%.*s)",
  Node.Cpp.text 1 " %s",
  Node.Cpp.text 1 "null",
  Node.Cpp.text 1 " %ld",
  Node.Cpp.text 1 "0603551d12",
  Node.Cpp.text 1 "0603551d1e"]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0, cells_1]).toArray

/-- `kInformation`, openssl/certificates.h:127 -/
def k.kInformation : M Ptr := do
  return (Ptr.to 168 0)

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
    let t4 : Int32 ← Library.snprintf to' size' (Ptr.to 216 0) t3
  if ((decide (n ≥ (128 : Int32))) && (decide (n < (256 : Int32)))) then -- :95
    let t5 : Ptr ← alloc 24
    store t5 tag'
    store (t5 +ₚ 8) n
    store (t5 +ₚ 16) inside'
    let t6 : Int32 ← Library.snprintf to' size' (Ptr.to 217 0) t5
  if (decide (n ≥ (256 : Int32))) then -- :96
    let t7 : Ptr ← alloc 24
    store t7 tag'
    store (t7 +ₚ 8) n
    store (t7 +ₚ 16) inside'
    let t8 : Int32 ← Library.snprintf to' size' (Ptr.to 218 0) t7

/-- `(anonymous namespace)::Extend`, openssl/certificates.h:109 -/
def unnamed.Extend (id : Ptr) (critical : Ptr) (value : Ptr) : M Unit := do
  let mut id' : Ptr := id
  let mut critical' : Ptr := critical
  let mut value' : Ptr := value
  let wrapped : Ptr ← alloc 3000 -- :110
  let both : Ptr ← alloc 3000 -- :111
  unnamed.Wrap wrapped (3000 : UInt64) (Ptr.to 162 0) value' -- :112
  let t1 : Ptr ← alloc 24 -- :113
  store t1 id'
  store (t1 +ₚ 8) critical'
  store (t1 +ₚ 16) wrapped
  let t2 : Int32 ← Library.snprintf both (3000 : UInt64) (Ptr.to 214 0) t1
  let t3 : UInt64 ← Library.strlen (Ptr.to 2 0) -- :114
  let mut at_ : UInt64 := t3
  let t4 : Ptr ← forward (Ptr.to 2 0) (toInt at_) 1 -- :115
  unnamed.Wrap t4 ((6000 : UInt64) - at_) (Ptr.to 37 0) both

/-- `(anonymous namespace)::Fields::Fields`, openssl/certificates.h:43 -/
def unnamed.Fields.Fields_43_2 (this : Ptr) : M Unit := do
  store (this +ₚ at_unnamed_Fields_version) (Ptr.to 219 0)
  store (this +ₚ at_unnamed_Fields_serial) (Ptr.to 220 0)
  store (this +ₚ at_unnamed_Fields_inner) (Ptr.to 146 0)
  store (this +ₚ at_unnamed_Fields_issuer) (Ptr.to 221 0)
  store (this +ₚ at_unnamed_Fields_validity) (Ptr.to 222 0)
  store (this +ₚ at_unnamed_Fields_subject) (Ptr.to 125 0)
  store (this +ₚ at_unnamed_Fields_key) (Ptr.to 223 0)
  store (this +ₚ at_unnamed_Fields_identifiers) (Ptr.to 109 0)
  store (this +ₚ at_unnamed_Fields_extensions) (Ptr.to 224 0)
  store (this +ₚ at_unnamed_Fields_inside) (Ptr.to 109 0)
  store (this +ₚ at_unnamed_Fields_outer) (Ptr.to 146 0)
  store (this +ₚ at_unnamed_Fields_signature) (Ptr.to 225 0)
  store (this +ₚ at_unnamed_Fields_more) (Ptr.to 109 0)

/-- `kSubjectNames`, openssl/certificates.h:121 -/
def k.kSubjectNames : M Ptr := do
  return (Ptr.to 212 0)

/-- `kConstraints`, openssl/certificates.h:123 -/
def k.kConstraints : M Ptr := do
  return (Ptr.to 151 0)

/-- `kCritical`, openssl/certificates.h:128 -/
def k.kCritical : M Ptr := do
  return (Ptr.to 110 0)

/-- `kKeyUsage`, openssl/certificates.h:120 -/
def k.kKeyUsage : M Ptr := do
  return (Ptr.to 141 0)

/-- `kIssuerKey`, openssl/certificates.h:125 -/
def k.kIssuerKey : M Ptr := do
  return (Ptr.to 131 0)

/-- `kSubjectKey`, openssl/certificates.h:119 -/
def k.kSubjectKey : M Ptr := do
  return (Ptr.to 129 0)

/-- `kExtendedUsage`, openssl/certificates.h:126 -/
def k.kExtendedUsage : M Ptr := do
  return (Ptr.to 171 0)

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
    let t10 : Int32 ← Library.snprintf t6 (cast UInt64 (3 : Int32)) (Ptr.to 215 0) t9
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

/-- `ossl_check_ACCESS_DESCRIPTION_freefunc_type`, openssl/x509v3.h:215 -/
def ossl_check_ACCESS_DESCRIPTION_freefunc_type (fr : Ptr) : M Ptr := do
  let mut fr' : Ptr := fr
  return fr' -- :215

/-- `ossl_check_ACCESS_DESCRIPTION_sk_type`, openssl/x509v3.h:215 -/
def ossl_check_ACCESS_DESCRIPTION_sk_type (sk : Ptr) : M Ptr := do
  let mut sk' : Ptr := sk
  return sk' -- :215

/-- `ossl_check_const_ACCESS_DESCRIPTION_sk_type`, openssl/x509v3.h:215 -/
def ossl_check_const_ACCESS_DESCRIPTION_sk_type (sk : Ptr) : M Ptr := do
  let mut sk' : Ptr := sk
  return sk' -- :215

/-- `ossl_check_GENERAL_NAME_freefunc_type`, openssl/x509v3.h:241 -/
def ossl_check_GENERAL_NAME_freefunc_type (fr : Ptr) : M Ptr := do
  let mut fr' : Ptr := fr
  return fr' -- :241

/-- `ossl_check_GENERAL_NAME_sk_type`, openssl/x509v3.h:241 -/
def ossl_check_GENERAL_NAME_sk_type (sk : Ptr) : M Ptr := do
  let mut sk' : Ptr := sk
  return sk' -- :241

/-- `ossl_check_const_GENERAL_NAME_sk_type`, openssl/x509v3.h:241 -/
def ossl_check_const_GENERAL_NAME_sk_type (sk : Ptr) : M Ptr := do
  let mut sk' : Ptr := sk
  return sk' -- :241

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 231 0) t1

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 230 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 229 0) t2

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
    let t6 : Int32 ← outside.c.printf (Ptr.to 215 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 90 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 5) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 213 0) t1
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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 226 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 227 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 109 0) else (Ptr.to 90 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 228 0) t15
  return (1 : Int32) -- :27

/-- `std::initializer_list::begin`, initializer_list:83 -/
def std.initializer_list.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Ptr") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_long.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Int64") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `ossl_check_ASN1_TYPE_freefunc_type`, openssl/asn1.h:556 -/
def ossl_check_ASN1_TYPE_freefunc_type (fr : Ptr) : M Ptr := do
  let mut fr' : Ptr := fr
  return fr' -- :556

/-- `ossl_check_ASN1_TYPE_sk_type`, openssl/asn1.h:556 -/
def ossl_check_ASN1_TYPE_sk_type (sk : Ptr) : M Ptr := do
  let mut sk' : Ptr := sk
  return sk' -- :556

/-- `ossl_check_const_ASN1_TYPE_sk_type`, openssl/asn1.h:556 -/
def ossl_check_const_ASN1_TYPE_sk_type (sk : Ptr) : M Ptr := do
  let mut sk' : Ptr := sk
  return sk' -- :556

/-- `ossl_check_ASN1_OBJECT_freefunc_type`, openssl/asn1.h:621 -/
def ossl_check_ASN1_OBJECT_freefunc_type (fr : Ptr) : M Ptr := do
  let mut fr' : Ptr := fr
  return fr' -- :621

/-- `ossl_check_ASN1_OBJECT_sk_type`, openssl/asn1.h:621 -/
def ossl_check_ASN1_OBJECT_sk_type (sk : Ptr) : M Ptr := do
  let mut sk' : Ptr := sk
  return sk' -- :621

/-- `ossl_check_const_ASN1_OBJECT_sk_type`, openssl/asn1.h:621 -/
def ossl_check_const_ASN1_OBJECT_sk_type (sk : Ptr) : M Ptr := do
  let mut sk' : Ptr := sk
  return sk' -- :621

/-- `(anonymous namespace)::Object`, openssl/certificate_parts.cc:16 -/
def unnamed.Object (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let text : Ptr ← alloc 80 -- :17
  let t1 : Int32 ← outside.openssl.OBJ_obj2txt text (cast Int32 (80 : UInt64)) own' (1 : Int32) -- :18
  unnamed.N outside (cast Int64 t1)
  unnamed.S outside text -- :19

/-- `(anonymous namespace)::Text`, openssl/certificate_parts.cc:21 -/
def unnamed.Text (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Int32 ← outside.openssl.ASN1_STRING_type own' -- :22
  unnamed.N outside (cast Int64 t1)
  let t2 : Int32 ← outside.openssl.ASN1_STRING_length own' -- :23
  let mut n : Int32 := t2
  unnamed.N outside (cast Int64 n) -- :24
  if (decide (n > (0 : Int32))) then -- :25
    let t3 : Ptr ← outside.openssl.ASN1_STRING_get0_data own'
    unnamed.Bytes outside t3 (cast UInt64 n)

/-- `(anonymous namespace)::General`, openssl/certificate_parts.cc:42 :51 -/
def unnamed.General.part_51 (outside : Outside) (own' : Ptr) : M Unit := do
  let t16 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_otherName) -- :51
  let t17 : Ptr ← load Ptr (t16 +ₚ at_otherName_st_type_id)
  unnamed.Object outside t17
  let t18 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_otherName) -- :52
  let t19 : Ptr ← load Ptr (t18 +ₚ at_otherName_st_value)
  let t20 : Int32 ← load Int32 (t19 +ₚ at_asn1_type_st_type)
  unnamed.N outside (cast Int64 t20)
  let t21 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_otherName) -- :53
  let t22 : Ptr ← load Ptr (t21 +ₚ at_otherName_st_value)
  let t23 : Int32 ← load Int32 (t22 +ₚ at_asn1_type_st_type)
  if (t23 == (12 : Int32)) then
    let t24 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_otherName)
    let t25 : Ptr ← load Ptr (t24 +ₚ at_otherName_st_value)
    let t26 : Ptr ← load Ptr ((t25 +ₚ at_asn1_type_st_value) +ₚ at_asn1_type_st_utf8string)
    unnamed.Text outside t26
  let t27 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_otherName) -- :54
  let t28 : Ptr ← load Ptr (t27 +ₚ at_otherName_st_value)
  let t29 : Int32 ← load Int32 (t28 +ₚ at_asn1_type_st_type)
  if (t29 == (22 : Int32)) then
    let t30 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_otherName)
    let t31 : Ptr ← load Ptr (t30 +ₚ at_otherName_st_value)
    let t32 : Ptr ← load Ptr ((t31 +ₚ at_asn1_type_st_value) +ₚ at_asn1_type_st_ia5string)
    unnamed.Text outside t32
  return ()

/-- `(anonymous namespace)::General`, openssl/certificate_parts.cc:42 -/
def unnamed.General (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Int32 ← load Int32 (own' +ₚ at_GENERAL_NAME_st_type) -- :43
  unnamed.N outside (cast Int64 t1)
  let t2 : Int32 ← load Int32 (own' +ₚ at_GENERAL_NAME_st_type) -- :44
  if (t2 == (1 : Int32)) then
    let t3 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_rfc822Name)
    unnamed.Text outside t3
  let t4 : Int32 ← load Int32 (own' +ₚ at_GENERAL_NAME_st_type) -- :45
  if (t4 == (2 : Int32)) then
    let t5 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_dNSName)
    unnamed.Text outside t5
  let t6 : Int32 ← load Int32 (own' +ₚ at_GENERAL_NAME_st_type) -- :46
  if (t6 == (6 : Int32)) then
    let t7 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_uniformResourceIdentifier)
    unnamed.Text outside t7
  let t8 : Int32 ← load Int32 (own' +ₚ at_GENERAL_NAME_st_type) -- :47
  if (t8 == (7 : Int32)) then
    let t9 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_ip)
    unnamed.Text outside t9
  let t10 : Int32 ← load Int32 (own' +ₚ at_GENERAL_NAME_st_type) -- :48
  if (t10 == (8 : Int32)) then
    let t11 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_rid)
    unnamed.Object outside t11
  let t12 : Int32 ← load Int32 (own' +ₚ at_GENERAL_NAME_st_type) -- :49
  if (t12 == (4 : Int32)) then
    let t13 : Ptr ← load Ptr ((own' +ₚ at_GENERAL_NAME_st_d) +ₚ at_GENERAL_NAME_st_dirn)
    let t14 : Int32 ← outside.openssl.X509_NAME_entry_count t13
    unnamed.N outside (cast Int64 t14)
  let t15 : Int32 ← load Int32 (own' +ₚ at_GENERAL_NAME_st_type) -- :50
  if (t15 == (0 : Int32)) then
    unnamed.General.part_51 outside own' -- :51

/-- `(anonymous namespace)::Access`, openssl/certificate_parts.cc:142 :154 -/
def unnamed.Access.loop_154 (outside : Outside) (all : Ptr) (count : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :154
    if !(decide (i < count)) then
      break
    let t10 : Ptr ← ossl_check_const_ACCESS_DESCRIPTION_sk_type all -- :155
    let t11 : Ptr ← outside.openssl.OPENSSL_sk_value t10 i
    let mut one : Ptr := t11
    let t12 : Ptr ← load Ptr (one +ₚ at_ACCESS_DESCRIPTION_st_method) -- :156
    unnamed.Object outside t12
    let t13 : Ptr ← load Ptr (one +ₚ at_ACCESS_DESCRIPTION_st_location) -- :157
    unnamed.General outside t13
    let t14 : Int32 := i
    let t15 : Int32 ← add t14 (1 : Int32)
    let t16 : Int32 := t15
    i := t16
  return i

/-- `(anonymous namespace)::IsDisputed`, openssl/certificate_parts.cc:29 :30 -/
def unnamed.IsDisputed.loop_30 (what' : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M (Option Bool × Ptr) := do
  let mut begin1 : Ptr := begin1₀
  let mut back : Option Bool := none
  for _ in Rounds.mk do -- :30
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut one : Ptr := t5
    let t6 : Int32 ← Library.strcmp one what' -- :31
    if (t6 == (0 : Int32)) then
      back := some true
      break
    let t7 : Ptr := begin1
    let t8 : Ptr ← forward t7 1 8
    let t9 : Ptr := t8
    begin1 := t9
  return (back, begin1)

/-- `(anonymous namespace)::IsDisputed`, openssl/certificate_parts.cc:29 -/
def unnamed.IsDisputed (what : Ptr) : M Bool := do
  let mut what' : Ptr := what
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :30
  let t2 : Ptr ← alloc 32
  store t2 (Ptr.to 190 0)
  store (t2 +ₚ 8) (Ptr.to 18 0)
  store (t2 +ₚ 16) (Ptr.to 206 0)
  store (t2 +ₚ 24) (Ptr.to 210 0)
  store t1 t2
  store (t1 +ₚ 8) (4 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_30 : (Option Bool × Ptr) ← unnamed.IsDisputed.loop_30 what' begin1 end1 -- :30
  begin1 := loop_30.2
  if let some answer := loop_30.1 then
    return answer
  return false -- :33

/-- `(anonymous namespace)::Access`, openssl/certificate_parts.cc:142 :152 -/
def unnamed.Access.part_152 (outside : Outside) (what' : Ptr) (all : Ptr) : M Unit := do
  let t7 : Ptr ← ossl_check_const_ACCESS_DESCRIPTION_sk_type all -- :152
  let t8 : Int32 ← outside.openssl.OPENSSL_sk_num t7
  let mut count : Int32 := t8
  let t9 : Bool ← unnamed.IsDisputed what' -- :153
  if (!t9) then
    unnamed.N outside (cast Int64 count)
  let mut i : Int32 := (0 : Int32) -- :154
  let loop_154 : Int32 ← unnamed.Access.loop_154 outside all count i -- :154
  i := loop_154
  let t17 : Ptr ← ossl_check_ACCESS_DESCRIPTION_sk_type all -- :159
  let t18 : Ptr ← ossl_check_ACCESS_DESCRIPTION_freefunc_type (Ptr.code 2)
  outside.openssl.OPENSSL_sk_pop_free t17 t18
  return ()

/-- `(anonymous namespace)::Line`, openssl/certificate_parts.cc:11 -/
def unnamed.Line (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc 0 -- :12
  let t2 : Int32 ← outside.c.printf (Ptr.to 213 0) t1
  let t3 : Ptr ← outside.c.place_of_stdout -- :13
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← outside.c.fflush t4

/-- `(anonymous namespace)::Rest`, openssl/certificate_parts.cc:35 -/
def unnamed.Rest (outside : Outside) (what : Ptr) : M Unit := do
  let mut what' : Ptr := what
  let t1 : Bool ← unnamed.IsDisputed what' -- :36
  if (!t1) then
    unnamed.End outside
    return ()
  outside.openssl.ERR_clear_error -- :37
  unnamed.Line outside -- :38

/-- `(anonymous namespace)::Packed`, openssl/certificate_parts.cc:347 -/
def unnamed.Packed (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Ptr ← outside.openssl.X509_ALGOR_it -- :348
  let t2 : Ptr ← outside.openssl.ASN1_item_pack own' t1 Ptr.null
  let mut octets : Ptr := t2
  let t3 : Int32 ← outside.openssl.ASN1_STRING_length octets -- :349
  unnamed.N outside (cast Int64 t3)
  let t4 : Ptr ← outside.openssl.ASN1_STRING_get0_data octets -- :350
  let t5 : Int32 ← outside.openssl.ASN1_STRING_length octets
  unnamed.Bytes outside t4 (cast UInt64 t5)
  outside.openssl.ASN1_STRING_free octets -- :351
  unnamed.End outside -- :352

/-- `(anonymous namespace)::Algorithms`, openssl/certificate_parts.cc:354 :360 -/
def unnamed.Algorithms.loop_360 (outside : Outside) (own : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :360
    if !(begin1 != end1) then
      break
    let t14 : Ptr ← load Ptr begin1
    let mut digest : Ptr := t14
    outside.openssl.X509_ALGOR_set_md own digest -- :361
    unnamed.Packed outside own -- :362
    let t15 : Ptr := begin1
    let t16 : Ptr ← forward t15 1 8
    let t17 : Ptr := t16
    begin1 := t17
  return begin1

/-- `(anonymous namespace)::Algorithms`, openssl/certificate_parts.cc:354 -/
def unnamed.Algorithms (outside : Outside) : M Unit := do
  let t1 : Ptr ← outside.openssl.X509_ALGOR_new -- :355
  let mut own : Ptr := t1
  let t2 : Ptr ← outside.openssl.OBJ_nid2obj (912 : Int32) -- :356
  let t3 : Int32 ← negate (1 : Int32)
  let t4 : Int32 ← outside.openssl.X509_ALGOR_set0 own t2 t3 Ptr.null
  unnamed.N outside (cast Int64 t4)
  unnamed.Packed outside own -- :357
  let t5 : Ptr ← outside.openssl.OBJ_nid2obj (911 : Int32) -- :358
  let t6 : Int32 ← outside.openssl.X509_ALGOR_set0 own t5 (5 : Int32) Ptr.null
  unnamed.N outside (cast Int64 t6)
  unnamed.Packed outside own -- :359
  let t7 : Ptr ← alloc size_of_std_initializer_list_2 -- :360
  let t8 : Ptr ← alloc 24
  let t9 : Ptr ← outside.openssl.EVP_sha1
  store t8 t9
  let t10 : Ptr ← outside.openssl.EVP_sha256
  store (t8 +ₚ 8) t10
  let t11 : Ptr ← outside.openssl.EVP_sha512
  store (t8 +ₚ 16) t11
  store t7 t8
  store (t7 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t7
  let t12 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t12
  let t13 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t13
  let loop_360 : Ptr ← unnamed.Algorithms.loop_360 outside own begin1 end1 -- :360
  begin1 := loop_360
  outside.openssl.X509_ALGOR_free own -- :364
  outside.openssl.X509_ALGOR_free Ptr.null -- :365

/-- `(anonymous namespace)::Alternatives`, openssl/certificate_parts.cc:59 :71 -/
def unnamed.Alternatives.loop_71 (outside : Outside) (what' : Ptr) (names : Ptr) (count : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :71
    if !(decide (i < count)) then
      break
    let t10 : Bool ← unnamed.IsDisputed what' -- :72
    if (!t10) then
      let t11 : Ptr ← ossl_check_const_GENERAL_NAME_sk_type names
      let t12 : Ptr ← outside.openssl.OPENSSL_sk_value t11 i
      unnamed.General outside t12
    let t13 : Int32 := i
    let t14 : Int32 ← add t13 (1 : Int32)
    let t15 : Int32 := t14
    i := t15
  return i

/-- `(anonymous namespace)::Alternatives`, openssl/certificate_parts.cc:59 :69 -/
def unnamed.Alternatives.part_69 (outside : Outside) (what' : Ptr) (names : Ptr) : M Unit := do
  let t7 : Ptr ← ossl_check_const_GENERAL_NAME_sk_type names -- :69
  let t8 : Int32 ← outside.openssl.OPENSSL_sk_num t7
  let mut count : Int32 := t8
  let t9 : Bool ← unnamed.IsDisputed what' -- :70
  if (!t9) then
    unnamed.N outside (cast Int64 count)
  let mut i : Int32 := (0 : Int32) -- :71
  let loop_71 : Int32 ← unnamed.Alternatives.loop_71 outside what' names count i -- :71
  i := loop_71
  let t16 : Ptr ← ossl_check_GENERAL_NAME_sk_type names -- :73
  let t17 : Ptr ← ossl_check_GENERAL_NAME_freefunc_type (Ptr.code 4)
  outside.openssl.OPENSSL_sk_pop_free t16 t17
  return ()

/-- `(anonymous namespace)::Any`, openssl/certificate_parts.cc:270 :288 -/
def unnamed.Any.part_288 (outside : Outside) (type : Ptr) (value : Ptr) : M Unit := do
  let t14 : Ptr ← outside.openssl.ASN1_TYPE_new -- :288
  let mut any : Ptr := t14
  let t15 : Int32 ← load Int32 type -- :289
  let t16 : Ptr ← load Ptr value
  let t17 : Int32 ← outside.openssl.ASN1_TYPE_set1 any t15 t16
  unnamed.N outside (cast Int64 t17)
  let t18 : Int32 ← outside.openssl.ASN1_TYPE_get any -- :290
  unnamed.N outside (cast Int64 t18)
  let t19 : Int32 ← outside.openssl.i2d_ASN1_TYPE any Ptr.null -- :291
  let mut n : Int32 := t19
  unnamed.N outside (cast Int64 n) -- :292
  let octets : Ptr ← alloc 200 -- :293
  let p : Ptr ← alloc 8 -- :294
  store p octets
  let t20 : Int32 ← outside.openssl.i2d_ASN1_TYPE any p -- :295
  unnamed.N outside (cast Int64 t20)
  let t21 : Ptr ← load Ptr p -- :296
  let t22 : Int ← Node.Cpp.distance t21 octets 1
  unnamed.N outside (ofInt t22 : Int64)
  unnamed.Bytes outside octets (cast UInt64 n) -- :297
  outside.openssl.ASN1_TYPE_free any -- :298
  return ()

/-- `(anonymous namespace)::Headers`, openssl/certificate_parts.cc:308 :309 -/
def unnamed.Headers.loop_309 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :309
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut digits : Ptr := t5
    let t6 : Int32 := (0 : Int32) -- :310
    store (Ptr.to 1 0) t6
    unnamed.Put digits -- :311
    unnamed.S outside digits -- :312
    let p : Ptr ← alloc 8 -- :313
    store p (Ptr.to 0 0)
    let length : Ptr ← alloc 8 -- :314
    store length (cast Int64 (7 : Int32))
    let tag : Ptr ← alloc 4 -- :315
    store tag (7 : Int32)
    let class_ : Ptr ← alloc 4 -- :316
    store class_ (7 : Int32)
    let t7 : Int32 ← load Int32 (Ptr.to 1 0) -- :317
    let t8 : Int32 ← outside.openssl.ASN1_get_object p length tag class_ (cast Int64 t7)
    let mut found : Int32 := t8
    unnamed.N outside (cast Int64 ((found &&& (128 : Int32)) == (0 : Int32))) -- :318
    unnamed.Line outside -- :319
    unnamed.N outside (cast Int64 found) -- :320
    if ((found &&& (128 : Int32)) == (0 : Int32)) then -- :321
      let t9 : Int64 ← load Int64 length -- :322
      unnamed.N outside t9
      let t10 : Int32 ← load Int32 tag -- :323
      unnamed.N outside (cast Int64 t10)
      let t11 : Int32 ← load Int32 class_ -- :324
      unnamed.N outside (cast Int64 t11)
      let t12 : Ptr ← load Ptr p -- :325
      let t13 : Int ← Node.Cpp.distance t12 (Ptr.to 0 0) 1
      unnamed.N outside (ofInt t13 : Int64)
    unnamed.End outside -- :327
    let t14 : Ptr := begin1
    let t15 : Ptr ← forward t14 1 8
    let t16 : Ptr := t15
    begin1 := t16
  return begin1

/-- `(anonymous namespace)::Headers`, openssl/certificate_parts.cc:308 -/
def unnamed.Headers (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :309
  let t2 : Ptr ← alloc 128
  store t2 (Ptr.to 94 0)
  store (t2 +ₚ 8) (Ptr.to 95 0)
  store (t2 +ₚ 16) (Ptr.to 96 0)
  store (t2 +ₚ 24) (Ptr.to 97 0)
  store (t2 +ₚ 32) (Ptr.to 98 0)
  store (t2 +ₚ 40) (Ptr.to 99 0)
  store (t2 +ₚ 48) (Ptr.to 100 0)
  store (t2 +ₚ 56) (Ptr.to 101 0)
  store (t2 +ₚ 64) (Ptr.to 102 0)
  store (t2 +ₚ 72) (Ptr.to 103 0)
  store (t2 +ₚ 80) (Ptr.to 37 0)
  store (t2 +ₚ 88) (Ptr.to 104 0)
  store (t2 +ₚ 96) (Ptr.to 105 0)
  store (t2 +ₚ 104) (Ptr.to 106 0)
  store (t2 +ₚ 112) (Ptr.to 107 0)
  store (t2 +ₚ 120) (Ptr.to 108 0)
  store t1 t2
  store (t1 +ₚ 8) (16 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_309 : Ptr ← unnamed.Headers.loop_309 outside begin1 end1 -- :309
  begin1 := loop_309

/-- `(anonymous namespace)::Integers`, openssl/certificate_parts.cc:332 :333 -/
def unnamed.Integers.loop_333 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :333
    if !(begin1 != end1) then
      break
    let t9 : Int64 ← load Int64 begin1
    let mut value : Int64 := t9
    let t10 : Ptr ← outside.openssl.ASN1_INTEGER_new -- :334
    let mut own : Ptr := t10
    let t11 : Int32 ← outside.openssl.ASN1_INTEGER_set_int64 own value -- :335
    unnamed.N outside (cast Int64 t11)
    let t12 : Ptr ← outside.openssl.ASN1_INTEGER_to_BN own Ptr.null -- :336
    let mut number : Ptr := t12
    let t13 : Ptr ← outside.openssl.BN_bn2hex number -- :337
    let mut digits : Ptr := t13
    unnamed.S outside digits -- :338
    outside.openssl.CRYPTO_free digits (Ptr.to 93 0) (339 : Int32) -- :339
    outside.openssl.BN_free number -- :340
    outside.openssl.ASN1_STRING_free own -- :341
    unnamed.End outside -- :342
    let t14 : Ptr := begin1
    let t15 : Ptr ← forward t14 1 8
    let t16 : Ptr := t15
    begin1 := t16
  return begin1

/-- `(anonymous namespace)::Integers`, openssl/certificate_parts.cc:332 -/
def unnamed.Integers (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list_long -- :333
  let t2 : Ptr ← alloc 72
  store t2 (0 : Int64)
  store (t2 +ₚ 8) (1 : Int64)
  let t3 : Int64 ← negate (1 : Int64)
  store (t2 +ₚ 16) t3
  store (t2 +ₚ 24) (127 : Int64)
  store (t2 +ₚ 32) (128 : Int64)
  let t4 : Int64 ← negate (128 : Int64)
  store (t2 +ₚ 40) t4
  store (t2 +ₚ 48) (256 : Int64)
  store (t2 +ₚ 56) (9223372036854775807 : Int64)
  let t5 : Int64 ← negate (9223372036854775807 : Int64)
  let t6 : Int64 ← sub t5 (cast Int64 (1 : Int32))
  store (t2 +ₚ 64) t6
  store t1 t2
  store (t1 +ₚ 8) (9 : UInt64)
  let range1 : Ptr := t1
  let t7 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t7
  let t8 : Ptr ← std.initializer_list_long.end_ range1
  let mut end1 : Ptr := t8
  let loop_333 : Ptr ← unnamed.Integers.loop_333 outside begin1 end1 -- :333
  begin1 := loop_333

/-- `kOther`, openssl/certificate_parts.cc:217 -/
def k.kOther : M Ptr := do
  return (Ptr.to 123 0)

/-- `(anonymous namespace)::Limits`, openssl/certificate_parts.cc:369 :371 -/
def unnamed.Limits.loop_371 (outside : Outside) (own : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :371
    if !(decide (i < (4 : Int32))) then
      break
    if (i == (1 : Int32)) then -- :372
      let t2 : Ptr ← outside.openssl.ASN1_INTEGER_new -- :373
      let t3 : Ptr := t2
      store (own +ₚ at_rsa_pss_params_st_saltLength) t3
      let t4 : Ptr ← load Ptr (own +ₚ at_rsa_pss_params_st_saltLength) -- :374
      let t5 : Int32 ← outside.openssl.ASN1_INTEGER_set_int64 t4 (cast Int64 (32 : Int32))
      unnamed.N outside (cast Int64 t5)
    if (i == (2 : Int32)) then -- :376
      let t6 : Ptr ← outside.openssl.X509_ALGOR_new -- :377
      let t7 : Ptr := t6
      store (own +ₚ at_rsa_pss_params_st_hashAlgorithm) t7
      let t8 : Ptr ← load Ptr (own +ₚ at_rsa_pss_params_st_hashAlgorithm) -- :378
      let t9 : Ptr ← outside.openssl.OBJ_nid2obj (672 : Int32)
      let t10 : Int32 ← outside.openssl.X509_ALGOR_set0 t8 t9 (5 : Int32) Ptr.null
      unnamed.N outside (cast Int64 t10)
    if (i == (3 : Int32)) then -- :380
      let t11 : Ptr ← load Ptr (own +ₚ at_rsa_pss_params_st_hashAlgorithm) -- :381
      let t12 : Ptr ← outside.openssl.X509_ALGOR_it
      let t13 : Ptr ← outside.openssl.ASN1_item_pack t11 t12 Ptr.null
      let mut hash : Ptr := t13
      let t14 : Ptr ← outside.openssl.X509_ALGOR_new -- :382
      let t15 : Ptr := t14
      store (own +ₚ at_rsa_pss_params_st_maskGenAlgorithm) t15
      let t16 : Ptr ← load Ptr (own +ₚ at_rsa_pss_params_st_maskGenAlgorithm) -- :383
      let t17 : Ptr ← outside.openssl.OBJ_nid2obj (911 : Int32)
      let t18 : Int32 ← outside.openssl.X509_ALGOR_set0 t16 t17 (16 : Int32) hash
      unnamed.N outside (cast Int64 t18)
    let t19 : Ptr ← outside.openssl.RSA_PSS_PARAMS_it -- :385
    let t20 : Ptr ← outside.openssl.ASN1_item_pack own t19 Ptr.null
    let mut octets : Ptr := t20
    let t21 : Int32 ← outside.openssl.ASN1_STRING_length octets -- :386
    unnamed.N outside (cast Int64 t21)
    let t22 : Ptr ← outside.openssl.ASN1_STRING_get0_data octets -- :387
    let t23 : Int32 ← outside.openssl.ASN1_STRING_length octets
    unnamed.Bytes outside t22 (cast UInt64 t23)
    outside.openssl.ASN1_STRING_free octets -- :388
    unnamed.End outside -- :389
    let t24 : Int32 := i
    let t25 : Int32 ← add t24 (1 : Int32)
    let t26 : Int32 := t25
    i := t26
  return i

/-- `(anonymous namespace)::Limits`, openssl/certificate_parts.cc:369 -/
def unnamed.Limits (outside : Outside) : M Unit := do
  let t1 : Ptr ← outside.openssl.RSA_PSS_PARAMS_new -- :370
  let mut own : Ptr := t1
  let mut i : Int32 := (0 : Int32) -- :371
  let loop_371 : Int32 ← unnamed.Limits.loop_371 outside own i -- :371
  i := loop_371
  outside.openssl.RSA_PSS_PARAMS_free own -- :391

/-- `(anonymous namespace)::Long`, openssl/certificate_parts.cc:585 :591 -/
def unnamed.Long.loop_591 (n₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut n : Int32 := n₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :591
    if !(decide (i < (588 : Int32))) then
      break
    let t5 : Ptr ← forward (Ptr.to 31 0) (toInt n) 1
    let t6 : Ptr ← alloc 0
    let t7 : Int32 ← Library.snprintf t5 ((1300 : UInt64) - (cast UInt64 n)) (Ptr.to 35 0) t6
    let t8 : Int32 ← add n t7
    let t9 : Int32 := t8
    n := t9
    let t10 : Int32 := i
    let t11 : Int32 ← add t10 (1 : Int32)
    let t12 : Int32 := t11
    i := t12
  return (n, i)

/-- `(anonymous namespace)::Odd`, openssl/certificate_parts.cc:537 :563 -/
def unnamed.Odd.loop_563 (outside : Outside) (value : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :563
    if !(begin2 != end2) then
      break
    let t21 : Ptr ← load Ptr begin2
    let mut one : Ptr := t21
    let t22 : Int32 ← Library.strcmp one value -- :564
    if (t22 == (0 : Int32)) then
      outside.openssl.ERR_clear_error
    let t23 : Ptr := begin2
    let t24 : Ptr ← forward t23 1 8
    let t25 : Ptr := t24
    begin2 := t25
  return begin2

/-- `(anonymous namespace)::Places`, openssl/certificate_parts.cc:510 -/
def unnamed.Places (outside : Outside) : M Unit := do
  let t1 : Ptr ← outside.openssl.X509_get_default_cert_file -- :511
  unnamed.S outside t1
  let t2 : Ptr ← outside.openssl.X509_get_default_cert_dir -- :512
  unnamed.S outside t2
  let t3 : Ptr ← outside.openssl.X509_get_default_cert_file_env -- :513
  unnamed.S outside t3
  let t4 : Ptr ← outside.openssl.X509_get_default_cert_dir_env -- :514
  unnamed.S outside t4
  unnamed.End outside -- :515

/-- `(anonymous namespace)::Results`, openssl/certificate_parts.cc:423 :424 -/
def unnamed.Results.loop_424 (outside : Outside) (i₀ : Int64) : M Int64 := do
  let mut i : Int64 := i₀
  for _ in Rounds.mk do -- :424
    if !(decide (i < (cast Int64 (100 : Int32)))) then
      break
    unnamed.N outside i -- :425
    let t2 : Ptr ← outside.openssl.X509_verify_cert_error_string i -- :426
    unnamed.S outside t2
    unnamed.End outside -- :427
    let t3 : Int64 := i
    let t4 : Int64 ← add t3 (1 : Int64)
    let t5 : Int64 := t4
    i := t5
  return i

/-- `(anonymous namespace)::Results`, openssl/certificate_parts.cc:423 -/
def unnamed.Results (outside : Outside) : M Unit := do
  let t1 : Int32 ← negate (1 : Int32) -- :424
  let mut i : Int64 := (cast Int64 t1)
  let loop_424 : Int64 ← unnamed.Results.loop_424 outside i -- :424
  i := loop_424

/-- `(anonymous namespace)::Rows`, openssl/certificate_parts.cc:432 :445 -/
def unnamed.Rows.loop_445 (outside : Outside) (all : Ptr) (count : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :445
    if !(decide (i < count)) then
      break
    let t13 : Ptr ← ossl_check_const_ASN1_TYPE_sk_type all
    let t14 : Ptr ← outside.openssl.OPENSSL_sk_value t13 i
    let t15 : Int32 ← outside.openssl.ASN1_TYPE_get t14
    unnamed.N outside (cast Int64 t15)
    let t16 : Int32 := i
    let t17 : Int32 ← add t16 (1 : Int32)
    let t18 : Int32 := t17
    i := t18
  return i

/-- `(anonymous namespace)::Rows`, openssl/certificate_parts.cc:432 :433 -/
def unnamed.Rows.loop_433 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :433
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut digits : Ptr := t5
    let t6 : Int32 := (0 : Int32) -- :434
    store (Ptr.to 1 0) t6
    unnamed.Put digits -- :435
    unnamed.S outside digits -- :436
    let p : Ptr ← alloc 8 -- :437
    store p (Ptr.to 0 0)
    let t7 : Int32 ← load Int32 (Ptr.to 1 0) -- :438
    let t8 : Ptr ← outside.openssl.d2i_ASN1_SEQUENCE_ANY Ptr.null p (cast Int64 t7)
    let mut all : Ptr := t8
    unnamed.N outside (cast Int64 (all != Ptr.null)) -- :439
    unnamed.Line outside -- :440
    let t9 : Ptr ← load Ptr p -- :441
    let t10 : Int ← Node.Cpp.distance t9 (Ptr.to 0 0) 1
    unnamed.N outside (ofInt t10 : Int64)
    if (all != Ptr.null) then -- :442
      let t11 : Ptr ← ossl_check_const_ASN1_TYPE_sk_type all -- :443
      let t12 : Int32 ← outside.openssl.OPENSSL_sk_num t11
      let mut count : Int32 := t12
      unnamed.N outside (cast Int64 count) -- :444
      let mut i : Int32 := (0 : Int32) -- :445
      let loop_445 : Int32 ← unnamed.Rows.loop_445 outside all count i -- :445
      i := loop_445
      let t19 : Ptr ← ossl_check_ASN1_TYPE_sk_type all -- :446
      let t20 : Ptr ← ossl_check_ASN1_TYPE_freefunc_type (Ptr.code 1)
      outside.openssl.OPENSSL_sk_pop_free t19 t20
    unnamed.End outside -- :448
    let t21 : Ptr := begin1
    let t22 : Ptr ← forward t21 1 8
    let t23 : Ptr := t22
    begin1 := t23
  return begin1

/-- `(anonymous namespace)::Rows`, openssl/certificate_parts.cc:432 -/
def unnamed.Rows (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :433
  let t2 : Ptr ← alloc 48
  store t2 (Ptr.to 19 0)
  store (t2 +ₚ 8) (Ptr.to 81 0)
  store (t2 +ₚ 16) (Ptr.to 82 0)
  store (t2 +ₚ 24) (Ptr.to 83 0)
  store (t2 +ₚ 32) (Ptr.to 37 0)
  store (t2 +ₚ 40) (Ptr.to 84 0)
  store t1 t2
  store (t1 +ₚ 8) (6 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_433 : Ptr ← unnamed.Rows.loop_433 outside begin1 end1 -- :433
  begin1 := loop_433

/-- `(anonymous namespace)::Streams`, openssl/certificate_parts.cc:454 :479 -/
def unnamed.Streams.loop_479 (outside : Outside) (bio' : Ptr) (first : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :479
    if !(decide (i < (3 : Int32))) then
      break
    let t28 : Ptr ← outside.openssl.d2i_X509_bio bio' Ptr.null -- :480
    let mut one' : Ptr := t28
    let mut t29 : Int32 := (default : Int32) -- :481
    if (one' == Ptr.null) then
      t29 := (2 : Int32)
    else
      let t30 : Int32 ← outside.openssl.X509_cmp one' first
      t29 := (cast Int32 (t30 == (0 : Int32)))
    let t31 : Int32 := t29
    unnamed.N outside (cast Int64 t31)
    let t32 : Int64 ← outside.openssl.BIO_ctrl bio' (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :482
    unnamed.N outside (cast Int64 (cast Int32 t32))
    unnamed.End outside -- :483
    outside.openssl.X509_free one' -- :484
    let t33 : Int32 := i
    let t34 : Int32 ← add t33 (1 : Int32)
    let t35 : Int32 := t34
    i := t35
  return i

/-- `(anonymous namespace)::Streams`, openssl/certificate_parts.cc:454 :498 -/
def unnamed.Streams.loop_498 (outside : Outside) (bio' : Ptr) (first : Ptr) (i'₀ : Int32) : M Int32 := do
  let mut i' : Int32 := i'₀
  for _ in Rounds.mk do -- :498
    if !(decide (i' < (3 : Int32))) then
      break
    let t56 : Ptr ← outside.openssl.PEM_read_bio_X509 bio' Ptr.null (Ptr.code 0) Ptr.null -- :499
    let mut one'2 : Ptr := t56
    let mut t57 : Int32 := (default : Int32) -- :500
    if (one'2 == Ptr.null) then
      t57 := (2 : Int32)
    else
      let t58 : Int32 ← outside.openssl.X509_cmp one'2 first
      t57 := (cast Int32 (t58 == (0 : Int32)))
    let t59 : Int32 := t57
    unnamed.N outside (cast Int64 t59)
    unnamed.End outside -- :501
    outside.openssl.X509_free one'2 -- :502
    let t60 : Int32 := i'
    let t61 : Int32 ← add t60 (1 : Int32)
    let t62 : Int32 := t61
    i' := t62
  return i'

/-- `(anonymous namespace)::Streams`, openssl/certificate_parts.cc:454 :476 -/
def unnamed.Streams.from_476 (outside : Outside) (bio'₀ : Ptr) (first : Ptr) (second : Ptr) : M Unit := do
  let mut bio' : Ptr := bio'₀
  let t26 : Int32 ← outside.openssl.i2d_X509_bio bio' second -- :476
  unnamed.N outside (cast Int64 t26)
  let t27 : Int64 ← outside.openssl.BIO_ctrl bio' (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :477
  unnamed.N outside (cast Int64 (cast Int32 t27))
  unnamed.End outside -- :478
  let mut i : Int32 := (0 : Int32) -- :479
  let loop_479 : Int32 ← unnamed.Streams.loop_479 outside bio' first i -- :479
  i := loop_479
  outside.openssl.BIO_free_all bio' -- :486
  let t36 : Ptr ← outside.openssl.BIO_s_mem -- :487
  let t37 : Ptr ← outside.openssl.BIO_new t36
  let t38 : Ptr := t37
  bio' := t38
  let t39 : Int32 ← outside.openssl.PEM_write_bio_X509 bio' first -- :488
  unnamed.N outside (cast Int64 t39)
  let text : Ptr ← alloc 8 -- :489
  store text Ptr.null
  let t40 : Int64 ← outside.openssl.BIO_ctrl bio' (3 : Int32) (cast Int64 (0 : Int32)) text -- :490
  let mut n : Int32 := (cast Int32 t40)
  unnamed.N outside (cast Int64 n) -- :491
  let t41 : Ptr ← load Ptr text -- :493
  let t42 : Ptr ← load Ptr text
  let t43 : Ptr ← forward t42 (toInt (28 : Int32)) 1
  let t44 : Ptr ← load Ptr text
  let t45 : Ptr ← forward t44 (toInt n) 1
  let t46 : Ptr ← forward t45 (-toInt (26 : Int32)) 1
  let t47 : Ptr ← alloc 24
  store t47 t41
  store (t47 +ₚ 8) t43
  store (t47 +ₚ 16) t46
  let t48 : Int32 ← outside.c.printf (Ptr.to 80 0) t47
  let t49 : Ptr ← load Ptr text -- :494
  let t50 : Ptr ← forward t49 (toInt (27 : Int32)) 1
  let t51 : Int8 ← load Int8 t50
  unnamed.N outside (cast Int64 t51)
  let t52 : Ptr ← load Ptr text -- :495
  let t53 : Ptr ← forward t52 (toInt (92 : Int32)) 1
  let t54 : Int8 ← load Int8 t53
  unnamed.N outside (cast Int64 t54)
  unnamed.End outside -- :496
  let t55 : Int32 ← outside.openssl.PEM_write_bio_X509 bio' second -- :497
  unnamed.N outside (cast Int64 t55)
  let mut i' : Int32 := (0 : Int32) -- :498
  let loop_498 : Int32 ← unnamed.Streams.loop_498 outside bio' first i' -- :498
  i' := loop_498
  outside.openssl.BIO_free_all bio' -- :504
  outside.openssl.X509_free first -- :505
  outside.openssl.X509_free second -- :506
  return ()

/-- `(anonymous namespace)::Streams`, openssl/certificate_parts.cc:454 :457 -/
def unnamed.Streams.loop_457 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :457
    if !(begin1 != end1) then
      break
    let t8 : Int32 ← load Int32 begin1
    let mut size : Int32 := t8
    let t9 : Ptr ← outside.openssl.BIO_s_mem -- :458
    let t10 : Ptr ← outside.openssl.BIO_new t9
    let mut bio : Ptr := t10
    let t11 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 0 0) size -- :459
    unnamed.N outside (cast Int64 t11)
    let t12 : Ptr ← outside.openssl.d2i_X509_bio bio Ptr.null -- :460
    let mut one : Ptr := t12
    unnamed.N outside (cast Int64 (one != Ptr.null)) -- :461
    unnamed.Line outside -- :462
    let t13 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :463
    unnamed.N outside (cast Int64 (cast Int32 t13))
    unnamed.End outside -- :464
    outside.openssl.X509_free one -- :465
    outside.openssl.BIO_free_all bio -- :466
    let t14 : Ptr := begin1
    let t15 : Ptr ← forward t14 1 4
    let t16 : Ptr := t15
    begin1 := t16
  return begin1

/-- `(anonymous namespace)::Purposes`, openssl/certificate_parts.cc:102 :114 -/
def unnamed.Purposes.loop_114 (outside : Outside) (all : Ptr) (count : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :114
    if !(decide (i < count)) then
      break
    let t7 : Ptr ← ossl_check_const_ASN1_OBJECT_sk_type all
    let t8 : Ptr ← outside.openssl.OPENSSL_sk_value t7 i
    unnamed.Object outside t8
    let t9 : Int32 := i
    let t10 : Int32 ← add t9 (1 : Int32)
    let t11 : Int32 := t10
    i := t11
  return i

/-- `(anonymous namespace)::Purposes`, openssl/certificate_parts.cc:102 :112 -/
def unnamed.Purposes.part_112 (outside : Outside) (what' : Ptr) (all : Ptr) : M Unit := do
  let t4 : Ptr ← ossl_check_const_ASN1_OBJECT_sk_type all -- :112
  let t5 : Int32 ← outside.openssl.OPENSSL_sk_num t4
  let mut count : Int32 := t5
  let t6 : Bool ← unnamed.IsDisputed what' -- :113
  if (!t6) then
    unnamed.N outside (cast Int64 count)
  let mut i : Int32 := (0 : Int32) -- :114
  let loop_114 : Int32 ← unnamed.Purposes.loop_114 outside all count i -- :114
  i := loop_114
  let t12 : Ptr ← ossl_check_ASN1_OBJECT_sk_type all -- :115
  let t13 : Ptr ← ossl_check_ASN1_OBJECT_freefunc_type (Ptr.code 3)
  outside.openssl.OPENSSL_sk_pop_free t12 t13
  return ()

/-- `(anonymous namespace)::Values`, openssl/certificate_parts.cc:612 :633 -/
def unnamed.Values.loop_633 (header : Int32) (inside : Int32) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :633
    if !(decide (i < inside)) then
      break
    let t28 : Int32 ← add header i
    let t29 : Ptr ← forward (Ptr.to 0 0) (toInt t28) 1
    let t30 : UInt8 ← load UInt8 t29
    let t31 : Int32 ← add (2 : Int32) i
    let t32 : Ptr ← forward (Ptr.to 0 0) (toInt t31) 1
    let t33 : UInt8 := t30
    store t32 t33
    let t34 : Int32 := i
    let t35 : Int32 ← add t34 (1 : Int32)
    let t36 : Int32 := t35
    i := t36
  return i

/-- `(anonymous namespace)::Values`, openssl/certificate_parts.cc:612 :632 -/
def unnamed.Values.from_632 (outside : Outside) (header : Int32) : M Unit := do
  let t26 : Int32 ← load Int32 (Ptr.to 1 0) -- :632
  let t27 : Int32 ← sub t26 header
  let mut inside : Int32 := t27
  let mut i : Int32 := (0 : Int32) -- :633
  let loop_633 : Int32 ← unnamed.Values.loop_633 header inside i -- :633
  i := loop_633
  let t37 : Ptr ← forward (Ptr.to 0 0) (toInt (1 : Int32)) 1 -- :634
  let t38 : UInt8 := (cast UInt8 (128 : Int32))
  store t37 t38
  let t39 : Int32 ← add (2 : Int32) inside -- :635
  let t40 : Ptr ← forward (Ptr.to 0 0) (toInt t39) 1
  let t41 : UInt8 := (cast UInt8 (0 : Int32))
  store t40 t41
  let t42 : Int32 ← add (3 : Int32) inside -- :636
  let t43 : Ptr ← forward (Ptr.to 0 0) (toInt t42) 1
  let t44 : UInt8 := (cast UInt8 (0 : Int32))
  store t43 t44
  let t45 : Ptr ← outside.openssl.BIO_s_mem -- :637
  let t46 : Ptr ← outside.openssl.BIO_new t45
  let mut bio' : Ptr := t46
  let t47 : Int32 ← add inside (4 : Int32) -- :638
  let t48 : Int32 ← outside.openssl.BIO_write bio' (Ptr.to 0 0) t47
  let t49 : Ptr ← outside.openssl.d2i_X509_bio bio' Ptr.null -- :639
  let mut one' : Ptr := t49
  unnamed.N outside (cast Int64 (one' != Ptr.null)) -- :640
  unnamed.Line outside -- :641
  outside.openssl.ERR_clear_error -- :642
  outside.openssl.X509_free one' -- :643
  outside.openssl.BIO_free_all bio' -- :644
  return ()

/-- `(anonymous namespace)::Values`, openssl/certificate_parts.cc:612 :613 -/
def unnamed.Values.loop_613 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :613
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut digits : Ptr := t5
    let t6 : Int32 := (0 : Int32) -- :614
    store (Ptr.to 1 0) t6
    unnamed.Put digits -- :615
    let t7 : Ptr ← outside.openssl.BIO_s_mem -- :616
    let t8 : Ptr ← outside.openssl.BIO_new t7
    let mut bio : Ptr := t8
    let t9 : Int32 ← load Int32 (Ptr.to 1 0) -- :617
    let t10 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 0 0) t9
    unnamed.S outside digits -- :618
    let t11 : Ptr ← outside.openssl.d2i_X509_bio bio Ptr.null -- :619
    let mut one : Ptr := t11
    unnamed.N outside (cast Int64 (one != Ptr.null)) -- :620
    unnamed.Line outside -- :621
    let t12 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :622
    unnamed.N outside (cast Int64 (cast Int32 t12))
    unnamed.End outside -- :623
    outside.openssl.X509_free one -- :624
    outside.openssl.BIO_free_all bio -- :625
    let t13 : Ptr := begin1
    let t14 : Ptr ← forward t13 1 8
    let t15 : Ptr := t14
    begin1 := t15
  return begin1

/-- `(anonymous namespace)::Nothing`, openssl/certificate_parts.cc:453 -/
def unnamed.Nothing (unnamed' : Ptr) (unnamed'3 : Int32) (unnamed'5 : Int32) (unnamed'7 : Ptr) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let mut unnamed'4 : Int32 := unnamed'3
  let mut unnamed'6 : Int32 := unnamed'5
  let mut unnamed'8 : Ptr := unnamed'7
  return (0 : Int32) -- :453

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
  if f == Ptr.code 5 then
    return (← unnamed.Error outside a0 a1 a2)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_UInt64_Ptr_Int32 f a0 a1 a2)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) : M Unit := do
  if f == Ptr.code 1 then
    return (← outside.openssl.ASN1_TYPE_free a0)
  if f == Ptr.code 2 then
    return (← outside.openssl.ACCESS_DESCRIPTION_free a0)
  if f == Ptr.code 3 then
    return (← outside.openssl.ASN1_OBJECT_free a0)
  if f == Ptr.code 4 then
    return (← outside.openssl.GENERAL_NAME_free a0)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Unit f a0)

/-- `a call through a pointer`, made here -/
def called.byPointer__Unit (outside : Outside) (f : Ptr) : M Unit := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer__Unit f)

/-- `(anonymous namespace)::Access`, openssl/certificate_parts.cc:142 -/
def unnamed.Access (outside : Outside) (what : Ptr) (value : Ptr) : M Unit := do
  let mut what' : Ptr := what
  let mut value' : Ptr := value
  let t1 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :143
  let t2 : Int8 := (cast Int8 (0 : Int32))
  store t1 t2
  let t3 : Ptr ← k.kInformation -- :144
  unnamed.Extend t3 (Ptr.to 109 0) value'
  let own : Ptr ← alloc size_of_unnamed_Fields -- :145
  unnamed.Fields.Fields_43_2 own
  let t4 : Ptr ← unnamed.Certificate outside own -- :146
  let mut certificate : Ptr := t4
  unnamed.S outside what' -- :147
  let t5 : Ptr ← outside.openssl.X509_get_ext certificate (0 : Int32) -- :148
  let t6 : Ptr ← outside.openssl.X509V3_EXT_d2i t5
  let mut all : Ptr := t6
  unnamed.N outside (cast Int64 (all != Ptr.null)) -- :149
  unnamed.Line outside -- :150
  if (all != Ptr.null) then -- :151
    unnamed.Access.part_152 outside what' all -- :152
  unnamed.Rest outside what' -- :161
  outside.openssl.X509_free certificate -- :162

/-- `(anonymous namespace)::Alternatives`, openssl/certificate_parts.cc:59 -/
def unnamed.Alternatives (outside : Outside) (what : Ptr) (value : Ptr) : M Unit := do
  let mut what' : Ptr := what
  let mut value' : Ptr := value
  let t1 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :60
  let t2 : Int8 := (cast Int8 (0 : Int32))
  store t1 t2
  let t3 : Ptr ← k.kSubjectNames -- :61
  unnamed.Extend t3 (Ptr.to 109 0) value'
  let own : Ptr ← alloc size_of_unnamed_Fields -- :62
  unnamed.Fields.Fields_43_2 own
  let t4 : Ptr ← unnamed.Certificate outside own -- :63
  let mut certificate : Ptr := t4
  unnamed.S outside what' -- :64
  let t5 : Ptr ← outside.openssl.X509_get_ext certificate (0 : Int32) -- :65
  let t6 : Ptr ← outside.openssl.X509V3_EXT_d2i t5
  let mut names : Ptr := t6
  unnamed.N outside (cast Int64 (names != Ptr.null)) -- :66
  unnamed.Line outside -- :67
  if (names != Ptr.null) then -- :68
    unnamed.Alternatives.part_69 outside what' names -- :69
  unnamed.Rest outside what' -- :75
  outside.openssl.X509_free certificate -- :76

/-- `(anonymous namespace)::AllAlternatives`, openssl/certificate_parts.cc:78 -/
def unnamed.AllAlternatives (outside : Outside) : M Unit := do
  unnamed.Alternatives outside (Ptr.to 178 0) (Ptr.to 179 0) -- :79
  unnamed.Alternatives outside (Ptr.to 180 0) (Ptr.to 181 0) -- :80
  unnamed.Alternatives outside (Ptr.to 182 0) (Ptr.to 183 0) -- :81
  unnamed.Alternatives outside (Ptr.to 184 0) (Ptr.to 185 0) -- :82
  unnamed.Alternatives outside (Ptr.to 186 0) (Ptr.to 187 0) -- :83
  unnamed.Alternatives outside (Ptr.to 188 0) (Ptr.to 189 0) -- :84
  unnamed.Alternatives outside (Ptr.to 190 0) (Ptr.to 191 0) -- :85
  unnamed.Alternatives outside (Ptr.to 192 0) (Ptr.to 193 0) -- :86
  unnamed.Alternatives outside (Ptr.to 194 0) (Ptr.to 195 0) -- :87
  unnamed.Alternatives outside (Ptr.to 196 0) (Ptr.to 197 0) -- :88
  unnamed.Alternatives outside (Ptr.to 198 0) (Ptr.to 199 0) -- :89
  unnamed.Alternatives outside (Ptr.to 200 0) (Ptr.to 201 0) -- :90
  unnamed.Alternatives outside (Ptr.to 202 0) (Ptr.to 203 0) -- :91
  unnamed.Alternatives outside (Ptr.to 18 0) (Ptr.to 19 0) -- :93
  unnamed.Alternatives outside (Ptr.to 204 0) (Ptr.to 205 0) -- :94
  unnamed.Alternatives outside (Ptr.to 206 0) (Ptr.to 207 0) -- :95
  unnamed.Alternatives outside (Ptr.to 20 0) (Ptr.to 21 0) -- :96
  unnamed.Alternatives outside (Ptr.to 208 0) (Ptr.to 209 0) -- :97
  unnamed.Alternatives outside (Ptr.to 210 0) (Ptr.to 211 0) -- :98

/-- `(anonymous namespace)::Any`, openssl/certificate_parts.cc:270 -/
def unnamed.Any (outside : Outside) (parameters : Ptr) : M Unit := do
  let mut parameters' : Ptr := parameters
  let own : Ptr ← alloc size_of_unnamed_Fields -- :271
  unnamed.Fields.Fields_43_2 own
  let inside : Ptr ← alloc 200 -- :272
  let outer : Ptr ← alloc 200 -- :273
  let t1 : Ptr ← alloc 8 -- :274
  store t1 parameters'
  let t2 : Int32 ← Library.snprintf inside (200 : UInt64) (Ptr.to 65 0) t1
  unnamed.Wrap outer (200 : UInt64) (Ptr.to 37 0) inside -- :275
  let t3 : Ptr := outer -- :276
  store (own +ₚ at_unnamed_Fields_outer) t3
  let t4 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :277
  let t5 : Int8 := (cast Int8 (0 : Int32))
  store t4 t5
  let t6 : Ptr ← unnamed.Certificate outside own -- :278
  let mut certificate : Ptr := t6
  let t7 : Ptr ← forward parameters' (toInt (0 : Int32)) 1 -- :279
  let t8 : Int8 ← load Int8 t7
  unnamed.S outside (if ((cast Int32 t8) == (0 : Int32)) then (Ptr.to 18 0) else parameters')
  let algorithm : Ptr ← alloc 8 -- :280
  store algorithm Ptr.null
  outside.openssl.X509_get0_signature Ptr.null algorithm certificate -- :281
  let object : Ptr ← alloc 8 -- :282
  store object Ptr.null
  let type : Ptr ← alloc 4 -- :283
  store type (7 : Int32)
  let value : Ptr ← alloc 8 -- :284
  store value Ptr.null
  let t10 : Ptr ← load Ptr algorithm -- :285
  outside.openssl.X509_ALGOR_get0 object type value t10
  let t11 : Int32 ← load Int32 type -- :286
  unnamed.N outside (cast Int64 t11)
  let t12 : Int32 ← load Int32 type -- :287
  let t13 : Int32 ← negate (1 : Int32)
  if (t12 != t13) then
    unnamed.Any.part_288 outside type value -- :288
  unnamed.End outside -- :300
  outside.openssl.X509_free certificate -- :301

/-- `(anonymous namespace)::Anything`, openssl/certificate_parts.cc:303 :304 -/
def unnamed.Anything.loop_304 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :304
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut parameters : Ptr := t5
    unnamed.Any outside parameters
    let t6 : Ptr := begin1
    let t7 : Ptr ← forward t6 1 8
    let t8 : Ptr := t7
    begin1 := t8
  return begin1

/-- `(anonymous namespace)::Anything`, openssl/certificate_parts.cc:303 -/
def unnamed.Anything (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :304
  let t2 : Ptr ← alloc 144
  store t2 (Ptr.to 109 0)
  store (t2 +ₚ 8) (Ptr.to 21 0)
  store (t2 +ₚ 16) (Ptr.to 110 0)
  store (t2 +ₚ 24) (Ptr.to 111 0)
  store (t2 +ₚ 32) (Ptr.to 94 0)
  store (t2 +ₚ 40) (Ptr.to 112 0)
  store (t2 +ₚ 48) (Ptr.to 113 0)
  store (t2 +ₚ 56) (Ptr.to 114 0)
  store (t2 +ₚ 64) (Ptr.to 115 0)
  store (t2 +ₚ 72) (Ptr.to 116 0)
  store (t2 +ₚ 80) (Ptr.to 117 0)
  store (t2 +ₚ 88) (Ptr.to 19 0)
  store (t2 +ₚ 96) (Ptr.to 95 0)
  store (t2 +ₚ 104) (Ptr.to 118 0)
  store (t2 +ₚ 112) (Ptr.to 119 0)
  store (t2 +ₚ 120) (Ptr.to 120 0)
  store (t2 +ₚ 128) (Ptr.to 121 0)
  store (t2 +ₚ 136) (Ptr.to 122 0)
  store t1 t2
  store (t1 +ₚ 8) (18 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_304 : Ptr ← unnamed.Anything.loop_304 outside begin1 end1 -- :304
  begin1 := loop_304

/-- `(anonymous namespace)::Authority`, openssl/certificate_parts.cc:167 -/
def unnamed.Authority (outside : Outside) (what : Ptr) (own : Ptr) : M Unit := do
  let mut what' : Ptr := what
  let t1 : Ptr ← unnamed.Certificate outside own -- :168
  let mut certificate : Ptr := t1
  unnamed.S outside what' -- :169
  let t2 : Int32 ← outside.openssl.X509_check_ca certificate -- :170
  unnamed.N outside (cast Int64 t2)
  unnamed.Line outside -- :171
  unnamed.End outside -- :172
  outside.openssl.X509_free certificate -- :173

/-- `(anonymous namespace)::Authorities`, openssl/certificate_parts.cc:175 -/
def unnamed.Authorities (outside : Outside) : M Unit := do
  let own : Ptr ← alloc size_of_unnamed_Fields -- :176
  unnamed.Fields.Fields_43_2 own
  let t1 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :177
  let t2 : Int8 := (cast Int8 (0 : Int32))
  store t1 t2
  unnamed.Authority outside (Ptr.to 150 0) own -- :178
  let t3 : Ptr ← k.kConstraints -- :179
  let t4 : Ptr ← k.kCritical
  unnamed.Extend t3 t4 (Ptr.to 152 0)
  unnamed.Authority outside (Ptr.to 153 0) own -- :180
  let t5 : Ptr ← k.kKeyUsage -- :181
  let t6 : Ptr ← k.kCritical
  unnamed.Extend t5 t6 (Ptr.to 143 0)
  unnamed.Authority outside (Ptr.to 154 0) own -- :182
  let t7 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :183
  let t8 : Int8 := (cast Int8 (0 : Int32))
  store t7 t8
  let t9 : Ptr ← k.kConstraints -- :184
  let t10 : Ptr ← k.kCritical
  unnamed.Extend t9 t10 (Ptr.to 152 0)
  let t11 : Ptr ← k.kKeyUsage -- :185
  let t12 : Ptr ← k.kCritical
  unnamed.Extend t11 t12 (Ptr.to 142 0)
  unnamed.Authority outside (Ptr.to 155 0) own -- :186
  let t13 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :187
  let t14 : Int8 := (cast Int8 (0 : Int32))
  store t13 t14
  let t15 : Ptr ← k.kConstraints -- :188
  let t16 : Ptr ← k.kCritical
  unnamed.Extend t15 t16 (Ptr.to 19 0)
  unnamed.Authority outside (Ptr.to 156 0) own -- :189
  let t17 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :190
  let t18 : Int8 := (cast Int8 (0 : Int32))
  store t17 t18
  let t19 : Ptr ← k.kKeyUsage -- :191
  let t20 : Ptr ← k.kCritical
  unnamed.Extend t19 t20 (Ptr.to 142 0)
  unnamed.Authority outside (Ptr.to 157 0) own -- :192
  let t21 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :193
  let t22 : Int8 := (cast Int8 (0 : Int32))
  store t21 t22
  unnamed.Extend (Ptr.to 158 0) (Ptr.to 109 0) (Ptr.to 142 0) -- :194
  unnamed.Authority outside (Ptr.to 159 0) own -- :195
  let t23 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :196
  let t24 : Int8 := (cast Int8 (0 : Int32))
  store t23 t24
  unnamed.Extend (Ptr.to 158 0) (Ptr.to 109 0) (Ptr.to 160 0) -- :197
  unnamed.Authority outside (Ptr.to 161 0) own -- :198
  let t25 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :199
  let t26 : Int8 := (cast Int8 (0 : Int32))
  store t25 t26
  let t27 : Ptr ← k.kConstraints -- :200
  let t28 : Ptr ← k.kCritical
  unnamed.Extend t27 t28 (Ptr.to 162 0)
  unnamed.Authority outside (Ptr.to 163 0) own -- :201
  let t29 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :203
  let t30 : Int8 := (cast Int8 (0 : Int32))
  store t29 t30
  let t31 : Ptr ← k.kConstraints -- :204
  let t32 : Ptr ← k.kCritical
  unnamed.Extend t31 t32 (Ptr.to 152 0)
  let t33 : Ptr ← k.kKeyUsage -- :205
  let t34 : Ptr ← k.kCritical
  unnamed.Extend t33 t34 (Ptr.to 164 0)
  unnamed.Authority outside (Ptr.to 165 0) own -- :206
  let t35 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :207
  let t36 : Int8 := (cast Int8 (0 : Int32))
  store t35 t36
  let first : Ptr ← alloc size_of_unnamed_Fields -- :208
  unnamed.Fields.Fields_43_2 first
  let t37 : Ptr := (Ptr.to 109 0) -- :209
  store (first +ₚ at_unnamed_Fields_version) t37
  let t38 : Ptr := (Ptr.to 78 0) -- :210
  store (first +ₚ at_unnamed_Fields_inner) t38
  unnamed.Authority outside (Ptr.to 166 0) first -- :211
  let t39 : Ptr ← load Ptr (first +ₚ at_unnamed_Fields_issuer) -- :212
  let t40 : Ptr := t39
  store (first +ₚ at_unnamed_Fields_subject) t40
  unnamed.Authority outside (Ptr.to 167 0) first -- :213

/-- `(anonymous namespace)::Issued`, openssl/certificate_parts.cc:218 -/
def unnamed.Issued (outside : Outside) (what : Ptr) (by_ : Ptr) (issuer : Ptr) (of : Ptr) (subject : Ptr) : M Unit := do
  let mut what' : Ptr := what
  let mut issuer' : Ptr := issuer
  let mut subject' : Ptr := subject
  let t1 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :219
  let t2 : Int8 := (cast Int8 (0 : Int32))
  store t1 t2
  let t3 : Ptr ← forward issuer' (toInt (0 : Int32)) 8 -- :220
  let t4 : Ptr ← load Ptr t3
  if (t4 != Ptr.null) then
    let t5 : Ptr ← forward issuer' (toInt (0 : Int32)) 8
    let t6 : Ptr ← load Ptr t5
    let t7 : Ptr ← forward issuer' (toInt (1 : Int32)) 8
    let t8 : Ptr ← load Ptr t7
    unnamed.Extend t6 (Ptr.to 109 0) t8
  let t9 : Ptr ← unnamed.Certificate outside by_ -- :221
  let mut one : Ptr := t9
  let t10 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :222
  let t11 : Int8 := (cast Int8 (0 : Int32))
  store t10 t11
  let t12 : Ptr ← forward subject' (toInt (0 : Int32)) 8 -- :223
  let t13 : Ptr ← load Ptr t12
  if (t13 != Ptr.null) then
    let t14 : Ptr ← forward subject' (toInt (0 : Int32)) 8
    let t15 : Ptr ← load Ptr t14
    let t16 : Ptr ← forward subject' (toInt (1 : Int32)) 8
    let t17 : Ptr ← load Ptr t16
    unnamed.Extend t15 (Ptr.to 109 0) t17
  let t18 : Ptr ← unnamed.Certificate outside of -- :224
  let mut other : Ptr := t18
  unnamed.S outside what' -- :225
  let t19 : Int32 ← outside.openssl.X509_check_issued one other -- :226
  unnamed.N outside (cast Int64 t19)
  unnamed.Line outside -- :227
  unnamed.End outside -- :228
  outside.openssl.X509_free one -- :229
  outside.openssl.X509_free other -- :230

/-- `(anonymous namespace)::Issuers`, openssl/certificate_parts.cc:232 -/
def unnamed.Issuers (outside : Outside) : M Unit := do
  let none_ : Ptr ← alloc 16 -- :233
  store none_ Ptr.null
  store (none_ +ₚ 8) Ptr.null
  let by_ : Ptr ← alloc size_of_unnamed_Fields -- :234
  unnamed.Fields.Fields_43_2 by_
  let t1 : Ptr ← k.kOther -- :235
  let t2 : Ptr := t1
  store (by_ +ₚ at_unnamed_Fields_subject) t2
  let of : Ptr ← alloc size_of_unnamed_Fields -- :236
  unnamed.Fields.Fields_43_2 of
  let t3 : Ptr ← k.kOther -- :237
  let t4 : Ptr := t3
  store (of +ₚ at_unnamed_Fields_issuer) t4
  let t5 : Ptr := (Ptr.to 78 0) -- :238
  store (of +ₚ at_unnamed_Fields_inner) t5
  unnamed.Issued outside (Ptr.to 124 0) by_ none_ of none_ -- :239
  let stranger : Ptr ← alloc size_of_unnamed_Fields -- :240
  unnamed.Fields.Fields_43 stranger of
  let t6 : Ptr := (Ptr.to 125 0) -- :241
  store (stranger +ₚ at_unnamed_Fields_issuer) t6
  unnamed.Issued outside (Ptr.to 126 0) by_ none_ stranger none_ -- :242
  let folded : Ptr ← alloc size_of_unnamed_Fields -- :244
  unnamed.Fields.Fields_43 folded of
  let t7 : Ptr := (Ptr.to 127 0) -- :245
  store (folded +ₚ at_unnamed_Fields_issuer) t7
  unnamed.Issued outside (Ptr.to 128 0) by_ none_ folded none_ -- :246
  let key : Ptr ← alloc 16 -- :247
  let t8 : Ptr ← k.kSubjectKey
  store key t8
  store (key +ₚ 8) (Ptr.to 130 0)
  let same : Ptr ← alloc 16 -- :248
  let t9 : Ptr ← k.kIssuerKey
  store same t9
  store (same +ₚ 8) (Ptr.to 132 0)
  let another : Ptr ← alloc 16 -- :249
  let t10 : Ptr ← k.kIssuerKey
  store another t10
  store (another +ₚ 8) (Ptr.to 133 0)
  unnamed.Issued outside (Ptr.to 134 0) by_ key of same -- :250
  unnamed.Issued outside (Ptr.to 135 0) by_ key of another -- :251
  unnamed.Issued outside (Ptr.to 136 0) by_ none_ of same -- :252
  let serial : Ptr ← alloc 16 -- :253
  let t11 : Ptr ← k.kIssuerKey
  store serial t11
  store (serial +ₚ 8) (Ptr.to 137 0)
  let other_serial : Ptr ← alloc 16 -- :254
  let t12 : Ptr ← k.kIssuerKey
  store other_serial t12
  store (other_serial +ₚ 8) (Ptr.to 138 0)
  unnamed.Issued outside (Ptr.to 139 0) by_ none_ of serial -- :255
  unnamed.Issued outside (Ptr.to 140 0) by_ none_ of other_serial -- :256
  let signs : Ptr ← alloc 16 -- :257
  let t13 : Ptr ← k.kKeyUsage
  store signs t13
  store (signs +ₚ 8) (Ptr.to 142 0)
  let signs_no : Ptr ← alloc 16 -- :258
  let t14 : Ptr ← k.kKeyUsage
  store signs_no t14
  store (signs_no +ₚ 8) (Ptr.to 143 0)
  unnamed.Issued outside (Ptr.to 144 0) by_ signs of none_ -- :259
  unnamed.Issued outside (Ptr.to 145 0) by_ signs_no of none_ -- :260
  let rsa : Ptr ← alloc size_of_unnamed_Fields -- :261
  unnamed.Fields.Fields_43 rsa of
  let t15 : Ptr := (Ptr.to 146 0) -- :262
  store (rsa +ₚ at_unnamed_Fields_inner) t15
  unnamed.Issued outside (Ptr.to 147 0) by_ none_ rsa none_ -- :263
  let unknown : Ptr ← alloc size_of_unnamed_Fields -- :264
  unnamed.Fields.Fields_43 unknown of
  let t16 : Ptr := (Ptr.to 148 0) -- :265
  store (unknown +ₚ at_unnamed_Fields_inner) t16
  unnamed.Issued outside (Ptr.to 149 0) by_ none_ unknown none_ -- :266

/-- `(anonymous namespace)::Letters`, openssl/certificate_parts.cc:395 :397 -/
def unnamed.Letters.loop_397 (outside : Outside) (none_ : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :397
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut names : Ptr := t5
    let first : Ptr ← alloc 40 -- :398
    let second : Ptr ← alloc 40 -- :399
    let t6 : Ptr ← outside.c.strstr names (Ptr.to 90 0) -- :400
    let mut gap : Ptr := t6
    let t7 : Int ← Node.Cpp.distance gap names 1 -- :401
    let t8 : Ptr ← alloc 16
    store t8 (cast Int32 (ofInt t7 : Int64))
    store (t8 +ₚ 8) names
    let t9 : Int32 ← Library.snprintf first (40 : UInt64) (Ptr.to 91 0) t8
    let t10 : Ptr ← forward gap (toInt (1 : Int32)) 1 -- :402
    let t11 : Ptr ← alloc 8
    store t11 t10
    let t12 : Int32 ← Library.snprintf second (40 : UInt64) (Ptr.to 92 0) t11
    let pair : Ptr ← alloc 100 -- :403
    let set : Ptr ← alloc 100 -- :404
    let subject : Ptr ← alloc 100 -- :405
    let issuer : Ptr ← alloc 100 -- :406
    let t13 : Ptr ← alloc 8 -- :407
    store t13 first
    let t14 : Int32 ← Library.snprintf pair (100 : UInt64) (Ptr.to 66 0) t13
    unnamed.Wrap set (100 : UInt64) (Ptr.to 37 0) pair -- :408
    unnamed.Wrap subject (100 : UInt64) (Ptr.to 67 0) set -- :409
    let t15 : Ptr ← alloc 8 -- :410
    store t15 second
    let t16 : Int32 ← Library.snprintf pair (100 : UInt64) (Ptr.to 66 0) t15
    unnamed.Wrap set (100 : UInt64) (Ptr.to 37 0) pair -- :411
    unnamed.Wrap issuer (100 : UInt64) (Ptr.to 67 0) set -- :412
    let by_ : Ptr ← alloc size_of_unnamed_Fields -- :413
    unnamed.Fields.Fields_43_2 by_
    let t17 : Ptr := subject -- :414
    store (by_ +ₚ at_unnamed_Fields_subject) t17
    let of : Ptr ← alloc size_of_unnamed_Fields -- :415
    unnamed.Fields.Fields_43_2 of
    let t18 : Ptr := issuer -- :416
    store (of +ₚ at_unnamed_Fields_issuer) t18
    let t19 : Ptr := (Ptr.to 78 0) -- :417
    store (of +ₚ at_unnamed_Fields_inner) t19
    unnamed.Issued outside second by_ none_ of none_ -- :418
    let t20 : Ptr := begin1
    let t21 : Ptr ← forward t20 1 8
    let t22 : Ptr := t21
    begin1 := t22
  return begin1

/-- `(anonymous namespace)::Letters`, openssl/certificate_parts.cc:395 -/
def unnamed.Letters (outside : Outside) : M Unit := do
  let none_ : Ptr ← alloc 16 -- :396
  store none_ Ptr.null
  store (none_ +ₚ 8) Ptr.null
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :397
  let t2 : Ptr ← alloc 40
  store t2 (Ptr.to 85 0)
  store (t2 +ₚ 8) (Ptr.to 86 0)
  store (t2 +ₚ 16) (Ptr.to 87 0)
  store (t2 +ₚ 24) (Ptr.to 88 0)
  store (t2 +ₚ 32) (Ptr.to 89 0)
  store t1 t2
  store (t1 +ₚ 8) (5 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_397 : Ptr ← unnamed.Letters.loop_397 outside none_ begin1 end1 -- :397
  begin1 := loop_397

/-- `(anonymous namespace)::Long`, openssl/certificate_parts.cc:585 -/
def unnamed.Long (outside : Outside) : M Unit := do
  let mut n : Int32 := (0 : Int32) -- :589
  let t1 : Ptr ← alloc 0 -- :590
  let t2 : Int32 ← Library.snprintf (Ptr.to 31 0) (1300 : UInt64) (Ptr.to 34 0) t1
  let t3 : Int32 ← add n t2
  let t4 : Int32 := t3
  n := t4
  let mut i : Int32 := (0 : Int32) -- :591
  let loop_591 : (Int32 × Int32) ← unnamed.Long.loop_591 n i -- :591
  n := loop_591.1
  i := loop_591.2
  let t13 : Ptr ← forward (Ptr.to 31 0) (toInt n) 1 -- :592
  let t14 : Ptr ← alloc 0
  let t15 : Int32 ← Library.snprintf t13 ((1300 : UInt64) - (cast UInt64 n)) (Ptr.to 36 0) t14
  let t16 : Int32 ← add n t15
  let t17 : Int32 := t16
  n := t17
  unnamed.Wrap (Ptr.to 33 0) (1400 : UInt64) (Ptr.to 37 0) (Ptr.to 31 0) -- :593
  let own : Ptr ← alloc size_of_unnamed_Fields -- :594
  unnamed.Fields.Fields_43_2 own
  let t18 : Ptr := (Ptr.to 33 0) -- :595
  store (own +ₚ at_unnamed_Fields_outer) t18
  let t19 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :596
  let t20 : Int8 := (cast Int8 (0 : Int32))
  store t19 t20
  let t21 : Ptr ← unnamed.Certificate outside own -- :597
  let mut certificate : Ptr := t21
  unnamed.N outside (cast Int64 (certificate != Ptr.null)) -- :598
  unnamed.Line outside -- :599
  let outer : Ptr ← alloc 8 -- :600
  store outer Ptr.null
  outside.openssl.X509_get0_signature Ptr.null outer certificate -- :601
  let object : Ptr ← alloc 8 -- :602
  store object Ptr.null
  let t22 : Ptr ← load Ptr outer -- :603
  outside.openssl.X509_ALGOR_get0 object Ptr.null Ptr.null t22
  let t23 : Ptr ← load Ptr object -- :604
  let t24 : Int32 ← outside.openssl.OBJ_obj2txt (Ptr.to 32 0) (cast Int32 (1400 : UInt64)) t23 (1 : Int32)
  unnamed.N outside (cast Int64 t24)
  let t25 : Ptr ← load Ptr object -- :605
  let t26 : UInt64 ← outside.openssl.OBJ_length t25
  unnamed.N outside (cast Int64 t26)
  unnamed.End outside -- :606
  outside.openssl.X509_free certificate -- :607

/-- `(anonymous namespace)::MoreLetters`, openssl/certificate_parts.cc:520 :524 -/
def unnamed.MoreLetters.loop_524 (outside : Outside) (none_ : Ptr) (names : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :524
    if !(decide (i < (10 : Int32))) then
      break
    let by_ : Ptr ← alloc size_of_unnamed_Fields -- :525
    unnamed.Fields.Fields_43_2 by_
    let t1 : Ptr ← forward names (toInt i) 8 -- :526
    let t2 : Ptr ← load Ptr t1
    let t3 : Ptr := t2
    store (by_ +ₚ at_unnamed_Fields_subject) t3
    let of : Ptr ← alloc size_of_unnamed_Fields -- :527
    unnamed.Fields.Fields_43_2 of
    let t4 : Int32 ← add i (1 : Int32) -- :528
    let t5 : Ptr ← forward names (toInt t4) 8
    let t6 : Ptr ← load Ptr t5
    let t7 : Ptr := t6
    store (of +ₚ at_unnamed_Fields_issuer) t7
    let t8 : Ptr := (Ptr.to 78 0) -- :529
    store (of +ₚ at_unnamed_Fields_inner) t8
    let t9 : Int32 ← add i (1 : Int32) -- :530
    let t10 : Ptr ← forward names (toInt t9) 8
    let t11 : Ptr ← load Ptr t10
    unnamed.Issued outside t11 by_ none_ of none_
    let t12 : Int32 ← add i (2 : Int32)
    let t13 : Int32 := t12
    i := t13
  return i

/-- `(anonymous namespace)::MoreLetters`, openssl/certificate_parts.cc:520 -/
def unnamed.MoreLetters (outside : Outside) : M Unit := do
  let none_ : Ptr ← alloc 16 -- :521
  store none_ Ptr.null
  store (none_ +ₚ 8) Ptr.null
  let names : Ptr ← alloc 80 -- :522
  store names (Ptr.to 68 0)
  store (names +ₚ 8) (Ptr.to 69 0)
  store (names +ₚ 16) (Ptr.to 70 0)
  store (names +ₚ 24) (Ptr.to 71 0)
  store (names +ₚ 32) (Ptr.to 72 0)
  store (names +ₚ 40) (Ptr.to 73 0)
  store (names +ₚ 48) (Ptr.to 74 0)
  store (names +ₚ 56) (Ptr.to 75 0)
  store (names +ₚ 64) (Ptr.to 76 0)
  store (names +ₚ 72) (Ptr.to 77 0)
  let mut i : Int32 := (0 : Int32) -- :524
  let loop_524 : Int32 ← unnamed.MoreLetters.loop_524 outside none_ names i -- :524
  i := loop_524

/-- `(anonymous namespace)::Odd`, openssl/certificate_parts.cc:537 :538 -/
def unnamed.Odd.loop_538 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :538
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut value : Ptr := t5
    let inside : Ptr ← alloc 200 -- :540
    let outer : Ptr ← alloc 200 -- :541
    let own : Ptr ← alloc size_of_unnamed_Fields -- :542
    unnamed.Fields.Fields_43_2 own
    let t6 : Ptr ← alloc 8 -- :543
    store t6 value
    let t7 : Int32 ← Library.snprintf inside (200 : UInt64) (Ptr.to 65 0) t6
    unnamed.Wrap outer (200 : UInt64) (Ptr.to 37 0) inside -- :544
    let t8 : Ptr := outer -- :545
    store (own +ₚ at_unnamed_Fields_outer) t8
    let t9 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :546
    let t10 : Int8 := (cast Int8 (0 : Int32))
    store t9 t10
    let t11 : Ptr ← unnamed.Certificate outside own -- :547
    let mut certificate : Ptr := t11
    unnamed.S outside value -- :548
    unnamed.N outside (cast Int64 (certificate != Ptr.null)) -- :549
    outside.openssl.X509_free certificate -- :550
    outside.openssl.ERR_clear_error -- :551
    let other : Ptr ← alloc size_of_unnamed_Fields -- :552
    unnamed.Fields.Fields_43_2 other
    let pair : Ptr ← alloc 200 -- :553
    let t12 : Ptr ← alloc 8 -- :554
    store t12 value
    let t13 : Int32 ← Library.snprintf inside (200 : UInt64) (Ptr.to 66 0) t12
    unnamed.Wrap pair (200 : UInt64) (Ptr.to 37 0) inside -- :555
    unnamed.Wrap outer (200 : UInt64) (Ptr.to 67 0) pair -- :556
    let t14 : Ptr := outer -- :557
    store (other +ₚ at_unnamed_Fields_subject) t14
    let t15 : Ptr ← unnamed.Certificate outside other -- :558
    let t16 : Ptr := t15
    certificate := t16
    unnamed.N outside (cast Int64 (certificate != Ptr.null)) -- :559
    outside.openssl.X509_free certificate -- :560
    unnamed.Line outside -- :561
    let t17 : Ptr ← alloc size_of_std_initializer_list -- :563
    let t18 : Ptr ← alloc 40
    store t18 (Ptr.to 49 0)
    store (t18 +ₚ 8) (Ptr.to 56 0)
    store (t18 +ₚ 16) (Ptr.to 57 0)
    store (t18 +ₚ 24) (Ptr.to 61 0)
    store (t18 +ₚ 32) (Ptr.to 64 0)
    store t17 t18
    store (t17 +ₚ 8) (5 : UInt64)
    let range2 : Ptr := t17
    let t19 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t19
    let t20 : Ptr ← std.initializer_list.end_ range2
    let mut end2 : Ptr := t20
    let loop_563 : Ptr ← unnamed.Odd.loop_563 outside value begin2 end2 -- :563
    begin2 := loop_563
    unnamed.End outside -- :565
    let t26 : Ptr := begin1
    let t27 : Ptr ← forward t26 1 8
    let t28 : Ptr := t27
    begin1 := t28
  return begin1

/-- `(anonymous namespace)::Odd`, openssl/certificate_parts.cc:537 -/
def unnamed.Odd (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :538
  let t2 : Ptr ← alloc 208
  store t2 (Ptr.to 39 0)
  store (t2 +ₚ 8) (Ptr.to 40 0)
  store (t2 +ₚ 16) (Ptr.to 41 0)
  store (t2 +ₚ 24) (Ptr.to 42 0)
  store (t2 +ₚ 32) (Ptr.to 43 0)
  store (t2 +ₚ 40) (Ptr.to 44 0)
  store (t2 +ₚ 48) (Ptr.to 45 0)
  store (t2 +ₚ 56) (Ptr.to 46 0)
  store (t2 +ₚ 64) (Ptr.to 47 0)
  store (t2 +ₚ 72) (Ptr.to 48 0)
  store (t2 +ₚ 80) (Ptr.to 49 0)
  store (t2 +ₚ 88) (Ptr.to 50 0)
  store (t2 +ₚ 96) (Ptr.to 51 0)
  store (t2 +ₚ 104) (Ptr.to 52 0)
  store (t2 +ₚ 112) (Ptr.to 53 0)
  store (t2 +ₚ 120) (Ptr.to 54 0)
  store (t2 +ₚ 128) (Ptr.to 55 0)
  store (t2 +ₚ 136) (Ptr.to 56 0)
  store (t2 +ₚ 144) (Ptr.to 57 0)
  store (t2 +ₚ 152) (Ptr.to 58 0)
  store (t2 +ₚ 160) (Ptr.to 59 0)
  store (t2 +ₚ 168) (Ptr.to 60 0)
  store (t2 +ₚ 176) (Ptr.to 61 0)
  store (t2 +ₚ 184) (Ptr.to 62 0)
  store (t2 +ₚ 192) (Ptr.to 63 0)
  store (t2 +ₚ 200) (Ptr.to 64 0)
  store t1 t2
  store (t1 +ₚ 8) (26 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_538 : Ptr ← unnamed.Odd.loop_538 outside begin1 end1 -- :538
  begin1 := loop_538
  return ()

/-- `(anonymous namespace)::Pieces`, openssl/certificate_parts.cc:570 -/
def unnamed.Pieces (outside : Outside) : M Unit := do
  let own : Ptr ← alloc size_of_unnamed_Fields -- :571
  unnamed.Fields.Fields_43_2 own
  let t1 : Ptr := (Ptr.to 38 0) -- :572
  store (own +ₚ at_unnamed_Fields_signature) t1
  let t2 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :573
  let t3 : Int8 := (cast Int8 (0 : Int32))
  store t2 t3
  let t4 : Ptr ← unnamed.Certificate outside own -- :574
  let mut certificate : Ptr := t4
  unnamed.N outside (cast Int64 (certificate != Ptr.null)) -- :575
  let bits : Ptr ← alloc 8 -- :576
  store bits Ptr.null
  outside.openssl.X509_get0_signature bits Ptr.null certificate -- :577
  let t5 : Ptr ← load Ptr bits -- :578
  unnamed.Text outside t5
  unnamed.Line outside -- :579
  unnamed.End outside -- :580
  outside.openssl.X509_free certificate -- :581

/-- `(anonymous namespace)::Streams`, openssl/certificate_parts.cc:454 -/
def unnamed.Streams (outside : Outside) : M Unit := do
  let own : Ptr ← alloc size_of_unnamed_Fields -- :455
  unnamed.Fields.Fields_43_2 own
  unnamed.Make own -- :456
  let t1 : Ptr ← alloc size_of_std_initializer_list_int -- :457
  let t2 : Ptr ← alloc 20
  let t3 : Int32 ← load Int32 (Ptr.to 1 0)
  store t2 t3
  let t4 : Int32 ← load Int32 (Ptr.to 1 0)
  let t5 : Int32 ← sub t4 (1 : Int32)
  store (t2 +ₚ 4) t5
  store (t2 +ₚ 8) (2 : Int32)
  store (t2 +ₚ 12) (1 : Int32)
  store (t2 +ₚ 16) (0 : Int32)
  store t1 t2
  store (t1 +ₚ 8) (5 : UInt64)
  let range1 : Ptr := t1
  let t6 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t6
  let t7 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t7
  let loop_457 : Ptr ← unnamed.Streams.loop_457 outside begin1 end1 -- :457
  begin1 := loop_457
  let t17 : Ptr ← outside.openssl.BIO_s_mem -- :468
  let t18 : Ptr ← outside.openssl.BIO_new t17
  let mut bio' : Ptr := t18
  let p : Ptr ← alloc 8 -- :469
  store p (Ptr.to 0 0)
  let t19 : Int32 ← load Int32 (Ptr.to 1 0) -- :470
  let t20 : Ptr ← outside.openssl.d2i_X509 Ptr.null p (cast Int64 t19)
  let mut first : Ptr := t20
  let t21 : Ptr := (Ptr.to 79 0) -- :471
  store (own +ₚ at_unnamed_Fields_serial) t21
  unnamed.Make own -- :472
  let t22 : Ptr := (Ptr.to 0 0) -- :473
  store p t22
  let t23 : Int32 ← load Int32 (Ptr.to 1 0) -- :474
  let t24 : Ptr ← outside.openssl.d2i_X509 Ptr.null p (cast Int64 t23)
  let mut second : Ptr := t24
  let t25 : Int32 ← outside.openssl.i2d_X509_bio bio' first -- :475
  unnamed.N outside (cast Int64 t25)
  let from_476 : Unit ← unnamed.Streams.from_476 outside bio' first second -- :476
  return from_476

/-- `(anonymous namespace)::Purposes`, openssl/certificate_parts.cc:102 -/
def unnamed.Purposes (outside : Outside) (what : Ptr) : M Unit := do
  let mut what' : Ptr := what
  let own : Ptr ← alloc size_of_unnamed_Fields -- :103
  unnamed.Fields.Fields_43_2 own
  let t1 : Ptr ← unnamed.Certificate outside own -- :104
  let mut certificate : Ptr := t1
  unnamed.S outside what' -- :105
  let critical : Ptr ← alloc 4 -- :106
  store critical (7 : Int32)
  let t2 : Ptr ← outside.openssl.X509_get_ext_d2i certificate (126 : Int32) critical Ptr.null -- :107
  let mut all : Ptr := t2
  let t3 : Int32 ← load Int32 critical -- :108
  unnamed.N outside (cast Int64 t3)
  unnamed.N outside (cast Int64 (all != Ptr.null)) -- :109
  unnamed.Line outside -- :110
  if (all != Ptr.null) then -- :111
    unnamed.Purposes.part_112 outside what' all -- :112
  unnamed.Rest outside what' -- :117
  outside.openssl.X509_free certificate -- :118

/-- `(anonymous namespace)::Usages`, openssl/certificate_parts.cc:120 -/
def unnamed.Usages (outside : Outside) : M Unit := do
  let t1 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :121
  let t2 : Int8 := (cast Int8 (0 : Int32))
  store t1 t2
  unnamed.Purposes outside (Ptr.to 169 0) -- :122
  let t3 : Ptr ← k.kConstraints -- :123
  let t4 : Ptr ← k.kCritical
  unnamed.Extend t3 t4 (Ptr.to 19 0)
  unnamed.Purposes outside (Ptr.to 170 0) -- :124
  let t5 : Ptr ← k.kExtendedUsage -- :125
  unnamed.Extend t5 (Ptr.to 109 0) (Ptr.to 172 0)
  unnamed.Purposes outside (Ptr.to 173 0) -- :126
  let t6 : Ptr ← k.kExtendedUsage -- :127
  let t7 : Ptr ← k.kCritical
  unnamed.Extend t6 t7 (Ptr.to 174 0)
  unnamed.Purposes outside (Ptr.to 175 0) -- :128
  let t8 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :129
  let t9 : Int8 := (cast Int8 (0 : Int32))
  store t8 t9
  let t10 : Ptr ← k.kExtendedUsage -- :130
  let t11 : Ptr ← k.kCritical
  unnamed.Extend t10 t11 (Ptr.to 176 0)
  unnamed.Purposes outside (Ptr.to 177 0) -- :131
  let t12 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :133
  let t13 : Int8 := (cast Int8 (0 : Int32))
  store t12 t13
  let t14 : Ptr ← k.kExtendedUsage -- :134
  unnamed.Extend t14 (Ptr.to 109 0) (Ptr.to 19 0)
  unnamed.Purposes outside (Ptr.to 18 0) -- :135
  let t15 : Ptr ← forward (Ptr.to 2 0) (toInt (0 : Int32)) 1 -- :136
  let t16 : Int8 := (cast Int8 (0 : Int32))
  store t15 t16
  let t17 : Ptr ← k.kExtendedUsage -- :137
  let t18 : Ptr ← k.kCritical
  unnamed.Extend t17 t18 (Ptr.to 162 0)
  unnamed.Purposes outside (Ptr.to 163 0) -- :138

/-- `(anonymous namespace)::Values`, openssl/certificate_parts.cc:612 -/
def unnamed.Values (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :613
  let t2 : Ptr ← alloc 64
  store t2 (Ptr.to 22 0)
  store (t2 +ₚ 8) (Ptr.to 23 0)
  store (t2 +ₚ 16) (Ptr.to 24 0)
  store (t2 +ₚ 24) (Ptr.to 25 0)
  store (t2 +ₚ 32) (Ptr.to 26 0)
  store (t2 +ₚ 40) (Ptr.to 27 0)
  store (t2 +ₚ 48) (Ptr.to 28 0)
  store (t2 +ₚ 56) (Ptr.to 29 0)
  store t1 t2
  store (t1 +ₚ 8) (8 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_613 : Ptr ← unnamed.Values.loop_613 outside begin1 end1 -- :613
  begin1 := loop_613
  let own : Ptr ← alloc size_of_unnamed_Fields -- :627
  unnamed.Fields.Fields_43_2 own
  let t16 : Ptr := (Ptr.to 30 0) -- :628
  store (own +ₚ at_unnamed_Fields_inner) t16
  let t17 : Ptr ← load Ptr (own +ₚ at_unnamed_Fields_inner) -- :629
  let t18 : Ptr := t17
  store (own +ₚ at_unnamed_Fields_outer) t18
  unnamed.Make own -- :630
  let t19 : Ptr ← forward (Ptr.to 0 0) (toInt (1 : Int32)) 1 -- :631
  let t20 : UInt8 ← load UInt8 t19
  let mut t21 : Int32 := (default : Int32)
  if (decide ((cast Int32 t20) < (128 : Int32))) then
    t21 := (2 : Int32)
  else
    let t22 : Ptr ← forward (Ptr.to 0 0) (toInt (1 : Int32)) 1
    let t23 : UInt8 ← load UInt8 t22
    t21 := (if ((cast Int32 t23) == (129 : Int32)) then (3 : Int32) else (4 : Int32))
  let t25 : Int32 := t21
  let mut header : Int32 := t25
  let from_632 : Unit ← unnamed.Values.from_632 outside header -- :632
  return from_632

/-- `calls`, openssl/certificate_parts.cc:649 -/
def calls_2 (outside : Outside) : M Unit := do
  unnamed.AllAlternatives outside -- :650
  unnamed.Usages outside -- :651
  unnamed.Access outside (Ptr.to 14 0) (Ptr.to 15 0) -- :652
  unnamed.Access outside (Ptr.to 16 0) (Ptr.to 17 0) -- :653
  unnamed.Access outside (Ptr.to 18 0) (Ptr.to 19 0) -- :654
  unnamed.Access outside (Ptr.to 20 0) (Ptr.to 21 0) -- :655
  unnamed.Authorities outside -- :656
  unnamed.Issuers outside -- :657
  unnamed.Anything outside -- :658
  unnamed.Headers outside -- :659
  unnamed.Integers outside -- :660
  unnamed.Algorithms outside -- :661
  unnamed.Rows outside -- :662
  unnamed.Streams outside -- :663
  unnamed.Places outside -- :664
  unnamed.Limits outside -- :665
  unnamed.Results outside -- :666
  unnamed.Letters outside -- :667
  unnamed.MoreLetters outside -- :668
  unnamed.Values outside -- :669
  unnamed.Odd outside -- :670
  unnamed.Pieces outside -- :671
  unnamed.Long outside -- :672

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32_Int32_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Int32) (a2 : Int32) (a3 : Ptr) : M Int32 := do
  if f == Ptr.code 0 then
    return (← unnamed.Nothing a0 a1 a2 a3)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32_Int32_Ptr_Int32 f a0 a1 a2 a3)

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
    ACCESS_DESCRIPTION_free := openssl.ACCESS_DESCRIPTION_free
    ASN1_INTEGER_new := openssl.ASN1_INTEGER_new
    ASN1_INTEGER_set_int64 := openssl.ASN1_INTEGER_set_int64
    ASN1_INTEGER_to_BN := openssl.ASN1_INTEGER_to_BN
    ASN1_OBJECT_free := openssl.ASN1_OBJECT_free
    ASN1_STRING_free := openssl.ASN1_STRING_free
    ASN1_STRING_get0_data := openssl.ASN1_STRING_get0_data
    ASN1_STRING_length := openssl.ASN1_STRING_length
    ASN1_STRING_type := openssl.ASN1_STRING_type
    ASN1_TYPE_free := openssl.ASN1_TYPE_free
    ASN1_TYPE_get := openssl.ASN1_TYPE_get
    ASN1_TYPE_new := openssl.ASN1_TYPE_new
    ASN1_TYPE_set1 := openssl.ASN1_TYPE_set1
    ASN1_get_object := openssl.ASN1_get_object
    ASN1_item_pack := openssl.ASN1_item_pack
    BIO_ctrl := openssl.BIO_ctrl
    BIO_free_all := openssl.BIO_free_all
    BIO_new := openssl.BIO_new
    BIO_s_mem := openssl.BIO_s_mem
    BIO_write := openssl.BIO_write
    BN_bn2hex := openssl.BN_bn2hex
    BN_free := openssl.BN_free
    CRYPTO_free := openssl.CRYPTO_free
    ERR_clear_error := openssl.ERR_clear_error
    ERR_print_errors_cb := openssl.ERR_print_errors_cb
    EVP_sha1 := openssl.EVP_sha1
    EVP_sha256 := openssl.EVP_sha256
    EVP_sha512 := openssl.EVP_sha512
    GENERAL_NAME_free := openssl.GENERAL_NAME_free
    OBJ_length := openssl.OBJ_length
    OBJ_nid2obj := openssl.OBJ_nid2obj
    OBJ_obj2txt := openssl.OBJ_obj2txt
    OPENSSL_sk_num := openssl.OPENSSL_sk_num
    OPENSSL_sk_pop_free := openssl.OPENSSL_sk_pop_free
    OPENSSL_sk_value := openssl.OPENSSL_sk_value
    PEM_read_bio_X509 := openssl.PEM_read_bio_X509
    PEM_write_bio_X509 := openssl.PEM_write_bio_X509
    RSA_PSS_PARAMS_free := openssl.RSA_PSS_PARAMS_free
    RSA_PSS_PARAMS_it := openssl.RSA_PSS_PARAMS_it
    RSA_PSS_PARAMS_new := openssl.RSA_PSS_PARAMS_new
    X509V3_EXT_d2i := openssl.X509V3_EXT_d2i
    X509_ALGOR_free := openssl.X509_ALGOR_free
    X509_ALGOR_get0 := openssl.X509_ALGOR_get0
    X509_ALGOR_it := openssl.X509_ALGOR_it
    X509_ALGOR_new := openssl.X509_ALGOR_new
    X509_ALGOR_set0 := openssl.X509_ALGOR_set0
    X509_ALGOR_set_md := openssl.X509_ALGOR_set_md
    X509_NAME_entry_count := openssl.X509_NAME_entry_count
    X509_check_ca := openssl.X509_check_ca
    X509_check_issued := openssl.X509_check_issued
    X509_cmp := openssl.X509_cmp
    X509_free := openssl.X509_free
    X509_get0_signature := openssl.X509_get0_signature
    X509_get_default_cert_dir := openssl.X509_get_default_cert_dir
    X509_get_default_cert_dir_env := openssl.X509_get_default_cert_dir_env
    X509_get_default_cert_file := openssl.X509_get_default_cert_file
    X509_get_default_cert_file_env := openssl.X509_get_default_cert_file_env
    X509_get_ext := openssl.X509_get_ext
    X509_get_ext_d2i := openssl.X509_get_ext_d2i
    X509_verify_cert_error_string := openssl.X509_verify_cert_error_string
    d2i_ASN1_SEQUENCE_ANY := openssl.d2i_ASN1_SEQUENCE_ANY
    d2i_X509 := openssl.d2i_X509
    d2i_X509_bio := openssl.d2i_X509_bio
    i2d_ASN1_TYPE := openssl.i2d_ASN1_TYPE
    i2d_X509_bio := openssl.i2d_X509_bio }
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
  " other-name 1",
  " 1 0 7 1.2.3.4 12 12 1 78",
  " other-name-ia5 1",
  " 1 0 7 1.2.3.4 22 22 1 78",
  " other-name-octets 1",
  " 1 0 7 1.2.3.4 4",
  " mail 1",
  " 1 1 22 1 6d",
  " host 1",
  " 1 2 22 1 68",
  " x400 1",
  " 1 3",
  " x400-without-anything 1",
  "",
  " directory 1",
  " 1 4 1",
  " edi-party 1",
  " 1 5",
  " uri 1",
  " 1 6 22 1 75",
  " address 1",
  " 1 7 4 4 7f000001",
  " registered 1",
  " 1 8 7 1.2.3.4",
  " several 1",
  " 3 2 22 1 68 2 22 1 69 7 4 1 7f",
  " none 1",
  "",
  " no-form 0",
  " (0680008F Type=GENERAL_NAME) (0688010A)",
  " no-ia5 1",
  "",
  " no-sequence 0",
  " (068000A8) (0688010A)",
  " cut 0",
  " (0680009B) (06800066) (0688010A)",
  " more-behind 1",
  "",
  " no-extensions -1 0",
  "",
  " another-one -1 0",
  "",
  " one 0 1",
  " 1 17 1.3.6.1.5.5.7.3.1",
  " twice -2 0",
  "",
  " critical 1 1",
  " 3 17 1.3.6.1.5.5.7.3.1 7 1.2.3.4 5 1.2.3",
  " none 0 1",
  "",
  " broken 1 0",
  " (0680007B) (06800066) (0688010A)",
  " one-way 1",
  " 1 18 1.3.6.1.5.5.7.48.1 6 22 3 783a79",
  " two-ways 1",
  " 2 18 1.3.6.1.5.5.7.48.1 6 22 0 18 1.3.6.1.5.5.7.48.2 6 22 1 78",
  " none 1",
  "",
  " no-sequence 0",
  " (068000A8) (0688010A)",
  " nothing 0",
  "",
  " ca 1",
  "",
  " ca-that-signs-no-certificates 0",
  "",
  " ca-that-signs-certificates 1",
  "",
  " no-ca 0",
  "",
  " usage-alone 4",
  "",
  " netscape 5",
  "",
  " netscape-client 0",
  "",
  " broken 0",
  " (1100009E)",
  " usage-of-nothing 0",
  " (1100009E)",
  " version-1-of-another-issuer 0",
  "",
  " version-1-of-itself 3",
  "",
  " its-issuer 0",
  "",
  " another-name 29",
  "",
  " the-same-name-otherwise 0",
  "",
  " the-same-key 0",
  "",
  " another-key 30",
  "",
  " a-key-that-the-issuer-has-not 0",
  "",
  " the-same-number 0",
  "",
  " another-number 31",
  "",
  " may-sign 0",
  "",
  " may-not-sign 32",
  "",
  " another-algorithm 77",
  "",
  " an-algorithm-that-nobody-knows 76",
  "",
  " none -1",
  " 0500 5 1 5 2 2 2 0500",
  " 0101ff 1 1 1 3 3 3 0101ff",
  " 010100 1 1 1 3 3 3 010100",
  " 020105 2 1 2 3 3 3 020105",
  " 0201ff 2 1 2 3 3 3 0201ff",
  " 02020080 2 1 2 4 4 4 02020080",
  " 06032a0305 6 1 6 5 5 5 06032a0305",
  " 0c0178 12 1 12 3 3 3 0c0178",
  " 040178 4 1 4 3 3 3 040178",
  " 0303040010 3 1 3 5 5 5 0303040010",
  " 3000 16 1 16 2 2 2 3000",
  " 3003020105 16 1 16 5 5 5 3003020105",
  " 3103020105 17 1 17 5 5 5 3103020105",
  " a003020105 -3 1 -3 5 5 5 a003020105",
  " 800178 -3 1 -3 3 3 3 800178",
  " 0a0105 10 1 10 3 3 3 0a0105",
  " 1e0400610062 30 1 30 6 6 6 1e0400610062",
  " 020105 1",
  " 0 1 2 0 2",
  " 3003020105 1",
  " 32 3 16 0 2",
  " 3080 1",
  " 33 0 16 0 2",
  " 0280 0",
  " 128 (0680007B)",
  " a10100 1",
  " 32 1 1 128 2",
  " 81810178 1",
  " 0 1 1 128 3",
  " 1f810100 1",
  " 0 0 129 0 4",
  " 5f1f0100 1",
  " 0 1 31 64 3",
  " df7f0100 1",
  " 0 1 127 192 3",
  " 3003 0",
  " 160 (0680009B)",
  " 30 0",
  " 128 (0680007B)",
  " 04820001aa 1",
  " 0 1 4 0 4",
  " 04850000000001aa 1",
  " 0 1 4 0 7",
  " 0484ffffffff 0",
  " 128 (0680009B)",
  " 04ff 0",
  " 128 (0680007B)",
  " 1f 0",
  " 128 (0680007B)",
  " 1 0",
  " 1 01",
  " 1 -01",
  " 1 7F",
  " 1 80",
  " 1 -80",
  " 1 0100",
  " 1 7FFFFFFFFFFFFFFF",
  " 1 -8000000000000000",
  " 1 13 300b06092a864886f70d01010a",
  " 1 15 300d06092a864886f70d0101080500",
  " 9 300706052b0e03021a",
  " 13 300b0609608648016503040201",
  " 13 300b0609608648016503040203",
  " 3000 1",
  " 2 0",
  " 300d310b3009060355040613025345 1",
  " 15 1 17",
  " 3006020105020106 1",
  " 8 2 2 2",
  " 31020500 0",
  " 0 (068000A8) (0688010A)",
  " 30 0",
  " 0 (0680007B) (06800066) (0688010A)",
  " 3003020105ff 1",
  " 5 1 2",
  " 258 1",
  " 0",
  " 257 0",
  " 0 (0680008E)",
  " 2 0",
  " 0 (0680008E)",
  " 1 0",
  " 0 (0680008E)",
  " 0 0",
  " 0 (0680008E)",
  " 1 1 516",
  " 1 258",
  " 0 0",
  " 2 0 (0680008E)",
  " 1 404 -----BEGIN CERTIFICATE----- MIH/MIHmoAMCAQICAQEwDQYJKoZIhvcNAQELBQAwLjELMAkGA1UEBhMCU0UxDjAM -----END CERTIFICATE----- 10 10",
  " 1 1",
  " 0",
  " 2 (0480006C Expecting: CERTIFICATE)",
  " /etc/ssl/cert.pem /etc/ssl/certs SSL_CERT_FILE SSL_CERT_DIR",
  " 2 3000",
  " 1 7 3005a203020120",
  " 1 24 3016a00f300d06096086480165030402010500a203020120",
  " 1 54 3034a00f300d06096086480165030402010500a11c301a06092a864886f70d010108300d06096086480165030402010500a203020120",
  " -1 unknown certificate verification error",
  " 0 ok",
  " 1 unspecified certificate verification error",
  " 2 unable to get issuer certificate",
  " 3 unable to get certificate CRL",
  " 4 unable to decrypt certificate's signature",
  " 5 unable to decrypt CRL's signature",
  " 6 unable to decode issuer public key",
  " 7 certificate signature failure",
  " 8 CRL signature failure",
  " 9 certificate is not yet valid",
  " 10 certificate has expired",
  " 11 CRL is not yet valid",
  " 12 CRL has expired",
  " 13 format error in certificate's notBefore field",
  " 14 format error in certificate's notAfter field",
  " 15 format error in CRL's lastUpdate field",
  " 16 format error in CRL's nextUpdate field",
  " 17 out of memory",
  " 18 self-signed certificate",
  " 19 self-signed certificate in certificate chain",
  " 20 unable to get local issuer certificate",
  " 21 unable to verify the first certificate",
  " 22 certificate chain too long",
  " 23 certificate revoked",
  " 24 issuer certificate doesn't have a public key",
  " 25 path length constraint exceeded",
  " 26 unsuitable certificate purpose",
  " 27 certificate not trusted",
  " 28 certificate rejected",
  " 29 subject issuer mismatch",
  " 30 authority and subject key identifier mismatch",
  " 31 authority and issuer serial number mismatch",
  " 32 key usage does not include certificate signing",
  " 33 unable to get CRL issuer certificate",
  " 34 unhandled critical extension",
  " 35 key usage does not include CRL signing",
  " 36 unhandled critical CRL extension",
  " 37 invalid non-CA certificate (has CA markings)",
  " 38 proxy path length constraint exceeded",
  " 39 key usage does not include digital signature",
  " 40 proxy certificates not allowed, please set the appropriate flag",
  " 41 invalid or inconsistent certificate extension",
  " 42 invalid or inconsistent certificate policy extension",
  " 43 no explicit policy",
  " 44 different CRL scope",
  " 45 unsupported extension feature",
  " 46 RFC 3779 resource not subset of parent's resources",
  " 47 permitted subtree violation",
  " 48 excluded subtree violation",
  " 49 name constraints minimum and maximum not supported",
  " 50 application verification failure",
  " 51 unsupported name constraint type",
  " 52 unsupported or invalid name constraint syntax",
  " 53 unsupported or invalid name syntax",
  " 54 CRL path validation error",
  " 55 path loop",
  " 56 Suite B: certificate version invalid",
  " 57 Suite B: invalid public key algorithm",
  " 58 Suite B: invalid ECC curve",
  " 59 Suite B: invalid signature algorithm",
  " 60 Suite B: curve not allowed for this LOS",
  " 61 Suite B: cannot sign P-384 with P-256",
  " 62 hostname mismatch",
  " 63 email address mismatch",
  " 64 IP address mismatch",
  " 65 no matching DANE TLSA records",
  " 66 EE certificate key too weak",
  " 67 CA certificate key too weak",
  " 68 CA signature digest algorithm too weak",
  " 69 invalid certificate verification context",
  " 70 issuer certificate lookup error",
  " 71 Certificate Transparency required, but no valid SCTs found",
  " 72 proxy subject name violation",
  " 73 OCSP verification needed",
  " 74 OCSP verification failed",
  " 75 OCSP unknown cert",
  " 76 Cannot find certificate signature algorithm",
  " 77 subject signature algorithm and issuer public key algorithm mismatch",
  " 78 cert info signature and signature algorithm mismatch",
  " 79 invalid CA certificate",
  " 80 Path length invalid for non-CA cert",
  " 81 Path length given without key usage keyCertSign",
  " 82 Key usage keyCertSign invalid for non-CA cert",
  " 83 Issuer name empty",
  " 84 Subject name empty",
  " 85 Missing Authority Key Identifier",
  " 86 Missing Subject Key Identifier",
  " 87 Empty Subject Alternative Name extension",
  " 88 Subject empty and Subject Alt Name extension not critical",
  " 89 Basic Constraints of CA cert not marked critical",
  " 90 Authority Key Identifier marked critical",
  " 91 Subject Key Identifier marked critical",
  " 92 CA cert does not include key usage extension",
  " 93 Using cert extension requires at least X509v3",
  " 94 Certificate public key has explicit ECC parameters",
  " 95 Raw public key untrusted, no trusted keys configured",
  " 96 unknown certificate verification error",
  " 97 unknown certificate verification error",
  " 98 unknown certificate verification error",
  " 99 unknown certificate verification error",
  " 0c02c3a9 29",
  "",
  " 1e0200e9 0",
  "",
  " 0c026669 29",
  "",
  " 0c02c3a9 29",
  "",
  " 0c0162 29",
  "",
  " 310d300b06035504030c04e182a041 0",
  "",
  " 310d300b06035504030c04efbfbd41 0",
  "",
  " 310b300906035504030c026162 29",
  "",
  " 31143008060355040b0c0142300806035504030c0141 0",
  "",
  " 310a300806035504030c0120 0",
  "",
  " 1f0100 0",
  " 0 (068000A8) (0688010A Type=X509)",
  " 1f81010178 0",
  " 0 (068000A8) (0688010A Type=X509)",
  " 1f8181818181810178 0",
  " 1 (0680007B)",
  " 04800000 0",
  " 2 (0680007B)",
  " 0489000000000000000001aa 0",
  " 10 (0680009B)",
  " 3080020101 0",
  " 0 (0680008E)",
  " 30800201010000ff 0",
  " 1 (068000A8) (0688010A Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 0000 0",
  " 0 (068000A8) (0688010A Type=X509)",
  " 1",
  " 0100 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 01020101 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 020a 0 0",
  " (0680009B) (06800066) (0688010A Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 02020001 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 0202ff80 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 0200 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 0a00 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 050100 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 0300 0 0",
  " (06800098) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 03020861 0 0",
  " (068000DC) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 030104 1 1",
  "",
  " 0600 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 060180 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 06022a80 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 06032a8001 0 0",
  " (0680008C Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 1e0161 0 0",
  " (068000D6) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 1c03000061 0 0",
  " (068000D7) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 2403040178 1 0",
  "",
  " 2c030c0178 1 1",
  "",
  " 2c03040178 1 1",
  "",
  " 23080302000103020002 1 1",
  "",
  " 2303040178 0 0",
  " (068000DC) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 23080302070103020002 1 1",
  "",
  " 28800000 1 1",
  "",
  " 1f8f8f8f8f7f00 0 0",
  " (0680007B) (06800066) (0688010A Type=ASN1_PRINTABLE) (0688010A Field=value, Type=X509_NAME_ENTRY) (0688010A) (0688010A) (0688010A Field=subject, Type=X509_CINF) (0688010A Field=cert_info, Type=X509)",
  " 2480248004017800000000 1 0",
  "",
  " 1 3 3 120034",
  "",
  " 1",
  " -1 590"]

/-- What a text gives for some calls, by the number of the line that they print (`crates/node-source/tests/openssl/certificate_parts.text`). -/
def by_text : List (Nat × String) := [
  (1, " other-name 1"),
  (2, " 1 0 7 1.2.3.4 12 12 1 78"),
  (3, " other-name-ia5 1"),
  (4, " 1 0 7 1.2.3.4 22 22 1 78"),
  (5, " other-name-octets 1"),
  (6, " 1 0 7 1.2.3.4 4"),
  (7, " mail 1"),
  (8, " 1 1 22 1 6d"),
  (9, " host 1"),
  (10, " 1 2 22 1 68"),
  (11, " x400 1"),
  (12, " 1 3"),
  (13, " x400-without-anything 0"),
  (15, " directory 1"),
  (16, " 1 4 1"),
  (17, " edi-party 1"),
  (18, " 1 5"),
  (19, " uri 1"),
  (20, " 1 6 22 1 75"),
  (21, " address 1"),
  (22, " 1 7 4 4 7f000001"),
  (23, " registered 1"),
  (24, " 1 8 7 1.2.3.4"),
  (25, " several 1"),
  (26, " 3 2 22 1 68 2 22 1 69 7 4 1 7f"),
  (27, " none 0"),
  (29, " no-form 0"),
  (31, " no-ia5 0"),
  (33, " no-sequence 0"),
  (35, " cut 0"),
  (37, " more-behind 0"),
  (39, " no-extensions -1 0"),
  (41, " another-one -1 0"),
  (43, " one 0 1"),
  (44, " 1 17 1.3.6.1.5.5.7.3.1"),
  (45, " twice -2 0"),
  (47, " critical 1 1"),
  (48, " 3 17 1.3.6.1.5.5.7.3.1 7 1.2.3.4 5 1.2.3"),
  (49, " none 0 0"),
  (51, " broken 1 0"),
  (53, " one-way 1"),
  (54, " 1 18 1.3.6.1.5.5.7.48.1 6 22 3 783a79"),
  (55, " two-ways 1"),
  (56, " 2 18 1.3.6.1.5.5.7.48.1 6 22 0 18 1.3.6.1.5.5.7.48.2 6 22 1 78"),
  (57, " none 0"),
  (59, " no-sequence 0"),
  (61, " nothing 0"),
  (63, " ca 1"),
  (65, " ca-that-signs-no-certificates 0"),
  (67, " ca-that-signs-certificates 1"),
  (69, " no-ca 0"),
  (71, " usage-alone 4"),
  (73, " netscape 5"),
  (75, " netscape-client 0"),
  (77, " broken 0"),
  (79, " usage-of-nothing 0"),
  (81, " version-1-of-another-issuer 0"),
  (83, " version-1-of-itself 3"),
  (85, " its-issuer 0"),
  (87, " another-name 29"),
  (89, " the-same-name-otherwise 0"),
  (91, " the-same-key 0"),
  (93, " another-key 30"),
  (95, " a-key-that-the-issuer-has-not 0"),
  (97, " the-same-number 0"),
  (99, " another-number 31"),
  (101, " may-sign 0"),
  (103, " may-not-sign 32"),
  (109, " none -1"),
  (110, " 0500 5 1 5 2 2 2 0500"),
  (111, " 0101ff 1 1 1 3 3 3 0101ff"),
  (112, " 010100 1 1 1 3 3 3 010100"),
  (113, " 020105 2 1 2 3 3 3 020105"),
  (114, " 0201ff 2 1 2 3 3 3 0201ff"),
  (115, " 02020080 2 1 2 4 4 4 02020080"),
  (116, " 06032a0305 6 1 6 5 5 5 06032a0305"),
  (117, " 0c0178 12 1 12 3 3 3 0c0178"),
  (118, " 040178 4 1 4 3 3 3 040178"),
  (119, " 0303040010 3 1 3 5 5 5 0303040010"),
  (120, " 3000 16 1 16 2 2 2 3000"),
  (121, " 3003020105 16 1 16 5 5 5 3003020105"),
  (122, " 3103020105 17 1 17 5 5 5 3103020105"),
  (123, " a003020105 -3 1 -3 5 5 5 a003020105"),
  (124, " 800178 -3 1 -3 3 3 3 800178"),
  (125, " 0a0105 10 1 10 3 3 3 0a0105"),
  (126, " 1e0400610062 30 1 30 6 6 6 1e0400610062"),
  (127, " 020105 1"),
  (128, " 0 1 2 0 2"),
  (129, " 3003020105 1"),
  (130, " 32 3 16 0 2"),
  (131, " 3080 1"),
  (133, " 0280 0"),
  (135, " a10100 1"),
  (136, " 32 1 1 128 2"),
  (137, " 81810178 1"),
  (138, " 0 1 1 128 3"),
  (139, " 1f810100 1"),
  (140, " 0 0 129 0 4"),
  (141, " 5f1f0100 1"),
  (142, " 0 1 31 64 3"),
  (143, " df7f0100 1"),
  (144, " 0 1 127 192 3"),
  (145, " 3003 0"),
  (147, " 30 0"),
  (149, " 04820001aa 1"),
  (150, " 0 1 4 0 4"),
  (151, " 04850000000001aa 1"),
  (152, " 0 1 4 0 7"),
  (153, " 0484ffffffff 0"),
  (155, " 04ff 0"),
  (157, " 1f 0"),
  (159, " 1 0"),
  (160, " 1 01"),
  (161, " 1 -01"),
  (162, " 1 7F"),
  (163, " 1 80"),
  (164, " 1 -80"),
  (165, " 1 0100"),
  (166, " 1 7FFFFFFFFFFFFFFF"),
  (167, " 1 -8000000000000000"),
  (168, " 1 13 300b06092a864886f70d01010a"),
  (169, " 1 15 300d06092a864886f70d0101080500"),
  (173, " 3000 1"),
  (174, " 2 0"),
  (175, " 300d310b3009060355040613025345 1"),
  (176, " 15 1 17"),
  (177, " 3006020105020106 1"),
  (178, " 8 2 2 2"),
  (179, " 31020500 0"),
  (181, " 30 0"),
  (183, " 3003020105ff 1"),
  (184, " 5 1 2"),
  (185, " 258 1"),
  (186, " 0"),
  (187, " 257 0"),
  (189, " 2 0"),
  (191, " 1 0"),
  (193, " 0 0"),
  (195, " 1 1 516"),
  (196, " 1 258"),
  (197, " 0 0"),
  (200, " 1 1"),
  (201, " 0"),
  (204, " 2 3000"),
  (205, " 1 7 3005a203020120"),
  (206, " 1 24 3016a00f300d06096086480165030402010500a203020120"),
  (207, " 1 54 3034a00f300d06096086480165030402010500a11c301a06092a864886f70d010108300d06096086480165030402010500a203020120"),
  (309, " 0c02c3a9 0"),
  (311, " 1e0200e9 0"),
  (313, " 0c026669 0"),
  (315, " 0c02c3a9 0"),
  (317, " 0c0162 29"),
  (319, " 310d300b06035504030c04e182a041 0"),
  (321, " 310d300b06035504030c04efbfbd41 29"),
  (323, " 310b300906035504030c026162 0"),
  (325, " 31143008060355040b0c0142300806035504030c0141 0"),
  (327, " 310a300806035504030c0120 0"),
  (329, " 1f0100 0"),
  (331, " 1f81010178 0"),
  (333, " 1f8181818181810178 0"),
  (335, " 04800000 0"),
  (337, " 0489000000000000000001aa 0"),
  (339, " 3080020101 0"),
  (341, " 30800201010000ff 0"),
  (343, " 0000 0"),
  (345, " 1"),
  (346, " 0100 0 0"),
  (348, " 01020101 0 0"),
  (350, " 020a 0 0"),
  (352, " 02020001 0 0"),
  (354, " 0202ff80 0 0"),
  (356, " 0200 0 0"),
  (358, " 0a00 0 0"),
  (360, " 050100 0 0"),
  (362, " 0300 0 0"),
  (364, " 03020861 0 0"),
  (366, " 030104 0 0"),
  (368, " 0600 0 0"),
  (370, " 060180 0 0"),
  (372, " 06022a80 0 0"),
  (374, " 06032a8001 0 0"),
  (376, " 1e0161 0 0"),
  (378, " 1c03000061 0 0"),
  (380, " 2403040178 1 1"),
  (382, " 2c030c0178 0 0"),
  (384, " 2c03040178 1 1"),
  (386, " 23080302000103020002 1 1"),
  (388, " 2303040178 0 0"),
  (390, " 23080302070103020002 0 0"),
  (396, " 2480248004017800000000 1 1"),
  (398, " 1 3 2 1234"),
  (400, " 1")]

def wanted : List String := released.mapIdx fun i line => (by_text.lookup (i + 1)).getD line

/-- spec 021 FR25: what the same calls print here is what they print in the release, but for the lines that a text gives otherwise (DEC-15). -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.CertificatePartsTest
