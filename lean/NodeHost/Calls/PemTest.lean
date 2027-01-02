import NodeHost.Printed

/-! `crates/node-source/tests/openssl/pem.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.PemTest

open Node.Cpp

section
variable [Surroundings]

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
  /-- `BIO_meth_new` -/
  BIO_meth_new : Int32 → Ptr → M Ptr
  /-- `BIO_meth_set_create` -/
  BIO_meth_set_create : Ptr → Ptr → M Int32
  /-- `BIO_meth_set_gets` -/
  BIO_meth_set_gets : Ptr → Ptr → M Int32
  /-- `BIO_new` -/
  BIO_new : Ptr → M Ptr
  /-- `BIO_new_file` -/
  BIO_new_file : Ptr → Ptr → M Ptr
  /-- `BIO_new_mem_buf` -/
  BIO_new_mem_buf : Ptr → Int32 → M Ptr
  /-- `BIO_set_init` -/
  BIO_set_init : Ptr → Int32 → M Unit
  /-- `BIO_write` -/
  BIO_write : Ptr → Ptr → Int32 → M Int32
  /-- `CRYPTO_free` -/
  CRYPTO_free : Ptr → Ptr → Int32 → M Unit
  /-- `ERR_clear_error` -/
  ERR_clear_error : M Unit
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit
  /-- `PEM_bytes_read_bio` -/
  PEM_bytes_read_bio : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → M Int32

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

/--  -/
def data_24 : Object := Node.Cpp.numbers 94 1 [120, 13, 10, 45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 10, 65, 65, 69, 67, 13, 10, 65, 119, 81, 70, 13, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 13, 10, 45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 10, 66, 103, 99, 73, 13, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 13, 10, 0]

/--  -/
def data_25 : Object := Node.Cpp.numbers 145 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 10, 80, 114, 111, 99, 45, 84, 121, 112, 101, 58, 32, 52, 44, 69, 78, 67, 82, 89, 80, 84, 69, 68, 13, 10, 68, 69, 75, 45, 73, 110, 102, 111, 58, 32, 65, 69, 83, 45, 49, 50, 56, 45, 67, 66, 67, 44, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 13, 10, 13, 10, 111, 117, 121, 120, 47, 82, 86, 67, 87, 110, 47, 120, 71, 50, 90, 106, 50, 100, 88, 87, 56, 103, 61, 61, 13, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 13, 10, 0]

/--  -/
def data_26 : Object := Node.Cpp.numbers 63 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 10, 65, 65, 69, 67, 13, 10, 75, 101, 121, 58, 32, 118, 97, 108, 117, 101, 13, 10, 13, 10, 65, 119, 81, 70, 13, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 13, 10, 0]

/--  -/
def data_32 : Object := Node.Cpp.numbers 79 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 65, 65, 69, 67, 13, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 13, 45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 65, 119, 81, 70, 13, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 13, 0]

/--  -/
def data_63 : Object := Node.Cpp.numbers 80 1 [80, 114, 111, 99, 45, 84, 121, 112, 101, 58, 32, 52, 44, 69, 78, 67, 82, 89, 80, 84, 69, 68, 13, 10, 68, 69, 75, 45, 73, 110, 102, 111, 58, 32, 65, 69, 83, 45, 49, 50, 56, 45, 67, 66, 67, 44, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 13, 0]

/--  -/
def data_178 : Object := Node.Cpp.numbers 81 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 0, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 69, 67, 0, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0]

/--  -/
def data_191 : Object := Node.Cpp.numbers 82 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 239, 187, 191, 45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 119, 81, 70, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0]

/-- The places from 0 on. -/
def cells_0 : List Object := [
  Node.Cpp.zeros 3000,
  Node.Cpp.zeros 8,
  Node.Cpp.zeros 4,
  Node.Cpp.text 1 "                    ",
  Node.Cpp.text 1 "\n",
  Node.Cpp.numbers 3 1 [13, 10, 0],
  Node.Cpp.numbers 2 1 [13, 0],
  Node.Cpp.text 1 "-----BEGIN -----%sAAEC%.*s%s-----END -----%smore",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 "crates/node-source/tests/openssl/pem.cc",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC 00112233445566778899AABBCCDDEEFF",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC;00112233445566778899AABBCCDDEEFF",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-ECB x",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTEDLY\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED x\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF",
  Node.Cpp.text 1 "-----BEGIN A-----\n%s\n\nouyx/RVCWn/xG2Zj2dXW8g==\n-----END A-----\n",
  Node.Cpp.text 1 "secret",
  Node.Cpp.text 1 "A",
  Node.Cpp.text 1 "gGlVC/sfig2dX+tIPsLgrs13p9rn0vBSs16wHIDsvmUkUtVK0NRdJAjg2rdnret+Va4rOffPh69dNrcA58xV4w==",
  Node.Cpp.text 1 "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF\n\n%.*s\n%s%s-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n\nAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n\nAAEC\nAAECAwQF\n-----END A-----\n",
  Node.Cpp.text 1 "ours",
  Node.Cpp.text 1 "x\n-----BEGIN A-----\nAAEC\nAwQF\n-----END A-----\n-----BEGIN A-----\nBgcI\n-----END A-----\n",
  data_24,
  data_25,
  data_26,
  Node.Cpp.text 1 "x%s-----BEGIN A-----%sAAEC%s-----END A-----%s-----BEGIN A-----%sAwQF%s-----END A-----%smore",
  Node.Cpp.text 1 "pem",
  Node.Cpp.text 1 "w",
  Node.Cpp.text 1 "r",
  Node.Cpp.text 1 "%s-----BEGIN %s-----%sAAEC%s-----END %s-----%s-----BEGIN %s-----%sAwQF%s-----END %s-----%smore",
  data_32,
  Node.Cpp.numbers 44 1 [120, 13, 45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 65, 65, 69, 67, 13, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 13, 120, 13, 0],
  Node.Cpp.numbers 42 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 195, 169, 10, 65, 65, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.numbers 42 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 195, 169, 10, 0],
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----BEGIN B-----\nAwQF\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nKey: value\n\n\nAAEC\n-----END A-----\n",
  Node.Cpp.numbers 20 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 10, 0],
  Node.Cpp.numbers 26 1 [13, 10, 65, 65, 69, 67, 13, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 13, 10, 0],
  Node.Cpp.text 1 "rsa PRIVATE KEY",
  Node.Cpp.text 1 "Ec PRIVATE KEY",
  Node.Cpp.text 1 "RSA private key",
  Node.Cpp.text 1 "-----BEGIN %s-----\nAAEC\n-----END %s-----\n",
  Node.Cpp.text 1 "ANY PRIVATE KEY",
  Node.Cpp.text 1 "Secret",
  Node.Cpp.text 1 "ouyx/RVCWn/xG2Zj2dXW8g==",
  Node.Cpp.text 1 "XsjrtFV0w4TDIb6h8Va98g==",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: aes-128-cbc,00112233445566778899aabbccddeeff",
  Node.Cpp.text 1 "Proc-Type:4,ENCRYPTED\nDEK-Info:AES-128-CBC,00112233445566778899AABBCCDDEEFF",
  Node.Cpp.text 1 "Proc-Type: 4, ENCRYPTED \nDEK-Info: AES-128-CBC ,00112233445566778899AABBCCDDEEFF",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC, 00112233445566778899AABBCCDDEEFF",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF00",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEE",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFG",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-129-CBC,00112233445566778899AABBCCDDEEFF",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-ECB,00112233445566778899AABBCCDDEEFF",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-ECB",
  Node.Cpp.text 1 "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF\nMore: value",
  Node.Cpp.text 1 "Key: value\nProc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF",
  data_63,
  Node.Cpp.text 1 "-----BEGIN A-----\n%s\n\n%s\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\nDEK-Info: DES-EDE3-CBC,0011223344556677\n\n%s\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF\n\n%s\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nKey: value\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nKey: value\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n\nKey: value\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n:\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\nDEK-Info: none\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nProc-Type: 4,MIC-ONLY\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nProc-Type: 5,ENCRYPTED\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nProc-Type: 4;ENCRYPTED\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\nDEK-Inf: AES-128-CBC\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "CERTIFICATE",
  Node.Cpp.text 1 "X509 CERTIFICATE",
  Node.Cpp.text 1 "X.509 CERTIFICATE",
  Node.Cpp.text 1 "TRUSTED CERTIFICATE",
  Node.Cpp.text 1 "CERTIFICATE REQUEST",
  Node.Cpp.text 1 "NEW CERTIFICATE REQUEST",
  Node.Cpp.text 1 "X509 CRL",
  Node.Cpp.text 1 "CRL",
  Node.Cpp.text 1 "PKCS7",
  Node.Cpp.text 1 "PKCS #7 SIGNED DATA",
  Node.Cpp.text 1 "CERTIFICATE CHAIN",
  Node.Cpp.text 1 "CMS",
  Node.Cpp.text 1 "PRIVATE KEY",
  Node.Cpp.text 1 "ENCRYPTED PRIVATE KEY",
  Node.Cpp.text 1 "RSA PRIVATE KEY",
  Node.Cpp.text 1 "EC PRIVATE KEY",
  Node.Cpp.text 1 "DSA PRIVATE KEY",
  Node.Cpp.text 1 "DH PRIVATE KEY",
  Node.Cpp.text 1 "ED25519 PRIVATE KEY",
  Node.Cpp.text 1 "X PRIVATE KEY",
  Node.Cpp.text 1 "PUBLIC KEY",
  Node.Cpp.text 1 "RSA PUBLIC KEY",
  Node.Cpp.text 1 "PARAMETERS",
  Node.Cpp.text 1 "EC PARAMETERS",
  Node.Cpp.text 1 "DSA PARAMETERS",
  Node.Cpp.text 1 "DH PARAMETERS",
  Node.Cpp.text 1 "X9.42 DH PARAMETERS",
  Node.Cpp.text 1 "RSA PARAMETERS",
  Node.Cpp.text 1 ":",
  Node.Cpp.text 1 " [%s]",
  Node.Cpp.text 1 "-----BEGIN A-----\n%s",
  Node.Cpp.text 1 "-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\nAAECAwQFBgcI\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n\nAAEC\nAAECAwQFBgcI\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAECAwQFBgcI\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "\n-----BEGIN A-----\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN  A-----\nAAEC\n-----END  A-----\n",
  Node.Cpp.text 1 "-----BEGINA-----\nAAEC\n-----ENDA-----\n",
  Node.Cpp.text 1 "-----BEGIN\tA-----\nAAEC\n-----END\tA-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END  A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----ENDA-----\n",
  Node.Cpp.text 1 "----BEGIN A-----\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "------BEGIN A-----\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A----\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A------\nAAEC\n-----END A------\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n------END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END A----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END A------\n",
  Node.Cpp.text 1 "-----begin A-----\nAAEC\n-----end A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END B-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END AB-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END -----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END a-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END A B-----\n",
  Node.Cpp.text 1 "a",
  Node.Cpp.text 1 "A B",
  Node.Cpp.text 1 "A  B",
  Node.Cpp.text 1 "A-B",
  Node.Cpp.text 1 "A--B",
  Node.Cpp.text 1 " A",
  Node.Cpp.text 1 "A ",
  Node.Cpp.text 1 "-A",
  Node.Cpp.text 1 "A-",
  Node.Cpp.text 1 "A\tB",
  Node.Cpp.text 1 "A:B",
  Node.Cpp.numbers 3 1 [195, 169, 0],
  Node.Cpp.text 1 "-----BEGIN A-----\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n\n\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n \nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n\t\n \nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n\nAwQF\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n\nAAEC\n\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n\nAAEC\nAwQF\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n\n-----END A-----\n",
  Node.Cpp.numbers 43 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 10, 65, 65, 69, 67, 13, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 13, 10, 0],
  Node.Cpp.numbers 40 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 65, 65, 69, 67, 13, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 13, 0],
  Node.Cpp.numbers 41 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 13, 10, 65, 65, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.numbers 41 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 13, 65, 65, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.text 1 "-----BEGIN A----- \nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\t\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC \n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\t \t\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END A----- \n",
  Node.Cpp.text 1 "-----BEGIN A-----\n AAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAA EC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAA\tEC\n-----END A-----\n",
  Node.Cpp.numbers 41 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 11, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.numbers 41 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 12, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.numbers 41 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 69, 67, 11, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.numbers 41 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 69, 67, 12, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.text 1 "-----BEGIN A-----\nAA*EC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC*\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n#\nAAEC\n-----END A-----\n",
  Node.Cpp.numbers 42 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 195, 169, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.numbers 41 1 [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 13, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.text 1 "-----BEGIN A-----\nAA-EC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC-\n-----END A-----\n",
  data_178,
  Node.Cpp.numbers 45 1 [120, 0, 10, 45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 0, 10, 65, 65, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 0, 10, 0],
  Node.Cpp.text 1 "some text\n-----BEGIN A-----\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "Subject: CN=x\n\n-----BEGIN A-----\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END A-----\nmore\n-----BEGIN A-----\nAwQF\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END A-----\n-----BEGIN A-----\nAwQF\n-----END A-----\nmore",
  Node.Cpp.text 1 "-----BEGIN B-----\nAAEC\n-----END B-----\n-----BEGIN A-----\nAwQF\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END A-----\n-----BEGIN B-----\nAwQF\n-----END B-----\n-----BEGIN A-----\nBgcI\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN B-----\n*\n-----END B-----\n-----BEGIN A-----\nAwQF\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN B-----\nAAEC\n-----BEGIN A-----\nAwQF\n-----END A-----\n",
  Node.Cpp.numbers 43 1 [239, 187, 191, 45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.numbers 44 1 [10, 239, 187, 191, 45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32, 65, 45, 45, 45, 45, 45, 10, 65, 65, 69, 67, 10, 45, 45, 45, 45, 45, 69, 78, 68, 32, 65, 45, 45, 45, 45, 45, 10, 0],
  Node.Cpp.numbers 4 1 [239, 187, 191, 0],
  data_191,
  Node.Cpp.text 1 "-----BEGIN A-----\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nA\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAA\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAE\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAA==\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAE=\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAB==\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAF=\n-----END A-----\n"]

/-- The places from 200 on. -/
def cells_1 : List Object := [
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC=\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nA===\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n====\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAA=\n=\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAA\n==\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAA==\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAA==AAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\nAA==\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n+/+/\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n-_-_\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAA\nEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nA\nA\nE\nC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END A-----",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n",
  Node.Cpp.text 1 "-----BEGIN A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----",
  Node.Cpp.text 1 "AAEC\n-----END A-----\n",
  Node.Cpp.text 1 "x-----BEGIN A-----\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 " -----BEGIN A-----\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----x\nAAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----END A-----x\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n -----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----AAEC\n-----END A-----\n",
  Node.Cpp.text 1 "-----BEGIN A-----\nAAEC\n-----BEGIN A-----\nAwQF\n-----END A-----\n",
  Node.Cpp.text 1 ":error:",
  Node.Cpp.text 1 " (%.8s",
  Node.Cpp.text 1 "%s%.*s)",
  Node.Cpp.text 1 " ",
  Node.Cpp.text 1 "%02x",
  Node.Cpp.text 1 " %s",
  Node.Cpp.text 1 "null",
  Node.Cpp.text 1 " %ld"]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0, cells_1]).toArray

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
def std.initializer_list_bool.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 1 "Bool") this)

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
    let t6 : Int32 ← outside.c.printf (Ptr.to 229 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 228 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 232 0) t1

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 231 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 230 0) t2

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 5) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 4 0) t1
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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 225 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 226 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 8 0) else (Ptr.to 228 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 227 0) t15
  return (1 : Int32) -- :27

/-- `(anonymous namespace)::Blocks`, openssl/pem.cc:24 :26 -/
def unnamed.Blocks.loop_26 (outside : Outside) (label' : Ptr) (ask' : Ptr) (own' : Ptr) (bio : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :26
    if !(decide (i < (4 : Int32))) then
      break
    let data : Ptr ← alloc 8 -- :27
    store data Ptr.null
    let n : Ptr ← alloc 8 -- :28
    let t2 : Int32 ← negate (7 : Int32)
    store n (cast Int64 t2)
    let name : Ptr ← alloc 8 -- :29
    store name Ptr.null
    let t3 : Int32 ← outside.openssl.PEM_bytes_read_bio data n name label' bio ask' own' -- :30
    let mut done : Int32 := t3
    unnamed.N outside (cast Int64 done) -- :31
    if (done != (1 : Int32)) then -- :32
      break
    let t4 : Ptr ← load Ptr name -- :33
    unnamed.S outside t4
    let t5 : Int64 ← load Int64 n -- :34
    unnamed.N outside t5
    let t6 : Int64 ← load Int64 n -- :35
    if (decide (t6 < (cast Int64 (40 : Int32)))) then
      let t7 : Ptr ← load Ptr data
      let t8 : Int64 ← load Int64 n
      unnamed.Bytes outside t7 (cast UInt64 t8)
    let t9 : Ptr ← load Ptr name -- :36
    outside.openssl.CRYPTO_free t9 (Ptr.to 9 0) (36 : Int32)
    let t10 : Ptr ← load Ptr data -- :37
    outside.openssl.CRYPTO_free t10 (Ptr.to 9 0) (37 : Int32)
    let t11 : Int32 := i
    let t12 : Int32 ← add t11 (1 : Int32)
    let t13 : Int32 := t12
    i := t13
  return i

/-- `(anonymous namespace)::Blocks`, openssl/pem.cc:24 -/
def unnamed.Blocks (outside : Outside) (from_ : Ptr) (size : Int32) (label : Ptr) (ask : Ptr) (own : Ptr) : M Unit := do
  let mut from_' : Ptr := from_
  let mut size' : Int32 := size
  let mut label' : Ptr := label
  let mut ask' : Ptr := ask
  let mut own' : Ptr := own
  let t1 : Ptr ← outside.openssl.BIO_new_mem_buf from_' size' -- :25
  let mut bio : Ptr := t1
  let mut i : Int32 := (0 : Int32) -- :26
  let loop_26 : Int32 ← unnamed.Blocks.loop_26 outside label' ask' own' bio i -- :26
  i := loop_26
  let t14 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :39
  unnamed.N outside (cast Int64 (cast Int32 t14))
  outside.openssl.BIO_free_all bio -- :40
  unnamed.End outside -- :41

/-- `(anonymous namespace)::Each`, openssl/pem.cc:44 :45 -/
def unnamed.Each.loop_45 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :45
    if !(begin1 != end1) then
      break
    let t3 : Ptr ← load Ptr begin1
    let mut from_ : Ptr := t3
    let t4 : Int32 ← negate (1 : Int32)
    unnamed.Blocks outside from_ t4 (Ptr.to 17 0) (Ptr.code 0) Ptr.null
    let t5 : Ptr := begin1
    let t6 : Ptr ← forward t5 1 8
    let t7 : Ptr := t6
    begin1 := t7
  return begin1

/-- `(anonymous namespace)::Each`, openssl/pem.cc:44 -/
def unnamed.Each (outside : Outside) (all : Ptr) : M Unit := do
  let range1 : Ptr := all -- :45
  let t1 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t1
  let t2 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t2
  let loop_45 : Ptr ← unnamed.Each.loop_45 outside begin1 end1 -- :45
  begin1 := loop_45

/-- `(anonymous namespace)::Around`, openssl/pem.cc:64 -/
def unnamed.Around (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :65
  let t2 : Ptr ← alloc 96
  store t2 (Ptr.to 180 0)
  store (t2 +ₚ 8) (Ptr.to 181 0)
  store (t2 +ₚ 16) (Ptr.to 182 0)
  store (t2 +ₚ 24) (Ptr.to 183 0)
  store (t2 +ₚ 32) (Ptr.to 184 0)
  store (t2 +ₚ 40) (Ptr.to 185 0)
  store (t2 +ₚ 48) (Ptr.to 186 0)
  store (t2 +ₚ 56) (Ptr.to 187 0)
  store (t2 +ₚ 64) (Ptr.to 188 0)
  store (t2 +ₚ 72) (Ptr.to 189 0)
  store (t2 +ₚ 80) (Ptr.to 190 0)
  store (t2 +ₚ 88) (Ptr.to 191 0)
  store t1 t2
  store (t1 +ₚ 8) (12 : UInt64)
  unnamed.Each outside t1

/-- `(anonymous namespace)::Behind`, openssl/pem.cc:297 :299 -/
def unnamed.Behind.loop_299 (outside : Outside) (data : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :299
    if !(begin1 != end1) then
      break
    let t5 : Int32 ← load Int32 begin1
    let mut first : Int32 := t5
    let t6 : Ptr ← forward data (toInt first) 1 -- :300
    let t8 : Ptr ← alloc 32
    store t8 first
    store (t8 +ₚ 8) data
    store (t8 +ₚ 16) t6
    store (t8 +ₚ 24) (if (first == (88 : Int32)) then (Ptr.to 8 0) else (Ptr.to 4 0))
    let t9 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 19 0) t8
    let password : Ptr ← alloc 7 -- :301
    copy 7 password (Ptr.to 16 0)
    let t10 : Int32 ← negate (1 : Int32) -- :302
    unnamed.Blocks outside (Ptr.to 0 0) t10 (Ptr.to 17 0) Ptr.null password
    let t11 : Ptr := begin1
    let t12 : Ptr ← forward t11 1 4
    let t13 : Ptr := t12
    begin1 := t13
  return begin1

/-- `(anonymous namespace)::Behind`, openssl/pem.cc:297 -/
def unnamed.Behind (outside : Outside) : M Unit := do
  let data : Ptr ← alloc 89 -- :298
  copy 89 data (Ptr.to 18 0)
  let t1 : Ptr ← alloc size_of_std_initializer_list_int -- :299
  let t2 : Ptr ← alloc 20
  store t2 (60 : Int32)
  store (t2 +ₚ 4) (63 : Int32)
  store (t2 +ₚ 8) (64 : Int32)
  store (t2 +ₚ 12) (65 : Int32)
  store (t2 +ₚ 16) (88 : Int32)
  store t1 t2
  store (t1 +ₚ 8) (5 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t4
  let loop_299 : Ptr ← unnamed.Behind.loop_299 outside data begin1 end1 -- :299
  begin1 := loop_299
  let t14 : Ptr ← alloc size_of_std_initializer_list -- :304
  let t15 : Ptr ← alloc 16
  store t15 (Ptr.to 20 0)
  store (t15 +ₚ 8) (Ptr.to 21 0)
  store t14 t15
  store (t14 +ₚ 8) (2 : UInt64)
  unnamed.Each outside t14

/-- `(anonymous namespace)::Commas`, openssl/pem.cc:308 :309 -/
def unnamed.Commas.loop_309 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :309
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut head : Ptr := t5
    let t6 : Ptr ← alloc 8 -- :311
    store t6 head
    let t7 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 15 0) t6
    let password : Ptr ← alloc 7 -- :312
    copy 7 password (Ptr.to 16 0)
    let t8 : Int32 ← negate (1 : Int32) -- :313
    unnamed.Blocks outside (Ptr.to 0 0) t8 (Ptr.to 17 0) Ptr.null password
    let t9 : Ptr := begin1
    let t10 : Ptr ← forward t9 1 8
    let t11 : Ptr := t10
    begin1 := t11
  return begin1

/-- `(anonymous namespace)::Commas`, openssl/pem.cc:308 -/
def unnamed.Commas (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :309
  let t2 : Ptr ← alloc 40
  store t2 (Ptr.to 10 0)
  store (t2 +ₚ 8) (Ptr.to 11 0)
  store (t2 +ₚ 16) (Ptr.to 12 0)
  store (t2 +ₚ 24) (Ptr.to 13 0)
  store (t2 +ₚ 32) (Ptr.to 14 0)
  store t1 t2
  store (t1 +ₚ 8) (5 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_309 : Ptr ← unnamed.Commas.loop_309 outside begin1 end1 -- :309
  begin1 := loop_309

/-- `(anonymous namespace)::Data`, openssl/pem.cc:56 -/
def unnamed.Data (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :57
  let t2 : Ptr ← alloc 160
  store t2 (Ptr.to 192 0)
  store (t2 +ₚ 8) (Ptr.to 193 0)
  store (t2 +ₚ 16) (Ptr.to 194 0)
  store (t2 +ₚ 24) (Ptr.to 195 0)
  store (t2 +ₚ 32) (Ptr.to 196 0)
  store (t2 +ₚ 40) (Ptr.to 197 0)
  store (t2 +ₚ 48) (Ptr.to 198 0)
  store (t2 +ₚ 56) (Ptr.to 199 0)
  store (t2 +ₚ 64) (Ptr.to 200 0)
  store (t2 +ₚ 72) (Ptr.to 201 0)
  store (t2 +ₚ 80) (Ptr.to 202 0)
  store (t2 +ₚ 88) (Ptr.to 203 0)
  store (t2 +ₚ 96) (Ptr.to 204 0)
  store (t2 +ₚ 104) (Ptr.to 205 0)
  store (t2 +ₚ 112) (Ptr.to 206 0)
  store (t2 +ₚ 120) (Ptr.to 207 0)
  store (t2 +ₚ 128) (Ptr.to 208 0)
  store (t2 +ₚ 136) (Ptr.to 209 0)
  store (t2 +ₚ 144) (Ptr.to 210 0)
  store (t2 +ₚ 152) (Ptr.to 211 0)
  store t1 t2
  store (t1 +ₚ 8) (20 : UInt64)
  unnamed.Each outside t1

/-- `(anonymous namespace)::Empty`, openssl/pem.cc:89 -/
def unnamed.Empty (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :90
  let t2 : Ptr ← alloc 72
  store t2 (Ptr.to 146 0)
  store (t2 +ₚ 8) (Ptr.to 147 0)
  store (t2 +ₚ 16) (Ptr.to 148 0)
  store (t2 +ₚ 24) (Ptr.to 149 0)
  store (t2 +ₚ 32) (Ptr.to 150 0)
  store (t2 +ₚ 40) (Ptr.to 151 0)
  store (t2 +ₚ 48) (Ptr.to 152 0)
  store (t2 +ₚ 56) (Ptr.to 153 0)
  store (t2 +ₚ 64) (Ptr.to 154 0)
  store t1 t2
  store (t1 +ₚ 8) (9 : UInt64)
  unnamed.Each outside t1

/-- `(anonymous namespace)::Encrypted`, openssl/pem.cc:170 :175 -/
def unnamed.Encrypted.loop_175 (outside : Outside) (password : Ptr) (aes : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :175
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut head : Ptr := t5
    let t6 : Ptr ← alloc 16 -- :183
    store t6 head
    store (t6 +ₚ 8) aes
    let t7 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 64 0) t6
    let t8 : Int32 ← negate (1 : Int32) -- :184
    unnamed.Blocks outside (Ptr.to 0 0) t8 (Ptr.to 17 0) (Ptr.code 3) password
    let t9 : Ptr := begin1
    let t10 : Ptr ← forward t9 1 8
    let t11 : Ptr := t10
    begin1 := t11
  return begin1

/-- `(anonymous namespace)::Encrypted`, openssl/pem.cc:170 -/
def unnamed.Encrypted (outside : Outside) : M Unit := do
  let password : Ptr ← alloc 7 -- :171
  copy 7 password (Ptr.to 16 0)
  let another : Ptr ← alloc 7 -- :172
  copy 7 another (Ptr.to 45 0)
  let aes : Ptr ← alloc 25 -- :173
  copy 25 aes (Ptr.to 46 0)
  let des : Ptr ← alloc 25 -- :174
  copy 25 des (Ptr.to 47 0)
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :175
  let t2 : Ptr ← alloc 128
  store t2 (Ptr.to 48 0)
  store (t2 +ₚ 8) (Ptr.to 49 0)
  store (t2 +ₚ 16) (Ptr.to 50 0)
  store (t2 +ₚ 24) (Ptr.to 51 0)
  store (t2 +ₚ 32) (Ptr.to 52 0)
  store (t2 +ₚ 40) (Ptr.to 53 0)
  store (t2 +ₚ 48) (Ptr.to 54 0)
  store (t2 +ₚ 56) (Ptr.to 55 0)
  store (t2 +ₚ 64) (Ptr.to 56 0)
  store (t2 +ₚ 72) (Ptr.to 57 0)
  store (t2 +ₚ 80) (Ptr.to 58 0)
  store (t2 +ₚ 88) (Ptr.to 59 0)
  store (t2 +ₚ 96) (Ptr.to 60 0)
  store (t2 +ₚ 104) (Ptr.to 61 0)
  store (t2 +ₚ 112) (Ptr.to 62 0)
  store (t2 +ₚ 120) (Ptr.to 63 0)
  store t1 t2
  store (t1 +ₚ 8) (16 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_175 : Ptr ← unnamed.Encrypted.loop_175 outside password aes begin1 end1 -- :175
  begin1 := loop_175
  let t12 : Ptr ← alloc 8 -- :186
  store t12 des
  let t13 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 65 0) t12
  let t14 : Int32 ← negate (1 : Int32) -- :187
  unnamed.Blocks outside (Ptr.to 0 0) t14 (Ptr.to 17 0) (Ptr.code 3) password
  let t15 : Ptr ← alloc 8 -- :188
  store t15 aes
  let t16 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 66 0) t15
  let t17 : Int32 ← negate (1 : Int32) -- :189
  unnamed.Blocks outside (Ptr.to 0 0) t17 (Ptr.to 17 0) (Ptr.code 3) another
  let t18 : Int32 ← negate (1 : Int32) -- :190
  unnamed.Blocks outside (Ptr.to 0 0) t18 (Ptr.to 17 0) (Ptr.code 0) Ptr.null
  let t19 : Int32 ← negate (1 : Int32) -- :191
  unnamed.Blocks outside (Ptr.to 0 0) t19 (Ptr.to 17 0) (Ptr.code 4) Ptr.null
  let t20 : Int32 ← negate (1 : Int32) -- :193
  unnamed.Blocks outside (Ptr.to 0 0) t20 (Ptr.to 17 0) Ptr.null password
  let t21 : Int32 ← negate (1 : Int32) -- :194
  unnamed.Blocks outside (Ptr.to 0 0) t21 (Ptr.to 17 0) Ptr.null another

/-- `(anonymous namespace)::Ends`, openssl/pem.cc:49 -/
def unnamed.Ends (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :50
  let t2 : Ptr ← alloc 128
  store t2 (Ptr.to 114 0)
  store (t2 +ₚ 8) (Ptr.to 212 0)
  store (t2 +ₚ 16) (Ptr.to 213 0)
  store (t2 +ₚ 24) (Ptr.to 214 0)
  store (t2 +ₚ 32) (Ptr.to 215 0)
  store (t2 +ₚ 40) (Ptr.to 216 0)
  store (t2 +ₚ 48) (Ptr.to 8 0)
  store (t2 +ₚ 56) (Ptr.to 4 0)
  store (t2 +ₚ 64) (Ptr.to 217 0)
  store (t2 +ₚ 72) (Ptr.to 218 0)
  store (t2 +ₚ 80) (Ptr.to 219 0)
  store (t2 +ₚ 88) (Ptr.to 220 0)
  store (t2 +ₚ 96) (Ptr.to 221 0)
  store (t2 +ₚ 104) (Ptr.to 222 0)
  store (t2 +ₚ 112) (Ptr.to 223 0)
  store (t2 +ₚ 120) (Ptr.to 224 0)
  store t1 t2
  store (t1 +ₚ 8) (16 : UInt64)
  unnamed.Each outside t1

/-- `(anonymous namespace)::Foreign`, openssl/pem.cc:271 :281 -/
def unnamed.Foreign.loop_281 (outside : Outside) (bio : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :281
    if !(decide (i < (3 : Int32))) then
      break
    let data : Ptr ← alloc 8 -- :282
    store data Ptr.null
    let n : Ptr ← alloc 8 -- :283
    store n (cast Int64 (0 : Int32))
    let password : Ptr ← alloc 7 -- :284
    copy 7 password (Ptr.to 16 0)
    let t12 : Int32 ← outside.openssl.PEM_bytes_read_bio data n Ptr.null (Ptr.to 17 0) bio Ptr.null password -- :285
    unnamed.N outside (cast Int64 t12)
    let t13 : Int64 ← load Int64 n -- :286
    if (decide (t13 > (cast Int64 (0 : Int32)))) then
      let t14 : Ptr ← load Ptr data
      let t15 : Int64 ← load Int64 n
      unnamed.Bytes outside t14 (cast UInt64 t15)
    let t16 : Ptr ← load Ptr data -- :287
    outside.openssl.CRYPTO_free t16 (Ptr.to 9 0) (287 : Int32)
    let t17 : Int32 := i
    let t18 : Int32 ← add t17 (1 : Int32)
    let t19 : Int32 := t18
    i := t19
  return i

/-- `(anonymous namespace)::Foreign`, openssl/pem.cc:271 :276 -/
def unnamed.Foreign.loop_276 (outside : Outside) (kind : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :276
    if !(begin1 != end1) then
      break
    let t8 : Ptr ← load Ptr begin1
    let mut from_ : Ptr := t8
    let t9 : Ptr := from_ -- :278
    store (Ptr.to 1 0) t9
    let t10 : Int32 := (0 : Int32) -- :279
    store (Ptr.to 2 0) t10
    let t11 : Ptr ← outside.openssl.BIO_new kind -- :280
    let mut bio : Ptr := t11
    let mut i : Int32 := (0 : Int32) -- :281
    let loop_281 : Int32 ← unnamed.Foreign.loop_281 outside bio i -- :281
    i := loop_281
    outside.openssl.BIO_free_all bio -- :289
    unnamed.End outside -- :290
    let t20 : Ptr := begin1
    let t21 : Ptr ← forward t20 1 8
    let t22 : Ptr := t21
    begin1 := t22
  return begin1

/-- `(anonymous namespace)::Foreign`, openssl/pem.cc:271 -/
def unnamed.Foreign (outside : Outside) : M Unit := do
  let t1 : Ptr ← outside.openssl.BIO_meth_new ((1 : Int32) ||| (1024 : Int32)) (Ptr.to 22 0) -- :272
  let mut kind : Ptr := t1
  let t2 : Int32 ← outside.openssl.BIO_meth_set_create kind (Ptr.code 1) -- :273
  unnamed.N outside (cast Int64 t2)
  let t3 : Int32 ← outside.openssl.BIO_meth_set_gets kind (Ptr.code 2) -- :274
  unnamed.N outside (cast Int64 t3)
  unnamed.End outside -- :275
  let t4 : Ptr ← alloc size_of_std_initializer_list -- :276
  let t5 : Ptr ← alloc 24
  store t5 (Ptr.to 23 0)
  store (t5 +ₚ 8) (Ptr.to 24 0)
  store (t5 +ₚ 16) (Ptr.to 25 0)
  store t4 t5
  store (t4 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t4
  let t6 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t6
  let t7 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t7
  let loop_276 : Ptr ← unnamed.Foreign.loop_276 outside kind begin1 end1 -- :276
  begin1 := loop_276
  let t23 : Int32 ← negate (1 : Int32) -- :293
  unnamed.Blocks outside (Ptr.to 26 0) t23 (Ptr.to 17 0) (Ptr.code 0) Ptr.null

/-- `(anonymous namespace)::Headers`, openssl/pem.cc:162 -/
def unnamed.Headers (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :163
  let t2 : Ptr ← alloc 88
  store t2 (Ptr.to 67 0)
  store (t2 +ₚ 8) (Ptr.to 68 0)
  store (t2 +ₚ 16) (Ptr.to 69 0)
  store (t2 +ₚ 24) (Ptr.to 70 0)
  store (t2 +ₚ 32) (Ptr.to 71 0)
  store (t2 +ₚ 40) (Ptr.to 72 0)
  store (t2 +ₚ 48) (Ptr.to 73 0)
  store (t2 +ₚ 56) (Ptr.to 74 0)
  store (t2 +ₚ 64) (Ptr.to 75 0)
  store (t2 +ₚ 72) (Ptr.to 76 0)
  store (t2 +ₚ 80) (Ptr.to 77 0)
  store t1 t2
  store (t1 +ₚ 8) (11 : UInt64)
  unnamed.Each outside t1

/-- `(anonymous namespace)::Hyphens`, openssl/pem.cc:109 -/
def unnamed.Hyphens (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :110
  let t2 : Ptr ← alloc 112
  store t2 (Ptr.to 115 0)
  store (t2 +ₚ 8) (Ptr.to 116 0)
  store (t2 +ₚ 16) (Ptr.to 117 0)
  store (t2 +ₚ 24) (Ptr.to 118 0)
  store (t2 +ₚ 32) (Ptr.to 119 0)
  store (t2 +ₚ 40) (Ptr.to 120 0)
  store (t2 +ₚ 48) (Ptr.to 121 0)
  store (t2 +ₚ 56) (Ptr.to 122 0)
  store (t2 +ₚ 64) (Ptr.to 123 0)
  store (t2 +ₚ 72) (Ptr.to 124 0)
  store (t2 +ₚ 80) (Ptr.to 125 0)
  store (t2 +ₚ 88) (Ptr.to 126 0)
  store (t2 +ₚ 96) (Ptr.to 127 0)
  store (t2 +ₚ 104) (Ptr.to 128 0)
  store t1 t2
  store (t1 +ₚ 8) (14 : UInt64)
  unnamed.Each outside t1

/-- `(anonymous namespace)::InFile`, openssl/pem.cc:234 :241 -/
def unnamed.InFile.loop_241 (outside : Outside) (bio : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :241
    if !(decide (i < (2 : Int32))) then
      break
    let data : Ptr ← alloc 8 -- :242
    store data Ptr.null
    let n : Ptr ← alloc 8 -- :243
    store n (cast Int64 (0 : Int32))
    let t13 : Int32 ← outside.openssl.PEM_bytes_read_bio data n Ptr.null (Ptr.to 17 0) bio (Ptr.code 0) Ptr.null -- :244
    unnamed.N outside (cast Int64 t13)
    let t14 : Int64 ← load Int64 n -- :245
    if (decide (t14 > (cast Int64 (0 : Int32)))) then
      let t15 : Ptr ← load Ptr data
      let t16 : Int64 ← load Int64 n
      unnamed.Bytes outside t15 (cast UInt64 t16)
    let t17 : Int64 ← outside.openssl.BIO_ctrl bio (133 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :246
    unnamed.N outside (cast Int64 (cast Int32 t17))
    let t18 : Ptr ← load Ptr data -- :247
    outside.openssl.CRYPTO_free t18 (Ptr.to 9 0) (247 : Int32)
    let t19 : Int32 := i
    let t20 : Int32 ← add t19 (1 : Int32)
    let t21 : Int32 := t20
    i := t21
  return i

/-- `(anonymous namespace)::InFile`, openssl/pem.cc:234 :235 -/
def unnamed.InFile.loop_235 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :235
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut end_ : Ptr := t5
    let t6 : Ptr ← alloc 56 -- :236
    store t6 end_
    store (t6 +ₚ 8) end_
    store (t6 +ₚ 16) end_
    store (t6 +ₚ 24) end_
    store (t6 +ₚ 32) end_
    store (t6 +ₚ 40) end_
    store (t6 +ₚ 48) end_
    let t7 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 27 0) t6
    let t8 : Ptr ← outside.openssl.BIO_new_file (Ptr.to 28 0) (Ptr.to 29 0) -- :237
    let mut bio : Ptr := t8
    let t9 : UInt64 ← Library.strlen (Ptr.to 0 0) -- :238
    let t10 : Int32 ← outside.openssl.BIO_write bio (Ptr.to 0 0) (cast Int32 t9)
    unnamed.N outside (cast Int64 t10)
    outside.openssl.BIO_free_all bio -- :239
    let t11 : Ptr ← outside.openssl.BIO_new_file (Ptr.to 28 0) (Ptr.to 30 0) -- :240
    let t12 : Ptr := t11
    bio := t12
    let mut i : Int32 := (0 : Int32) -- :241
    let loop_241 : Int32 ← unnamed.InFile.loop_241 outside bio i -- :241
    i := loop_241
    outside.openssl.BIO_free_all bio -- :249
    unnamed.End outside -- :250
    let t22 : Ptr := begin1
    let t23 : Ptr ← forward t22 1 8
    let t24 : Ptr := t23
    begin1 := t24
  return begin1

/-- `(anonymous namespace)::InFile`, openssl/pem.cc:234 -/
def unnamed.InFile (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :235
  let t2 : Ptr ← alloc 24
  store t2 (Ptr.to 4 0)
  store (t2 +ₚ 8) (Ptr.to 5 0)
  store (t2 +ₚ 16) (Ptr.to 6 0)
  store t1 t2
  store (t1 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_235 : Ptr ← unnamed.InFile.loop_235 outside begin1 end1 -- :235
  begin1 := loop_235

/-- `(anonymous namespace)::Labels`, openssl/pem.cc:95 :96 -/
def unnamed.Labels.loop_96 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :96
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut label : Ptr := t5
    let t6 : Ptr ← alloc 16 -- :97
    store t6 label
    store (t6 +ₚ 8) label
    let t7 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 43 0) t6
    let mut n : Int32 := t7
    unnamed.Blocks outside (Ptr.to 0 0) n label (Ptr.code 0) Ptr.null -- :98
    unnamed.Blocks outside (Ptr.to 0 0) n (Ptr.to 17 0) (Ptr.code 0) Ptr.null -- :99
    let t8 : Ptr := begin1
    let t9 : Ptr ← forward t8 1 8
    let t10 : Ptr := t9
    begin1 := t10
  return begin1

/-- `(anonymous namespace)::Labels`, openssl/pem.cc:95 -/
def unnamed.Labels (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :96
  let t2 : Ptr ← alloc 112
  store t2 (Ptr.to 17 0)
  store (t2 +ₚ 8) (Ptr.to 134 0)
  store (t2 +ₚ 16) (Ptr.to 8 0)
  store (t2 +ₚ 24) (Ptr.to 135 0)
  store (t2 +ₚ 32) (Ptr.to 136 0)
  store (t2 +ₚ 40) (Ptr.to 137 0)
  store (t2 +ₚ 48) (Ptr.to 138 0)
  store (t2 +ₚ 56) (Ptr.to 139 0)
  store (t2 +ₚ 64) (Ptr.to 140 0)
  store (t2 +ₚ 72) (Ptr.to 141 0)
  store (t2 +ₚ 80) (Ptr.to 142 0)
  store (t2 +ₚ 88) (Ptr.to 143 0)
  store (t2 +ₚ 96) (Ptr.to 144 0)
  store (t2 +ₚ 104) (Ptr.to 145 0)
  store t1 t2
  store (t1 +ₚ 8) (14 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_96 : Ptr ← unnamed.Labels.loop_96 outside begin1 end1 -- :96
  begin1 := loop_96

/-- `(anonymous namespace)::Left`, openssl/pem.cc:212 :219 -/
def unnamed.Left.loop_219 (outside : Outside) (label : Ptr) (bio : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :219
    if !(decide (i < (2 : Int32))) then
      break
    let data : Ptr ← alloc 8 -- :220
    store data Ptr.null
    let n : Ptr ← alloc 8 -- :221
    store n (cast Int64 (0 : Int32))
    let t17 : Int32 ← outside.openssl.PEM_bytes_read_bio data n Ptr.null label bio (Ptr.code 0) Ptr.null -- :222
    unnamed.N outside (cast Int64 t17)
    let t18 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :223
    unnamed.N outside (cast Int64 (cast Int32 t18))
    let t19 : Ptr ← load Ptr data -- :224
    outside.openssl.CRYPTO_free t19 (Ptr.to 9 0) (224 : Int32)
    let t20 : Int32 := i
    let t21 : Int32 ← add t20 (1 : Int32)
    let t22 : Int32 := t21
    i := t22
  return i

/-- `(anonymous namespace)::Left`, openssl/pem.cc:212 :215 -/
def unnamed.Left.loop_215 (outside : Outside) (end_ : Ptr) (label : Ptr) (lead₀ : Int32) : M Int32 := do
  let mut lead : Int32 := lead₀
  for _ in Rounds.mk do -- :215
    if !(decide (lead < (16 : Int32))) then
      break
    let t11 : Ptr ← Library.memset (Ptr.to 0 0) (cast Int32 (120 : Int8)) (cast UInt64 lead) -- :216
    let t12 : Ptr ← forward (Ptr.to 0 0) (toInt lead) 1 -- :217
    let t13 : Ptr ← alloc 88
    store t13 end_
    store (t13 +ₚ 8) label
    store (t13 +ₚ 16) end_
    store (t13 +ₚ 24) end_
    store (t13 +ₚ 32) label
    store (t13 +ₚ 40) end_
    store (t13 +ₚ 48) label
    store (t13 +ₚ 56) end_
    store (t13 +ₚ 64) end_
    store (t13 +ₚ 72) label
    store (t13 +ₚ 80) end_
    let t14 : Int32 ← Library.snprintf t12 ((3000 : UInt64) - (cast UInt64 lead)) (Ptr.to 31 0) t13
    let t15 : Int32 ← negate (1 : Int32) -- :218
    let t16 : Ptr ← outside.openssl.BIO_new_mem_buf (Ptr.to 0 0) t15
    let mut bio : Ptr := t16
    let mut i : Int32 := (0 : Int32) -- :219
    let loop_219 : Int32 ← unnamed.Left.loop_219 outside label bio i -- :219
    i := loop_219
    outside.openssl.BIO_free_all bio -- :226
    let t23 : Int32 := lead
    let t24 : Int32 ← add t23 (1 : Int32)
    let t25 : Int32 := t24
    lead := t25
  return lead

/-- `(anonymous namespace)::Left`, openssl/pem.cc:212 :214 -/
def unnamed.Left.loop_214 (outside : Outside) (end_ : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :214
    if !(begin2 != end2) then
      break
    let t10 : Ptr ← load Ptr begin2
    let mut label : Ptr := t10
    let mut lead : Int32 := (0 : Int32) -- :215
    let loop_215 : Int32 ← unnamed.Left.loop_215 outside end_ label lead -- :215
    lead := loop_215
    unnamed.End outside -- :228
    let t26 : Ptr := begin2
    let t27 : Ptr ← forward t26 1 8
    let t28 : Ptr := t27
    begin2 := t28
  return begin2

/-- `(anonymous namespace)::Left`, openssl/pem.cc:212 :213 -/
def unnamed.Left.loop_213 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :213
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut end_ : Ptr := t5
    let t6 : Ptr ← alloc size_of_std_initializer_list -- :214
    let t7 : Ptr ← alloc 16
    store t7 (Ptr.to 17 0)
    store (t7 +ₚ 8) (Ptr.to 8 0)
    store t6 t7
    store (t6 +ₚ 8) (2 : UInt64)
    let range2 : Ptr := t6
    let t8 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t8
    let t9 : Ptr ← std.initializer_list.end_ range2
    let mut end2 : Ptr := t9
    let loop_214 : Ptr ← unnamed.Left.loop_214 outside end_ begin2 end2 -- :214
    begin2 := loop_214
    let t29 : Ptr := begin1
    let t30 : Ptr ← forward t29 1 8
    let t31 : Ptr := t30
    begin1 := t31
  return begin1

/-- `(anonymous namespace)::Left`, openssl/pem.cc:212 -/
def unnamed.Left (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :213
  let t2 : Ptr ← alloc 24
  store t2 (Ptr.to 4 0)
  store (t2 +ₚ 8) (Ptr.to 5 0)
  store (t2 +ₚ 16) (Ptr.to 6 0)
  store t1 t2
  store (t1 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_213 : Ptr ← unnamed.Left.loop_213 outside begin1 end1 -- :213
  begin1 := loop_213

/-- `(anonymous namespace)::Lines`, openssl/pem.cc:116 :130 -/
def unnamed.Lines.loop_130 (outside : Outside) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :130
    if !(begin1' != end1') then
      break
    let t46 : Int32 ← load Int32 begin1'
    let mut width' : Int32 := t46
    let t47 : Ptr ← Library.memset (Ptr.to 0 0) (cast Int32 (120 : Int8)) (cast UInt64 width') -- :131
    let t48 : Ptr ← forward (Ptr.to 0 0) (toInt width') 1 -- :132
    let t49 : Ptr ← alloc 0
    let t50 : Int32 ← Library.snprintf t48 ((3000 : UInt64) - (cast UInt64 width')) (Ptr.to 113 0) t49
    let t51 : Int32 ← negate (1 : Int32) -- :133
    unnamed.Blocks outside (Ptr.to 0 0) t51 (Ptr.to 17 0) (Ptr.code 0) Ptr.null
    let t52 : Ptr ← forward (Ptr.to 0 0) (toInt width') 1 -- :134
    let t53 : Ptr ← alloc 0
    let t54 : Int32 ← Library.snprintf t52 ((3000 : UInt64) - (cast UInt64 width')) (Ptr.to 114 0) t53
    let t55 : Int32 ← negate (1 : Int32) -- :135
    unnamed.Blocks outside (Ptr.to 0 0) t55 (Ptr.to 17 0) (Ptr.code 0) Ptr.null
    let t56 : Ptr := begin1'
    let t57 : Ptr ← forward t56 1 4
    let t58 : Ptr := t57
    begin1' := t58
  return begin1'

/-- `(anonymous namespace)::Lines`, openssl/pem.cc:116 :129 -/
def unnamed.Lines.from_129 (outside : Outside) : M Unit := do
  let t40 : Ptr ← alloc size_of_std_initializer_list -- :129
  let t41 : Ptr ← alloc 24
  store t41 (Ptr.to 110 0)
  store (t41 +ₚ 8) (Ptr.to 111 0)
  store (t41 +ₚ 16) (Ptr.to 112 0)
  store t40 t41
  store (t40 +ₚ 8) (3 : UInt64)
  unnamed.Each outside t40
  let t42 : Ptr ← alloc size_of_std_initializer_list_int -- :130
  let t43 : Ptr ← alloc 20
  store t43 (252 : Int32)
  store (t43 +ₚ 4) (253 : Int32)
  store (t43 +ₚ 8) (254 : Int32)
  store (t43 +ₚ 12) (255 : Int32)
  store (t43 +ₚ 16) (508 : Int32)
  store t42 t43
  store (t42 +ₚ 8) (5 : UInt64)
  let range1' : Ptr := t42
  let t44 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t44
  let t45 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t45
  let loop_130 : Ptr ← unnamed.Lines.loop_130 outside begin1' end1' -- :130
  begin1' := loop_130
  return ()

/-- `(anonymous namespace)::Lines`, openssl/pem.cc:116 :120 -/
def unnamed.Lines.loop_120 (width : Int32) (n₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut n : Int32 := n₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :120
    if !(decide (i < (1000 : Int32))) then
      break
    let t14 : Int32 := n -- :121
    let t15 : Int32 ← add t14 (1 : Int32)
    let t16 : Int32 := t15
    n := t16
    let t17 : Ptr ← forward (Ptr.to 0 0) (toInt t14) 1
    let t18 : Int8 := (65 : Int8)
    store t17 t18
    let t19 : Int32 ← add i (1 : Int32) -- :122
    let t20 : Int32 ← remainder t19 width
    if ((t20 == (0 : Int32)) || (i == (999 : Int32))) then
      let t21 : Int32 := n
      let t22 : Int32 ← add t21 (1 : Int32)
      let t23 : Int32 := t22
      n := t23
      let t24 : Ptr ← forward (Ptr.to 0 0) (toInt t21) 1
      let t25 : Int8 := (10 : Int8)
      store t24 t25
    let t26 : Int32 := i
    let t27 : Int32 ← add t26 (1 : Int32)
    let t28 : Int32 := t27
    i := t28
  return (n, i)

/-- `(anonymous namespace)::Lines`, openssl/pem.cc:116 :118 -/
def unnamed.Lines.loop_118 (outside : Outside) (isBehindAnother : Bool) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :118
    if !(begin2 != end2) then
      break
    let t10 : Int32 ← load Int32 begin2
    let mut width : Int32 := t10
    let t12 : Ptr ← alloc 8 -- :119
    store t12 (if isBehindAnother then (Ptr.to 4 0) else (Ptr.to 8 0))
    let t13 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 108 0) t12
    let mut n : Int32 := t13
    let mut i : Int32 := (0 : Int32) -- :120
    let loop_120 : (Int32 × Int32) ← unnamed.Lines.loop_120 width n i -- :120
    n := loop_120.1
    i := loop_120.2
    let t29 : Ptr ← forward (Ptr.to 0 0) (toInt n) 1 -- :124
    let t30 : Ptr ← alloc 0
    let t31 : Int32 ← Library.snprintf t29 ((3000 : UInt64) - (cast UInt64 n)) (Ptr.to 109 0) t30
    let t32 : Int32 ← add n t31
    let t33 : Int32 := t32
    n := t33
    unnamed.Blocks outside (Ptr.to 0 0) n (Ptr.to 17 0) (Ptr.code 0) Ptr.null -- :125
    let t34 : Ptr := begin2
    let t35 : Ptr ← forward t34 1 4
    let t36 : Ptr := t35
    begin2 := t36
  return begin2

/-- `(anonymous namespace)::Lines`, openssl/pem.cc:116 :117 -/
def unnamed.Lines.loop_117 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :117
    if !(begin1 != end1) then
      break
    let t5 : Bool ← load Bool begin1
    let mut isBehindAnother : Bool := t5
    let t6 : Ptr ← alloc size_of_std_initializer_list_int -- :118
    let t7 : Ptr ← alloc 64
    store t7 (4 : Int32)
    store (t7 +ₚ 4) (60 : Int32)
    store (t7 +ₚ 8) (63 : Int32)
    store (t7 +ₚ 12) (64 : Int32)
    store (t7 +ₚ 16) (65 : Int32)
    store (t7 +ₚ 20) (66 : Int32)
    store (t7 +ₚ 24) (68 : Int32)
    store (t7 +ₚ 28) (76 : Int32)
    store (t7 +ₚ 32) (250 : Int32)
    store (t7 +ₚ 36) (252 : Int32)
    store (t7 +ₚ 40) (253 : Int32)
    store (t7 +ₚ 44) (254 : Int32)
    store (t7 +ₚ 48) (255 : Int32)
    store (t7 +ₚ 52) (256 : Int32)
    store (t7 +ₚ 56) (400 : Int32)
    store (t7 +ₚ 60) (1000 : Int32)
    store t6 t7
    store (t6 +ₚ 8) (16 : UInt64)
    let range2 : Ptr := t6
    let t8 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t8
    let t9 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t9
    let loop_118 : Ptr ← unnamed.Lines.loop_118 outside isBehindAnother begin2 end2 -- :118
    begin2 := loop_118
    let t37 : Ptr := begin1
    let t38 : Ptr ← forward t37 1 1
    let t39 : Ptr := t38
    begin1 := t39
  return begin1

/-- `(anonymous namespace)::Lines`, openssl/pem.cc:116 -/
def unnamed.Lines (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list_bool -- :117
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
  let loop_117 : Ptr ← unnamed.Lines.loop_117 outside begin1 end1 -- :117
  begin1 := loop_117
  let from_129 : Unit ← unnamed.Lines.from_129 outside -- :129
  return from_129

/-- `(anonymous namespace)::More`, openssl/pem.cc:198 :202 -/
def unnamed.More.loop_202 (n₀ : Int32) (i₀ : Int32) : M (Int32 × Int32) := do
  let mut n : Int32 := n₀
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :202
    if !(decide (i < (253 : Int32))) then
      break
    let t6 : Int32 := n
    let t7 : Int32 ← add t6 (1 : Int32)
    let t8 : Int32 := t7
    n := t8
    let t9 : Ptr ← forward (Ptr.to 0 0) (toInt t6) 1
    let t10 : Int8 := (if (decide (i < (252 : Int32))) then (65 : Int8) else (32 : Int8))
    store t9 t10
    let t11 : Int32 := i
    let t12 : Int32 ← add t11 (1 : Int32)
    let t13 : Int32 := t12
    i := t13
  return (n, i)

/-- `(anonymous namespace)::More`, openssl/pem.cc:198 :205 -/
def unnamed.More.loop_205 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :205
    if !(begin1 != end1) then
      break
    let t22 : Ptr ← load Ptr begin1
    let mut label : Ptr := t22
    let t23 : Ptr ← alloc 16 -- :206
    store t23 label
    store (t23 +ₚ 8) label
    let t24 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 43 0) t23
    let t25 : Int32 ← negate (1 : Int32) -- :207
    unnamed.Blocks outside (Ptr.to 0 0) t25 (Ptr.to 44 0) (Ptr.code 0) Ptr.null
    let t26 : Ptr := begin1
    let t27 : Ptr ← forward t26 1 8
    let t28 : Ptr := t27
    begin1 := t28
  return begin1

/-- `(anonymous namespace)::More`, openssl/pem.cc:198 -/
def unnamed.More (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :199
  let t2 : Ptr ← alloc 48
  store t2 (Ptr.to 32 0)
  store (t2 +ₚ 8) (Ptr.to 33 0)
  store (t2 +ₚ 16) (Ptr.to 34 0)
  store (t2 +ₚ 24) (Ptr.to 35 0)
  store (t2 +ₚ 32) (Ptr.to 36 0)
  store (t2 +ₚ 40) (Ptr.to 37 0)
  store t1 t2
  store (t1 +ₚ 8) (6 : UInt64)
  unnamed.Each outside t1
  let t3 : Ptr ← alloc 0 -- :201
  let t4 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 38 0) t3
  let mut n : Int32 := t4
  let mut i : Int32 := (0 : Int32) -- :202
  let loop_202 : (Int32 × Int32) ← unnamed.More.loop_202 n i -- :202
  n := loop_202.1
  i := loop_202.2
  let t14 : Ptr ← forward (Ptr.to 0 0) (toInt n) 1 -- :203
  let t15 : Ptr ← alloc 0
  let t16 : Int32 ← Library.snprintf t14 ((3000 : UInt64) - (cast UInt64 n)) (Ptr.to 39 0) t15
  let t17 : Int32 ← negate (1 : Int32) -- :204
  unnamed.Blocks outside (Ptr.to 0 0) t17 (Ptr.to 17 0) (Ptr.code 0) Ptr.null
  let t18 : Ptr ← alloc size_of_std_initializer_list -- :205
  let t19 : Ptr ← alloc 24
  store t19 (Ptr.to 40 0)
  store (t19 +ₚ 8) (Ptr.to 41 0)
  store (t19 +ₚ 16) (Ptr.to 42 0)
  store t18 t19
  store (t18 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t18
  let t20 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t20
  let t21 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t21
  let loop_205 : Ptr ← unnamed.More.loop_205 outside begin1 end1 -- :205
  begin1 := loop_205

/-- `(anonymous namespace)::Older`, openssl/pem.cc:140 :147 -/
def unnamed.Older.loop_147 (outside : Outside) (wanted : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :147
    if !(begin2 != end2) then
      break
    let t9 : Ptr ← load Ptr begin2
    let mut label : Ptr := t9
    let t10 : Ptr ← alloc 16 -- :148
    store t10 label
    store (t10 +ₚ 8) label
    let t11 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 43 0) t10
    let t12 : Int32 ← negate (1 : Int32) -- :149
    let t13 : Ptr ← outside.openssl.BIO_new_mem_buf (Ptr.to 0 0) t12
    let mut bio : Ptr := t13
    let data : Ptr ← alloc 8 -- :150
    store data Ptr.null
    let n : Ptr ← alloc 8 -- :151
    store n (cast Int64 (0 : Int32))
    let t14 : Int32 ← outside.openssl.PEM_bytes_read_bio data n Ptr.null wanted bio (Ptr.code 0) Ptr.null -- :152
    if (t14 == (1 : Int32)) then
      let t15 : Ptr ← alloc 8
      store t15 label
      let t16 : Int32 ← outside.c.printf (Ptr.to 107 0) t15
    let t17 : Ptr ← load Ptr data -- :153
    outside.openssl.CRYPTO_free t17 (Ptr.to 9 0) (153 : Int32)
    outside.openssl.BIO_free_all bio -- :154
    outside.openssl.ERR_clear_error -- :155
    let t18 : Ptr := begin2
    let t19 : Ptr ← forward t18 1 8
    let t20 : Ptr := t19
    begin2 := t20
  return begin2

/-- `(anonymous namespace)::Older`, openssl/pem.cc:140 :144 -/
def unnamed.Older.loop_144 (outside : Outside) (labels : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :144
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut wanted : Ptr := t5
    unnamed.S outside wanted -- :145
    let t6 : Ptr ← alloc 0 -- :146
    let t7 : Int32 ← outside.c.printf (Ptr.to 106 0) t6
    let range2 : Ptr := labels -- :147
    let mut begin2 : Ptr := range2
    let t8 : Ptr ← forward range2 (toInt (29 : Int64)) 8
    let mut end2 : Ptr := t8
    let loop_147 : Ptr ← unnamed.Older.loop_147 outside wanted begin2 end2 -- :147
    begin2 := loop_147
    unnamed.End outside -- :157
    let t21 : Ptr := begin1
    let t22 : Ptr ← forward t21 1 8
    let t23 : Ptr := t22
    begin1 := t23
  return begin1

/-- `(anonymous namespace)::Older`, openssl/pem.cc:140 -/
def unnamed.Older (outside : Outside) : M Unit := do
  let labels : Ptr ← alloc 232 -- :141
  store labels (Ptr.to 78 0)
  store (labels +ₚ 8) (Ptr.to 79 0)
  store (labels +ₚ 16) (Ptr.to 80 0)
  store (labels +ₚ 24) (Ptr.to 81 0)
  store (labels +ₚ 32) (Ptr.to 82 0)
  store (labels +ₚ 40) (Ptr.to 83 0)
  store (labels +ₚ 48) (Ptr.to 84 0)
  store (labels +ₚ 56) (Ptr.to 85 0)
  store (labels +ₚ 64) (Ptr.to 86 0)
  store (labels +ₚ 72) (Ptr.to 87 0)
  store (labels +ₚ 80) (Ptr.to 88 0)
  store (labels +ₚ 88) (Ptr.to 89 0)
  store (labels +ₚ 96) (Ptr.to 90 0)
  store (labels +ₚ 104) (Ptr.to 91 0)
  store (labels +ₚ 112) (Ptr.to 92 0)
  store (labels +ₚ 120) (Ptr.to 93 0)
  store (labels +ₚ 128) (Ptr.to 94 0)
  store (labels +ₚ 136) (Ptr.to 95 0)
  store (labels +ₚ 144) (Ptr.to 96 0)
  store (labels +ₚ 152) (Ptr.to 97 0)
  store (labels +ₚ 160) (Ptr.to 98 0)
  store (labels +ₚ 168) (Ptr.to 99 0)
  store (labels +ₚ 176) (Ptr.to 100 0)
  store (labels +ₚ 184) (Ptr.to 101 0)
  store (labels +ₚ 192) (Ptr.to 102 0)
  store (labels +ₚ 200) (Ptr.to 103 0)
  store (labels +ₚ 208) (Ptr.to 104 0)
  store (labels +ₚ 216) (Ptr.to 105 0)
  store (labels +ₚ 224) (Ptr.to 44 0)
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :144
  let t2 : Ptr ← alloc 104
  store t2 (Ptr.to 78 0)
  store (t2 +ₚ 8) (Ptr.to 79 0)
  store (t2 +ₚ 16) (Ptr.to 81 0)
  store (t2 +ₚ 24) (Ptr.to 82 0)
  store (t2 +ₚ 32) (Ptr.to 84 0)
  store (t2 +ₚ 40) (Ptr.to 86 0)
  store (t2 +ₚ 48) (Ptr.to 89 0)
  store (t2 +ₚ 56) (Ptr.to 44 0)
  store (t2 +ₚ 64) (Ptr.to 90 0)
  store (t2 +ₚ 72) (Ptr.to 100 0)
  store (t2 +ₚ 80) (Ptr.to 103 0)
  store (t2 +ₚ 88) (Ptr.to 104 0)
  store (t2 +ₚ 96) (Ptr.to 98 0)
  store t1 t2
  store (t1 +ₚ 8) (13 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_144 : Ptr ← unnamed.Older.loop_144 outside labels begin1 end1 -- :144
  begin1 := loop_144
  return ()

/-- `(anonymous namespace)::Others`, openssl/pem.cc:104 -/
def unnamed.Others (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :105
  let t2 : Ptr ← alloc 40
  store t2 (Ptr.to 129 0)
  store (t2 +ₚ 8) (Ptr.to 130 0)
  store (t2 +ₚ 16) (Ptr.to 131 0)
  store (t2 +ₚ 24) (Ptr.to 132 0)
  store (t2 +ₚ 32) (Ptr.to 133 0)
  store t1 t2
  store (t1 +ₚ 8) (5 : UInt64)
  unnamed.Each outside t1

/-- `(anonymous namespace)::Spaces`, openssl/pem.cc:73 -/
def unnamed.Spaces (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :74
  let t2 : Ptr ← alloc 184
  store t2 (Ptr.to 155 0)
  store (t2 +ₚ 8) (Ptr.to 156 0)
  store (t2 +ₚ 16) (Ptr.to 157 0)
  store (t2 +ₚ 24) (Ptr.to 158 0)
  store (t2 +ₚ 32) (Ptr.to 159 0)
  store (t2 +ₚ 40) (Ptr.to 160 0)
  store (t2 +ₚ 48) (Ptr.to 161 0)
  store (t2 +ₚ 56) (Ptr.to 162 0)
  store (t2 +ₚ 64) (Ptr.to 163 0)
  store (t2 +ₚ 72) (Ptr.to 164 0)
  store (t2 +ₚ 80) (Ptr.to 165 0)
  store (t2 +ₚ 88) (Ptr.to 166 0)
  store (t2 +ₚ 96) (Ptr.to 167 0)
  store (t2 +ₚ 104) (Ptr.to 168 0)
  store (t2 +ₚ 112) (Ptr.to 169 0)
  store (t2 +ₚ 120) (Ptr.to 170 0)
  store (t2 +ₚ 128) (Ptr.to 171 0)
  store (t2 +ₚ 136) (Ptr.to 172 0)
  store (t2 +ₚ 144) (Ptr.to 173 0)
  store (t2 +ₚ 152) (Ptr.to 174 0)
  store (t2 +ₚ 160) (Ptr.to 175 0)
  store (t2 +ₚ 168) (Ptr.to 176 0)
  store (t2 +ₚ 176) (Ptr.to 177 0)
  store t1 t2
  store (t1 +ₚ 8) (23 : UInt64)
  unnamed.Each outside t1
  let zeros : Ptr ← alloc 81 -- :82
  copy 81 zeros (Ptr.to 178 0)
  unnamed.Blocks outside zeros (cast Int32 ((81 : UInt64) - (cast UInt64 (1 : Int32)))) (Ptr.to 17 0) (Ptr.code 0) Ptr.null -- :83
  let early : Ptr ← alloc 45 -- :84
  copy 45 early (Ptr.to 179 0)
  unnamed.Blocks outside early (cast Int32 ((45 : UInt64) - (cast UInt64 (1 : Int32)))) (Ptr.to 17 0) (Ptr.code 0) Ptr.null -- :85

/-- `(anonymous namespace)::Widths`, openssl/pem.cc:318 :321 -/
def unnamed.Widths.loop_321 (outside : Outside) (blanks : Ptr) (end_ : Ptr) (n₀ : Int32) : M Int32 := do
  let mut n : Int32 := n₀
  for _ in Rounds.mk do -- :321
    if !(decide (n ≤ (20 : Int32))) then
      break
    let t6 : Ptr ← alloc 40 -- :322
    store t6 end_
    store (t6 +ₚ 8) n
    store (t6 +ₚ 16) blanks
    store (t6 +ₚ 24) end_
    store (t6 +ₚ 32) end_
    let t7 : Int32 ← Library.snprintf (Ptr.to 0 0) (3000 : UInt64) (Ptr.to 7 0) t6
    let t8 : Int32 ← negate (1 : Int32) -- :323
    let t9 : Ptr ← outside.openssl.BIO_new_mem_buf (Ptr.to 0 0) t8
    let mut bio : Ptr := t9
    let data : Ptr ← alloc 8 -- :324
    store data Ptr.null
    let size : Ptr ← alloc 8 -- :325
    store size (cast Int64 (0 : Int32))
    let t10 : Int32 ← outside.openssl.PEM_bytes_read_bio data size Ptr.null (Ptr.to 8 0) bio (Ptr.code 0) Ptr.null -- :326
    unnamed.N outside (cast Int64 t10)
    let t11 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :327
    unnamed.N outside (cast Int64 (cast Int32 t11))
    let t12 : Ptr ← load Ptr data -- :328
    outside.openssl.CRYPTO_free t12 (Ptr.to 9 0) (328 : Int32)
    outside.openssl.BIO_free_all bio -- :329
    let t13 : Int32 := n
    let t14 : Int32 ← add t13 (1 : Int32)
    let t15 : Int32 := t14
    n := t15
  return n

/-- `(anonymous namespace)::Widths`, openssl/pem.cc:318 :320 -/
def unnamed.Widths.loop_320 (outside : Outside) (blanks : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :320
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut end_ : Ptr := t5
    let mut n : Int32 := (0 : Int32) -- :321
    let loop_321 : Int32 ← unnamed.Widths.loop_321 outside blanks end_ n -- :321
    n := loop_321
    unnamed.End outside -- :331
    let t16 : Ptr := begin1
    let t17 : Ptr ← forward t16 1 8
    let t18 : Ptr := t17
    begin1 := t18
  return begin1

/-- `(anonymous namespace)::Widths`, openssl/pem.cc:318 -/
def unnamed.Widths (outside : Outside) : M Unit := do
  let blanks : Ptr ← alloc 21 -- :319
  copy 21 blanks (Ptr.to 3 0)
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :320
  let t2 : Ptr ← alloc 24
  store t2 (Ptr.to 4 0)
  store (t2 +ₚ 8) (Ptr.to 5 0)
  store (t2 +ₚ 16) (Ptr.to 6 0)
  store t1 t2
  store (t1 +ₚ 8) (3 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_320 : Ptr ← unnamed.Widths.loop_320 outside blanks begin1 end1 -- :320
  begin1 := loop_320

/-- `calls`, openssl/pem.cc:337 -/
def calls_2 (outside : Outside) : M Unit := do
  unnamed.Ends outside -- :338
  unnamed.Data outside -- :339
  unnamed.Around outside -- :340
  unnamed.Spaces outside -- :341
  unnamed.Empty outside -- :342
  unnamed.Labels outside -- :343
  unnamed.Others outside -- :344
  unnamed.Hyphens outside -- :345
  unnamed.Lines outside -- :346
  unnamed.Older outside -- :347
  unnamed.Headers outside -- :348
  unnamed.Encrypted outside -- :349
  unnamed.More outside -- :350
  unnamed.Left outside -- :351
  unnamed.InFile outside -- :352
  unnamed.Foreign outside -- :353
  unnamed.Behind outside -- :354
  unnamed.Commas outside -- :355
  unnamed.Widths outside -- :356

/-- `(anonymous namespace)::Gets`, openssl/pem.cc:261 :263 -/
def unnamed.Gets.loop_263 (to' : Ptr) (size' : Int32) (n₀ : Int32) : M Int32 := do
  let mut n : Int32 := n₀
  for _ in Rounds.mk do -- :263
    let t1 : Int32 ← sub size' (1 : Int32)
    let mut t6 : Bool := (decide (n < t1))
    if t6 then
      let t2 : Ptr ← load Ptr (Ptr.to 1 0)
      let t3 : Int32 ← load Int32 (Ptr.to 2 0)
      let t4 : Ptr ← forward t2 (toInt t3) 1
      let t5 : Int8 ← load Int8 t4
      t6 := ((cast Int32 t5) != (0 : Int32))
    let t7 : Bool := t6
    if !t7 then
      break
    let t8 : Ptr ← load Ptr (Ptr.to 1 0) -- :264
    let t9 : Int32 ← load Int32 (Ptr.to 2 0)
    let t10 : Int32 ← add t9 (1 : Int32)
    let t11 : Int32 := t10
    store (Ptr.to 2 0) t11
    let t12 : Ptr ← forward t8 (toInt t9) 1
    let t13 : Int8 ← load Int8 t12
    let mut c : Int8 := t13
    let t14 : Int32 := n -- :265
    let t15 : Int32 ← add t14 (1 : Int32)
    let t16 : Int32 := t15
    n := t16
    let t17 : Ptr ← forward to' (toInt t14) 1
    let t18 : Int8 := c
    store t17 t18
    if ((cast Int32 c) == (cast Int32 (10 : Int8))) then -- :266
      break
  return n

/-- `(anonymous namespace)::Gets`, openssl/pem.cc:261 -/
def unnamed.Gets (unnamed' : Ptr) (to : Ptr) (size : Int32) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let mut to' : Ptr := to
  let mut size' : Int32 := size
  let mut n : Int32 := (0 : Int32) -- :262
  let loop_263 : Int32 ← unnamed.Gets.loop_263 to' size' n -- :263
  n := loop_263
  let t19 : Ptr ← forward to' (toInt n) 1 -- :268
  let t20 : Int8 := (cast Int8 (0 : Int32))
  store t19 t20
  return n -- :269

/-- `(anonymous namespace)::Create`, openssl/pem.cc:257 -/
def unnamed.Create (outside : Outside) (bio : Ptr) : M Int32 := do
  let mut bio' : Ptr := bio
  outside.openssl.BIO_set_init bio' (1 : Int32) -- :258
  return (1 : Int32) -- :259

/-- `(anonymous namespace)::Given`, openssl/pem.cc:14 -/
def unnamed.Given (outside : Outside) (to : Ptr) (size : Int32) (isWriting : Int32) (own : Ptr) : M Int32 := do
  let mut to' : Ptr := to
  let mut size' : Int32 := size
  let mut isWriting' : Int32 := isWriting
  let mut own' : Ptr := own
  unnamed.N outside (cast Int64 size') -- :15
  unnamed.N outside (cast Int64 isWriting') -- :16
  let mut from_ : Ptr := own' -- :17
  let t1 : UInt64 ← Library.strlen from_ -- :18
  let mut n : Int32 := (cast Int32 t1)
  let t2 : Ptr ← Library.memcpy to' from_ (cast UInt64 n) -- :19
  return n -- :20

/-- `(anonymous namespace)::Refused`, openssl/pem.cc:13 -/
def unnamed.Refused (unnamed' : Ptr) (unnamed'3 : Int32) (unnamed'5 : Int32) (unnamed'7 : Ptr) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let mut unnamed'4 : Int32 := unnamed'3
  let mut unnamed'6 : Int32 := unnamed'5
  let mut unnamed'8 : Ptr := unnamed'7
  let t1 : Int32 ← negate (1 : Int32) -- :13
  return t1

/-- `(anonymous namespace)::Nothing`, openssl/pem.cc:12 -/
def unnamed.Nothing (unnamed' : Ptr) (unnamed'3 : Int32) (unnamed'5 : Int32) (unnamed'7 : Ptr) : M Int32 := do
  let mut unnamed'2 : Ptr := unnamed'
  let mut unnamed'4 : Int32 := unnamed'3
  let mut unnamed'6 : Int32 := unnamed'5
  let mut unnamed'8 : Ptr := unnamed'7
  return (0 : Int32) -- :12

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Int32) (a1 : Int32) (a2 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Int32_Int32_Ptr_Int32 f a0 a1 a2)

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
  if f == Ptr.code 1 then
    return (← unnamed.Create outside a0)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32 f a0)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32_Int32_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Int32) (a2 : Int32) (a3 : Ptr) : M Int32 := do
  if f == Ptr.code 0 then
    return (← unnamed.Nothing a0 a1 a2 a3)
  if f == Ptr.code 3 then
    return (← unnamed.Given outside a0 a1 a2 a3)
  if f == Ptr.code 4 then
    return (← unnamed.Refused a0 a1 a2 a3)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32_Int32_Ptr_Int32 f a0 a1 a2 a3)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Int32_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) (a2 : Int32) : M Int32 := do
  if f == Ptr.code 2 then
    return (← unnamed.Gets a0 a1 a2)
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
    place_of_stdout := c.place_of_stdout
    printf := c.printf
    strstr := c.strstr }
  openssl := {
    BIO_ctrl := openssl.BIO_ctrl
    BIO_free_all := openssl.BIO_free_all
    BIO_meth_new := openssl.BIO_meth_new
    BIO_meth_set_create := openssl.BIO_meth_set_create
    BIO_meth_set_gets := openssl.BIO_meth_set_gets
    BIO_new := openssl.BIO_new
    BIO_new_file := openssl.BIO_new_file
    BIO_new_mem_buf := openssl.BIO_new_mem_buf
    BIO_set_init := openssl.BIO_set_init
    BIO_write := openssl.BIO_write
    CRYPTO_free := openssl.CRYPTO_free
    ERR_clear_error := openssl.ERR_clear_error
    ERR_print_errors_cb := openssl.ERR_print_errors_cb
    PEM_bytes_read_bio := openssl.PEM_bytes_read_bio }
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
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 0",
  " 0 0 (04800064)",
  " 0 0 (04800064)",
  " 0 0 (04800064)",
  " 1 A 1 00 0 0 (0480006C Expecting: A)",
  " 1 A 2 0001 0 0 (0480006C Expecting: A)",
  " 1 A 1 00 0 0 (0480006C Expecting: A)",
  " 1 A 2 0001 0 0 (0480006C Expecting: A)",
  " 0 0 (04800064)",
  " 0 0 (04800064)",
  " 0 0 (04800064)",
  " 1 A 1 00 0 0 (0480006C Expecting: A)",
  " 1 A 1 00 0 0 (0480006C Expecting: A)",
  " 0 0 (04800064)",
  " 0 0 (04800064)",
  " 1 A 4 00010200 0 0 (0480006C Expecting: A)",
  " 1 A 3 fbffbf 0 0 (0480006C Expecting: A)",
  " 0 0",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 1 A 3 030405 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 1 A 3 030405 0 0 (0480006C Expecting: A)",
  " 1 A 3 030405 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 1 A 3 060708 0 0 (0480006C Expecting: A)",
  " 0 39 (04800064)",
  " 0 0 (04800066)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 1 A 3 030405 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 0 (04800066)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 0 (04800064)",
  " 0 0 (04800064)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 0 (04800064)",
  " 0 0 (04800064)",
  " 0 0 (04800064)",
  " 0 0 (04800064)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 0 (04800064)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 40 (04800064)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 21 (04800066)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 21 (04800066)",
  " 0 0",
  " 0 0 (0480006B)",
  " 0 16 (04800066)",
  " 0 16 (04800066)",
  " 0 0",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 a 3 000102 0 0 (0480006C Expecting: a)",
  " 0 0 (0480006C Expecting: A)",
  " 1  3 000102 0 0 (0480006C Expecting: )",
  " 0 0 (0480006C Expecting: A)",
  " 1 A B 3 000102 0 0 (0480006C Expecting: A B)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A  B 3 000102 0 0 (0480006C Expecting: A  B)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A-B 3 000102 0 0 (0480006C Expecting: A-B)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A--B 3 000102 0 0 (0480006C Expecting: A--B)",
  " 0 0 (0480006C Expecting: A)",
  " 1  A 3 000102 0 0 (0480006C Expecting:  A)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A  3 000102 0 0 (0480006C Expecting: A )",
  " 0 0 (0480006C Expecting: A)",
  " 1 -A 3 000102 0 0 (0480006C Expecting: -A)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A- 3 000102 0 0 (0480006C Expecting: A-)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A\tB 3 000102 0 0 (0480006C Expecting: A\tB)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0",
  " 0 0",
  " 1 é 3 000102 0 0 (0480006C Expecting: é)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (04800066)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 0 1256 (04800066)",
  " 0 911 (04800066)",
  " 0 904 (04800066)",
  " 1 A 750 0 0 (0480006C Expecting: A)",
  " 0 966",
  " 0 965",
  " 0 962",
  " 0 953",
  " 0 769",
  " 0 767",
  " 0 766",
  " 0 766",
  " 0 766",
  " 0 766",
  " 0 765",
  " 0 763",
  " 1 A 12 000102000102030405060708 0 0 (0480006C Expecting: A)",
  " 0 16 (04800066)",
  " 1 A 12 000102030405060708000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " CERTIFICATE: [CERTIFICATE] [X509 CERTIFICATE]",
  " X509 CERTIFICATE: [X509 CERTIFICATE]",
  " TRUSTED CERTIFICATE: [CERTIFICATE] [X509 CERTIFICATE] [TRUSTED CERTIFICATE]",
  " CERTIFICATE REQUEST: [CERTIFICATE REQUEST] [NEW CERTIFICATE REQUEST]",
  " X509 CRL: [X509 CRL]",
  " PKCS7: [CERTIFICATE] [PKCS7] [PKCS #7 SIGNED DATA]",
  " CMS: [CERTIFICATE] [PKCS7] [CMS]",
  " ANY PRIVATE KEY: [PRIVATE KEY] [ENCRYPTED PRIVATE KEY] [RSA PRIVATE KEY] [EC PRIVATE KEY] [DSA PRIVATE KEY] [ANY PRIVATE KEY]",
  " PRIVATE KEY: [PRIVATE KEY]",
  " PARAMETERS: [PARAMETERS] [EC PARAMETERS] [DSA PARAMETERS] [DH PARAMETERS] [X9.42 DH PARAMETERS]",
  " DH PARAMETERS: [DH PARAMETERS] [X9.42 DH PARAMETERS]",
  " X9.42 DH PARAMETERS: [X9.42 DH PARAMETERS]",
  " PUBLIC KEY: [PUBLIC KEY]",
  " 0 0 (0480006B)",
  " 0 0",
  " 0 0 (04800064)",
  " 0 0 (0480006B)",
  " 0 0 (04800069)",
  " 0 0 (04800072)",
  " 0 0 (0480006A)",
  " 0 0",
  " 0 0",
  " 0 0 (04800069)",
  " 0 0 (0480006B)",
  " 1024 0 1 A 9 000102030405060708 0 0 (0480006C Expecting: A)",
  " 1024 0 1 A 9 000102030405060708 0 0 (0480006C Expecting: A)",
  " 1024 0 1 A 9 000102030405060708 0 0 (0480006C Expecting: A)",
  " 1024 0 1 A 9 000102030405060708 0 0 (0480006C Expecting: A)",
  " 0 0 (04800067)",
  " 1024 0 1 A 9 000102030405060708 0 0 (0480006C Expecting: A)",
  " 0 0 (04800067)",
  " 0 0 (04800067)",
  " 0 0 (04800067)",
  " 0 0 (04800072)",
  " 0 0 (04800072)",
  " 0 0 (04800082)",
  " 0 0 (04800072)",
  " 1024 0 1 A 9 000102030405060708 0 0 (0480006C Expecting: A)",
  " 0 0 (0480006B)",
  " 1024 0 1 A 9 000102030405060708 0 0 (0480006C Expecting: A)",
  " 1024 0 1 A 9 000102030405060708 0 0 (0480006C Expecting: A)",
  " 1024 0 0 0 (1C800064) (04800065)",
  " 0 0 (1C800064) (04800065)",
  " 0 0 (04800068)",
  " 1 A 9 000102030405060708 0 0 (0480006C Expecting: A)",
  " 0 0 (1C800064) (04800065)",
  " 0 0 (04800066)",
  " 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 1 A 3 000102 0 0 (0480006C Expecting: A)",
  " 0 21 (04800066)",
  " 1 A 192 0 0 (0480006C Expecting: A)",
  " 1 rsa PRIVATE KEY 3 000102 0 0 (0480006C Expecting: ANY PRIVATE KEY)",
  " 1 Ec PRIVATE KEY 3 000102 0 0 (0480006C Expecting: ANY PRIVATE KEY)",
  " 0 0 (0480006C Expecting: ANY PRIVATE KEY)",
  " 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4",
  " 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4",
  " 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4 1 46 1 4",
  " 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4 1 44 1 4",
  " 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A) (0480006C Expecting: A)",
  " 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: )",
  " 84 1 000102 41 1 030405 80",
  " 91 1 000102 45 1 030405 87",
  " 84 0 84 0 84 (0480006C Expecting: A) (0480006C Expecting: A)",
  " 1 1",
  " 1 000102030405 1 060708 0 (0480006C Expecting: A)",
  " 1 000102030405 1 060708 0 (0480006C Expecting: A)",
  " 1 000102030405060708 0 0 (0480006C Expecting: A) (0480006C Expecting: A)",
  " 0 0 (0480006B)",
  " 0 16 (04800066)",
  " 0 16 (04800066)",
  " 1 A 50 0 0 (0480006C Expecting: A)",
  " 0 40",
  " 0 16",
  " 0 16",
  " 0 16 (04800066)",
  " 0 0 (04800081)",
  " 0 0 (04800072)",
  " 0 0 (1C800064) (04800065)",
  " 0 0 (0480006A)",
  " 0 0 (04800070)",
  " 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4",
  " 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4",
  " 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: ) (0480006C Expecting: )"]

/-- What a text gives for some calls, by the number of the line that they print (`crates/node-source/tests/openssl/pem.text`). -/
def by_text : List (Nat × String) := [
  (16, " 1 A 3 030405 0 0 (0480006C Expecting: A)"),
  (44, " 1 A 3 030405 0 0 (0480006C Expecting: A)"),
  (43, " 1 A 3 030405 0 0 (0480006C Expecting: A)"),
  (61, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (62, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (65, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (66, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (67, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (68, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (70, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (72, " 1 A 3 000102 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (190, " 1 A 9 00010229ecaf6a5b9e 0 0 (0480006C Expecting: A)"),
  (50, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (75, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (77, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (78, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (79, " 1 A 6 000102030405 0 0 (0480006C Expecting: A)"),
  (80, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (91, " 0 0 (0480006C Expecting: A  B)"),
  (95, " 0 0 (0480006C Expecting: A--B)"),
  (97, " 0 0 (0480006C Expecting:  A)"),
  (99, " 0 0 (0480006C Expecting: A )"),
  (101, " 0 0 (0480006C Expecting: -A)"),
  (103, " 0 0 (0480006C Expecting: A-)"),
  (105, " 0 0 (0480006C Expecting: A\tB)"),
  (107, " 1 A:B 3 000102 0 0 (0480006C Expecting: A:B)"),
  (108, " 0 0 (0480006C Expecting: A)"),
  (109, " 0 0 (0480006C Expecting: é)"),
  (170, " 0 0 (0480006C Expecting: A)"),
  (174, " 0 0 (0480006C Expecting: A)"),
  (221, " 1 A 3 000102 1 A 3 030405 0 0 (0480006C Expecting: A)"),
  (222, " 1 A 3 000102 0 0 (0480006C Expecting: A)"),
  (223, " 0 0 (0480006C Expecting: A)"),
  (224, " 0 0 (04800066)"),
  (225, " 0 0 (04800066)"),
  (226, " 0 0 (0480006B)"),
  (227, " 1 A 192 0 0 (0480006C Expecting: A)"),
  (228, " 0 0 (0480006C Expecting: ANY PRIVATE KEY)"),
  (229, " 0 0 (0480006C Expecting: ANY PRIVATE KEY)"),
  (230, " 0 0 (0480006C Expecting: ANY PRIVATE KEY)"),
  (235, " 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4 1 43 1 4"),
  (236, " 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4 1 41 1 4"),
  (239, " 84 1 000102 41 1 030405 80"),
  (250, " 1 A 63 0 0 (0480006C Expecting: A)"),
  (251, " 1 A 12 000102000102000102030405 0 0 (0480006C Expecting: A)"),
  (259, " 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4 1 4")]

def wanted : List String := released.mapIdx fun i line => (by_text.lookup (i + 1)).getD line

/-- spec 021 FR25: what the same calls print here is what they print in the release, but for the lines that a text gives otherwise (DEC-15). -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.PemTest
