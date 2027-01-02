import Node.Cpp.Memory
import NodeHost.Openssl.KeyState
import NodeHost.Openssl.Property
import NodeHost.Openssl.SecureHeap

/-!
# What OpenSSL keeps for Node's C++

Node's C++ calls OpenSSL 3.5.10. In this directory those functions stand over our own `Crypto`, by hand: what an algorithm computes comes from its standard, and what a function does from its page in the manual (`openssl-manual`).
What no page says comes from OpenSSL's own files, each with its link (spec 021 DEC-15): names, numbers and texts from its tables (`NodeHost.Gen.OpensslNames`, `NodeHost.Gen.OpensslErrors`), and how the library finds an algorithm by
its name (`NodeHost.Openssl.Names`). The pinned release runs the same calls for the comparison (`NodeHost.Calls`, made from the files in `crates/node-source/tests/openssl`).

Nearly all types of OpenSSL are only declared in its headers, so that C++ has a pointer and never looks behind it. Such an object is 16 bytes of C++'s memory here: how many have it, and a number, by which a list of the process has
what it is.
-/

namespace NodeHost.Openssl

open Node.Cpp (Ptr)

/-- The kinds of algorithms: what `EVP_MD_fetch` and its like ask for. -/
inductive Kind where
  | digest | cipher | code | derivation | generator | key | exchange | signature | encryption | encapsulation | decoder | encoder | store
deriving DecidableEq, Repr, Inhabited, Hashable

/-- The names of algorithms that the library knows. All names of one algorithm have one number, from 1 on. -/
structure Names where
  /-- By the names in small letters. -/
  numbers : Std.HashMap String Nat := {}
  /-- The names that have the number `n + 1`, the first one first. -/
  all : Array (List String) := #[]
  /-- The kinds that have brought theirs. -/
  brought : List Kind := []
deriving Inhabited

/-- A library context (`OSSL_LIB_CTX(3)`): what one part of a program has for itself. -/
structure LibraryContext where
  /-- Nothing before the first question for a name. -/
  names : Option Names := none
  /-- The query that stands behind every one, when somebody has set any (`EVP_set_default_properties(3)`). -/
  defaults : Option (List Property.Clause) := none
  /-- What has been fetched: of a kind, by the number of the name and the query, the place of the algorithm. Who asks again gets that, and the query isn't read again. -/
  fetched : Std.HashMap (Kind × Nat × String) Nat := {}
  /-- How many threads the library may begin (`OSSL_set_max_threads(3)`). -/
  threads : Nat := 0
deriving Inhabited

/-- A number of any size: a `BIGNUM`, with its sign, which zero can have too. -/
structure BigNumber where
  magnitude : Nat := 0
  isNegative : Bool := false
  /-- Whether its words are in the heap for secrets, if there is one, and where they are then. -/
  isSecret : Bool := false
  place : Ptr := .null
  /-- For how many words it has room. -/
  room : Nat := 0
deriving Inhabited

/-- A parameter that a builder will make (`OSSL_PARAM_BLD_DEF`): a number or a text, or zeros. -/
structure Building where
  name : Ptr
  kind : UInt32
  size : Nat
  number : Ptr := .null
  text : Ptr := .null
  isSecret : Bool := false

/-- A certificate (`x509_st`), by what it was read from and by its parts, each of which a caller can ask for and keeps its address. -/
structure CertificateParts where
  /-- The octets of `tbsCertificate` as they came: "This is because some objects cache the encoding for efficiency reasons" (d2i_X509(3)). -/
  signed : ByteArray
  version : Int
  (serial notBefore notAfter issuer subject key outerAlgorithm innerAlgorithm signature : Ptr)
  extensions : List Ptr
  /-- What stands behind a trusted certificate (`X509_CERT_AUX`). -/
  trust : ByteArray := .empty

/-- What stands behind one of OpenSSL's pointers. -/
inductive Item where
  /-- Nothing any more: the number is free for another one. -/
  | ended
  | hashing (own : Hashing)
  | ciphering (own : Ciphering)
  | coding (own : Coding)
  | derivation (own : Deriving)
  | context (own : LibraryContext)
  | number (own : BigNumber)
  /-- A `BN_CTX`. -/
  | workspace
  /-- A `BN_GENCB`: a function and what it gets. -/
  | report (own : Option (Ptr × Ptr))
  /-- An `OSSL_PARAM_BLD`, the last one first. -/
  | builder (own : List Building)
  /-- An `EC_GROUP`, by the place of its curve. -/
  | curve (own : Nat)
  /-- An `EC_POINT` of a curve. -/
  | point (curve : Nat) (own : Crypto.Ec.Point)
  /-- An `ECDSA_SIG`: two numbers, or null. -/
  | signature (r s : Ptr)
  /-- An `EVP_PKEY`. -/
  | key (own : Key)
  /-- An `EVP_PKEY_CTX`. -/
  | keyContext (own : KeyContext)
  /-- An `ASN1_OBJECT` that has no number in the library, by the octets of its identifier. -/
  | object (own : ByteArray)
  /-- An `X509_ALGOR`: its object, and its parameters by their kind and their value. -/
  | algorithm (object : Ptr) (kind : Int32) (value : Ptr)
  /-- An `X509_NAME_ENTRY`, with the number of the set in which it stands. -/
  | entry (set : Nat) (object value : Ptr)
  /-- An `X509_NAME`: where its encoding is and how long, and its entries. -/
  | name (place : Ptr) (size : Nat) (entries : List Ptr)
  /-- An `X509_EXTENSION`. -/
  | extension (object : Ptr) (isCritical : Bool) (value : Ptr)
  /-- An `X509_PUBKEY`, and its key once somebody has asked for it. -/
  | keyInfo (encoded : ByteArray) (algorithm bits : Ptr) (key : Option Ptr)
  /-- An `X509`. -/
  | certificate (own : CertificateParts)
deriving Inhabited

/-- What the library keeps in a process. -/
structure Library where
  items : Array Item := #[]
  /-- The numbers of those that have ended. -/
  free : List Nat := []
  /-- The context of who names none. -/
  main : LibraryContext := {}
  /-- Where the arrays are that describe parameters, by the number of what takes them. -/
  descriptions : Std.HashMap Nat Ptr := {}
  /-- The heap for secrets, if somebody has made it. -/
  secureHeap : Option SecureHeap := none
  /-- Where its texts are that nobody gives back, such as names. -/
  texts : Std.HashMap String Ptr := {}
  /-- The place for a code for which nobody gives one (`HMAC(3)`). -/
  code : Ptr := .null
  /-- What the program has told the provider, each setting with its value, the last one first. -/
  settings : List (String × String) := []
deriving Inhabited

/-- An error in the queue of a thread (`ERR_get_error(3)`, `ERR_new(3)`). -/
structure Fault where
  /-- The part of the library and the reason, as one number. -/
  code : UInt64 := 0
  /-- How many marks it has (`ERR_set_mark(3)`). -/
  marks : Nat := 0
  /-- Whether it was taken back. It counts until somebody asks for the errors. -/
  isTakenBack : Bool := false
  file : String := ""
  line : Int := -1
  function : String := ""
  text : String := ""
deriving Inhabited

end NodeHost.Openssl
