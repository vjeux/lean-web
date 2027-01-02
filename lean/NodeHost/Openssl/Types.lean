import Node.Cpp.Memory
import NodeHost.Openssl.CipherState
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

/-- What a digest of the provider keeps of a message (`algctx` of an `EVP_MD_CTX`). -/
structure HashState where
  /-- The pieces of the message, the last one first. -/
  pieces : List ByteArray := []
  /-- How many bytes come out. Of a function that gives as many as somebody asks for, nothing as long as nobody has. -/
  length : Option Nat := none
deriving Inhabited

def HashState.message (own : HashState) : ByteArray := own.pieces.foldr (fun piece all => all ++ piece) .empty

/-- A digest on its way: an `EVP_MD_CTX`, whose fields are in [`crypto/evp/evp_local.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_local.h). -/
structure Hashing where
  /-- What `EVP_DigestInit_ex` was given last (`reqdigest`). -/
  given : Ptr := .null
  /-- The digest that it came to, by its place among those of the provider (`digest`). -/
  digest : Option Nat := none
  /-- What that one keeps. There is none when a beginning has failed on the way. -/
  state : Option HashState := none
  /-- `EVP_MD_CTX_FLAG_FINALISED` -/
  hasEnded : Bool := false
deriving Inhabited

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

/-- What stands behind one of OpenSSL's pointers. -/
inductive Item where
  /-- Nothing any more: the number is free for another one. -/
  | ended
  | hashing (own : Hashing)
  | ciphering (own : Ciphering)
  | context (own : LibraryContext)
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
  file : String := ""
  line : Int := -1
  function : String := ""
  text : String := ""
deriving Inhabited

end NodeHost.Openssl
