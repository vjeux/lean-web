import Node.Cpp.Memory
import Std.Data.HashMap

/-!
# What OpenSSL keeps for Node's C++

Node's C++ calls OpenSSL 3.5.10. In this directory those functions stand over our own `Crypto`, by hand: what an algorithm computes comes from its standard, what a function does from its page in the manual (`openssl-manual`), and
what that leaves open from the lines that the pinned release gives for the same calls (`NodeHost.Calls`, made from the files in `crates/node-source/tests/openssl`). Names, numbers and texts are what the release says of
itself (`spec-data/openssl/`, `NodeHost.Gen.OpensslNames`, `NodeHost.Gen.OpensslErrors`).

Whoever wrote this had read C files of OpenSSL on Jan 1 2027, which `spec-data/openssl/3.5.10/LICENSE.md` names. Nothing here is made from them.

Nearly all types of OpenSSL are only declared in its headers, so that C++ has a pointer and never looks behind it. Such an object is 16 bytes of C++'s memory here: how many have it, and a number, by which a list of the process has
what it is.
-/

namespace NodeHost.Openssl

open Node.Cpp (Ptr)

/-- A digest on its way (`EVP_MD_CTX`). -/
structure Hashing where
  /-- What `EVP_DigestInit_ex` was given last. -/
  given : Ptr := .null
  /-- The number of the digest among those of the provider. -/
  digest : Option Nat := none
  /-- The pieces of the message, the last one first. -/
  pieces : List ByteArray := []
  /-- How many bytes come out. Of a function that gives as many as somebody asks for, 0 as long as nobody has. -/
  length : Nat := 0
  hasEnded : Bool := false
  /-- A beginning has failed, after which nothing but another one has a meaning. -/
  hasFailed : Bool := false
deriving Inhabited

def Hashing.message (own : Hashing) : ByteArray := own.pieces.foldr (fun piece all => all ++ piece) .empty

/-- What stands behind one of OpenSSL's pointers. -/
inductive Item where
  /-- Nothing any more: the number is free for another one. -/
  | ended
  | hashing (own : Hashing)
deriving Inhabited

/-- The kinds of algorithms: what `EVP_MD_fetch` and its like ask for. -/
inductive Kind where
  | digest | cipher | code | derivation | generator | key | exchange | signature | encryption | encapsulation | decoder | encoder | store
deriving DecidableEq, Repr, Inhabited

/-- The names of algorithms that the library knows. All names of one algorithm have one number, from 1 on. -/
structure Names where
  /-- By the names in small letters. -/
  numbers : Std.HashMap String Nat := {}
  /-- The names that have the number `n + 1`, the first one first. -/
  all : Array (List String) := #[]
  /-- The kinds that have brought theirs. -/
  brought : List Kind := []
deriving Inhabited

/-- What the library keeps in a process. -/
structure Library where
  items : Array Item := #[]
  /-- The numbers of those that have ended. -/
  free : List Nat := []
  /-- Nothing before the first question for a name. -/
  names : Option Names := none
  /-- Whether only implementations are asked for that FIPS allows (`EVP_default_properties_enable_fips(3)`). -/
  onlyFips : Bool := false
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
