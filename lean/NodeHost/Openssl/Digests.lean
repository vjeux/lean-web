import Crypto.Mac.Hmac
import NodeHost.Openssl.Basic

/-!
# OpenSSL's digests

`EVP_DigestInit(3)` and `HMAC(3)` over the hash functions of `Crypto`. A digest is known in two ways: by the older functions, which have a table of names (`EVP_get_digestbyname`), and from the provider (`EVP_MD_fetch`). An older
one leads to the provider's of the same name once it is used. What no page says is in the lines of `NodeHost.Calls.DigestsTest`: what a context does before its beginning and after its end, and what each digest makes of a length that is
not its own.
-/

namespace NodeHost.Openssl.Digests

open Node.Cpp (M Ptr load store missing)

/-! ## What they compute -/

/-- How a digest gives its bytes. They differ when somebody asks for another length than its own (`EVP_DigestFinalXOF`). -/
inductive Function where
  /-- One over words in blocks: nothing for a length that is too short. -/
  | blocks (own : Crypto.Hash)
  /-- A sponge with a length of its own: the whole digest for any length, and nothing for none. -/
  | sponge (own : Crypto.Hash)
  /-- BLAKE2: a length that is too short is an error of the provider. -/
  | blake (own : Crypto.Hash)
  /-- As many bytes as somebody asks for (FIPS 202, 6.2; SP 800-185, 3.3): the rate and the bits behind the message. -/
  | extendable (rate : Nat) (suffix : Crypto.Sha3.Suffix)
  /-- No bytes at all. -/
  | nothing

/-- The digests of the provider by their names there (`OSSL_PROVIDER-default(7)`, "Hashing Algorithms / Message Digests"). -/
def functions : List (String × Function) := [
  ("SHA1", .blocks .sha1), ("SHA2-224", .blocks .sha224), ("SHA2-256", .blocks .sha256), ("SHA2-256/192", .blocks .sha256_192), ("SHA2-384", .blocks .sha384), ("SHA2-512", .blocks .sha512),
  ("SHA2-512/224", .blocks .sha512_224), ("SHA2-512/256", .blocks .sha512_256), ("SHA3-224", .sponge .sha3_224), ("SHA3-256", .sponge .sha3_256), ("SHA3-384", .sponge .sha3_384), ("SHA3-512", .sponge .sha3_512),
  ("KECCAK-224", .sponge .keccak224), ("KECCAK-256", .sponge .keccak256), ("KECCAK-384", .sponge .keccak384), ("KECCAK-512", .sponge .keccak512),
  ("SHAKE-128", .extendable 168 .xof), ("SHAKE-256", .extendable 136 .xof), ("KECCAK-KMAC-128", .extendable 168 .custom), ("KECCAK-KMAC-256", .extendable 136 .custom),
  ("BLAKE2S-256", .blake .blake2s256), ("BLAKE2B-512", .blake .blake2b512), ("SM3", .blocks .sm3), ("MD5", .blocks .md5), ("MD5-SHA1", .blocks .md5Sha1), ("RIPEMD-160", .blocks .ripemd160), ("NULL", .nothing)]

/-- A digest of the provider: what it says of itself, and what it computes. -/
structure Provided where
  says : Gen.Digest
  function : Option Function

def provided : Array Provided := (Gen.digests.map fun own => { says := own.own, function := functions.lookup own.own.name }).toArray

/-- Its flag `EVP_MD_FLAG_XOF`: it gives as many bytes as somebody asks for. -/
def isExtendable (own : Gen.Digest) : Bool := own.flags / 2 % 2 == 1

/-- The hash function that a digest is by itself, if it has a length of its own. -/
def Function.hash? : Function → Option Crypto.Hash
  | .blocks own | .sponge own | .blake own => some own
  | .extendable .. | .nothing => none

/-! ## The older names -/

def older : Array (Gen.Older Gen.Digest) := Gen.digestNames.toArray
def olderPlaces : Std.HashMap String Nat := placesOf Gen.digestNames

/-- `EVP_get_digestbyname()` -/
def byName (name : Ptr) : M Ptr := do match ← olderBy Gen.digestNames olderPlaces .digest (← C.pathAt name) with
  | some i => return constant olderDigest i
  | none => return .null

/-- `EVP_sha256()` and its like: an older one by its name, and by no name `EVP_md_null()`. -/
def named (name : String) : Ptr := constant olderDigest (if name.isEmpty then Gen.digestNames.length - 1 else (olderPlaces[name]?).getD 0)

/-- `EVP_MD_do_all_sorted()`: a name that leads to another one comes without a digest, and with the other one. -/
def allByName (call : (f own from_ to_ data : Ptr) → M Unit) (f data : Ptr) : M Unit := do
  for (own, i) in Gen.digestNames.zipIdx do
    if own.name.isEmpty then continue
    let from_ ← textOf own.name
    match own.leads with
    | .own _ => call f (constant olderDigest i) from_ .null data
    | .alias to_ _ => call f .null from_ (← textOf to_) data

/-! ## From the provider -/

/-- `EVP_MD_fetch()`: nobody gives one back, for it is always the same. -/
def fetch (_library name query : Ptr) : M Ptr := do
  match ← Openssl.fetch .digest (← C.pathAt name) (← if query == .null then pure none else some <$> C.pathAt query) with
  | some i => return constant providedDigest i
  | none => return .null

/-- `EVP_MD_do_all_provided()` -/
def allProvided (call : (f own data : Ptr) → M Unit) (_library f data : Ptr) : M Unit := do
  for i in ← inOrder .digest do call f (constant providedDigest i) data

/-! ## What they say of themselves -/

def says (own : Ptr) : Option Gen.Digest := match constant? olderDigest own with
  | some i => do match (← older[i]?).leads with
    | .own says => some says
    | .alias .. => none
  | none => (constant? providedDigest own).bind fun i => (provided[i]?).map (·.says)

/-- The reason `EVP_R_MESSAGE_DIGEST_IS_NULL`. -/
def isNull : Nat := 159

/-- `EVP_MD_get_size()` -/
def size (own : Ptr) : M Int32 := do match says own with
  | some says => return Int32.ofNat says.size
  | none => raise ofDigests isNull; return -1
/-- `EVP_MD_get_type()` -/
def type (own : Ptr) : M Int32 := return ((says own).map fun says => Int32.ofNat says.nid).getD 0
/-- `EVP_MD_get_flags()` -/
def flags (own : Ptr) : M UInt64 := return ((says own).map fun says => UInt64.ofNat says.flags).getD 0
/-- `EVP_MD_get0_name()` -/
def name (own : Ptr) : M Ptr := match says own with
  | some says => textOf says.name
  | none => return .null
/-- `EVP_MD_get0_provider()`: an older one has none. -/
def providerOf (own : Ptr) : M Ptr := return if (constant? providedDigest own).isSome then provider else .null
/-- `EVP_MD_is_a()`: whether both names have one number, also when nobody knows either. -/
def isA (own name : Ptr) : M Int32 := do match says own with
  | none => return 0
  | some says =>
    let names ← names
    let n := names.number (← C.pathAt name)
    return if names.number says.name == n && (n != 0 || (constant? olderDigest own).isSome) then 1 else 0
/-- `EVP_MD_names_do_all()`: an older one has no names to say. -/
def allNames (call : (f name data : Ptr) → M Unit) (own f data : Ptr) : M Int32 := do
  let some i := constant? providedDigest own | return 1
  let names ← names
  let n := names.number ((provided[i]?).map (·.says.name) |>.getD "")
  for name in (names.all[n - 1]?).getD [] do call f (← textOf name) data
  return 1

/-! ## A digest on its way -/

def hashingAt (context : Ptr) : M Hashing := do match ← itemAt context with
  | .hashing own => return own
  | _ => Node.Cpp.undefined "a context of a digest that is none"
/-- One that goes on: the release ends with the process when somebody gives bytes to one whose last beginning has failed. -/
def goingOn (context : Ptr) : M Hashing := do
  let own ← hashingAt context
  if own.hasFailed then Node.Cpp.undefined "a digest whose beginning has failed"
  return own
def change (context : Ptr) (own : Hashing) : M Unit := setItem context (.hashing own)

/-- `EVP_MD_CTX_new()` -/
def newContext : M Ptr := newItem (.hashing {})
/-- `EVP_MD_CTX_get0_md()`: what it was given last. -/
def given (context : Ptr) : M Ptr := return (← hashingAt context).given
/-- `EVP_MD_CTX_copy()` -/
def copy (to_ from_ : Ptr) : M Int32 := do change to_ (← hashingAt from_); return 1

/-- The provider's digest to one that was given. An older one asks for the name that it has, as anybody would. -/
def providedOf (own : Ptr) (query : Option String) : M (Option Nat) := match constant? providedDigest own, says own with
  | some i, _ => return some i
  | none, some says => if says.nid = 0 then return Gen.digests.findIdx? (·.own.name == "NULL") else Openssl.fetch .digest says.name query
  | none, none => return none

/-- `EVP_DigestInit_ex()`. A context that has the same digest from the provider keeps the length that was asked for, and so does one that is given none. -/
def begin_ (context type _engine : Ptr) : M Int32 := do
  let own ← if type == .null then goingOn context else hashingAt context
  if type == .null then
    if own.digest.isNone then
      raise ofDigests 139  -- `EVP_R_NO_DIGEST_SET`
      return 0
    change context { own with pieces := [], hasEnded := false }
    return 1
  match ← providedOf type (some "") with
  | none =>
    raise ofDigests 134  -- `EVP_R_INITIALIZATION_ERROR`
    change context { given := type, hasFailed := own.digest.isSome || own.hasFailed }
    return 0
  | some i =>
    let isSame := own.digest == some i && (constant? providedDigest type).isSome
    change context { given := type, digest := some i, length := if isSame then own.length else ((provided[i]?).map (·.says.size)).getD 0 }
    return 1

/-- `EVP_DigestUpdate()`. No bytes are always right. -/
def update (context data : Ptr) (n : UInt64) : M Int32 := do
  if n == 0 then return 1
  let own ← goingOn context
  if own.digest.isNone then return 0
  if own.hasEnded then
    raise ofDigests 189  -- `EVP_R_UPDATE_ERROR`
    return 0
  change context { own with pieces := (← readBytes data n.toNat) :: own.pieces }
  return 1

/-- `EVP_MD_CTX_get_size_ex()`: of one that gives as many bytes as somebody asks for, how many that are, or -1 as long as nobody has. -/
def contextSize (context : Ptr) : M Int32 := do
  let own ← hashingAt context
  let some i := own.digest | return ← size own.given
  let some digest := provided[i]? | return -1
  return if isExtendable digest.says && own.length = 0 then -1 else Int32.ofNat own.length

/-- The function of a digest that has begun. -/
def functionOf (own : Hashing) : M (Option Function) := match own.digest with
  | none => return none
  | some i => match provided[i]? with
    | some { function := some function, .. } => return some function
    | some { says, .. } => missing s!"the digest {says.name}"
    | none => return none

/-- `EVP_DigestFinal_ex()`: nothing as long as the length isn't known, and that ends nothing. -/
def final (context to_ size : Ptr) : M Int32 := do
  let own ← goingOn context
  let some function ← functionOf own | return 0
  let n ← contextSize context
  if n < 0 then return 0
  if own.hasEnded then
    raise ofDigests 188  -- `EVP_R_FINAL_ERROR`
    return 0
  let message := own.message
  putBytes to_ <| match function with
    | .blocks hash | .sponge hash | .blake hash => hash.digest message
    | .extendable rate suffix => Crypto.Sha3.keccak rate suffix message (8 * message.size) (8 * own.length)
    | .nothing => .empty
  if size != .null then store size (UInt32.ofNat own.length)
  change context { own with pieces := [], hasEnded := true }
  return 1

/-- `EVP_DigestFinalXOF()`: so many bytes. A digest with a length of its own gives all of them or none. -/
def finalOf (context to_ : Ptr) (n : UInt64) : M Int32 := do
  let own ← goingOn context
  let some function ← functionOf own
    | raise ofDigests 218  -- `EVP_R_INVALID_NULL_ALGORITHM`
      return 0
  if own.hasEnded then
    raise ofDigests 188
    return 0
  let (n, message) := (n.toNat, own.message)
  let (gives, out) : Bool × ByteArray := match function with
    | .blocks hash => if n < hash.outputSize then (false, .empty) else (true, hash.digest message)
    | .sponge hash => (true, if n = 0 then .empty else hash.digest message)
    | .blake hash => if 0 < n && n < hash.outputSize then (false, .empty) else (true, if n = 0 then .empty else hash.digest message)
    | .extendable rate suffix => (true, Crypto.Sha3.keccak rate suffix message (8 * message.size) (8 * n))
    | .nothing => (true, .empty)
  if !gives && function matches .blake _ then raise ofProvider 218  -- `PROV_R_INVALID_DIGEST_SIZE`
  putBytes to_ out
  change context { own with pieces := [], hasEnded := true, length := if function matches .extendable .. then n else own.length }
  return if gives then 1 else 0

/-- `EVP_Digest()`: all of it at once. -/
def whole (data : Ptr) (n : UInt64) (to_ size type engine : Ptr) : M Int32 := do
  let context ← newContext
  let done ← if (← begin_ context type engine) == 0 then pure 0 else if (← update context data n) == 0 then pure 0 else final context to_ size
  freeItem context
  return done

/-- `HMAC()`: where nobody gives a place for the code, it stands in one of the library's own. An older digest is asked for by its name here. One that says no size gives no code, and neither does one with a length that somebody
can choose. -/
def hmac (type key : Ptr) (keySize : Int32) (data : Ptr) (n : UInt64) (to_ size : Ptr) : M Ptr := do
  if (← Digests.size type) ≤ 0 then return .null
  let some says := says type | return .null
  let none_ : M Ptr := do
    if size != .null then store size (0 : UInt32)
    return .null
  let some i ← (if (constant? providedDigest type).isSome then providedOf type none else Openssl.fetch .digest says.name none) | return ← none_
  let some function := (provided[i]?).bind (·.function) | missing s!"the digest {says.name}"
  let some hash := function.hash? | return ← none_
  let code := Crypto.hmac hash (← readBytes key keySize.toNatClampNeg) (← readBytes data n.toNat)
  if to_ == .null && (← library).code == .null then
    let p ← Node.Cpp.alloc 64
    modifyLibrary fun l => { l with code := p }
  let to_ ← if to_ == .null then pure (← library).code else pure to_
  putBytes to_ code
  if size != .null then store size (UInt32.ofNat code.size)
  return to_

end NodeHost.Openssl.Digests
