import Crypto.Mac.Hmac
import NodeHost.Openssl.Memory

/-!
# OpenSSL's digests

`EVP_DigestInit(3)` and `HMAC(3)` over the hash functions of `Crypto`. A digest is known in two ways: by the older functions, which have a table of names (`EVP_get_digestbyname(3)`), and from the provider (`EVP_MD_fetch(3)`). An
older one leads to the provider's of the same name once it is used. What the pages leave open is from the library's own files: what a context does in [`crypto/evp/digest.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/digest.c), what a digest says of itself in
[`crypto/evp/evp_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_lib.c), and what each digest makes of a length in `providers/implementations/digests/`. `NodeHost.Calls.DigestsTest` holds it to the release.
-/

namespace NodeHost.Openssl.Digests

open Node.Cpp (M Ptr load store missing undefined)

/-! ## What they compute -/

/-- How a digest gives its bytes, which shows when somebody asks for another length than its own (`EVP_DigestFinalXOF(3)`). -/
inductive Function where
  /-- One over words in blocks ([`digestcommon.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/include/prov/digestcommon.h)): nothing for a length that is too short. -/
  | blocks (own : Crypto.Hash)
  /-- A sponge with a length of its own ([`sha3_prov.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/digests/sha3_prov.c)): the whole digest for any length, and nothing for none. -/
  | sponge (own : Crypto.Hash)
  /-- BLAKE2 ([`blake2_prov.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/digests/blake2_prov.c)): nothing for no length, and an error for one that is too short. -/
  | blake (own : Crypto.Hash)
  /-- As many bytes as somebody asks for (FIPS 202, 6.2; SP 800-185, 3.3): the rate and the bits behind the message. -/
  | extendable (rate : Nat) (suffix : Crypto.Sha3.Suffix)
  /-- No bytes at all ([`null_prov.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/digests/null_prov.c)). -/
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
  says : Digest
  function : Option Function

def provided : Array Provided := digests.map fun own => { says := own, function := functions.lookup own.name }
def saidAt (i : Nat) : Digest := ((provided[i]?).map (·.says)).getD default
def functionAt (i : Nat) : M Function := match provided[i]? with
  | some { function := some function, .. } => return function
  | some { says, .. } => missing s!"the digest {says.name}"
  | none => undefined "a digest that is none"

/-- The hash function that a digest is by itself, if it has a length of its own. -/
def Function.hash? : Function → Option Crypto.Hash
  | .blocks own | .sponge own | .blake own => some own
  | .extendable .. | .nothing => none
/-- Whether a context says how long its digest is, and not the digest: `get_ctx_params` of SHAKE and BLAKE2. -/
def Function.saysLength : Function → Bool
  | .blake _ | .extendable .. => true
  | _ => false

/-- The function of a digest for its end, `OSSL_FUNC_digest_final` of provider-digest(7), with a place for `room` bytes: whether all went well, the bytes, and how many it says that there are. -/
def Function.end_ (function : Function) (state : HashState) (room : Nat) : M (Bool × ByteArray × Nat) := do
  let message := state.message
  match function with
  | .blocks hash => return if room < hash.outputSize then (false, .empty, 0) else (true, hash.digest message, hash.outputSize)
  | .sponge hash => return (true, if room = 0 then .empty else hash.digest message, hash.outputSize)
  | .blake hash =>
    if 0 < room && room < hash.outputSize then
      raise ofProvider 218  -- `PROV_R_INVALID_DIGEST_SIZE`
      return (false, .empty, hash.outputSize)
    return (true, if room = 0 then .empty else hash.digest message, hash.outputSize)
  | .extendable rate suffix => match state.length with
    | none =>
      raise ofProvider 166  -- `PROV_R_INVALID_DIGEST_LENGTH`
      return (false, .empty, 0)
    | some n => return (true, if room = 0 then .empty else Crypto.Sha3.keccak rate suffix message (8 * message.size) (8 * n), n)
  | .nothing => return (true, .empty, 0)

/-! ## The older ones -/

/-- What the library adds when it begins, where a name that leads to another one is no digest, and behind it `EVP_md_null(3)`. -/
def older : Array (Option Digest) := (Gen.addedDigests.map fun
  | .method own => some (ofOlderDigest own)
  | .alias .. => none).toArray.push (some (ofOlderDigest Gen.nullDigest))

/-- `EVP_get_digestbyname(3)` -/
def byName (name : Ptr) : M Ptr := do match ← olderBy .digest olderDigestPlaces (← C.pathAt name) with
  | some i => return constant olderDigest i
  | none => return .null

/-- `EVP_sha256(3)` and its like: an older one by its name, and by no name `EVP_md_null(3)`. -/
def named (name : String) : Ptr := constant olderDigest (if name.isEmpty then older.size - 1 else (placeBy olderDigestPlaces name).getD 0)

/-- `EVP_MD_do_all_sorted` in [`crypto/evp/names.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/names.c): a name that leads to another one comes without a digest, and with the other one. -/
def allByName (call : (f own from_ to_ data : Ptr) → M Unit) (f data : Ptr) : M Unit := do
  for own in olderInOrder .digest do
    let from_ ← textOf own.name
    match own.leads with
    | .inl i => call f (constant olderDigest i) from_ .null data
    | .inr to_ => call f .null from_ (← textOf to_) data

/-! ## From the provider -/

/-- The library that somebody means: the one of the process, for Node makes no other. -/
def ofProcess (library : Ptr) : M Unit := if library == .null then pure () else missing "a library context of its own"

/-- `EVP_MD_fetch(3)`: nobody gives one back, for it is always the same. -/
def fetch (library name query : Ptr) : M Ptr := do
  ofProcess library
  match ← Openssl.fetch .digest (← C.pathAt name) (← if query == .null then pure none else some <$> C.pathAt query) with
  | some i => return constant providedDigest i
  | none => return .null

/-- `EVP_MD_do_all_provided(3)` -/
def allProvided (call : (f own data : Ptr) → M Unit) (library f data : Ptr) : M Unit := do
  ofProcess library
  for i in ← inOrder .digest do call f (constant providedDigest i) data

/-! ## What they say of themselves -/

/-- What a pointer leads to, if it is a digest. -/
def says? (own : Ptr) : Option Digest := match constant? olderDigest own with
  | some i => (older[i]?).join
  | none => (constant? providedDigest own).map saidAt
def says (own : Ptr) : M Digest := match says? own with
  | some says => return says
  | none => undefined "a digest that is none"

/-- `EVP_MD_get_size(3)`: for none an error and -1. -/
def size (own : Ptr) : M Int32 := do
  if own == .null then
    raise ofDigests 159  -- `EVP_R_MESSAGE_DIGEST_IS_NULL`
    return -1
  return Int32.ofNat (← says own).size
/-- `EVP_MD_get_type(3)` -/
def type (own : Ptr) : M Int32 := return Int32.ofNat (← says own).nid
/-- `EVP_MD_get_flags(3)` -/
def flags (own : Ptr) : M UInt64 := return UInt64.ofNat (← says own).flags
/-- `EVP_MD_get0_name(3)`: the first one of its list, and of an older one the short name of its object. -/
def name (own : Ptr) : M Ptr := if own == .null then return .null else do textOf (← says own).name
/-- `EVP_MD_get0_provider(3)`: an older one has none. -/
def providerOf (own : Ptr) : M Ptr := do
  let _ ← says own
  return if (constant? providedDigest own).isSome then provider else .null
/-- `EVP_MD_is_a(3)`: whether both names have one number (`evp_is_a` in [`crypto/evp/evp_fetch.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/evp_fetch.c)). The name of `EVP_md_null(3)` has none, as all names that nobody knows, so that one is any of these. -/
def isA (own name : Ptr) : M Int32 := do
  if own == .null then return 0
  let names ← names
  return if names.number (← C.pathAt name) = names.number (← says own).name then 1 else 0
/-- `EVP_MD_names_do_all(3)`: an older one has no names to say. -/
def allNames (call : (f name data : Ptr) → M Unit) (own f data : Ptr) : M Int32 := do
  let says ← says own
  let names ← names
  if (constant? providedDigest own).isSome then
    for name in names.named (names.number says.name) do call f (← textOf name) data
  return 1

/-! ## A digest on its way -/

def hashingAt (context : Ptr) : M Hashing := do match ← itemAt context with
  | .hashing own => return own
  | _ => undefined "a context of a digest that is none"
def change (context : Ptr) (own : Hashing) : M Unit := setItem context (.hashing own)
/-- What a context has for its digest. When a beginning has failed there is none, and OpenSSL goes on with a null pointer. -/
def stateOf (own : Hashing) : M HashState := match own.state with
  | some state => return state
  | none => undefined "a digest whose beginning has failed"

/-- `EVP_MD_CTX_new(3)` -/
def newContext : M Ptr := newItem (.hashing {})
/-- `EVP_MD_CTX_get0_md(3)`: what it was given last. -/
def given (context : Ptr) : M Ptr := if context == .null then return .null else return (← hashingAt context).given
/-- `EVP_MD_CTX_copy(3)`: the destination is emptied first, also when it is the same context. -/
def copy (to_ from_ : Ptr) : M Int32 := do
  if to_ != .null then change to_ {}
  if from_ == .null then
    raise ofDigests (fatal 258)  -- `ERR_R_PASSED_NULL_PARAMETER`
    return 0
  change to_ (← hashingAt from_)
  return 1

/-- `EVP_DigestInit_ex(3)`, by `evp_md_init_internal`. An older digest is fetched by the name of its object, `EVP_md_null(3)` as `NULL`, without any query. What the context has for a digest stays when it is given the same one from the
provider, or none, and with it the length that somebody has asked for; otherwise it goes first, also when no digest comes after it. -/
def begin_ (context type engine : Ptr) : M Int32 := do
  if engine != .null then missing "an engine"
  let own := { ← hashingAt context with hasEnded := false }
  if type == .null then
    change context own
    let some i := own.digest
      | raise ofDigests 139  -- `EVP_R_NO_DIGEST_SET`
        return 0
    change context { own with state := some (started i own.state) }
    return 1
  let isSame := own.digest.isSome && constant? providedDigest type == own.digest
  let own := { own with given := type, state := if isSame then own.state else none }
  change context own
  let says ← says type
  let i ← match constant? providedDigest type with
    | some i => pure i
    | none => match ← Openssl.fetch .digest (if says.nid = 0 then "NULL" else says.name) (some "") with
      | some i => pure i
      | none =>
        raise ofDigests 134  -- `EVP_R_INITIALIZATION_ERROR`
        return 0
  change context { own with digest := some i, state := some (started i own.state) }
  return 1
where
  /-- `newctx` and `init` of the provider: no message, and the length that was there, or the digest's own. -/
  started (i : Nat) : Option HashState → HashState
    | some state => { state with pieces := [] }
    | none => { length := if (saidAt i).size = 0 then none else some (saidAt i).size }

/-- `EVP_DigestUpdate(3)`: no bytes are always right, and after the end and without a digest none are. -/
def update (context data : Ptr) (n : UInt64) : M Int32 := do
  if n == 0 then return 1
  let own ← hashingAt context
  if own.hasEnded then
    raise ofDigests 189  -- `EVP_R_UPDATE_ERROR`
    return 0
  if own.digest.isNone then return 0
  let state ← stateOf own
  let piece ← readBytes data n.toNat
  change context { own with state := some { state with pieces := piece :: state.pieces } }
  return 1

/-- `EVP_MD_CTX_get_size_ex(3)`: what the context says of its length, and -1 as long as nobody has said one; the page has 0 for that. A digest with a length of its own says it, as the one that was given. -/
def contextSize (context : Ptr) : M Int32 := do
  let own ← hashingAt context
  let some i := own.digest | return ← size own.given
  if !(← functionAt i).saysLength then return ← size own.given
  match own.state.bind (·.length) with
  | none | some 0 => return -1
  | some n => return Int32.ofNat n

/-- `EVP_DigestFinal_ex(3)`: nothing as long as the length isn't known, and that ends nothing. -/
def final (context to_ size : Ptr) : M Int32 := do
  let own ← hashingAt context
  let some i := own.digest | return 0
  let n ← contextSize context
  if n < 0 then return 0
  if own.hasEnded then
    raise ofDigests 188  -- `EVP_R_FINAL_ERROR`
    return 0
  let (isDone, out, length) ← (← functionAt i).end_ (← stateOf own) n.toNatClampNeg
  putBytes to_ out
  change context { own with hasEnded := true }
  if size != .null then store size (UInt32.ofNat length)
  return if isDone then 1 else 0

/-- `EVP_DigestFinalXOF(3)`: so many bytes. One that gives as many as somebody asks for keeps the number for its next beginning; 2^64 - 1 stands there for none. -/
def finalOf (context to_ : Ptr) (n : UInt64) : M Int32 := do
  let own ← hashingAt context
  let some i := own.digest
    | raise ofDigests 218  -- `EVP_R_INVALID_NULL_ALGORITHM`
      return 0
  if own.hasEnded then
    raise ofDigests 188
    return 0
  let (function, state) := (← functionAt i, ← stateOf own)
  let state := if function matches .extendable .. then { state with length := if n == 0xFFFFFFFFFFFFFFFF then none else some n.toNat } else state
  let (isDone, out, _) ← function.end_ state n.toNat
  putBytes to_ out
  change context { own with state := some state, hasEnded := true }
  return if isDone then 1 else 0

/-- `EVP_Digest(3)`: all of it at once. -/
def whole (data : Ptr) (n : UInt64) (to_ size type engine : Ptr) : M Int32 := do
  let context ← newContext
  let done ← if (← begin_ context type engine) == 0 then pure 0 else if (← update context data n) == 0 then pure 0 else final context to_ size
  freeItem context
  return if done == 0 then 0 else 1

/-- `HMAC(3)`, which [`crypto/hmac/hmac.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/hmac/hmac.c) gives by `EVP_Q_mac(3)`: it fetches the code and then the digest by its name, also an older one. Where nobody gives a place, the code stands in one of the library's own.
There is none for a digest that says no size, for one whose length somebody can choose, and without a key, for which the data's place stands in when the key has no bytes. -/
def hmac (type key : Ptr) (keySize : Int32) (data : Ptr) (n : UInt64) (to_ size : Ptr) : M Ptr := do
  if (← Digests.size type) ≤ 0 then return .null
  if size != .null then store size (0 : UInt32)
  if (← Openssl.fetch .code "HMAC" none).isNone then return .null
  let some i ← Openssl.fetch .digest (← says type).name none | return .null
  let key := if key == .null && keySize == 0 then data else key
  if key == .null then return .null
  if keySize < 0 then return ← orNoMemory .null
  let some hash := (← functionAt i).hash? | return .null
  let code := Crypto.hmac hash (← readBytes key keySize.toNatClampNeg) (← readBytes data n.toNat)
  if to_ == .null && (← library).code == .null then
    let p ← Node.Cpp.alloc 64
    modifyLibrary fun l => { l with code := p }
  let to_ ← if to_ == .null then pure (← library).code else pure to_
  putBytes to_ code
  if size != .null then store size (UInt32.ofNat code.size)
  return to_

end NodeHost.Openssl.Digests
