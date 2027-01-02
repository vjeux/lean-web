import Crypto.Kdf.Hkdf
import Crypto.Kdf.Pbkdf2
import Crypto.Kdf.Scrypt
import NodeHost.Openssl.Codes

/-!
# OpenSSL's key derivations

`EVP_KDF(3)` with the derivations that Node asks for: HKDF, PBKDF2, scrypt and Argon2, each from its standard in `Crypto`. Their settings are on `EVP_KDF-HKDF(7)`, `EVP_KDF-PBKDF2(7)`, `EVP_KDF-SCRYPT(7)` and `EVP_KDF-ARGON2(7)`, and what
they do with a wrong one is from the provider's files in [`providers/implementations/kdfs/`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/kdfs), each above its part. What a context does is from [`crypto/evp/kdf_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/evp/kdf_lib.c).
`NodeHost.Calls.DerivationsTest` holds it to the release.
-/

namespace NodeHost.Openssl.Derivations

open Node.Cpp (M Ptr undefined unsupported)
open Crypto

/-- The reasons of the provider that these have besides those of `Modes`. -/
def missingDigest : Nat := 129
def missingPassword : Nat := 130
def missingSalt : Nat := 131
def invalidSaltLength : Nat := 112
def invalidIterations : Nat := 123
def invalidMode : Nat := 125
def extendableDigest : Nat := 183
def invalidOutputLength : Nat := 217
def invalidThreads : Nat := 234
def invalidMemory : Nat := 235

/-- What a derivation gives: its bytes, or nothing when it fails. -/
abbrev Given := Option ByteArray

/-- The bytes of a parameter (`OSSL_PARAM_get_octet_string(3)`), as many as there are. -/
def octetsIn (own : Parameter) : M (Option ByteArray) := Modes.octetsOf own own.size

/-- A password or a salt (`pbkdf2_set_membuf`, `scrypt_set_membuf`): no bytes are one too, whatever stands there, and a null pointer with a length is none. -/
def ofMemory (word : Parameter) : M (Option ByteArray × Bool) := do
  if word.size = 0 then return (some .empty, true)
  if word.data.isNone then return (none, true)
  let bytes ← octetsIn word
  return (bytes, bytes.isSome)

/-! ## HKDF: [`hkdf.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/kdfs/hkdf.c) -/

/-- `kdf_hkdf_set_ctx_params`. All that the settings say of `info` comes one behind the other, up to 32 KiB, where the page has 1,024 bytes. -/
def setHkdf (own : HkdfState) (context : Option Nat) (words : List Parameter) : M (HkdfState × Bool) := do
  let mut own := own
  if (named words "digest").isSome then
    let (digest, isRight) ← chosen .digest "digest" words context own.digest
    own := { own with digest }
    if !isRight then return (own, false)
    if digest.any isExtendable then return ← Modes.refused own extendableDigest
  if let some word := named words "mode" then
    let mode ← if word.kind == typeOfText then pure (["EXTRACT_AND_EXPAND", "EXTRACT_ONLY", "EXPAND_ONLY"].findIdx? (·.toLower == (textIn word).toLower)) else do
      let n ← word.asSigned
      pure (n.bind fun n => if 0 ≤ n && n ≤ 2 then some n.toNat else none)
    let some mode := mode | return ← Modes.refused own invalidMode
    own := { own with mode }
  if let some word := named words "key" then
    own := { own with key := ← octetsIn word }
    if own.key.isNone then return (own, false)
  if let some word := named words "salt" then
    own := { own with salt := ← octetsIn word }
    if own.salt.isNone then return (own, false)
  let all := words.filter (·.name == "info")
  if all.isEmpty then return (own, true)
  if all.any (·.kind != typeOfOctets) then return (own, false)
  let info := all.foldl (fun info word => info ++ word.data.getD .empty) ByteArray.empty
  if info.size > 32 * 1024 then return (own, false)
  return ({ own with info }, true)

/-- `kdf_hkdf_derive`: RFC 5869, 2, all of it or one of its two steps. -/
def deriveHkdf (own : HkdfState) (context : Option Nat) (size : Nat) (hasPlace : Bool) : M Given := do
  let fails (reason : Nat) : M Given := do
    raise ofProvider reason
    return none
  let some i := own.digest | fails missingDigest
  let some key := own.key | fails 128  -- `PROV_R_MISSING_KEY`
  if size = 0 then return ← fails Modes.invalidKeyLength
  let some hash ← functionOf i | return none
  let extract : M Given := Codes.hmacOf (Digests.saidAt i).name context (some (own.salt.getD .empty)) key
  let expand (key : ByteArray) : Given := if hasPlace then Hkdf.expand hash key own.info size else none
  match own.mode with
  | 0 => return (← extract).bind expand
  | 1 => if size ≠ hash.outputSize then fails 139 else extract  -- `PROV_R_WRONG_OUTPUT_BUFFER_SIZE`
  | _ => return expand key

/-! ## PBKDF2: [`pbkdf2.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/kdfs/pbkdf2.c) -/

/-- `kdf_pbkdf2_new`: its digest is SHA-1 as long as nobody names one. -/
def newPbkdf2 (context : Option Nat) : M Pbkdf2State := return { digest := ← fetch .digest "SHA1" none context }

/-- `kdf_pbkdf2_set_ctx_params` -/
def setPbkdf2 (own : Pbkdf2State) (context : Option Nat) (words : List Parameter) : M (Pbkdf2State × Bool) := do
  let mut own := own
  if (named words "digest").isSome then
    let (digest, isRight) ← chosen .digest "digest" words context own.digest
    own := { own with digest }
    if !isRight then return (own, false)
    if digest.any isExtendable then return ← Modes.refused own extendableDigest
  if let some word := named words "pkcs5" then
    let some n ← word.asSigned | return (own, false)
    own := { own with isStrict := n = 0 }
  if let some word := named words "pass" then
    let (password, isRight) ← ofMemory word
    own := { own with password }
    if !isRight then return (own, false)
  if let some word := named words "salt" then
    if own.isStrict && word.size < 16 then return ← Modes.refused own invalidSaltLength
    let (salt, isRight) ← ofMemory word
    own := { own with salt }
    if !isRight then return (own, false)
  if let some word := named words "iter" then
    let some n ← word.asNumber (2 ^ 64) | return (own, false)
    if n < (if own.isStrict then 1000 else 1) then return ← Modes.refused own invalidIterations
    own := { own with iterations := n }
  return (own, true)

/-- `kdf_pbkdf2_derive`: RFC 8018, 5.2, with the least sizes of SP 800-132 when somebody has asked for them. -/
def derivePbkdf2 (own : Pbkdf2State) (size : Nat) : M Given := do
  let fails (reason : Nat) : M Given := do
    raise ofProvider reason
    return none
  let some password := own.password | fails missingPassword
  let some salt := own.salt | fails missingSalt
  let length ← digestSize own.digest
  let some hash ← functionOf (own.digest.getD 0) | return none
  if length = 0 then return none
  if size / length ≥ 0xFFFFFFFF then return ← fails Modes.invalidKeyLength
  if own.isStrict then
    if size * 8 < 112 then return ← fails 171  -- `PROV_R_KEY_SIZE_TOO_SMALL`
    if salt.size < 16 then return ← fails invalidSaltLength
    if own.iterations < 1000 then return ← fails invalidIterations
  -- No bytes are all right, which RFC 8018 doesn't ask for.
  return if size = 0 then some .empty else Pbkdf2.derive hash password salt own.iterations size

/-! ## scrypt: [`scrypt.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/kdfs/scrypt.c) -/

/-- `set_digest`: it stands on SHA-256. -/
def fetchForScrypt (own : ScryptState) (context : Option Nat) : M (ScryptState × Bool) := do
  let isThere := (← fetch .digest "sha256" own.query context).isSome
  let own := { own with hasDigest := isThere }
  if isThere then return (own, true) else Modes.refused own 147  -- `PROV_R_UNABLE_TO_LOAD_SHA256`

/-- `kdf_scrypt_set_ctx_params`: nothing says what is wrong with a number. -/
def setScrypt (own : ScryptState) (context : Option Nat) (words : List Parameter) : M (ScryptState × Bool) := do
  let mut own := own
  for name in ["pass", "salt"] do
    if let some word := named words name then
      let (bytes, isRight) ← ofMemory word
      own := if name == "pass" then { own with password := bytes } else { own with salt := bytes }
      if !isRight then return (own, false)
  if let some word := named words "n" then
    let some n ← word.asNumber (2 ^ 64) | return (own, false)
    if n ≤ 1 || n.nextPowerOfTwo ≠ n then return (own, false)
    own := { own with n }
  for name in ["r", "p", "maxmem_bytes"] do
    if let some word := named words name then
      let some n ← word.asNumber (2 ^ 64) | return (own, false)
      if n < 1 then return (own, false)
      own := if name == "r" then { own with r := n } else if name == "p" then { own with p := n } else { own with most := n }
  let some word := named words "properties" | return (own, true)
  if word.kind != typeOfText then return (own, false)
  fetchForScrypt { own with query := word.data.map fun _ => textIn word } context

/-- How much memory it takes (`scrypt_alg`): the blocks B, and V, X and T (RFC 7914, 4 to 6). Nothing for numbers that the RFC doesn't allow, or for which no `int` or no 64 bits have the size. -/
def memoryOfScrypt (n r p : Nat) : Option Nat :=
  let (blocks, rest) := (128 * r * p, 128 * r * (n + 2))
  if p > (2 ^ 30 - 1) / r || (16 * r ≤ 63 && n ≥ 2 ^ (16 * r)) || blocks ≥ 2 ^ 31 || n + 2 > (2 ^ 64 - 1) / 128 / r || blocks + rest ≥ 2 ^ 64 then none else some (blocks + rest)

/-- `kdf_scrypt_derive`: RFC 7914, 6, and without a place only whether it may be. -/
def deriveScrypt (own : ScryptState) (context : Option Nat) (size : Nat) (hasPlace : Bool) : M (ScryptState × Given) := do
  let fails (reason : Nat) : M (ScryptState × Given) := do
    raise ofProvider reason
    return (own, none)
  let some password := own.password | fails missingPassword
  let some salt := own.salt | fails missingSalt
  let (own, isRight) ← if own.hasDigest then pure (own, true) else fetchForScrypt own context
  if !isRight then return (own, none)
  if !(memoryOfScrypt own.n own.r own.p).any (· ≤ own.most) then
    raise ofDigests 172  -- `EVP_R_MEMORY_LIMIT_EXCEEDED`
    return (own, none)
  if !hasPlace then return (own, some .empty)
  let done := if (← fetch .derivation "PBKDF2" own.query context).isNone then none else if size = 0 then some .empty else Scrypt.derive password salt own.n own.r own.p size
  if done.isNone then raise ofDigests 181  -- `EVP_R_PBKDF2_ERROR`
  return (own, done)

/-! ## Argon2: [`argon2.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/kdfs/argon2.c) -/

/-- `kdf_argon2_ctx_set_out_length` -/
def sizeArgon2 (own : Argon2State) (n : Nat) : M (Argon2State × Bool) := do
  if n < 4 then
    raise ofProvider invalidOutputLength "min: 4"
    return (own, false)
  return ({ own with size := n }, true)

/-- `kdf_argon2_set_ctx_params`: what somebody sets has 32 bits, and for each there is a least number (RFC 9106, 3.1). -/
def setArgon2 (own : Argon2State) (words : List Parameter) : M (Argon2State × Bool) := do
  let mut own := own
  let fails (own : Argon2State) (reason : Nat) (text : String) : M (Argon2State × Bool) := do
    raise ofProvider reason text
    return (own, false)
  for name in ["pass", "salt", "secret", "ad"] do
    if let some word := named words name then
      if word.data.isNone then return (own, false)
      let bytes ← octetsIn word
      let isShort := name == "salt" && bytes.any (·.size < 8)
      let bytes? := if isShort then none else bytes
      own := match name with
        | "pass" => { own with password := bytes? }
        | "salt" => { own with salt := bytes? }
        | "secret" => { own with secret := bytes? }
        | _ => { own with data := bytes? }
      if isShort then return ← fails own invalidSaltLength "min: 8"
      if bytes.isNone then return (own, false)
  for name in ["size", "iter", "threads", "lanes", "memcost", "early_clean", "version"] do
    if let some word := named words name then
      let some n ← word.asNumber (2 ^ 32) | return (own, false)
      match name with
      | "size" =>
        let (next, isRight) ← sizeArgon2 own n
        own := next
        if !isRight then return (own, false)
      | "iter" =>
        if n < 1 then return ← fails own invalidIterations "min: 1"
        own := { own with passes := n }
      | "threads" =>
        if n < 1 then return ← fails own invalidThreads "min threads: 1"
        if n > 0xFFFFFF then return ← fails own invalidThreads "max threads: 16777215"
        own := { own with threads := n }
      | "lanes" =>
        if n > 0xFFFFFF then return ← fails own Modes.failedToSet "max lanes: 16777215"
        if n < 1 then return ← fails own Modes.failedToSet "min lanes: 1"
        own := { own with lanes := n }
      | "memcost" =>
        if n < 8 then return ← fails own invalidMemory "min: 8"
        own := { own with memory := n }
      | "early_clean" => own := { own with forgets := n ≠ 0 }
      | _ =>
        if n ≠ 0x10 && n ≠ 0x13 then return ← fails own invalidMode "invalid Argon2 version"
        own := { own with version := n }
  let some word := named words "properties" | return (own, true)
  if word.kind != typeOfText then return (own, false)
  return ({ own with query := word.data.map fun _ => textIn word, hasCode := false, hasDigest := false }, true)

/-- Whether there is memory for so many blocks of 1 KiB. All but Argon2d take it from the heap for secrets, if there is one. -/
def hasMemoryFor (own : Argon2State) (blocks : Nat) : M Bool := do
  if own.kind = .d then return true
  let some heap ← secureHeap | return true
  if (heap.take (1024 * blocks)).isSome then return true
  raise ofLibrary 111  -- `CRYPTO_R_SECURE_MALLOC_FAILURE`
  return false

/-- `kdf_argon2_derive`: RFC 9106, 3.2. That threads work at it shows nowhere but in how many there may be. -/
def deriveArgon2 (own : Argon2State) (context : Option Nat) (words : List Parameter) (size : Nat) : M (Argon2State × Given) := do
  let fails (own : Argon2State) (reason : Nat) (text : String) : M (Argon2State × Given) := do
    raise ofProvider reason text
    return (own, none)
  let own ← if own.hasCode then pure own else pure { own with hasCode := (← fetch .code "blake2bmac" own.query context).isSome }
  if !own.hasCode then return ← fails own 150 "cannot fetch blake2bmac"  -- `PROV_R_MISSING_MAC`
  let own ← if own.hasDigest then pure own else pure { own with hasDigest := (← fetch .digest "blake2b512" own.query context).isSome }
  if !own.hasDigest then return ← fails own missingDigest "cannot fetch blake2b512"
  let some salt := own.salt | fails own missingSalt ""
  let (own, isRight) ← if size = own.size then pure (own, true) else if (named words "size").isSome then do
      raise ofProvider 106  -- `PROV_R_OUTPUT_BUFFER_TOO_SMALL`
      pure (own, false)
    else sizeArgon2 own (size % 2 ^ 32)
  if !isRight then return (own, none)
  if own.threads > 1 then
    let most := (← contextAt context).threads
    if own.threads > most then return ← fails own invalidThreads s!"requested {own.threads} threads, available: {most % 2 ^ 32}"
    if own.threads > own.lanes then return ← fails own invalidThreads s!"requested more threads ({own.threads}) than lanes ({own.lanes})"
  if own.memory < 8 * own.lanes then return ← fails own invalidMemory "m_cost must be greater or equal than 8 times the number of lanes"
  if !(← hasMemoryFor own (own.memory / (4 * own.lanes) * (4 * own.lanes))) then return ← fails own invalidMemory "cannot allocate required memory"
  if own.version ≠ 0x13 then unsupported "Argon2 in its version 1.0"
  let all : Argon2.Parameters := { kind := own.kind, lanes := own.lanes, memory := own.memory, passes := own.passes, tagLength := own.size, secret := own.secret.getD .empty, data := own.data.getD .empty }
  let out := Argon2.derive all (own.password.getD .empty) salt
  return (if own.forgets then { own with password := own.password.map fun _ => .empty, secret := own.secret.map fun _ => .empty } else own, out)

/-! ## The functions -/

/-- `EVP_KDF_fetch(3)` -/
def fetch_ (library name query : Ptr) : M Ptr := fetched providedDerivation .derivation library name query

/-- `EVP_KDF_CTX_new(3)`. None of Node's functions asks for the other derivations of the provider. -/
def newContext (derivation : Ptr) : M Ptr := do
  if derivation == .null then return .null
  let some own := fetched? providedDerivation derivation | undefined "a derivation that is none"
  let name := ((Gen.derivations[own.place]?).bind (·.names.head?)).getD ""
  let state : DerivationState ← match name with
    | "HKDF" => pure (.hkdf {})
    | "PBKDF2" => .pbkdf2 <$> newPbkdf2 own.context
    | "SCRYPT" => pure (.scrypt {})
    | "ARGON2D" => pure (.argon2 { kind := .d })
    | "ARGON2I" => pure (.argon2 { kind := .i })
    | "ARGON2ID" => pure (.argon2 { kind := .id })
    | _ => unsupported s!"OpenSSL's derivation {name}"
  newItem (.derivation { derivation := own, state })

def derivingAt (context : Ptr) : M Deriving := do match ← itemAt context with
  | .derivation own => return own
  | _ => undefined "a context of a derivation that is none"

/-- `OSSL_FUNC_kdf_derive`: the settings first. -/
def derive (own : DerivationState) (context : Option Nat) (words : List Parameter) (size : Nat) (hasPlace : Bool) : M (DerivationState × Given) := match own with
  | .hkdf own => do
    let (own, isRight) ← setHkdf own context words
    if !isRight then return (.hkdf own, none)
    return (.hkdf own, ← deriveHkdf own context size hasPlace)
  | .pbkdf2 own => do
    let (own, isRight) ← setPbkdf2 own context words
    if !isRight then return (.pbkdf2 own, none)
    return (.pbkdf2 own, ← derivePbkdf2 own size)
  | .scrypt own => do
    let (own, isRight) ← setScrypt own context words
    if !isRight then return (.scrypt own, none)
    let (own, out) ← deriveScrypt own context size hasPlace
    return (.scrypt own, out)
  | .argon2 own => do
    let (own, isRight) ← setArgon2 own words
    if !isRight then return (.argon2 own, none)
    let (own, out) ← deriveArgon2 own context words size
    return (.argon2 own, out)

/-- `EVP_KDF_derive(3)` -/
def deriveContext (context to_ : Ptr) (size : UInt64) (all : Ptr) : M Int32 := do
  if context == .null then return 0
  let own ← derivingAt context
  let (state, out) ← derive own.state own.derivation.context (← given all) size.toNat (to_ != .null)
  setItem context (.derivation { own with state })
  let some out := out | return 0
  putBytes to_ out
  return 1

end NodeHost.Openssl.Derivations
