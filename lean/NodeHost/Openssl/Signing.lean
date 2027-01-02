import Crypto.Curve.Sm2
import Crypto.Dsa.Dsa
import NodeHost.Openssl.RsaOperations

/-!
# Signatures

What a signature on its way does in the provider, which EVP_DigestSign(3), EVP_DigestVerify(3), EVP_PKEY_sign(3), EVP_PKEY_verify(3) and EVP_PKEY_verify_recover(3) call: EVP_SIGNATURE-RSA(7), EVP_SIGNATURE-DSA(7), EVP_SIGNATURE-ECDSA(7), EVP_SIGNATURE-ED25519(7),
EVP_SIGNATURE-ML-DSA(7) and EVP_SIGNATURE-SLH-DSA(7). The algorithms are those of the standards (RFC 8017, FIPS 186-4 and 186-5, RFC 6979, RFC 8032, FIPS 204 and 205, GB/T 32918.2) in `Crypto`. In which order settings are taken and what is an error is in the files of
[`providers/implementations/signature`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/signature/rsa_sig.c), and behind them in [`crypto/ec/ecdsa_ossl.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ecdsa_ossl.c),
[`dsa/dsa_ossl.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/dsa/dsa_ossl.c), [`sm2/sm2_sign.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/sm2/sm2_sign.c), [`ml_dsa/ml_dsa_sign.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ml_dsa/ml_dsa_sign.c) and [`slh_dsa/slh_dsa.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/slh_dsa/slh_dsa.c).
-/

namespace NodeHost.Openssl.Signing

open Node.Cpp
open Crypto.Number (len)
open Keys (Family ofRsa ofDsa)
open Curves (ofCurves)

/-- `EVP_PKEY_OP_SIGN`, `EVP_PKEY_OP_VERIFY`, `EVP_PKEY_OP_VERIFYRECOVER`, `EVP_PKEY_OP_SIGNMSG`, `EVP_PKEY_OP_VERIFYMSG` of `openssl/evp.h` -/
def toSign : Nat := 2 ^ 4
def toVerify : Nat := 2 ^ 5
def toRecover : Nat := 2 ^ 6
def toSignMessage : Nat := 2 ^ 14
def toVerifyMessage : Nat := 2 ^ 15

/-- `PROV_R_…` of `openssl/proverr.h` -/
def noKey : Nat := 114
def invalidDigest : Nat := 122
def invalidDigestLength : Nat := 166
def invalidPaddingMode : Nat := 168
def digestNotAllowed : Nat := 174
def smallOutput : Nat := 106
def invalidSaltLength : Nat := 112
def shortSalt : Nat := 172
def noExtendable : Nat := 183
def illegalPadding : Nat := 165

/-- `ERR_R_BN_LIB`, `ERR_R_RSA_LIB`, `ERR_R_ECDSA_LIB` -/
def rsaFailed : Nat := common 4
def ecdsaFailed : Nat := common 42

/-- A step of a signature on its way, whose state it changes. -/
abbrev Step (σ : Type) := StateT σ M
def change {σ : Type} (f : σ → σ) : Step σ Unit := fun own => return ((), f own)
/-- Refuses with an error of the provider. -/
def refuse {σ : Type} (reason : Nat) (text : String := "") : Step σ Bool := do
  raise ofProvider reason text
  return false

/-- What a signature, or the question for its size, gives: how many bytes it has, and the bytes. -/
abbrev Written := Nat × Option ByteArray
def whole (own : ByteArray) : Written := (own.size, some own)

/-! ## The digest of a message -/

/-- Whether a digest that there may be has a name (`EVP_MD_is_a(3)`). -/
def isA (digest : Option Nat) (name : String) : M Bool := do
  let some digest := digest | return false
  let names ← names
  return names.number name = names.number (Digests.saidAt digest).name

/-- `EVP_DigestInit_ex2(3)` with the digest of a signature. -/
def beginMessage (digest : Option Nat) (before : Option Hashing) : M (Option Hashing) := do
  let some digest := digest
    | raise ofDigests 139  -- `EVP_R_NO_DIGEST_SET`
      return none
  let state := if (before.bind (·.digest)) = some digest then before.bind (·.state) else none
  return some { digest := some digest, state := some (Digests.begin_.started digest state) }

/-- `EVP_DigestUpdate(3)` -/
def moreMessage (own : Hashing) (data : ByteArray) : M (Option Hashing) := do
  if data.isEmpty then return some own
  if own.hasEnded then
    raise ofDigests 189  -- `EVP_R_UPDATE_ERROR`
    return none
  return some { own with state := own.state.map fun state => { state with pieces := data :: state.pieces } }

/-- `EVP_DigestFinal_ex(3)` -/
def endMessage (own : Hashing) : M (Option (ByteArray × Hashing)) := do
  let (some digest, some state) := (own.digest, own.state) | return none
  if own.hasEnded then
    raise ofDigests 188  -- `EVP_R_FINAL_ERROR`
    return none
  let (isDone, out, _) ← (← Digests.functionAt digest).end_ state (Digests.saidAt digest).size
  return if isDone then some (out, { own with hasEnded := true }) else none

/-- Names that a context has room for, `OSSL_MAX_NAME_SIZE` and `OSSL_MAX_PROPQUERY_SIZE`. -/
def nameRoom : Nat := 50
def queryRoom : Nat := 256

/-- A digest and the query for it among settings: nothing when the digest isn't named, and refused when one can't be read. -/
def digestIn (words : List Parameter) (name properties : String) : M (Option (Option (String × Option String))) := do
  let some word := named words name | return some none
  let some own ← word.asText (some nameRoom) | return none
  match named words properties with
  | none => return some (some (own, none))
  | some word =>
    let some query ← word.asText (some queryRoom) | return none
    return some (some (own, some query))

/-- The digests of FIPS 180-4 and FIPS 202 (`ossl_digest_get_approved_nid`), and those that RSA signs besides (`ossl_digest_rsa_sign_get_md_nid`), by the numbers of their objects. -/
def approved : List Nat := [64, 675, 672, 673, 674, 1094, 1095, 1096, 1097, 1098, 1099]
def forRsa : List Nat := approved ++ [4, 114, 117, 1143]
def numberIn (all : List Nat) (digest : Nat) : Nat := let n := (Digests.saidAt digest).nid; if all.contains n then n else 0

/-- `EVP_MD_xof` -/
def isExtendable (digest : Nat) : Bool := (Digests.saidAt digest).flags / 2 % 2 = 1

/-! ## RSA: [`rsa_sig.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/signature/rsa_sig.c) -/

section Rsa

abbrev OnRsa := Step RsaSigning

/-- `rsa_check_padding` -/
def paddingFits (name maskName : Option String) (number : Nat) : OnRsa Bool := do
  let own ← get
  if own.padding = RsaOperations.unpadded then if name.isSome || number ≠ 0 then return ← refuse invalidPaddingMode
  if own.padding = RsaOperations.x931 then if (RsaOperations.x931Trailers.lookup number).isNone then return ← refuse 170  -- `PROV_R_INVALID_X931_DIGEST`
  if own.padding = RsaOperations.pss && own.leastSalt ≠ -1 then
    let isOther (digest : Option Nat) (name : Option String) : M Bool := match name with
      | none => return false
      | some name => return !(← isA digest name)
    if (← isOther own.digest name) || (← isOther own.maskDigest maskName) then return ← refuse digestNotAllowed
  return true

/-- `rsa_setup_md` -/
def setRsaDigest (context : Option Nat) (name : String) (query : Option String) : OnRsa Bool := do
  let own ← get
  let some digest ← fetch .digest name (query <|> own.properties) context | refuse invalidDigest s!"{name} could not be fetched"
  let number := numberIn forRsa digest
  if number = 0 then return ← refuse digestNotAllowed s!"digest={name}"
  if isExtendable digest then return ← refuse noExtendable
  if !(← paddingFits (some name) none number) then return false
  if name.length ≥ nameRoom then return ← refuse invalidDigest s!"{name} exceeds name buffer length"
  if !own.takesDigest then
    if !own.digestName.isEmpty && !(← isA (some digest) own.digestName) then return ← refuse digestNotAllowed s!"digest {name} != {own.digestName}"
    return true
  if !own.isMaskGiven then change fun own => { own with maskDigest := some digest, maskName := name }
  change fun own => { own with message := none, digest := some digest, digestName := name }
  return true

/-- `rsa_setup_mgf1_md` -/
def setRsaMask (context : Option Nat) (name : String) (query : Option String) : OnRsa Bool := do
  let own ← get
  let some digest ← fetch .digest name (query <|> own.properties) context | refuse invalidDigest s!"{name} could not be fetched"
  let number := numberIn forRsa digest
  if number = 0 then return ← refuse digestNotAllowed s!"digest={name}"
  if !(← paddingFits none (some name) number) then return false
  change fun own => { own with maskName := name.take (nameRoom - 1) |>.toString }
  if name.length ≥ nameRoom then return ← refuse invalidDigest s!"{name} exceeds name buffer length"
  change fun own => { own with maskDigest := some digest, isMaskGiven := true }
  return true

def sizeOfDigest (own : Option Nat) : Nat := (own.map fun digest => (Digests.saidAt digest).size).getD 0

/-- The names of paddings and of lengths of salts (`OSSL_PKEY_RSA_PAD_MODE_…` and `OSSL_PKEY_RSA_PSS_SALT_LEN_…` of `openssl/core_names.h`). -/
def paddingNames : List (String × Int) := [("pkcs1", 1), ("none", 3), ("x931", 5), ("pss", 6)]
def saltNames : List (String × Int) := [("digest", -1), ("max", -3), ("auto", -2), ("auto-digestmax", -4)]

/-- `atoi` of C, for a text of digits with a sign in front. -/
def numberIn? (text : String) : Int :=
  let own := text.toList.dropWhile fun c => c = ' ' || ('\t' ≤ c && c ≤ '\r')
  let (sign, own) : Int × List Char := match own with
    | '-' :: own => (-1, own)
    | '+' :: own => (1, own)
    | own => (1, own)
  sign * ((own.takeWhile Char.isDigit).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat)

/-- `rsa_set_ctx_params`: a padding before the salt's length, and both before the digests. -/
def setRsa (context : Option Nat) (words : List Parameter) : OnRsa Bool := do
  if words.isEmpty then return true
  let own ← get
  let isIn (operations : List Nat) : Bool := operations.contains own.operation
  let some digest ← digestIn words "digest" "properties" | return false
  let mut padding := own.padding
  if let some word := named words "pad-mode" then
    if word.kind == typeOfInteger then
      let some n ← word.asSigned | return false
      padding := n
    else if word.kind == typeOfText then
      let some text := Groups.wordOf word | return false
      padding := (paddingNames.lookup text).getD padding
    else return false
    let isPss := (own.key.map (·.isPss)).getD false
    let wrong : Option String :=
      if padding = 4 then some "OAEP padding not allowed for signing / verifying"
      else if padding = 6 then if isIn [toSign, toSignMessage, toVerify, toVerifyMessage] then none else some "PSS padding only allowed for sign and verify operations"
      else if padding = 1 then if isPss then some "PKCS#1 padding not allowed with RSA-PSS" else none
      else if padding = 3 then if isPss then some "No padding not allowed with RSA-PSS" else none
      else if padding = 5 then if isPss then some "X.931 padding not allowed with RSA-PSS" else none
      else some ""
    if let some text := wrong then return ← refuse illegalPadding text
  let mut saltLength := own.saltLength
  if let some word := named words "saltlen" then
    if padding ≠ 6 then return ← refuse 136 "PSS saltlen can only be specified if PSS padding has been specified first"  -- `PROV_R_NOT_SUPPORTED`
    if word.kind == typeOfInteger then
      let some n ← word.asSigned | return false
      saltLength := n
    else if word.kind == typeOfText then
      let some text := Groups.wordOf word | undefined "a length of a salt without a place"
      saltLength := (saltNames.lookup text).getD (numberIn? text)
    else return false
    if saltLength < -4 then return ← refuse invalidSaltLength
    if own.leastSalt ≠ -1 then
      if saltLength = -2 || saltLength = -4 then
        if !isIn [toVerify, toVerifyMessage] then return ← refuse invalidSaltLength "Cannot use autodetected salt length"
      else if saltLength = -1 then
        if own.leastSalt > sizeOfDigest own.digest then
          return ← refuse shortSalt s!"Should be more than {own.leastSalt}, but would be set to match digest size ({sizeOfDigest own.digest})"
      else if 0 ≤ saltLength && saltLength < own.leastSalt then return ← refuse shortSalt s!"Should be more than {own.leastSalt}, but would be set to {saltLength}"
  let some mask ← digestIn words "mgf1-digest" "mgf1-properties" | return false
  if mask.isSome && padding ≠ 6 then return ← refuse 167  -- `PROV_R_INVALID_MGF1_MD`
  change fun own => { own with saltLength, padding }
  let digest := if own.digest.isNone && digest.isNone && padding = 6 then some ("SHA1", none) else digest
  if let some (name, query) := mask then if !(← setRsaMask context name query) then return false
  match digest with
  | some (name, query) => setRsaDigest context name query
  | none => paddingFits none none (((← get).digest.map (numberIn forRsa)).getD 0)

/-- `rsa_signverify_init`. A key for RSASSA-PSS brings its restrictions (RFC 4055, 3.1). -/
def beginRsa (context : Option Nat) (key : Option RsaKey) (operation : Nat) (words : List Parameter) : OnRsa Bool := do
  if key.isNone && (← get).key.isNone then return ← refuse noKey
  if key.isSome then change fun own => { own with key }
  let isPss := ((← get).key.map (·.isPss)).getD false
  if operation = toRecover && isPss then return ← refuse 178 s!"operation: {operation}"  -- `PROV_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE`
  change fun own => { own with operation, takesMore := true, takesEnd := true, takesWhole := true, saltLength := -4, leastSalt := -1, padding := if isPss then 6 else 1 }
  if let some limits := (← get).key.bind (·.limits) then
    if isPss then
      let some name := Keys.pssDigests.lookup limits.digest | return ← refuse invalidDigest "PSS restrictions lack hash algorithm"
      let some maskName := Keys.pssDigests.lookup limits.maskDigest | return ← refuse invalidDigest "PSS restrictions lack MGF1 hash algorithm"
      change fun own => { own with digestName := name, maskName, saltLength := limits.saltLength }
      let query := (← get).properties
      if !(← setRsaMask context maskName query) then return false
      if !(← setRsaDigest context name query) then return false
      let own ← get
      let (n, k) ← RsaOperations.modulusOf (own.key.getD {})
      let most : Int := (k : Int) - sizeOfDigest own.digest - (if len n % 8 = 1 then 1 else 0)
      if limits.saltLength < 0 || limits.saltLength > most then return ← refuse invalidSaltLength
      change fun own => { own with leastSalt := limits.saltLength }
  setRsa context words

def keyOfRsa : OnRsa RsaKey := do match (← get).key with
  | some key => return key
  | none => undefined "a signature without a key"

/-- The hash functions of a signature by RSASSA-PSS. -/
def hashesOfRsa : OnRsa (Crypto.Hash × Crypto.Hash) := do
  let own ← get
  let hash (digest : Option Nat) : M Crypto.Hash := do match (← Digests.functionAt (digest.getD digests.size)).hash? with
    | some hash => return hash
    | none => undefined "a digest without a length"
  return (← hash own.digest, ← hash own.maskDigest)

/-- `rsa_sign_directly` -/
def signRsaDigest (room : Option Nat) (text : ByteArray) : OnRsa (Option Written) := do
  let (own, key) := (← get, ← keyOfRsa)
  let (_, k) ← RsaOperations.modulusOf key
  let refuse (reason : Nat) (text : String := "") : OnRsa (Option Written) := do
    raise ofProvider reason text
    return none
  let some room := room | return some (k, none)
  if room < k then return ← refuse 179 s!"is {room}, should be at least {k}"  -- `PROV_R_INVALID_SIGNATURE_SIZE`
  let some digest := own.digest
    | match ← RsaOperations.privateEncrypt key text own.padding with
      | some signature => return some (whole signature)
      | none => refuse rsaFailed
  if text.size ≠ (Digests.saidAt digest).size then return ← refuse invalidDigestLength
  let number := numberIn forRsa digest
  let signature ← if own.padding = RsaOperations.x931 then
      if k < text.size + 1 then return ← refuse 171 s!"RSA key size = {k}, expected minimum = {text.size + 1}"  -- `PROV_R_KEY_SIZE_TOO_SMALL`
      RsaOperations.privateEncrypt key (text.push ((RsaOperations.x931Trailers.lookup number).getD 0)) own.padding
    else if own.padding = RsaOperations.pkcs1 then RsaOperations.sign key number text
    else if own.padding = RsaOperations.pss then
      let size := (Digests.saidAt digest).size
      if own.leastSalt ≠ -1 then
        if own.saltLength = -1 && own.leastSalt > size then return ← refuse shortSalt s!"minimum salt length set to {own.leastSalt}, but the digest only gives {size}"
        if 0 ≤ own.saltLength && own.saltLength < own.leastSalt then return ← refuse shortSalt s!"minimum salt length set to {own.leastSalt}, but theactual salt length is only set to {own.saltLength}"
      let (hash, maskHash) ← hashesOfRsa
      let some block ← RsaOperations.pssBlock key hash maskHash text own.saltLength | return ← refuse rsaFailed
      RsaOperations.privateEncrypt key block RsaOperations.unpadded
    else return ← refuse invalidPaddingMode "Only X.931, PKCS#1 v1.5 or PSS padding allowed"
  match signature with
  | some signature => return some (whole signature)
  | none => refuse rsaFailed

/-- `rsa_signverify_message_update` -/
def moreRsa (data : ByteArray) : OnRsa Bool := do
  let some message := (← get).message | return false
  if !(← get).takesMore then return ← refuse 240  -- `PROV_R_UPDATE_CALL_OUT_OF_ORDER`
  change fun own => { own with takesWhole := false }
  let some message ← moreMessage message data | return false
  change fun own => { own with message := some message }
  return true

/-- The digest of a message, after which nothing more of it comes. -/
def endRsa : OnRsa (Option ByteArray) := do
  let some message := (← get).message | return none
  let some (digest, message) ← endMessage message | return none
  change fun own => { own with message := some message, takesMore := false, takesEnd := false, takesWhole := false }
  return some digest

/-- `rsa_sign_message_final` -/
def signRsaMessage (room : Option Nat) : OnRsa (Option Written) := do
  if (← get).message.isNone then return none
  if !(← get).takesEnd then
    raise ofProvider 237  -- `PROV_R_FINAL_CALL_OUT_OF_ORDER`
    return none
  if room.isNone then return ← signRsaDigest none .empty
  let some digest ← endRsa | return none
  signRsaDigest room digest

/-- What `rsa_verify_recover` finds in a signature, for a place of so many bytes or for the library itself. -/
def recoverRsa (room : Option Nat) (signature : ByteArray) : OnRsa (Option ByteArray) := do
  let (own, key) := (← get, ← keyOfRsa)
  let refuse (reason : Nat) (text : String := "") : OnRsa (Option ByteArray) := do
    raise ofProvider reason text
    return none
  let small (size : Nat) : OnRsa (Option ByteArray) := refuse smallOutput s!"buffer size is {room.getD 0}, should be {size}"
  let some digest := own.digest
    | let (_, k) ← RsaOperations.modulusOf key
      if room.any (· < k) then return ← small k
      match ← RsaOperations.publicDecrypt key signature own.padding with
      | some text => return some text
      | none => refuse rsaFailed
  let (size, number) := ((Digests.saidAt digest).size, numberIn forRsa digest)
  if own.padding = RsaOperations.x931 then
    let some text ← RsaOperations.publicDecrypt key signature own.padding | return ← refuse rsaFailed
    if text.isEmpty then return ← refuse rsaFailed
    if text[text.size - 1]? ≠ RsaOperations.x931Trailers.lookup number then return ← refuse 173  -- `PROV_R_ALGORITHM_MISMATCH`
    let text := text.extract 0 (text.size - 1)
    if text.size ≠ size then return ← refuse invalidDigestLength s!"Should be {size}, but got {text.size}"
    if room.any (· < size) then return ← small size
    return some text
  if own.padding = RsaOperations.pkcs1 then
    if room.any (· < size) then return ← small size
    match ← RsaOperations.verify key number none signature with
    | some text => return some text
    | none => return ← refuse rsaFailed
  refuse invalidPaddingMode "Only X.931 or PKCS#1 v1.5 padding allowed"

/-- `rsa_verify_directly` -/
def verifyRsaDigest (signature text : ByteArray) : OnRsa Bool := do
  let (own, key) := (← get, ← keyOfRsa)
  let some digest := own.digest
    | match ← RsaOperations.publicDecrypt key signature own.padding with
      | some found => if found.isEmpty then refuse rsaFailed else return found == text
      | none => refuse rsaFailed
  let (size, number) := ((Digests.saidAt digest).size, numberIn forRsa digest)
  if own.padding = RsaOperations.pkcs1 then
    return ← if (← RsaOperations.verify key number (some text) signature).isSome then return true else refuse rsaFailed
  if own.padding = RsaOperations.x931 then return (← recoverRsa none signature) == some text
  if own.padding = RsaOperations.pss then
    if text.size ≠ size then return ← refuse invalidDigestLength s!"Should be {size}, but got {text.size}"
    let some block ← RsaOperations.publicDecrypt key signature RsaOperations.unpadded | return ← refuse rsaFailed
    let (hash, maskHash) ← hashesOfRsa
    return ← if ← RsaOperations.pssVerify key hash maskHash text block own.saltLength then return true else refuse rsaFailed
  refuse invalidPaddingMode "Only X.931, PKCS#1 v1.5 or PSS padding allowed"

/-- `rsa_verify_message_final` -/
def verifyRsaMessage (signature : ByteArray) : OnRsa Bool := do
  if (← get).message.isNone then return false
  if !(← get).takesEnd then return ← refuse 237
  let some digest ← endRsa | return false
  verifyRsaDigest signature digest

/-- `rsa_digest_signverify_init` -/
def beginRsaMessage (context : Option Nat) (name : Option String) (key : Option RsaKey) (operation : Nat) (words : List Parameter) : OnRsa Bool := do
  if !(← beginRsa context key operation words) then return false
  if let some name := name then
    if name.isEmpty || Openssl.key (← get).digestName != Openssl.key name then
      if !(← setRsaDigest context name (← get).properties) then return false
  change fun own => { own with takesDigest := false }
  let message ← beginMessage (← get).digest (← get).message
  change fun own => { own with message }
  return message.isSome

end Rsa

/-! ## DSA, ECDSA and SM2: [`dsa_sig.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/signature/dsa_sig.c), [`ecdsa_sig.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/signature/ecdsa_sig.c), [`sm2_sig.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/signature/sm2_sig.c) -/

section Pairs

/-- Which one of the three it is. -/
inductive Pair where
  | dsa | ecdsa | sm2
deriving BEq

abbrev OnPair := Step DigestSigning

/-- `dsa_setup_md` and `ecdsa_setup_md` -/
def setDigest (pair : Pair) (context : Option Nat) (name : String) (query : Option String) : OnPair Bool := do
  let own ← get
  let isLong := name.length ≥ nameRoom
  if pair == .ecdsa && isLong then return ← refuse invalidDigest s!"{name} exceeds name buffer length"
  let some digest ← fetch .digest name (query <|> own.properties) context | refuse invalidDigest s!"{name} could not be fetched"
  let size := (Digests.saidAt digest).size
  if pair == .ecdsa then if size = 0 then return ← refuse invalidDigest s!"{name} has invalid md size 0"
  if pair == .dsa then
    if numberIn approved digest = 0 then return ← refuse digestNotAllowed s!"digest={name}"
    if isLong then return ← refuse invalidDigest s!"{name} exceeds name buffer length"
  if isExtendable digest then return ← refuse noExtendable
  if !own.takesDigest then
    if !own.digestName.isEmpty && !(← isA (some digest) own.digestName) then return ← refuse digestNotAllowed s!"digest {name} != {own.digestName}"
    return true
  set { own with message := none, digest := some digest, digestSize := size, digestName := name }
  return true

/-- `sm2sig_set_mdname`: the digest is SM3 and no other. -/
def setSm2Digest (context : Option Nat) (name : Option String) : OnPair Bool := do
  if (← get).digest.isNone then
    let digest ← fetch .digest (← get).digestName (← get).properties context
    change fun own => { own with digest }
  let own ← get
  if own.digest.isNone then return false
  let some name := name | return true
  if name.length ≥ nameRoom || !(← isA own.digest name) then return ← refuse invalidDigest s!"digest={name}"
  change fun own => { own with digestName := name }
  return true

/-- `dsa_set_ctx_params`, `ecdsa_set_ctx_params` and `sm2sig_set_ctx_params` -/
def setPair (pair : Pair) (context : Option Nat) (words : List Parameter) : OnPair Bool := do
  if words.isEmpty then return true
  if pair == .sm2 then
    if let some word := named words "distid" then
      if !(← get).needsIdentity then return false
      let some identity ← if word.size = 0 then pure (some .empty) else word.asOctets | return false
      change fun own => { own with identity }
    if let some word := named words "digest-size" then
      let some n ← word.asNumber (2 ^ 64) | return false
      if n ≠ (← get).digestSize then return false
    if let some word := named words "digest" then
      let some name ← word.asText | return false
      if !(← setSm2Digest context (some name)) then return false
    return true
  if let some word := named words "nonce-type" then
    let some n ← word.asNumber (2 ^ 32) | return false
    change fun own => { own with nonceType := n }
  let some digest ← digestIn words "digest" "properties" | return false
  if let some (name, query) := digest then if !(← setDigest pair context name (some (query.getD ""))) then return false
  if pair == .ecdsa then
    if let some word := named words "digest-size" then
      let some n ← word.asNumber (2 ^ 64) | return false
      if !(← get).takesDigest && n ≠ (← get).digestSize then return false
      change fun own => { own with digestSize := n }
  return true

/-- `…_signverify_init` -/
def beginPair (pair : Pair) (context : Option Nat) (key : Option KeyData) (operation : Nat) (words : List Parameter) : OnPair Bool := do
  if key.isNone && (← get).key.isNone then return ← refuse noKey
  if key.isSome then change fun own => { own with key }
  change fun own => { own with operation, library := context }
  setPair pair context words

/-- `…_digest_signverify_init` -/
def beginPairMessage (pair : Pair) (context : Option Nat) (name : Option String) (key : Option KeyData) (operation : Nat) (words : List Parameter) : OnPair Bool := do
  if pair == .sm2 then change fun own => { own with needsIdentity := true }
  if !(← beginPair pair context key operation words) then return false
  if pair == .sm2 then
    if !(← setSm2Digest context name) then return false
  else
    if let some name := name then
      if name.isEmpty || Openssl.key (← get).digestName != Openssl.key name then
        if !(← setDigest pair context name none) then return false
    change fun own => { own with takesDigest := false }
  let message ← beginMessage (← get).digest (← get).message
  change fun own => { own with message }
  return message.isSome

/-! ### The numbers -/

/-- `ERR_LIB_SM2` -/
def ofSm2 : Nat := 53
/-- `ERR_R_PASSED_NULL_PARAMETER` -/
def nullGiven : Nat := fatal 258

def refusePair (part : Nat) (reasons : List Nat) : M (Option (Nat × Nat)) := do
  for reason in reasons do raise part reason
  return none

/-- A secret number for a signature, by RFC 6979 or a random one, and the signature, again when one of its numbers is 0. -/
def signWith (own : DigestSigning) (order secret : Nat) (digest : ByteArray) (sign : Nat → Option (Nat × Nat)) : M (Option (Nat × Nat)) := do
  if own.nonceType = 1 then
    let some hash := (← Digests.functionAt (own.digest.getD digests.size)).hash? | undefined "a digest without a length"
    let some k := Crypto.Ecdsa.deterministicNumber.deterministicOf order hash secret digest 100000 | Node.Cpp.limit "secret numbers that are too large"
    return sign k
  for _ in [0:100] do
    let some k ← Numbers.randomBelow order | return none
    if let some pair := sign k then return some pair
  undefined "an order that is no prime"

/-- The signature of ECDSA. A private key that counts as 0, which the standard doesn't have, leaves the digest alone. -/
def ecdsaPair (domain : Crypto.Ec.Domain) (e d k : Nat) : Option (Nat × Nat) :=
  if d % domain.n ≠ 0 then Crypto.Ec.Ecdsa.signNumber domain e (d % domain.n) k else
    match domain.mul k domain.base, Crypto.Number.inverse k domain.n with
    | .affine x _, some inverse =>
      let (r, s) := (domain.field.integer x % domain.n, inverse * e % domain.n)
      if r = 0 || s = 0 then none else some (r, s)
    | _, _ => none
/-- The same for DSA. -/
def dsaPair (own : Crypto.Dsa.Domain) (z x k : Nat) : Option (Nat × Nat) :=
  if x % own.q ≠ 0 then Crypto.Dsa.signNumber own z (x % own.q) k else do
    let (r, s) := (Nat.powMod own.g k own.p % own.q, (← Crypto.Number.inverse k own.q) * z % own.q)
    if r = 0 || s = 0 then none else some (r, s)

/-- `ossl_ecdsa_sign`, `ossl_ecdsa_deterministic_sign` -/
def signEcdsa (own : DigestSigning) (key : EcKey) (digest : ByteArray) : M (Option (Nat × Nat)) := do
  let some group := key.group | refusePair ofCurves [nullGiven]
  if own.nonceType ≠ 0 && own.digestName.isEmpty then return ← refusePair ofCurves [151]  -- `EC_R_INVALID_DIGEST`
  let some d := key.privateKey | refusePair ofCurves [125]  -- `EC_R_MISSING_PRIVATE_KEY`
  let domain := group.domain
  if len domain.n < 64 then return ← refusePair ofCurves (if own.nonceType ≠ 0 then [] else [ecdsaFailed])
  if own.nonceType = 1 && Keys.sizeOf d > Keys.sizeOf domain.n then return ← refusePair ofCurves [158]  -- `EC_R_RANDOM_NUMBER_GENERATION_FAILED`
  signWith own domain.n d digest (ecdsaPair domain (Crypto.Ecdsa.leftmostBits domain.n digest) d)

/-- `ossl_ecdsa_verify`: -1 for what is no signature at all. -/
def verifyEcdsa (key : EcKey) (signature digest : ByteArray) : M Int32 := do
  let some (r, s, size) := Pairs.read? signature | return -1
  if size ≠ signature.size || Pairs.write r s != signature then return -1
  let (some group, some point) := (key.group, key.publicKey)
    | raise ofCurves 124  -- `EC_R_MISSING_PARAMETERS`
      return -1
  let domain := group.domain
  if r = 0 || r ≥ domain.n || s = 0 || s ≥ domain.n then
    raise ofCurves 156  -- `EC_R_BAD_SIGNATURE`
    return 0
  return if Crypto.Ec.Ecdsa.verifyNumber domain (Crypto.Ecdsa.leftmostBits domain.n digest) point r s then 1 else 0

/-- The number of a digest for DSA: as many of its first bytes as the order has. -/
def dsaNumber (q : Nat) (digest : ByteArray) : Nat := Crypto.toNatBE (digest.extract 0 (Keys.sizeOf q))

/-- `ossl_dsa_do_sign_int` -/
def signDsa (own : DigestSigning) (key : FfcKey) (digest : ByteArray) : M (Option (Nat × Nat)) := do
  let (some p, some q, some g) := (key.domain.p, key.domain.q, key.domain.g) | refusePair ofDsa [101]  -- `DSA_R_MISSING_PARAMETERS`
  let some x := key.privateKey | refusePair ofDsa [111]  -- `DSA_R_MISSING_PRIVATE_KEY`
  if p = 0 || q = 0 || g = 0 then return ← refusePair ofDsa [112, ofBigNumbers]  -- `DSA_R_INVALID_PARAMETERS`
  if len q < 128 || (own.nonceType = 1 && Keys.sizeOf x > Keys.sizeOf q) then return ← refusePair ofDsa [ofBigNumbers, ofBigNumbers]
  if own.nonceType = 1 && own.digestName.isEmpty then
    let _ ← fetch .digest "" own.properties own.library
    return ← refusePair ofDsa [ofBigNumbers, ofBigNumbers]
  signWith own q x digest (dsaPair { p, q, g } (dsaNumber q digest) x)

/-- `DSA_verify(3)` -/
def verifyDsa (key : FfcKey) (signature digest : ByteArray) : M Int32 := do
  let some (r, s, size) := Pairs.read? signature | return -1
  if size ≠ signature.size || Pairs.write r s != signature then return -1
  let wrong (reason : Nat) : M Int32 := do
    raise ofDsa reason
    return -1
  let (some p, some q, some g) := (key.domain.p, key.domain.q, key.domain.g) | wrong 101
  if len q ∉ [160, 224, 256] then return ← wrong 102  -- `DSA_R_BAD_Q_VALUE`
  if len p > 10000 then return ← wrong 103  -- `DSA_R_MODULUS_TOO_LARGE`
  let some y := key.publicKey | undefined "a key for DSA without its public number"
  return if Crypto.Dsa.verifyNumber { p, q, g } (dsaNumber q digest) y (r, s) then 1 else 0

/-- The same for SM2 (GB/T 32918.2, 6.1). -/
def sm2Pair (domain : Crypto.Ec.Domain) (e d k : Nat) : Option (Nat × Nat) :=
  if d % domain.n ≠ 0 then Crypto.Ec.Sm2.signNumber domain e (d % domain.n) k else
    match domain.mul k domain.base with
    | .affine x _ =>
      let r := (e + x) % domain.n
      if r = 0 || r + k = domain.n then none else some (r, k)
    | _ => none

/-- `ossl_sm2_internal_sign` -/
def signSm2 (key : EcKey) (digest : ByteArray) : M (Option (Nat × Nat)) := do
  let some group := key.group | undefined "a key for SM2 without a curve"
  let some d := key.privateKey | refusePair ofSm2 [113, fatal 259]  -- `SM2_R_INVALID_PRIVATE_KEY`, `ERR_R_INTERNAL_ERROR`
  let domain := group.domain
  -- The library looks for its random number without end then.
  if (d + 1) % domain.n = 0 then undefined "a private key for SM2 that is one less than the order"
  signWith {} domain.n d digest (sm2Pair domain (Crypto.toNatBE digest) d)

/-- `ossl_sm2_internal_verify` -/
def verifySm2 (key : EcKey) (signature digest : ByteArray) : M Int32 := do
  let wrong (reason : Nat) (answer : Int32) : M Int32 := do
    raise ofSm2 reason
    return answer
  let some (r, s, size) := Pairs.read? signature | wrong 104 (-1)  -- `SM2_R_INVALID_ENCODING`
  if size ≠ signature.size || Pairs.write r s != signature then return ← wrong 104 (-1)
  let some group := key.group | undefined "a key for SM2 without a curve"
  -- A point that isn't there adds nothing (`EC_POINT_mul(3)`).
  let point := key.publicKey.getD .infinity
  let domain := group.domain
  if r = 0 || r ≥ domain.n || s = 0 || s ≥ domain.n || (r + s) % domain.n = 0 then return ← wrong 101 0  -- `SM2_R_BAD_SIGNATURE`
  return if Crypto.Ec.Sm2.verifyNumber domain (Crypto.toNatBE digest) point r s then 1 else 0

/-! ### The steps -/

/-- How many bytes a signature has at most, by the order of its key (`DSA_size(3)`, `ECDSA_size(3)`). -/
def mostBytes (key : Option KeyData) : M Nat := match key with
  | some (.ffc own) => match own.domain.q with
    | some q => return Groups.signatureSize q
    | none => undefined "a signature with a key for DSA without an order"
  | some (.ec own) => match own.group with
    | some group => return Groups.signatureSize group.domain.n
    | none => return 0
  | _ => undefined "a signature without a key"

/-- `…_sign_directly`: a wrong length, or too little room, is no error that is told. -/
def signPairDigest (pair : Pair) (room : Option Nat) (digest : ByteArray) : OnPair (Option Written) := do
  let own ← get
  let size ← mostBytes own.key
  let some room := room | return some (size, none)
  if room < size || (own.digestSize ≠ 0 && digest.size ≠ own.digestSize) then return none
  let signature ← match pair, own.key with
    | .dsa, some (.ffc key) => signDsa own key digest
    | .ecdsa, some (.ec key) => signEcdsa own key digest
    | .sm2, some (.ec key) => signSm2 key digest
    | _, _ => undefined "a signature with a key of another kind"
  return signature.map fun (r, s) => whole (Pairs.write r s)

/-- `…_verify_directly` -/
def verifyPairDigest (pair : Pair) (signature digest : ByteArray) : OnPair Int32 := do
  let own ← get
  if own.digestSize ≠ 0 && digest.size ≠ own.digestSize then return 0
  match pair, own.key with
  | .dsa, some (.ffc key) => verifyDsa key signature digest
  | .ecdsa, some (.ec key) => verifyEcdsa key signature digest
  | .sm2, some (.ec key) => verifySm2 key signature digest
  | _, _ => undefined "a signature with a key of another kind"

/-- `sm2sig_compute_z_digest`: who signs comes in front of the message (GB/T 32918.2, 5.5). -/
def identify : OnPair Bool := do
  let own ← get
  if !own.needsIdentity then return true
  change fun own => { own with needsIdentity := false }
  let some (.ec key) := own.key | return false
  let (some group, some point) := (key.group, key.publicKey)
    | raise ofSm2 nullGiven
      return false
  if own.identity.size ≥ 8191 then
    raise ofSm2 111  -- `SM2_R_ID_TOO_LARGE`
    return false
  let some hash := (← Digests.functionAt (own.digest.getD digests.size)).hash? | return false
  let some identity := Crypto.Ec.Sm2.identity group.domain hash own.identity point | undefined "a key for SM2 whose point is at infinity"
  let some message := own.message | return false
  let some message ← moreMessage message identity | return false
  change fun own => { own with message := some message }
  return true

def morePair (pair : Pair) (data : ByteArray) : OnPair Bool := do
  if (← get).message.isNone then
    -- ECDSA and SM2 look whether the digest has begun, and DSA goes on without one.
    if pair == .dsa then undefined "more of a message for a signature by DSA whose digest was refused" else return false
  if pair == .sm2 then if !(← identify) then return false
  let some message := (← get).message | return false
  let some message ← moreMessage message data | return false
  change fun own => { own with message := some message }
  return true

def endPair (pair : Pair) : OnPair (Option ByteArray) := do
  if pair == .sm2 then if !(← identify) then return none
  let some message := (← get).message | return none
  let some (digest, message) ← endMessage message | return none
  change fun own => { own with message := some message }
  return some digest

def signPairMessage (pair : Pair) (room : Option Nat) : OnPair (Option Written) := do
  if (← get).message.isNone then return none
  if room.isNone then return ← signPairDigest pair none .empty
  let some digest ← endPair pair | return none
  signPairDigest pair room digest

def verifyPairMessage (pair : Pair) (signature : ByteArray) : OnPair Int32 := do
  if (← get).message.isNone then return 0
  let some digest ← endPair pair | return 0
  verifyPairDigest pair signature digest

end Pairs

/-! ## Ed25519 and Ed448, ML-DSA, SLH-DSA: [`eddsa_sig.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/signature/eddsa_sig.c), [`ml_dsa_sig.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/signature/ml_dsa_sig.c), [`slh_dsa_sig.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/signature/slh_dsa_sig.c) -/

section Pure

abbrev OnPure := Step PureSigning

/-- How somebody asks for a context of a signature: at most 255 bytes, and after an error there is none. -/
def setContext (words : List Parameter) : OnPure Bool := do
  let some word := named words "context-string" | return true
  let own ← word.asOctets (some 255)
  change fun state => { state with context := own.getD .empty }
  return own.isSome

/-- The instances of RFC 8032 by their names: 1 Ed25519, 2 Ed25519ctx, 3 Ed25519ph, 4 Ed448, 5 Ed448ph. -/
def instances : List (String × Nat) := [("ed25519", 1), ("ed25519ctx", 2), ("ed25519ph", 3), ("ed448", 4), ("ed448ph", 5)]

/-- What a number with a sign among settings says. -/
def setSigned (words : List Parameter) (name : String) (f : PureSigning → Int → PureSigning) : OnPure Bool := do
  let some word := named words name | return true
  let some n ← word.asSigned | return false
  change (f · n)
  return true

/-- `eddsa_set_ctx_params`, `ml_dsa_set_ctx_params` and `slh_dsa_set_ctx_params` -/
def setPure (family : Family) (words : List Parameter) : OnPure Bool := do
  if words.isEmpty then return true
  match family with
  | .edwards is448 =>
    if let some word := named words "instance" then
      if (← get).isPreset then return ← refuse 242 "the EdDSA instance is preset, you may not try to specify it"  -- `PROV_R_NO_INSTANCE_ALLOWED`
      let some name ← word.asText (some nameRoom) | return false
      let some variant := instances.lookup (Openssl.key name) | return ← refuse 243 s!"unknown INSTANCE name: {name}"  -- `PROV_R_INVALID_EDDSA_INSTANCE_FOR_ATTEMPTED_OPERATION`
      -- One for a key of the other curve changes nothing, and nobody is told.
      if (variant > 3) = is448 then change fun own => { own with variant }
    setContext words
  | .mlDsa _ =>
    if !(← setContext words) then return false
    if let some word := named words "test-entropy" then
      change fun own => { own with entropy := none }
      let some bytes ← word.asOctets (some 32) | return false
      if bytes.size ≠ 32 then return ← refuse Keys.invalidSeedLength
      change fun own => { own with entropy := some bytes }
    return (← setSigned words "deterministic" fun own n => { own with isDeterministic := n }) && (← setSigned words "message-encoding" fun own n => { own with encodes := n }) &&
      (← setSigned words "mu" fun own n => { own with isMu := n })
  | .slhDsa P _ =>
    if !(← setContext words) then return false
    if let some word := named words "test-entropy" then
      let bytes ← word.asOctets (some P.n)
      let entropy := bytes.filter (·.size = P.n)
      change fun own => { own with entropy }
      if entropy.isNone then return false
    return (← setSigned words "deterministic" fun own n => { own with isDeterministic := n }) && (← setSigned words "message-encoding" fun own n => { own with encodes := n })
  | _ => undefined "a signature of another kind"

/-- `…_digest_signverify_init`, for a whole message; and for a digest that somebody brings, which only Ed25519 and Ed448 take (`isHashed`). Without a new key the old one stays, with all that somebody has said. -/
def beginPure (family : Family) (name : Option String) (key : Option RawKey) (isHashed : Bool) (words : List Parameter) : OnPure Bool := do
  if name.any (!·.isEmpty) then
    return ← refuse invalidDigest (match family with
      | .edwards _ => "Explicit digest not allowed with EdDSA operations"
      | .mlDsa _ => "Explicit digest not supported for ML-DSA operations"
      | _ => "Explicit digest not supported for SLH-DSA operations")
  if family matches .mlDsa _ then change fun own => { own with isMu := 0 }
  if key.isNone && (← get).key.isSome && !isHashed then return ← setPure family words
  if key.isNone && ((← get).key.isNone || family matches .edwards _) then return ← refuse noKey
  if key.isSome then change fun own => { own with key }
  if let .edwards is448 := family then change fun own => { own with variant := if is448 then 4 else 1, isPreset := false, isHashed, context := .empty }
  setPure family words

def keyOfPure : OnPure RawKey := do match (← get).key with
  | some key => return key
  | none => undefined "a signature without a key"

/-- What is signed of a message with its context (FIPS 204, algorithm 2, step 10; FIPS 205, algorithm 22, step 8), or the message itself when somebody has encoded it already. -/
def encodedMessage (own : PureSigning) (message : ByteArray) : ByteArray := if own.encodes = 0 then message else Crypto.SlhDsa.withContext own.context message

/-- Of a message, or of μ. -/
def representative (own : PureSigning) (tr message : ByteArray) : ByteArray := if own.isMu ≠ 0 then message else Crypto.MlDsa.representative tr (encodedMessage own message)

def signPure (family : Family) (room : Option Nat) (message : ByteArray) : OnPure (Option Written) := do
  let (own, key) := (← get, ← keyOfPure)
  let refuse (reason : Nat) (text : String := "") : OnPure (Option Written) := do
    raise ofProvider reason text
    return none
  match family with
  | .edwards is448 =>
    let size := if is448 then 114 else 64
    let some room := room | return some (size, none)
    if room < size then return ← refuse smallOutput
    let some secret := key.privateKey | return ← refuse 221  -- `PROV_R_NOT_A_PRIVATE_KEY`
    if own.isHashed then if !(← takesDigest own message) then return none
    let isPh := own.variant = 3 || own.variant = 5
    let signature := if is448 then Crypto.Ed448.sign secret message own.context isPh
      -- Ed25519ctx needs a context, and Ed25519 takes none.
      else if (own.variant = 2 && own.context.isEmpty) || (own.variant = 1 && !own.context.isEmpty) then none
      else Crypto.Ed25519.sign secret message (if own.variant = 1 then none else some own.context) isPh
    match signature with
    | some signature => return some (whole signature)
    | none => refuse 175  -- `PROV_R_FAILED_TO_SIGN`
  | .mlDsa P =>
    let some secret := key.privateKey | return none
    let some room := room | return some (P.signatureSize, none)
    if room < P.signatureSize then return none
    let random ← match own.entropy with
      | some own => pure own
      | none => if own.isDeterministic = 1 then pure (Crypto.zeros 32) else Modes.randomOf 32
    let some secret := Crypto.MlDsa.Secret.decode P secret | undefined "a private key of ML-DSA that is none"
    return (Crypto.MlDsa.signRepresentative P secret (representative own secret.tr message) random).map whole
  | .slhDsa P size =>
    let random ← match own.entropy, room with
      | some own, _ => pure (some own)
      | none, some _ => if own.isDeterministic = 0 then some <$> Modes.randomOf P.n else pure none
      | none, none => pure none
    let some room := room | return some (size, none)
    if room < size then return ← refuse 179 s!"is {room}, should be at least {size}"
    let some secret := key.privateKey.bind (Crypto.SlhDsa.PrivateKey.read? P) | return ← refuse Keys.missingKey
    return some (whole (Crypto.SlhDsa.signInternal P (encodedMessage own message) secret random))
  | _ => undefined "a signature of another kind"
where
  /-- A digest that somebody brings has 64 bytes, and only the two instances with a digest take one. -/
  takesDigest (own : PureSigning) (message : ByteArray) : OnPure Bool := do
    if own.variant ∉ [3, 5] then return ← refuse 243
    if message.size ≠ 64 then return ← refuse invalidDigestLength
    unsupported "Ed25519ph and Ed448ph of a digest that somebody brings"

/-- How OpenSSL verifies by Ed25519 (`ossl_ed25519_verify` of [`crypto/ec/curve25519.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/curve25519.c)). -/
def rule : Crypto.Ed25519.Rule := { cofactored := false, reduceK := true, strictKey := false, refuseSmallOrder := false }

def verifyPure (family : Family) (signature message : ByteArray) : OnPure Bool := do
  let (own, key) := (← get, ← keyOfPure)
  match family with
  | .edwards is448 =>
    if signature.size ≠ (if is448 then 114 else 64) then return false
    if own.isHashed then if !(← signPure.takesDigest own message) then return false
    let some shown := key.publicKey | undefined "a key of EdDSA without its public half"
    let isPh := own.variant = 3 || own.variant = 5
    if is448 then return Crypto.Ed448.verify shown message signature own.context (isCofactored := true) isPh
    if (own.variant = 2 && own.context.isEmpty) || (own.variant = 1 && !own.context.isEmpty) then return false
    return Crypto.Ed25519.verify rule shown message signature (if own.variant = 1 then none else some own.context) isPh
  | .mlDsa P =>
    let some shown := key.publicKey | return false
    return Crypto.MlDsa.verifyRepresentative P shown (representative own (Crypto.MlDsa.H shown 64) message) signature
  | .slhDsa P size =>
    let some shown := key.publicKey.bind (Crypto.SlhDsa.PublicKey.read? P) | return ← refuse Keys.missingKey
    return signature.size = size && Crypto.SlhDsa.verifyInternal P (encodedMessage own message) signature shown
  | _ => undefined "a signature of another kind"

end Pure

/-! ## All of them -/

/-- The signature for keys of a family, before it has a key (`…_newctx`). -/
def start (family : Family) (properties : Option String) : M SignatureState := match family with
  | .rsa _ => return .rsa { properties }
  | .dsa => return .dsa { properties }
  | .ec => return .ecdsa { properties }
  | .sm2 => return .sm2 { properties, digestName := "SM3", digestSize := 32 }
  | .edwards _ | .mlDsa _ | .slhDsa .. => return .pure {}
  | _ => undefined "a signature by keys that give none"

/-- Runs a step on what a signature keeps. -/
def on {σ α : Type} (step : Step σ α) (own : σ) (wrap : σ → SignatureState) : M (α × SignatureState) := do
  let (answer, own) ← step.run own
  return (answer, wrap own)

/-- `OSSL_FUNC_signature_set_ctx_params` of provider-signature(7), and so on. -/
def setWords (family : Family) (context : Option Nat) (words : List Parameter) : SignatureState → M (Bool × SignatureState)
  | .rsa own => on (setRsa context words) own .rsa
  | .dsa own => on (setPair .dsa context words) own .dsa
  | .ecdsa own => on (setPair .ecdsa context words) own .ecdsa
  | .sm2 own => on (setPair .sm2 context words) own .sm2
  | .pure own => on (setPure family words) own .pure

def rsaKey? : Option KeyData → Option RsaKey
  | some (.rsa own) => some own
  | _ => none
def rawKey? : Option KeyData → Option RawKey
  | some (.raw own) => some own
  | _ => none

/-- For a digest that who calls has made. -/
def beginDigest (family : Family) (context : Option Nat) (key : Option KeyData) (operation : Nat) (words : List Parameter) : SignatureState → M (Bool × SignatureState)
  | .rsa own => on (beginRsa context (rsaKey? key) operation words) own .rsa
  | .dsa own => on (beginPair .dsa context key operation words) own .dsa
  | .ecdsa own => on (beginPair .ecdsa context key operation words) own .ecdsa
  | .sm2 own => on (beginPair .sm2 context key operation words) own .sm2
  | .pure own => on (beginPure family none (rawKey? key) true words) own .pure

def onMessage (verifies : Bool) : Nat := if verifies then toVerifyMessage else toSignMessage

/-- For a message. -/
def beginWhole (family : Family) (context : Option Nat) (name : Option String) (key : Option KeyData) (verifies : Bool) (words : List Parameter) : SignatureState → M (Bool × SignatureState)
  | .rsa own => on (beginRsaMessage context name (rsaKey? key) (onMessage verifies) words) own .rsa
  | .dsa own => on (beginPairMessage .dsa context name key (onMessage verifies) words) own .dsa
  | .ecdsa own => on (beginPairMessage .ecdsa context name key (onMessage verifies) words) own .ecdsa
  | .sm2 own => on (beginPairMessage .sm2 context name key (onMessage verifies) words) own .sm2
  | .pure own => on (beginPure family name (rawKey? key) false words) own .pure

/-- More of a message. Those that take it only at once have no such step. -/
def more (data : ByteArray) : SignatureState → M (Bool × SignatureState)
  | .rsa own => on (moreRsa data) own .rsa
  | .dsa own => on (morePair .dsa data) own .dsa
  | .ecdsa own => on (morePair .ecdsa data) own .ecdsa
  | .sm2 own => on (morePair .sm2 data) own .sm2
  | .pure _ => undefined "a part of a message for a signature that takes it only at once"

/-- The signature of the message that has come, for a place of so many bytes, or only its size. Afterwards somebody may name another digest. -/
def signEnd (room : Option Nat) : SignatureState → M (Option Written × SignatureState)
  | .rsa own => on (signRsaMessage room) own fun own => .rsa { own with takesDigest := true }
  | .dsa own => on (signPairMessage .dsa room) own fun own => .dsa { own with takesDigest := true }
  | .ecdsa own => on (signPairMessage .ecdsa room) own fun own => .ecdsa { own with takesDigest := true }
  | .sm2 own => on (signPairMessage .sm2 room) own .sm2
  | .pure _ => undefined "the end of a message for a signature that takes it only at once"

def ofBool (b : Bool) : Int32 := if b then 1 else 0

def verifyEnd (signature : ByteArray) : SignatureState → M (Int32 × SignatureState)
  | .rsa own => on (ofBool <$> verifyRsaMessage signature) own fun own => .rsa { own with takesDigest := true }
  | .dsa own => on (verifyPairMessage .dsa signature) own fun own => .dsa { own with takesDigest := true }
  | .ecdsa own => on (verifyPairMessage .ecdsa signature) own fun own => .ecdsa { own with takesDigest := true }
  | .sm2 own => on (verifyPairMessage .sm2 signature) own .sm2
  | .pure _ => undefined "the end of a message for a signature that takes it only at once"

/-- The signature of a digest, or of a whole message. -/
def signAtOnce (family : Family) (room : Option Nat) (data : ByteArray) : SignatureState → M (Option Written × SignatureState)
  | .rsa own => on (signRsaDigest room data) own .rsa
  | .dsa own => on (signPairDigest .dsa room data) own .dsa
  | .ecdsa own => on (signPairDigest .ecdsa room data) own .ecdsa
  | .sm2 own => on (signPairDigest .sm2 room data) own .sm2
  | .pure own => on (signPure family room data) own .pure

def verifyAtOnce (family : Family) (signature data : ByteArray) : SignatureState → M (Int32 × SignatureState)
  | .rsa own => on (ofBool <$> verifyRsaDigest signature data) own .rsa
  | .dsa own => on (verifyPairDigest .dsa signature data) own .dsa
  | .ecdsa own => on (verifyPairDigest .ecdsa signature data) own .ecdsa
  | .sm2 own => on (verifyPairDigest .sm2 signature data) own .sm2
  | .pure own => on (ofBool <$> verifyPure family signature data) own .pure

end NodeHost.Openssl.Signing
