import Crypto.Hpke.Mechanisms
import NodeHost.Openssl.KeyChecks
import NodeHost.Openssl.Signing

/-!
# Secrets between two keys, and for who has one

What EVP_PKEY_derive(3), EVP_PKEY_encrypt(3), EVP_PKEY_decrypt(3), EVP_PKEY_encapsulate(3) and EVP_PKEY_decapsulate(3) call in the provider: Diffie–Hellman (EVP_KEYEXCH-DH(7); SP 800-56A, 5.7.1.1), ECDH (EVP_KEYEXCH-ECDH(7); SP 800-56A, 5.7.1.2), X25519 and X448 (EVP_KEYEXCH-X25519(7); RFC 7748, 6),
RSA's ciphers (RFC 8017, 7), RSASVE (EVP_KEM-RSA(7); SP 800-56B, 7.2.1), DHKEM (EVP_KEM-EC(7), EVP_KEM-X25519(7); RFC 9180, 4.1) and ML-KEM (EVP_KEM-ML-KEM(7); FIPS 203). In which order settings are taken, what is an error and how long a secret is are from the files of
[`providers/implementations/exchange`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/exchange/dh_exch.c), `asymciphers` and `kem` beside it, and from [`dh/dh_key.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/dh/dh_key.c), [`ec/ecdh_ossl.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ecdh_ossl.c) and [`ec/ecx_key.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ecx_key.c) of `crypto`.
-/

namespace NodeHost.Openssl.Agreeing

open Node.Cpp
open Crypto.Number (len)
open Keys (Family ofRsa ofDh missingKey invalidKey)
open Curves (ofCurves)
open Signing (Step change refuse smallOutput)

/-- What an operation gives: how long it is, and the bytes that go to who asks, or only the length; or the number of a failure. -/
structure Refusal where
  answer : Int32
  /-- What stands at the place all the same. -/
  left : Option ByteArray := none
abbrev Outcome := Except Refusal (Nat × Option ByteArray)
def failed {σ : Type} (answer : Int32 := 0) : Step σ Outcome := return .error { answer }
def refuseWith {σ : Type} (reason : Nat) (text : String := "") (answer : Int32 := 0) : Step σ Outcome := do
  raise ofProvider reason text
  return .error { answer }
def done {σ : Type} (own : ByteArray) : Step σ Outcome := return .ok (own.size, some own)

/-! ## Agreement: [`dh_exch.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/exchange/dh_exch.c), [`ecdh_exch.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/exchange/ecdh_exch.c), [`ecx_exch.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/exchange/ecx_exch.c) -/

abbrev OnExchange := Step ExchangeState

/-- What derives a key from the secret at once, which Node does by itself with what the secret is. -/
def ofDerivation : List String := ["kdf-type", "kdf-digest", "kdf-digest-props", "kdf-outlen", "kdf-ukm", "cekalg"]

/-- `dh_set_ctx_params` and `ecdh_set_ctx_params`. X25519 and X448 take nothing. -/
def setExchange (family : Family) (words : List Parameter) : OnExchange Bool := do
  if words.isEmpty || family matches .montgomery _ then return true
  for name in ofDerivation do if (named words name).isSome then unsupported "a key that is derived from an agreement at once"
  if family matches .dh _ then
    if let some word := named words "pad" then
      let some n ← word.asNumber (2 ^ 32) | return false
      change fun own => { own with pads := n ≠ 0 }
  else if let some word := named words "ecdh-cofactor-mode" then
    let some mode ← word.asSigned | return false
    if mode < -1 || mode > 1 then return false
    change fun own => { own with cofactor := mode }
  return true

/-- `dh_init`, `ecdh_init`, `ecx_init` -/
def beginExchange (family : Family) (key : KeyData) (words : List Parameter) : OnExchange Bool := do
  if let .ec own := key then if own.group.isNone then return false
  change fun own => { own with own := some key }
  setExchange family words

/-- `dh_set_peer`, `ecdh_set_peer`, `ecx_set_peer`: a key with other numbers is none. The order counts when the other key says it. -/
def setPeer (peer : KeyData) : OnExchange Bool := do
  let isSame := match (← get).own, peer with
    | some (.ffc own), .ffc peer => peer.domain.p = own.domain.p && peer.domain.g = own.domain.g && (peer.domain.q.isNone || peer.domain.q = own.domain.q)
    | some (.ec own), .ec peer => match own.group, peer.group with
      | some a, some b => Groups.isSame a b
      | _, _ => false
    | _, _ => true
  if !isSame then return ← refuse 203  -- `PROV_R_MISMATCHING_DOMAIN_PARAMETERS`
  change fun own => { own with peer := some peer }
  return true

/-- `ossl_dh_compute_key` -/
def dhSecret (own : FfcKey) (y : Nat) : M (Option ByteArray) := do
  let wrong (reason : Nat) : M (Option ByteArray) := do
    raise ofDh reason
    return none
  let some p := own.domain.p | undefined "an agreement without a prime"
  if len p > 10000 then return ← wrong KeyChecks.largeModulus
  if own.domain.q.any (len · > 10000) then return ← wrong 130  -- `DH_R_Q_TOO_LARGE`
  if len p < 512 then return ← wrong KeyChecks.smallModulus
  let some x := own.privateKey | wrong 100  -- `DH_R_NO_PRIVATE_VALUE`
  let z := Nat.powMod y x p
  if z ≤ 1 || z = p - 1 then return ← wrong 128  -- `DH_R_INVALID_SECRET`
  return some (Crypto.ofNatBE (Keys.sizeOf p) z)

/-- `dh_derive`, `ecdh_derive`, `ecx_derive`, for a place of so many bytes, or only for the length. -/
def derive (room : Option Nat) : OnExchange Outcome := do
  let state ← get
  let (some own, some peer) := (state.own, state.peer) | refuseWith missingKey
  match own, peer with
  | .ffc own, .ffc peer =>
    let some p := own.domain.p | undefined "an agreement without a prime"
    let size := Keys.sizeOf p
    let some room := room | return .ok (size, none)
    if room < size then return ← refuseWith smallOutput
    let some secret ← dhSecret own (peer.publicKey.getD 0) | failed
    if state.pads then return ← done secret
    -- The zeros in front go behind it, and aren't counted.
    let zeros := (secret.toList.takeWhile (· == 0)).length
    return .ok (size - zeros, some (secret.extract zeros size ++ Crypto.zeros zeros))
  | .ec own, .ec peer =>
    let some group := own.group | failed
    let domain := group.domain
    let size := domain.field.bytes
    let some room := room | return .ok (size, none)
    let usesCofactor := if state.cofactor ≠ -1 then state.cofactor = 1 else own.usesCofactor
    let some d := own.privateKey
      | raise ofCurves 125  -- `EC_R_MISSING_PRIVATE_KEY`
        return ← failed
    let some point := peer.publicKey | undefined "an agreement with a key that has no point"
    let some secret := domain.agree d point (cofactor := usesCofactor)
      | raise ofCurves Curves.atInfinity
        raise ofCurves 155  -- `EC_R_POINT_ARITHMETIC_FAILURE`
        return ← failed
    -- For too little room there is a part of it.
    if room = 0 then failed else done (secret.extract 0 room)
  | .raw own, .raw peer =>
    let some secret := own.privateKey | refuseWith missingKey
    let size := secret.size
    let some room := room | return .ok (size, none)
    if room < size then return ← refuseWith smallOutput
    let shown := peer.publicKey.getD .empty
    let some agreed := if size = 56 then Crypto.X448.derive secret shown else Crypto.X25519.derive secret shown | undefined "a key of another length"
    if Crypto.X25519.isAllZero agreed then return ← refuseWith 164  -- `PROV_R_FAILED_DURING_DERIVATION`
    done agreed
  | _, _ => undefined "an agreement between keys of two kinds"

/-! ## RSA's ciphers: [`rsa_enc.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/asymciphers/rsa_enc.c) -/

abbrev OnEncryption := Step EncryptionState

/-- The paddings by their names, with one that is written wrong. -/
def paddingNames : List (String × Int) := [("pkcs1", 1), ("none", 3), ("oaep", 4), ("oeap", 4), ("x931", 5)]

/-- `EVP_PKEY_OP_ENCRYPT`, `EVP_PKEY_OP_DECRYPT`, `EVP_PKEY_OP_ENCAPSULATE`, `EVP_PKEY_OP_DECAPSULATE` -/
def toEncrypt : Nat := 2 ^ 9
def toDecrypt : Nat := 2 ^ 10
def toEncapsulate : Nat := 2 ^ 12
def toDecapsulate : Nat := 2 ^ 13

/-- `rsa_set_ctx_params` -/
def setEncryption (context : Option Nat) (words : List Parameter) : OnEncryption Bool := do
  if words.isEmpty then return true
  if let some (.ec _) := (← get).key then unsupported "settings of SM2's cipher"
  let some digest ← Signing.digestIn words "digest" "digest-props" | return false
  if let some (name, query) := digest then
    let digest ← fetch .digest name (some (query.getD "")) context
    change fun own => { own with digest }
    if digest.isNone then return false
  if let some word := named words "pad-mode" then
    let mut padding : Int := 0
    if word.kind == typeOfInteger then
      let some n ← word.asSigned | return false
      padding := n
    else if word.kind == typeOfText then
      let some text := Groups.wordOf word | return false
      padding := (paddingNames.lookup text).getD 0
    else return false
    if padding = RsaOperations.pss then return false
    if padding = RsaOperations.oaep && (← get).digest.isNone then
      let digest ← fetch .digest "SHA1" (some ((digest.bind (·.2)).getD "")) context
      change fun own => { own with digest }
      if digest.isNone then return false
    change fun own => { own with padding }
  let some mask ← Signing.digestIn words "mgf1-digest" "mgf1-properties" | return false
  if let some (name, query) := mask then
    let maskDigest ← fetch .digest name query context
    change fun own => { own with maskDigest }
    if maskDigest.isNone then return false
  if let some word := named words "oaep-label" then
    let some label ← word.asOctets | return false
    change fun own => { own with label }
  for name in ["tls-client-version", "tls-negotiated-version"] do if (named words name).isSome then unsupported "RSA's padding for TLS"
  if let some word := named words "implicit-rejection" then
    let some n ← word.asNumber (2 ^ 32) | return false
    change fun own => { own with isSilent := n ≠ 0 }
  return true

/-- A key that is for RSASSA-PSS does nothing else (`ossl_rsa_key_op_get_protect`). -/
def isForAll {σ : Type} (own : RsaKey) (operation : Nat) : Step σ Bool := if own.isPss then refuse 178 s!"operation: {operation}" else return true  -- `PROV_R_OPERATION_NOT_SUPPORTED_FOR_THIS_KEYTYPE`

/-- `rsa_init`, `sm2_init` -/
def beginEncryption (context : Option Nat) (key : KeyData) (operation : Nat) (words : List Parameter) : OnEncryption Bool := do
  if let .rsa own := key then if !(← isForAll own operation) then return false
  change fun own => { own with key := some key, padding := 1, isSilent := true }
  setEncryption context words

def rsaOf : OnEncryption (RsaKey × Nat) := do match (← get).key with
  | some (.rsa own) => return (own, (← RsaOperations.modulusOf own).2)
  | _ => unsupported "SM2's cipher"

/-- The digest of OAEP, which is SHA-1 when nobody has said one, and that of its mask; nothing for one without a length. -/
def hashesOf (context : Option Nat) : OnEncryption (Option Crypto.Hash × Option Crypto.Hash) := do
  if (← get).digest.isNone then
    let digest ← fetch .digest "SHA-1" none context
    change fun own => { own with digest }
  let own ← get
  let hash (digest : Option Nat) : M (Option Crypto.Hash) := do return (← Digests.functionAt (digest.getD digests.size)).hash?
  return (← hash own.digest, ← hash (own.maskDigest <|> own.digest))

/-- `rsa_encrypt` -/
def encrypt (context : Option Nat) (room : Option Nat) (text : ByteArray) : OnEncryption Outcome := do
  let (key, size) ← rsaOf
  let some room := room | return .ok (size, none)
  if room < size then return ← refuseWith smallOutput
  let own ← get
  let out ← if own.padding = RsaOperations.oaep then
      let (some hash, maskHash) ← hashesOf context
        | raise ofRsa 181  -- `RSA_R_INVALID_LENGTH`
          return ← failed
      let some maskHash := maskHash | return ← failed
      let some block ← RsaOperations.oaepBlock size hash maskHash text own.label | return ← failed
      RsaOperations.publicEncrypt key block RsaOperations.unpadded
    else RsaOperations.publicEncrypt key text own.padding
  match out with
  | some out => done out
  | none => failed (-1)

/-- `rsa_decrypt` -/
def decrypt (context : Option Nat) (room : Option Nat) (text : ByteArray) : OnEncryption Outcome := do
  let (key, size) ← rsaOf
  let own ← get
  -- The secret of TLS has 48 bytes (RFC 5246, 7.4.7.1).
  let isOfTls := own.padding = RsaOperations.ofTls
  let size := if isOfTls then 48 else size
  let some room := room | return .ok (size, none)
  let badLength := 142  -- `PROV_R_BAD_LENGTH`
  if room < size then return ← refuseWith badLength
  if isOfTls then
    let some _ ← RsaOperations.privateDecrypt key text RsaOperations.unpadded | return ← refuseWith 162
    -- Which version the client has said is a setting of its own, and without it nothing is taken.
    return ← refuseWith 161  -- `PROV_R_BAD_TLS_CLIENT_VERSION`
  let out ← if own.padding = RsaOperations.oaep then
      let some block ← RsaOperations.privateDecrypt key text RsaOperations.unpadded | return ← refuseWith 162  -- `PROV_R_FAILED_TO_DECRYPT`
      let (some hash, some maskHash) ← hashesOf context | return ← failed
      RsaOperations.oaepOpen block hash maskHash own.label room
    else RsaOperations.privateDecrypt key text (if own.padding = RsaOperations.pkcs1 && !own.isSilent then RsaOperations.pkcs1Told else own.padding)
  match out with
  | some out => done out
  | none => failed

/-! ## Encapsulation: [`rsa_kem.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/kem/rsa_kem.c), [`ec_kem.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/kem/ec_kem.c), [`ecx_kem.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/kem/ecx_kem.c), [`ml_kem_kem.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/kem/ml_kem_kem.c) -/

abbrev OnEncapsulation := Step EncapsulationState

/-- A mechanism of RFC 9180, by its number there, with the length of its private keys. -/
structure Dhkem where
  id : Nat
  secretSize : Nat

/-- The mechanism for a key (`ossl_HPKE_KEM_INFO_find_curve`), by the name that NIST has for its curve. -/
def dhkemOf : KeyData → Option Dhkem
  | .ec own => match own.group.bind fun group => group.place.bind (Curves.all[·]?) with
    | some (says, _) => ([("P-256", ⟨0x10, 32⟩), ("P-384", ⟨0x11, 48⟩), ("P-521", ⟨0x12, 66⟩)] : List (String × Dhkem)).lookup (says.nist.getD "")
    | none => none
  | .raw own => if ((own.publicKey <|> own.privateKey).map (·.size)) = some 56 then some ⟨0x21, 56⟩ else some ⟨0x20, 32⟩
  | _ => none

/-- `…_set_ctx_params` -/
def setEncapsulation (family : Family) (operation : Nat) (words : List Parameter) : OnEncapsulation Bool := do
  if family matches .mlKem _ then
    if operation ≠ toEncapsulate then
      change fun own => { own with material := none }
      return true
    let some word := named words "ikme" | return true
    let bytes ← word.asOctets (some 32)
    let material := bytes.filter (·.size = 32)
    change fun own => { own with material }
    return ← if material.isSome then return true else refuse Keys.invalidSeedLength
  if !family matches .rsa _ then
    if let some word := named words "ikme" then
      let material ← match word.data, word.size with
        | none, _ | _, 0 => pure none
        | _, _ =>
          let some bytes ← word.asOctets | return false
          pure (some bytes)
      change fun own => { own with material }
  if let some word := named words "operation" then
    let some name := Groups.wordOf word | return false
    -- The one mechanism that a key has is chosen from the beginning on.
    if Openssl.key name ≠ (if family matches .rsa _ then "rsasve" else "dhkem") then return false
  return true

/-- `…_init`: 0 for a key that doesn't do, and -2 for a curve that DHKEM doesn't have. -/
def beginEncapsulation (family : Family) (key : KeyData) (operation : Nat) (words : List Parameter) : OnEncapsulation Int32 := do
  let takes := operation = toDecapsulate
  let fits : Option Int32 ← match key with
    | .rsa own =>
      if !(← isForAll own operation) then pure (some 0)
      else if own.e.all (· ≤ 1) then (do raise ofProvider invalidKey; return some 0)
      else pure none
    | .ec own =>
      if own.publicKey.isNone then (do raise ofProvider Keys.notPublic; return some 0)
      else
        let order := (own.group.map (·.domain.n)).getD 1
        let isRight := match own.privateKey with
          | none => !takes
          | some d => d % order ≠ 0
        pure (if !isRight then some 0 else if (dhkemOf key).isNone then some (-2) else none)
    | .raw own => match family with
      | .mlKem _ => if (if takes then own.privateKey else own.publicKey).isNone then (do raise ofProvider missingKey; return some 0) else pure none
      | _ => pure (if takes && own.privateKey.isNone then some 0 else none)
    | _ => undefined "an encapsulation for a key of another kind"
  if let some answer := fits then return answer
  change fun own => { own with key := some key }
  return if ← setEncapsulation family operation words then 1 else 0

/-- What an encapsulation gives: how long the ciphertext and the secret are, and both, when there is a place for them. -/
abbrev Encapsulated := Except Int32 (Nat × Nat × Option (ByteArray × ByteArray))

/-- `PROV_R_INVALID_OUTPUT_LENGTH`, `PROV_R_BAD_LENGTH`, `PROV_R_INVALID_INPUT_LENGTH` -/
def outputLength : Nat := 217
def badLength : Nat := 142
def inputLength : Nat := 230

def keyOf : OnEncapsulation KeyData := do match (← get).key with
  | some key => return key
  | none => undefined "an encapsulation without a key"

/-- The secret of two keys by DHKEM, from what Diffie and Hellman have of them and from both public keys (RFC 9180, 4.1, `ExtractAndExpand`). -/
def dhkemSecret (own : Dhkem) (agreed sender recipient : ByteArray) : Option ByteArray := do
  let hash := if own.id = 0x10 || own.id = 0x20 then Crypto.Hash.sha256 else if own.id = 0x11 then .sha384 else .sha512
  Crypto.Hpke.Kdf.deriveLabeled (.twoStages hash) (Crypto.Hpke.suiteOfKem own.id) agreed "eae_prk" "shared_secret" (sender ++ recipient) hash.outputSize

/-- How long the encoded public keys and the secrets of a mechanism are (RFC 9180, 7.1, table 2). -/
def sizesOf (own : Dhkem) : Nat × Nat := ((([(0x10, 65, 32), (0x11, 97, 48), (0x12, 133, 64), (0x20, 32, 32), (0x21, 56, 64)] : List (Nat × Nat × Nat)).lookup own.id).getD (0, 0))

/-- What Diffie and Hellman have of a private key and a public one, both as octets, or nothing with an error (`generate_ecdhkm`, `generate_ecxdhkm`). -/
def agreedOf (key : KeyData) (secret : ByteArray) (peer : KeyData) : M (Option ByteArray) := match key, peer with
  | .ec own, .ec peer => do
    if !(← KeyChecks.pointRight peer false) then return none
    let (some group, some point) := (own.group, peer.publicKey) | return none
    return group.domain.agree (Crypto.toNatBE secret) point
  | .raw _, .raw peer => do
    let shown := peer.publicKey.getD .empty
    let agreed := (if secret.size = 56 then Crypto.X448.derive secret shown else Crypto.X25519.derive secret shown).getD .empty
    if Crypto.X25519.isAllZero agreed then
      raise ofProvider 164  -- `PROV_R_FAILED_DURING_DERIVATION`
      return none
    return some agreed
  | _, _ => undefined "an encapsulation between keys of two kinds"

/-- A public key as DHKEM writes it. -/
def shownOf : KeyData → M (Option ByteArray)
  | .ec own => return do some (Keys.encoded (← own.group).domain 4 (← own.publicKey))
  | .raw own => do
    if own.publicKey.isNone then raise ofProvider Keys.notPublic
    return own.publicKey
  | _ => return none

/-- `rsasve_generate`, `dhkem_encap`, `ml_kem_encapsulate`, with the room for both, when there is a place at all. -/
def encapsulate (family : Family) (rooms : Option (Option Nat × Option Nat)) : OnEncapsulation Encapsulated := do
  let key ← keyOf
  let wrong (reason : Nat) (text : String := "") (answer : Int32 := 0) : OnEncapsulation Encapsulated := do
    raise ofProvider reason text
    return .error answer
  match family, key with
  | .rsa _, .rsa own =>
    let (n, size) ← RsaOperations.modulusOf own
    let some (first, second) := rooms | return .ok (size, size, none)
    if first.any (· < size) || second.any (· < size) then return ← wrong outputLength
    let some z ← Numbers.randomBelow (n - 3) | return .error 0
    let secret := Crypto.ofNatBE size (z + 2)
    let some out ← RsaOperations.publicEncrypt own secret RsaOperations.unpadded | return .error 0
    return .ok (size, size, some (out, secret))
  | .mlKem P, .raw own =>
    let (_, _, size, _) := P.sizes
    let some shown := own.publicKey | wrong missingKey
    let some (first, second) := rooms | return .ok (size, 32, none)
    let some first := first | wrong 247 "null ciphertext input/output length pointer"  -- `PROV_R_NULL_LENGTH_POINTER`
    if first < size then return ← wrong smallOutput "ciphertext buffer too small"
    let some second := second | wrong 247 "null shared secret input/output length pointer"
    if second < 32 then return ← wrong smallOutput "shared-secret buffer too small"
    let random ← match (← get).material with
      | some own => pure own
      | none => Modes.randomOf 32
    change fun own => { own with material := none }
    let some (secret, out) := Crypto.MlKem.encaps P shown random | return .error 0
    return .ok (size, 32, some (out, secret))
  | _, _ =>
    let some own := dhkemOf key | undefined "a curve that DHKEM doesn't have"
    let (size, secretSize) := sizesOf own
    let some (first, second) := rooms | return .ok (size, secretSize, none)
    let (some first, some second) := (first, second) | undefined "an encapsulation that gets no length"
    if second < secretSize then return ← wrong badLength "*secretlen too small"
    if first < size then return ← wrong badLength "*enclen too small"
    let random ← match (← get).material with
      | some own => pure own
      | none => Modes.randomOf own.secretSize
    if random.size < own.secretSize then return ← wrong inputLength s!"ikm length is :{random.size}, should be at least {own.secretSize}"
    let some (ephemeral, sender) := (Crypto.Hpke.mechanisms.find? (·.id = own.id)).bind (·.deriveKeyPair random) | wrong Keys.failedToGenerate
    let some recipient ← shownOf key | return .error 0
    let some agreed ← agreedOf key ephemeral key | return .error 0
    let some secret := dhkemSecret own agreed sender recipient | return .error 0
    return .ok (size, secretSize, some (sender, secret))

/-- `rsasve_recover`, `dhkem_decap`, `ml_kem_decapsulate` -/
def decapsulate (family : Family) (wantsSize : Bool) (room : Option Nat) (ciphertext : ByteArray) : OnEncapsulation Outcome := do
  let key ← keyOf
  match family, key with
  | .rsa _, .rsa own =>
    let (n, size) ← RsaOperations.modulusOf own
    if wantsSize then return .ok (size, none)
    if ciphertext.size ≠ size then return ← refuseWith badLength
    if room.any (· < size) then return ← refuseWith outputLength
    let c := Crypto.toNatBE ciphertext
    if c ≤ 1 || c ≥ n - 1 then
      raise ofRsa (if c ≤ 1 then RsaOperations.tooSmall else RsaOperations.largeForModulus)
      return ← failed
    match ← RsaOperations.privateDecrypt own ciphertext RsaOperations.unpadded with
    | some secret => done secret
    | none => failed
  | .mlKem P, .raw own =>
    let some secret := own.privateKey | refuseWith missingKey
    if wantsSize then return .ok (32, none)
    if room.any (· < 32) then return ← refuseWith smallOutput "shared-secret buffer too small"
    -- Of a ciphertext with another length there is no secret and no error, but random bytes stand there (`ossl_ml_kem_decap`).
    match Crypto.MlKem.decaps P secret ciphertext with
    | some secret => done secret
    | none => return .error { answer := 0, left := ← Modes.randomOf 32 }
  | _, _ =>
    let some own := dhkemOf key | undefined "a curve that DHKEM doesn't have"
    let (size, secretSize) := sizesOf own
    if wantsSize then return .ok (secretSize, none)
    let some room := room | undefined "a secret for which there is no length"
    if room < secretSize then return ← refuseWith badLength "*secretlen too small"
    if ciphertext.size ≠ size then return ← refuseWith invalidKey "Invalid enc public key"
    let peer : KeyData ← match key with
      | .ec own =>
        let some group := own.group | return ← failed
        let some (point, true) ← Curves.pointIn group.domain ciphertext | return ← failed
        pure (.ec { group := some group, publicKey := some point })
      | _ => pure (.raw { publicKey := some ciphertext })
    let some recipient ← shownOf key | failed
    let mine := match key with
      | .ec own => Crypto.ofNatBE 66 (own.privateKey.getD 0)
      | .raw own => own.privateKey.getD .empty
      | _ => .empty
    let some agreed ← agreedOf key mine peer | failed
    let some secret := dhkemSecret own agreed ciphertext recipient | failed
    done secret

end NodeHost.Openssl.Agreeing
