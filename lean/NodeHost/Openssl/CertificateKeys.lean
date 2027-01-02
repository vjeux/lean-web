import Crypto.Pkix.WriteKeys
import NodeHost.Openssl.Certificates
import NodeHost.Openssl.KeyItems
import NodeHost.Openssl.KeySettings
import NodeHost.Openssl.MessageSignatures

/-!
# The key of a certificate, and the signature on it

Which information is a key, and how a key is written, is by RFC 3279, 2.3, RFC 4055, RFC 5480, RFC 8410, RFC 9881, RFC 9909 and RFC 9935 (`Crypto.Pkix.publicKeyOf` and `PublicKey.info`). What a caller sees is by X509_get_pubkey(3),
X509_PUBKEY_new(3), X509_check_private_key(3) and X509_verify(3), and the errors by [`crypto/x509/x_pubkey.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x509/x_pubkey.c),
[`crypto/asn1/a_verify.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_verify.c), [`crypto/x509/x_all.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/x509/x_all.c)
and [`providers/implementations/encode_decode/encode_key2any.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/providers/implementations/encode_decode/encode_key2any.c).
-/

namespace NodeHost.Openssl.CertificateKeys

open Node.Cpp (M Ptr alloc load store undefined toInt)
open Crypto.Pkix (PublicKey SubjectPublicKeyInfo PssParameters EcParameters RsaUse)

/-- `ERR_LIB_X509` -/
def ofCertificates : Nat := 11
def asn1Lib : Nat := common 13

/-! ## From the texts' keys to the library's, and back -/

def kindNamed? (name : String) : Option Nat := Keys.provided.findIdx? fun (own, _) => own.names.head? == some name
def newKey (name : String) (data : KeyData) : M (Option Ptr) := do match kindNamed? name with
  | some kind => return some (← newItem (.key (← KeyItems.assigned kind data)))
  | none => undefined s!"a kind of key {name}"

/-- The place of a digest of the provider by its identifier. -/
def digestPlace? (own : Crypto.Rsa.DigestAlgorithm) : Option Nat := do
  let nid ← Objects.numberOfOctets? (Objects.octetsOf own.oid).toList
  (List.range Digests.provided.size).find? fun i => (Digests.saidAt i).nid == nid

/-- The curve of a key and a point on it. One that says its numbers is the curve with a name that has the same ones, when there is one. -/
def curveKey (curve : EcParameters) (point : ByteArray) : Option EcKey := do
  let domain ← curve.domain?
  let own ← domain.decode point
  let form : UInt32 := if (point[0]?).getD 4 = 4 then 4 else 2
  let group ← match curve with
    | .named id => (Objects.numberOfOctets? (Objects.octetsOf id).toList).bind Groups.placeOf |>.bind Groups.byPlace
    | _ => some (Groups.ofNumbers domain)
  return { group := some { group with form }, publicKey := some own, form }

/-- The library's key for a key of the texts; nothing for a kind that it doesn't have, or when it can't be used. -/
def fromPublic (own : PublicKey) : M (Option Ptr) := do match own with
  | .rsa use key =>
    let data : RsaKey := { n := some key.n, e := some key.e }
    match use with
    | .any => newKey "RSA" (.rsa data)
    | .pss none => newKey "RSA-PSS" (.rsa { data with isPss := true })
    | .pss (some limits) => match digestPlace? limits.hash, digestPlace? limits.maskHash with
      | some digest, some maskDigest => newKey "RSA-PSS" (.rsa { data with isPss := true, limits := some { digest, maskDigest, saltLength := limits.saltLength } })
      | _, _ => return none
    | .oaep _ => return none
  | .dsa (some domain) y => newKey "DSA" (.ffc { domain := { p := some domain.p, q := some domain.q, g := some domain.g }, publicKey := some y })
  | .dsa none _ => return none
  | .dh own y => newKey "DHX" (.ffc { domain := Keys.withGroup { p := some own.p, q := some own.q, g := some own.g, j := own.j }, publicKey := some y })
  | .dhKeyAgreement own y => newKey "DH" (.ffc { domain := Keys.withGroup { p := some own.p, g := some own.g }, publicKey := some y, length := own.l.getD 0 })
  | .ec .any curve point => match curveKey curve point with
    | some own => newKey (if (own.group.map Groups.number) == some Groups.sm2 then "SM2" else "EC") (.ec own)
    | none => return none
  | .ec .. => return none
  | .x25519 own => newKey "X25519" (.raw { publicKey := some own })
  | .x448 own => newKey "X448" (.raw { publicKey := some own })
  | .ed25519 own => newKey "ED25519" (.raw { publicKey := some own })
  | .ed448 own => newKey "ED448" (.raw { publicKey := some own })
  | .mlDsa set own => newKey (if set.k = 4 then "ML-DSA-44" else if set.k = 6 then "ML-DSA-65" else "ML-DSA-87") (.raw { publicKey := some own })
  | .mlKem set own => newKey (if set.k = 2 then "ML-KEM-512" else if set.k = 3 then "ML-KEM-768" else "ML-KEM-1024") (.raw { publicKey := some own })
  | .slhDsa set own => match Crypto.SlhDsa.sets.find? fun (_, one, _) => one == set with
    | some (name, _) => newKey name (.raw { publicKey := some own })
    | none => return none
  | .hybridKem .. => return none

/-- `PROV_R_NOT_A_PUBLIC_KEY` and `PROV_R_MISSING_OID` -/
def noPublicHalf : Nat := 220
def noIdentifier : Nat := 209

def refuse {α : Type} (reason : Nat) : M (Option α) := do
  raise ofProvider reason
  -- A key without octets for its public half makes one error more, of who puts the information together (`key_to_pubkey`).
  if reason = noPublicHalf then raise ofProvider (common 11)  -- `ERR_R_X509_LIB`
  return none

/-- The texts' key for the library's public half, or nothing with an error. -/
def toPublic (own : Key) : M (Option PublicKey) := do
  let some kind := own.kind | return none
  let family ← Keys.familyAt kind
  match family, own.data with
  | .rsa isPss, .rsa key =>
    let (some n, some e) := (key.n, key.e) | return ← refuse noPublicHalf
    let digest (place : Nat) : Option Crypto.Rsa.DigestAlgorithm :=
      let id := (objectsByNumber[(Digests.saidAt place).nid]?).map (·.arcs)
      Crypto.Pkix.digests.find? fun one => some one.oid == id
    let use : RsaUse := if !isPss then .any else .pss (key.limits.bind fun limits => do
      return { hash := ← digest limits.digest, maskHash := ← digest limits.maskDigest, saltLength := limits.saltLength.toNat })
    return some (.rsa use ⟨n, e⟩)
  | .dsa, .ffc key =>
    let some y := key.publicKey | return ← refuse noPublicHalf
    let domain : Option Crypto.Dsa.Domain := do return ⟨← key.domain.p, ← key.domain.q, ← key.domain.g⟩
    return some (.dsa domain y)
  | .dh isX942, .ffc key =>
    let some y := key.publicKey | return ← refuse noPublicHalf
    let (some p, some g) := (key.domain.p, key.domain.g) | return ← refuse noPublicHalf
    if isX942 then match key.domain.q with
      | some q => return some (.dh { p, g, q, j := key.domain.j } y)
      | none => return ← refuse noPublicHalf
    return some (.dhKeyAgreement { p, g, l := if 0 < key.length then some key.length.toNat else none } y)
  | .ec, .ec key | .sm2, .ec key =>
    let (some group, some point) := (key.group, key.publicKey) | return ← refuse noPublicHalf
    let curve ← if !group.isNamed then pure (EcParameters.written group.domain) else do
      let arcs := ((objectsByNumber[Groups.number group]?).map (·.arcs)).getD []
      if arcs.isEmpty then return ← refuse noIdentifier
      pure (.named arcs)
    return some (.ec .any curve (Keys.encoded group.domain key.form point))
  | _, .raw key =>
    let some bytes := key.publicKey | return ← refuse noPublicHalf
    match family with
    | .montgomery is448 => return some (if is448 then .x448 bytes else .x25519 bytes)
    | .edwards is448 => return some (if is448 then .ed448 bytes else .ed25519 bytes)
    | .mlDsa set => return some (.mlDsa set bytes)
    | .mlKem set => return some (.mlKem set bytes)
    | .slhDsa set _ => return some (.slhDsa set bytes)
    | _ => undefined "octets for a key that is none"
  | _, _ => undefined "a key of two kinds"

/-- The octets of a key's information (RFC 5280, 4.1.2.7), as `i2d_PUBKEY` of X509_PUBKEY_new(3) writes them. -/
def infoOctets (key : Ptr) : M (Option ByteArray) := do
  let some own ← toPublic (← KeyItems.keyAt key) | return none
  match own.info >>= (·.write) with
  | .ok bytes => return some bytes
  | .error _ => undefined "a key that has no information"

/-! ## The information on a key: `X509_PUBKEY` -/

/-- The text that says why a key can't be read stays between the marks of who tries (`x509_pubkey_ex_d2i_ex`), so nothing is left of it but one error for each question. -/
def noKey : M Ptr := do
  raise ofDigests 114  -- `EVP_R_DECODE_ERROR`
  return .null

/-- The key of an information, which is read once. -/
def keyOfInfo (p : Ptr) : M Ptr := do
  let .keyInfo encoded algorithm bits known ← itemAt p | undefined "an information on a key that is none"
  let key ← match known with
    | some key => pure key
    | none => do
      let key ← match Crypto.Pkix.publicKeyOfInfo encoded .basic with
        | .ok own => pure ((← fromPublic own).getD .null)
        | .error _ => pure .null
      setItem p (.keyInfo encoded algorithm bits (some key))
      pure key
  if key == .null then noKey else return key
/-- `X509_PUBKEY_get0(3)` and `X509_PUBKEY_get(3)` -/
def given (p : Ptr) : M Ptr := do
  if p == .null then
    raise ofCertificates (fatal 258)
    return .null
  keyOfInfo p
def shared (p : Ptr) : M Ptr := do
  let key ← given p
  if key != .null then let _ ← shareItem key
  return key
/-- `X509_get0_pubkey(3)` and `X509_get_pubkey(3)` -/
def ofCertificate (p : Ptr) : M Ptr := do if p == .null then return .null else given (← Certificates.at_ p).key
def sharedOfCertificate (p : Ptr) : M Ptr := do if p == .null then return .null else shared (← Certificates.at_ p).key

/-- An information from its octets, and how many it has. -/
def readInfo (own : ByteArray) : M (Option (Ptr × Nat)) := do
  let some (tree, n) ← Certificates.readAs "SubjectPublicKeyInfo" Certificates.keyInfoType "X509_PUBKEY" own | return none
  return some (← Certificates.newKeyInfo tree, n)
/-- `i2d_X509_PUBKEY(3)` -/
def infoToOctets (p to_ : Ptr) : M Int32 := do if p == .null then return 0 else Asn1.handOut (← Certificates.keyInfoOctets p) to_
/-- `d2i_PUBKEY(3)` -/
def ofInfoOctets (to_ from_ : Ptr) (n : Int64) : M Ptr := do
  let place ← load Ptr from_
  let some (info, size) ← readInfo (← readBytes place n.toNatClampNeg) | return .null
  let key ← shared info
  Certificates.freeKeyInfo info
  if key == .null then return .null
  store from_ (place +ₚ size)
  if to_ != .null then
    freeItem (← load Ptr to_)
    store to_ key
  return key

/-- `X509_PUBKEY_set(3)` -/
def setInfo (to_ key : Ptr) : M Int32 := do
  if to_ == .null || key == .null then
    raise ofCertificates (fatal 258)
    return 0
  let read ← match ← infoOctets key with
    | some bytes => readInfo bytes
    | none => pure none
  let some (info, _) := read | do
    raise ofCertificates 111  -- `X509_R_UNSUPPORTED_ALGORITHM`
    return 0
  Certificates.freeKeyInfo (← load Ptr to_)
  if let .keyInfo encoded algorithm bits _ ← itemAt info then setItem info (.keyInfo encoded algorithm bits (some key))
  let _ ← shareItem key
  store to_ info
  return 1

/-- `X509_PUBKEY_set0_param(3)`: a new algorithm, and a new key where there are octets for one. Both belong to the information from here on. -/
def setInfoParts (p object : Ptr) (kind : Int32) (value octets : Ptr) (n : Int32) : M Int32 := do
  let .keyInfo _ algorithm bits key ← itemAt p | undefined "an information on a key that is none"
  let _ ← Certificates.setAlgorithm algorithm object kind value
  let bits ← if octets == .null then pure bits else do
    let own ← readBytes octets n.toNatClampNeg
    Node.Cpp.free octets
    Asn1.freeString bits
    Asn1.newBits (Crypto.Pkix.bitsOfOctets own)
  let encoded := Crypto.Der.sequence [← Certificates.algorithmOctets algorithm, ← Asn1.bitOctets bits]
  setItem p (.keyInfo encoded algorithm bits key)
  return 1

/-- Octets for a BIO (`ASN1_item_i2d_bio`). -/
def toBio (asked : Asked) (bio : Ptr) (own : ByteArray) : M Int32 := do
  let from_ ← Node.Cpp.allocWith (own.data.map .number)
  let n ← Bio.write asked bio from_ (Int32.ofNat own.size)
  Node.Cpp.free from_
  return if n == Int32.ofNat own.size then 1 else 0
/-- `i2d_PUBKEY_bio(3)` and `i2d_X509_PUBKEY_bio(3)` -/
def keyToBio (asked : Asked) (bio key : Ptr) : M Int32 := do match ← (if key == .null then pure none else infoOctets key) with
  | some bytes => toBio asked bio bytes
  | none =>
    raise Asn1.ofAsn1 asn1Lib
    return 0
def infoToBio (asked : Asked) (bio p : Ptr) : M Int32 := do toBio asked bio (← Certificates.keyInfoOctets p)

/-! ## Who has signed -/

/-- `X509_check_private_key(3)`: "They merely compare the public materials". -/
def check (p key : Ptr) : M Int32 := do
  let own ← ofCertificate p
  let refuse (reason : Nat) : M Int32 := do
    raise ofCertificates reason
    return 0
  if own == .null then return ← refuse 108  -- `X509_R_UNABLE_TO_GET_CERTS_PUBLIC_KEY`
  let same ← KeyItems.areSame own key
  if same == 1 then return 1
  if same == 0 then return ← refuse 116  -- `X509_R_KEY_VALUES_MISMATCH`
  if same == -1 then return ← refuse 115  -- `X509_R_KEY_TYPE_MISMATCH`
  refuse 117  -- `X509_R_UNKNOWN_KEY_TYPE`

/-- The digest and the kind of key of an algorithm for signatures, by their numbers; the digest is 0 where the algorithm says it otherwise. -/
def signatureParts? (number : Nat) : Option (Nat × Nat) := Gen.signatureParts.lookup number

def refuseSignature (reason : Nat) (answer : Int32 := -1) : M Int32 := do
  raise Asn1.ofAsn1 reason
  return answer

/-- Begin a verification by the parameters of RSASSA-PSS (RFC 4055, 3.1). "The parameters MUST be present when used in the algorithm identifier associated with a signature value." -/
def beginPss (context algorithm key : Ptr) : M Bool := do
  let (_, kind, value) ← Certificates.algorithmAt algorithm
  let wrong : M Bool := do
    raise Keys.ofRsa 149  -- `RSA_R_INVALID_PSS_PARAMETERS`
    return false
  if kind != 16 then return ← wrong
  let .ok own := Crypto.Pkix.pssParametersOf (← Asn1.octets value) | wrong
  let digest (one : Crypto.Rsa.DigestAlgorithm) : M (Option Ptr) := do
    let some nid := Objects.numberOfOctets? (Objects.octetsOf one.oid).toList | return none
    return some (Digests.named (shortName nid))
  let (some hash, some mask) := (← digest own.hash, ← digest own.maskHash) | wrong
  let place ← alloc 8
  store place Ptr.null
  let begun ← MessageSignatures.beginWith true context place hash .null key
  let settings ← load Ptr place
  Node.Cpp.free place
  if begun == 0 then return false
  for set in [KeySettings.setPadding settings 6, KeySettings.setSaltLength settings (Int32.ofNat own.saltLength), KeySettings.setMask settings mask] do
    if (← set) ≤ 0 then return false
  return true

/-- The verification of some octets by an algorithm, a signature and a key (`ASN1_item_verify_ctx`). -/
def verifyOctets (algorithm signature key : Ptr) (own : ByteArray) : M Int32 := do
  if key == .null then return ← refuseSignature (fatal 258)
  if (← load Int64 (signature +ₚ 16)) &&& 7 != 0 then return ← refuseSignature 220  -- `ASN1_R_INVALID_BIT_STRING_BITS_LEFT`
  let number := (← Objects.number (← Certificates.algorithmAt algorithm).1).toNatClampNeg
  let some (digest, kind) := signatureParts? number | refuseSignature 199  -- `ASN1_R_UNKNOWN_SIGNATURE_ALGORITHM`
  let isPss := digest = 0 && kind = 912  -- `EVP_PKEY_RSA_PSS`
  let is (name : String) : M Bool := do return (← KeyItems.isA key (← textOf name)) == 1
  let isRight ← if isPss then do pure ((← is "RSA") || (← is "RSA-PSS")) else is (shortName kind)
  if !isRight then return ← refuseSignature 200  -- `ASN1_R_WRONG_PUBLIC_KEY_TYPE`
  let context ← Digests.newContext
  let answer ← if isPss then do
      if ← beginPss context algorithm key then pure 1 else refuseSignature (fatal 259)  -- `ERR_R_INTERNAL_ERROR`
    else do
      let begun ← MessageSignatures.beginWith true context .null (if digest = 0 then .null else Digests.named (shortName digest)) .null key
      if begun == 0 then let _ ← refuseSignature (common 6)  -- `ERR_R_EVP_LIB`
      pure begun
  let answer ← if answer ≤ 0 then pure answer else do
    let from_ ← Node.Cpp.allocWith (own.data.map .number)
    let found ← MessageSignatures.verify context (← Asn1.data signature) (UInt64.ofInt (toInt (← Asn1.length signature))) from_ (UInt64.ofNat own.size)
    Node.Cpp.free from_
    if found ≤ 0 then refuseSignature (common 6) found else pure 1
  MessageSignatures.free context
  return answer

/-- `X509_verify(3)`: "This field MUST contain the same algorithm identifier as the signature field in the sequence tbsCertificate" (RFC 5280, 4.1.1.2), or else there is no signature to look at. -/
def verify (p key : Ptr) : M Int32 := do
  let own ← Certificates.at_ p
  if (← Certificates.algorithmOctets own.outerAlgorithm) != (← Certificates.algorithmOctets own.innerAlgorithm) then return 0
  verifyOctets own.outerAlgorithm own.signature key own.signed

end NodeHost.Openssl.CertificateKeys
