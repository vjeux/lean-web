import Crypto.Curve.Ecdsa
import Crypto.Curve.Ed25519
import Crypto.Curve.Encoding
import Crypto.Curve.Nist
import Crypto.Der.Write
import Crypto.Lattice.MlDsa
import Crypto.Rsa.Schemes
import Net.Gen.Tls.Tls13

/-!
# Signatures in a handshake

The signature schemes of RFC 9846, 4.3.3, with the keys that each takes, and what `CertificateVerify` signs (4.5.2). The keys
come out of certificates; who reads these gives them here.
-/

namespace Net.Tls

open Crypto

/-- The public key of a certificate, as its algorithm says what it is for. -/
inductive PeerKey where
  /-- One whose algorithm is `rsaEncryption`. -/
  | rsa (key : Rsa.PublicKey)
  /-- One whose algorithm is `id-RSASSA-PSS`, with the hash and the length of a salt if its parameters say them. -/
  | rsaPss (key : Rsa.PublicKey) (parameters : Option (Tls.SignatureScheme × Nat))
  | ecdsa (curve : Tls.NamedGroup) (point : Bytes)
  | ed25519 (key : Bytes)
  | mlDsa (scheme : Tls.SignatureScheme) (key : Bytes)
deriving DecidableEq

/-- The curve of a key for ECDSA. -/
def signingCurve? : Tls.NamedGroup → Option Curve
  | .secp256r1 => some Curves.P256
  | .secp384r1 => some Curves.P384
  | .secp521r1 => some Curves.P521
  | _ => none

/-- The number of a string of DER that is an INTEGER without a sign, and what stands behind it. No byte 0 stands in front that
is not needed, and no number is negative (X.690, 8.3). -/
def derInteger? (own : List UInt8) : Option (Nat × List UInt8) :=
  match own with
  | 0x02 :: length :: rest =>
    let n := length.toNat
    let bytes := rest.take n
    let isShort := match bytes with
      | 0 :: next :: _ => next ≥ 0x80
      | first :: _ => first < 0x80
      | [] => false
    if n < 0x80 && bytes.length = n && isShort then some (bytes.foldl (fun all b => 256 * all + b.toNat) 0, rest.drop n)
      else none
  | _ => none

/-- The two numbers of a signature of ECDSA: "a DER-encoded [X690] ECDSA-Sig-Value structure" (RFC 9846, 4.3.3), which is a
SEQUENCE of two INTEGERs. [RFC 5246: 4.7/17] -/
def ecdsaSignature? (own : Bytes) : Option (Nat × Nat) := do
  let inside ← match own.toList with
    | 0x30 :: length :: rest =>
      if length < 0x80 && rest.length = length.toNat then some rest
      else match length, rest with
        | 0x81, size :: rest => if size ≥ 0x80 && rest.length = size.toNat then some rest else none
        | _, _ => none
    | _ => none
  let (r, rest) ← derInteger? inside
  let (s, rest) ← derInteger? rest
  guard rest.isEmpty
  return (r, s)

/-- An INTEGER of DER that is not negative (X.690, 8.3). -/
def derInteger (n : Nat) : Bytes :=
  let own := Der.bytesOf n
  let own := if own.size = 0 then ⟨#[0]⟩ else if own[0]?.any (· ≥ 0x80) then ⟨#[0]⟩ ++ own else own
  Der.tlv 0x02 own

/-- How they are written. [RFC 5246: 4.7/17] -/
def writeEcdsa (own : Nat × Nat) : Bytes :=
  Der.sequence [derInteger own.1, derInteger own.2]

/-- What a scheme is made of (RFC 9846, 4.3.3). -/
inductive Algorithm where
  /-- "RSASSA-PKCS1-v1_5 [RFC8017] with the corresponding hash algorithm". -/
  | pkcs1 (digest : Rsa.DigestAlgorithm)
  /-- "RSASSA-PSS with a mask generation function of MGF1 […]. The digest used in MGF1 and the digest being signed are both the
  corresponding hash algorithm as defined in [SHS]. The length of the Salt MUST be equal to the length of the output of the
  digest algorithm." -/
  | pss (hash : Hash)
  | ecdsa (hash : Hash)
  /-- "the "PureEdDSA" algorithms and not the "prehash" variants". -/
  | ed25519
  | mlDsa (parameters : MlDsa.Params)

/-- The algorithm of a scheme that is here; `ed448`, and those of other countries, are not. [draft-ietf-tls-mldsa: 3.1/1] -/
def algorithm? : Tls.SignatureScheme → Option Algorithm
  | .rsa_pkcs1_sha256 => some (.pkcs1 .sha256)
  | .rsa_pkcs1_sha384 => some (.pkcs1 .sha384)
  | .rsa_pkcs1_sha512 => some (.pkcs1 .sha512)
  | .rsa_pkcs1_sha1 => some (.pkcs1 .sha1)
  | .ecdsa_secp256r1_sha256 => some (.ecdsa .sha256)
  | .ecdsa_secp384r1_sha384 => some (.ecdsa .sha384)
  | .ecdsa_secp521r1_sha512 => some (.ecdsa .sha512)
  | .ecdsa_sha1 => some (.ecdsa .sha1)
  | .rsa_pss_rsae_sha256 | .rsa_pss_pss_sha256 => some (.pss .sha256)
  | .rsa_pss_rsae_sha384 | .rsa_pss_pss_sha384 => some (.pss .sha384)
  | .rsa_pss_rsae_sha512 | .rsa_pss_pss_sha512 => some (.pss .sha512)
  | .ed25519 => some .ed25519
  | .mldsa44 => some (.mlDsa MlDsa.mlDsa44)
  | .mldsa65 => some (.mlDsa MlDsa.mlDsa65)
  | .mldsa87 => some (.mlDsa MlDsa.mlDsa87)
  | _ => none

/-- Whether a key can be used with a scheme: "the signature algorithm MUST be compatible with the key in the sender's end-entity
certificate" (RFC 9846, 4.5.2). In TLS 1.3 a scheme of ECDSA has its curve, `hasCurves`; in TLS 1.2 it says only the hash. An
RSA key whose algorithm is `rsaEncryption` takes the schemes with `rsae`: "If the public key is carried in an X.509 certificate,
it MUST use the rsaEncryption OID", and one with `id-RSASSA-PSS` those with `pss`; if that one has parameters, "the parameters
in the signature MUST be identical to those in the public key" (RFC 9846, 4.3.3). [draft-ietf-tls-mldsa: 3.2/4] -/
def isCompatible (hasCurves : Bool) (scheme : Tls.SignatureScheme) : PeerKey → Bool
  | .rsa _ => [.rsa_pkcs1_sha1, .rsa_pkcs1_sha256, .rsa_pkcs1_sha384, .rsa_pkcs1_sha512, .rsa_pss_rsae_sha256,
      .rsa_pss_rsae_sha384,
      .rsa_pss_rsae_sha512].contains scheme
  | .rsaPss _ parameters =>
    [(.rsa_pss_pss_sha256, 32), (.rsa_pss_pss_sha384, 48), (.rsa_pss_pss_sha512, 64)].any fun own => own.1 == scheme &&
      parameters.all (· == own)
  | .ecdsa curve _ =>
    if hasCurves then [(.secp256r1, .ecdsa_secp256r1_sha256), (.secp384r1, .ecdsa_secp384r1_sha384),
      (.secp521r1, .ecdsa_secp521r1_sha512)].contains (curve, scheme)
    else [.ecdsa_sha1, .ecdsa_secp256r1_sha256, .ecdsa_secp384r1_sha384, .ecdsa_secp521r1_sha512].contains scheme
  | .ed25519 _ => scheme == .ed25519
  | .mlDsa own _ => scheme == own

/-- Whether a signature under a scheme is right. `rule` is how a stack verifies Ed25519, and `takesAbsent` says that a
DigestInfo of RSASSA-PKCS1-v1_5 without parameters is as good as one with NULL, which only TLS 1.2 asks for (RFC 5246, 4.7). [draft-ietf-tls-mldsa: 3.2/1] -/
def verify (scheme : Tls.SignatureScheme) (key : PeerKey) (message signature : Bytes) (rule : Ed25519.Rule := .rfc)
    (takesAbsent : Bool := false) : Bool :=
  match algorithm? scheme, key with
  | some (.pkcs1 digest), .rsa key => Rsa.pkcs1Verify key digest message signature takesAbsent
  | some (.pss hash), .rsa key | some (.pss hash), .rsaPss key _ =>
      Rsa.pssVerify key hash (.mgf1 hash) message signature hash.outputSize
  | some (.ecdsa hash), .ecdsa curve point => (do
      let curve ← signingCurve? curve
      let key ← Point.decode (c := curve) point
      let (r, s) ← ecdsaSignature? signature
      return Ecdsa.verify curve hash key message r s).getD false
  | some .ed25519, .ed25519 key => Ed25519.verify rule key message signature
  | some (.mlDsa parameters), .mlDsa own key => own == scheme && MlDsa.verify parameters key message .empty signature
  | _, _ => false

/-- A private key, for whoever has a certificate. That of ML-DSA is as its key generation gives it. -/
inductive OwnKey where
  | rsa (own : Rsa.PrivateKey)
  | ecdsa (curve : Tls.NamedGroup) (d : Nat)
  | ed25519 (seed : Bytes)
  | mlDsa (scheme : Tls.SignatureScheme) (key : Bytes)

/-- A signature under a scheme with `random` bytes: the salt of RSASSA-PSS, the number k of ECDSA, or the 32 bytes of ML-DSA, whose
context "MUST be the empty string" (draft-ietf-tls-mldsa, 3.2), and which signs without any too. Without any the number of ECDSA
comes from the key and the message: "to avoid predictable or repeated nonces (which could reveal the long-term signing key), it
is RECOMMENDED that implementations implement "deterministic ECDSA" as specified in [RFC6979]" (RFC 9325, 4.2). [draft-ietf-tls-mldsa: 3.2/1] -/
def sign (scheme : Tls.SignatureScheme) (key : OwnKey) (message random : Bytes) : Option Bytes :=
  match algorithm? scheme, key with
  | some (.pkcs1 digest), .rsa own => Rsa.pkcs1Sign own digest message
  | some (.pss hash), .rsa own => if random.size = hash.outputSize then Rsa.pssSign own hash (.mgf1 hash) message random
      else none
  | some (.ecdsa hash), .ecdsa curve d =>
      do
        let curve ← signingCurve? curve
        return writeEcdsa (← if random.isEmpty then Ecdsa.signDeterministic curve hash d message
          else Ecdsa.sign curve hash d (toNatBE random) message)
  | some .ed25519, .ed25519 seed => Ed25519.sign seed message
  | some (.mlDsa parameters), .mlDsa own key =>
      if own == scheme then MlDsa.sign parameters key message .empty (if random.isEmpty then ⟨Array.replicate 32 0⟩ else random) else none
  | _, _ => none

end Net.Tls

namespace Net.Tls13

open Crypto

/-- The schemes that a `CertificateVerify` of TLS 1.3 can have: those of RSASSA-PKCS1-v1_5 "refer solely to signatures which
appear in certificates […] and are not defined for use in signed TLS handshake messages", and so do the legacy ones (RFC 9846,
4.3.3): "The SHA-1 algorithm MUST NOT be used in any signatures of CertificateVerify messages" (RFC 9846, 4.5.2). -/
def isForHandshake (scheme : Tls.SignatureScheme) : Bool :=
  (Tls.algorithm? scheme).isSome &&
    ![.rsa_pkcs1_sha1, .rsa_pkcs1_sha256, .rsa_pkcs1_sha384, .rsa_pkcs1_sha512, .ecdsa_sha1].contains scheme

/-- What `CertificateVerify` signs (RFC 9846, 4.5.2): "A string that consists of octet 32 (0x20) repeated 64 times", "[t]he
context string", "[a] single 0 byte which serves as the separator", and "[t]he content to be signed", which is
`Transcript-Hash(Handshake Context, Certificate)`. "The context string for a server signature is "TLS 1.3, server
CertificateVerify". The context string for a client signature is "TLS 1.3, client CertificateVerify"." -/
def signedContent (isServer : Bool) (transcript : Bytes) : Bytes :=
  ⟨Array.replicate 64 0x20⟩ ++ (if isServer then "TLS 1.3, server CertificateVerify"
    else "TLS 1.3, client CertificateVerify").toUTF8 ++
    ⟨#[0]⟩ ++ transcript

end Net.Tls13
