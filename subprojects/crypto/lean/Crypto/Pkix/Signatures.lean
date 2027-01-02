import Crypto.Curve.Ecdsa
import Crypto.Curve.Ed25519
import Crypto.Curve.Ed448
import Crypto.Curve.Encoding
import Crypto.Curve.Nist
import Crypto.Pkix.Keys

/-!
# Signatures on certificates and lists

Which algorithm an AlgorithmIdentifier names (RFC 3279, 2.2; RFC 4055, 3 and 5; RFC 5758, 3; RFC 8410, 6; RFC 9881, 3; RFC 9909, 4), and whether a signature is one of some octets by a public
key. The signature of a certificate is a string of bits, and what stands in it depends on the algorithm: the octets of RSA, of EdDSA, ML-DSA and SLH-DSA as they are, and the two numbers of DSA and
ECDSA in a SEQUENCE.
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber

/-- An algorithm for signatures. -/
inductive SignatureAlgorithm where
  /-- RSASSA-PKCS1-v1_5 with a hash function (RFC 3279, 2.2.1; RFC 4055, 5). -/
  | pkcs1 (digest : Rsa.DigestAlgorithm)
  | pss (parameters : PssParameters)
  | dsa (hash : Hash)
  | ecdsa (hash : Hash)
  | ed25519
  | ed448
  | mlDsa (set : MlDsa.Params)
  | slhDsa (set : SlhDsa.Params)

/-- RSASSA-PKCS1-v1_5 by the hash function in its identifier. MD2's, `{ pkcs-1 2 }`, is not here: "the use of MD2 for new applications is discouraged" (RFC 3279, 2.1.1), and OpenSSL, as Node has it, doesn't know MD2 either. -/
def idMd2WithRsa : List Nat := [1, 2, 840, 113549, 1, 1, 2]
def pkcs1Algorithms : List (List Nat × Rsa.DigestAlgorithm) :=
  let id (n : Nat) : List Nat := [1, 2, 840, 113549, 1, 1, n]
  -- [RFC 3370: 3.2/14, 16; 7/11, 12]
  [(id 4, .md5), (id 5, .sha1), (id 14, .sha224), (id 11, .sha256), (id 12, .sha384), (id 13, .sha512), (id 15, .sha512_224), (id 16, .sha512_256)]

/-- ECDSA (RFC 3279, 2.2.3; RFC 5758, 3.2) and DSA (RFC 3279, 2.2.2; RFC 5758, 3.1): "Conforming client implementations that process ECDSA signatures with any of the SHA2 hash algorithms when processing
certificates and CRLs MUST recognize the corresponding OIDs". -/
def ecdsaAlgorithms : List (List Nat × Hash) :=
  -- [SEC 1: C.5/5]
  [([1, 2, 840, 10045, 4, 1], .sha1), ([1, 2, 840, 10045, 4, 3, 1], .sha224), ([1, 2, 840, 10045, 4, 3, 2], .sha256), ([1, 2, 840, 10045, 4, 3, 3], .sha384), ([1, 2, 840, 10045, 4, 3, 4], .sha512)]
/-- [RFC 3370: 3.1/13; 7/9] -/
def dsaAlgorithms : List (List Nat × Hash) := [([1, 2, 840, 10040, 4, 3], .sha1), ([2, 16, 840, 1, 101, 3, 4, 3, 1], .sha224), ([2, 16, 840, 1, 101, 3, 4, 3, 2], .sha256)]

/-- The algorithm that an AlgorithmIdentifier names: `none` for one that is not here, among them `id-alg-unsigned`: "When verifying X.509 signatures, receivers MUST reject id-alg-unsigned" and are
"RECOMMENDED to satisfy these requirements by […] treating id-alg-unsigned as the same as an unrecognized signature algorithm" (RFC 9925, 4). An error is for parameters that the algorithm's text does
not allow: absent ones, or for RSASSA-PKCS1-v1_5 NULL ones, where "Implementations MUST accept the parameters being absent as well as present" (RFC 4055, 5). [SEC 1: C.5/4] -/
def signatureAlgorithmOf (own : AlgorithmIdentifier) : Option (Result SignatureAlgorithm) :=
  let id := own.algorithm
  -- [RFC 3279: 2/3; 2.2/4]
  if let some digest := pkcs1Algorithms.lookup id then some do
    -- [RFC 3279: 2.2.1/20; RFC 4055: 6/18]
    if own.parameters.any (· != nullParameters) then throw ⟨"RFC 4055, 5", "the parameters have to be NULL"⟩
    return .pkcs1 digest
  else if id = idRsassaPss then some do
    -- "The parameters MUST be present when used in the algorithm identifier associated with a signature value" (RFC 4055, 3.1).
    -- [RFC 4055: 3/7]
    let some parameters := own.parameters | throw ⟨"RFC 4055, 3.1", "the parameters have to be there"⟩
    -- [RFC 4055: 3/7]
    return .pss (← pssParametersOf parameters)
  -- "When the id-dsa-with-sha1 algorithm identifier appears as the algorithm field in an AlgorithmIdentifier, the encoding SHALL omit the parameters field" (RFC 3279, 2.2.2; RFC 5758, 3.1), and so for
  -- ECDSA (RFC 3279, 2.2.3; RFC 5758, 3.2).
  -- [RFC 3370: 3.1/14; RFC 3279: 2/3; 2.2/4; 2.2.2/8]
  else if let some hash := dsaAlgorithms.lookup id then some do noParameters own "RFC 5758, 3.1"; return .dsa hash
  -- [SEC 1: C.5/5, 6; RFC 3279: 2/3; 2.2/4; 2.2.3/9]
  else if let some hash := ecdsaAlgorithms.lookup id then some do noParameters own "RFC 5758, 3.2"; return .ecdsa hash
  -- "The same algorithm identifiers are used for signatures as are used for public keys. When used to identify signature algorithms, the parameters MUST be absent" (RFC 8410, 6).
  else if id = idEd25519 then some do noParameters own "RFC 8410, 6"; return .ed25519
  else if id = idEd448 then some do noParameters own "RFC 8410, 6"; return .ed448
  -- "The parameters of these signature algorithms MUST be absent" (RFC 9881, 3).
  else if let some set := mlDsaSets.lookup id then some do noParameters own "RFC 9881, 3"; return .mlDsa set
  else if let some set := slhDsaSets.lookup id then some do noParameters own "RFC 9909, 3"; return .slhDsa set
  else none

/-- Whether an RSA key may be used for RSASSA-PSS with these parameters, by whoever signs and by whoever verifies. One for RSAES-OAEP never is, and one that has parameters for RSASSA-PSS only with the same: "all parameters in the signature structure algorithm identifier MUST match the parameters in the key structure algorithm identifier except the saltLength field. The saltLength
field in the signature parameters MUST be greater or equal to that in the key parameters field" (RFC 4055, 3.3). -/
def RsaUse.allowsPss (use : RsaUse) (parameters : PssParameters) : Bool := match use with
  -- [RFC 4055: 3.3/3, 4, 6, 7]
  | .any | .pss none => true
  -- [RFC 4055: 3.1/28; 3.3/9]
  | .pss (some of) => of.hash.oid == parameters.hash.oid && of.maskHash.oid == parameters.maskHash.oid && of.saltLength ≤ parameters.saltLength
  | .oaep _ => false

/-- What can be left open about signatures, for the profiles (spec 063 FR16). -/
structure SignatureRule where
  /-- Whether RSASSA-PKCS1-v1_5 also takes a DigestInfo without parameters (`Rsa.pkcs1Verify`): "Implementations MUST accept the parameters being absent as well as present" (RFC 4055, 5) says it of the
  AlgorithmIdentifiers. -/
  takesAbsent : Bool := true
  ed25519 : Ed25519.Rule := .rfc
  ed448IsCofactored : Bool := true

/-- The two numbers of a signature of DSA or ECDSA: "they SHALL be ASN.1 encoded using the following ASN.1 structure: Dss-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }" (RFC 3279, 2.2.2, and 2.2.3
for ECDSA). -/
def pairOf (type : String) (own : ByteArray) : Option (Nat × Nat) := do
  -- [SEC 1: C.5/66; RFC 3370: 3.1/15; RFC 3279: 2.2.3/12]
  let value ← (readIn "PKIX1Algorithms88" type own).toOption
  -- [RFC 3370: 3.1/16; 7/27; RFC 3279: 2.2.2/10; 2.2.3/11]
  return (← ((part value "r") >>= natural).toOption, ← ((part value "s") >>= natural).toOption)

/-- Whether a signature by ECDSA is one of a message, on P-256, P-384 and P-521 (see SP 800-186, 3.2.1) with the arithmetic of `Curve`, which is the one with theorems, and on the others with that of `Ec`. -/
def ecdsaVerify (domain : Ec.Domain) (point : Ec.Point) (hash : Hash) (message : ByteArray) (r s : Nat) : Bool :=
  let same (c : Curve) : Bool := domain.field == .prime c.p && domain.a == c.a && domain.b == c.b && domain.gx == c.gx && domain.gy == c.gy && domain.n == c.n
  match [Curves.P256, Curves.P384, Curves.P521].find? same, point with
  | some c, .affine x y => match (Point.ofCoordinates? x y : Option (Point c)) with
    | some q => Ecdsa.verify c hash q message r s
    | none => false
  | _, _ => Ec.Ecdsa.verify domain hash point message r s

/-- Whether a signature is one of some octets by a key, and that the algorithm may be used with that key.

An RSA key for RSASSA-PSS alone signs with nothing else: "the certificate user MUST only use the certified RSA public key for RSASSA-PSS operations" (RFC 4055, 1.2); and if it has parameters, only with these (`RsaUse.allowsPss`). One for RSAES-OAEP or for the agreement of keys signs nothing.

DSA's key needs its parameters, which can come from the issuer's key (`PublicKey.inherit`). -/
def verifies (rule : SignatureRule) (key : PublicKey) (algorithm : SignatureAlgorithm) (message : ByteArray) (signature : List Bool) : Bool :=
  let own := bytesOfBits signature
  signature.length % 8 = 0 && match algorithm, key with
  | .pkcs1 digest, .rsa .any key => Rsa.pkcs1Verify key digest message own rule.takesAbsent
  | .pss parameters, .rsa use key => use.allowsPss parameters && Rsa.pssVerify key parameters.hash.hash (.mgf1 parameters.maskHash.hash) message own parameters.saltLength
  -- [RFC 3279: 2.2.2/9]
  | .dsa hash, .dsa (some domain) y => (pairOf "Dss-Sig-Value" own).any (Dsa.verify domain hash y message)
  | .ecdsa hash, .ec .any _ _ => match key.point?, pairOf "ECDSA-Sig-Value" own with
    -- [RFC 3279: 2.2.3/10]
    | some (domain, point), some (r, s) => ecdsaVerify domain point hash message r s
    | _, _ => false
  | .ed25519, .ed25519 key => Ed25519.verify rule.ed25519 key message own
  | .ed448, .ed448 key => Ed448.verify key message own (isCofactored := rule.ed448IsCofactored)
  -- "The optional context string (ctx) parameter […] is left to its default value: the empty string" (RFC 9881, 3).
  | .mlDsa set, .mlDsa of key => set.k == of.k && MlDsa.verify set key message .empty own
  | .slhDsa set, .slhDsa of key => set == of && SlhDsa.verify set key message .empty own
  | _, _ => false

/-- Whether a certificate is signed with its own key: "The signature on a self-signed certificate is generated with the private key associated with the certificate's subject public key" (RFC 5280, 4.2.1.1). The names of its
issuer and its subject say less, for a CA that changes its key issues certificates to itself as well (RFC 5280, 6.1). -/
def Certificate.isSelfSigned (own : Certificate) (rule : SignatureRule := {}) : Bool :=
  match publicKeyOf own.key, signatureAlgorithmOf own.outerAlgorithm with
  | some (.ok key), some (.ok algorithm) => own.issuer == own.subject && verifies rule key algorithm own.signed own.signature
  | _, _ => false

end Crypto.Pkix
