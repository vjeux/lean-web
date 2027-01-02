import Crypto.Kem.Concrete
import Crypto.Curve.X25519
import Crypto.Curve.X448
import Crypto.Number.Groups
import Crypto.Pkix.Signatures

/-!
# Private keys, and how keys are written

PKCS #8's PrivateKeyInfo (RFC 5208, 5) and its second version, OneAsymmetricKey (RFC 5958, 2), with what the text of each algorithm puts into it: RSAPrivateKey (RFC 8017, A.1.2), ECPrivateKey (RFC 5915, 3; SEC 1, C.4),
an INTEGER for DSA and Diffie-Hellman, CurvePrivateKey (RFC 8410, 7), and for ML-DSA and ML-KEM the seed, the expanded key or both (RFC 9881, 6; RFC 9935, 6). Then the way back: keys as values of ASN.1, written
by DER.
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber

/-- The modules that have the formats of private keys. -/
def keyModules : Thunk Spec := .mk fun _ => specOf ["AsymmetricKeyPackageModuleV1", "PKIX-CommonTypes-2009", "AlgorithmInformation-2009", "PKIX1Explicit-2009", "PKIX1-PSS-OAEP-Algorithms-2009", "CryptographicMessageSyntax-2009",
  "CMSAesRsaesOaep-2009", "PKCS-1", "ECPrivateKey", "PKIXAlgs-2009", "Safecurves-pkix-18", "X509-ML-DSA-2025", "X509-ML-KEM-2025", "SLH-DSA-Module-2024"]

def readKey (module type : String) (own : ByteArray) (rules : Rules := .distinguished) : Result Val := do read? keyModules.get rules (← keyModules.get.type? module type) own

/-- A private key for a curve (RFC 5915, 3): "privateKey is the private key. It is an octet string of length ceiling (log2(n)/8) (where n is the order of the curve) obtained from the unsigned integer via the
Integer-to-Octet-String-Primitive (I2OSP)", with parameters and the public key, both of which the type can be without. -/
structure EcPrivateKey where
  octets : ByteArray
  parameters : Option EcParameters := none
  /-- "The format of the public key is specified in Section 2.2 of [RFC5480]." -/
  publicKey : Option ByteArray := none

/-- A private key that comes from a seed: "the privateKey field in OneAsymmetricKey contains one of the following DER-encoded CHOICE structures" (RFC 9881, 6; RFC 9935, 6): "The seed format (tag [0]) contains just the
[…] seed value from which both the expanded private key and public key can be derived", "the expanded private key", or both. -/
structure SeededKey where
  seed : Option ByteArray := none
  expanded : Option ByteArray := none

/-- What a PrivateKeyInfo says. -/
inductive PrivateKey where
  /-- With the public exponent, and the numbers in both forms of a private key (RFC 8017, 3.2). -/
  | rsa (use : RsaUse) (e d : Nat) (key : Rsa.PrivateKey)
  | dsa (domain : Option Dsa.Domain) (x : Nat)
  | dh (own : DhParameters) (x : Nat)
  | dhKeyAgreement (own : Group.Pkcs3) (x : Nat)
  | ec (use : EcUse) (curve : EcParameters) (key : EcPrivateKey)
  | x25519 (own : ByteArray)
  | x448 (own : ByteArray)
  | ed25519 (own : ByteArray)
  | ed448 (own : ByteArray)
  | mlDsa (set : MlDsa.Params) (own : SeededKey)
  | slhDsa (set : SlhDsa.Params) (own : ByteArray)
  | mlKem (set : MlKem.Params) (own : SeededKey)
  /-- For a hybrid mechanism by its label: the seed of 32 octets (draft-irtf-cfrg-hybrid-kems, 5.2). -/
  | hybridKem (label : String) (own : ByteArray)

/-- A key with the version, the attributes, and the public key beside it. "version identifies the version of OneAsymmetricKey. If publicKey is present, then version is set to v2 else version is set to v1"
(RFC 5958, 2). -/
structure PrivateKeyInfo where
  isSecondVersion : Bool := false
  algorithm : AlgorithmIdentifier
  key : ByteArray
  /-- "It contains information corresponding to the public key (e.g., certificates)" (RFC 5958, 2): each with its values as octets. -/
  attributes : List (List Nat × List ByteArray) := []
  publicKey : Option (List Bool) := none

/-- RSAPrivateKey (RFC 8017, A.1.2): "o version […] SHALL be 0 for this version of the document, unless multi-prime is used; in which case, it SHALL be 1", and `otherPrimeInfos` "SHALL be omitted if version is 0 and SHALL
contain at least one instance of OtherPrimeInfo if version is 1", each with "a prime factor r_i of n, where i >= 3", d_i and the coefficient t_i. The modulus has to be the product of the primes. -/
def rsaPrivateKeyOf (use : RsaUse) (own : ByteArray) (rules : Rules := .distinguished) : Result PrivateKey := do
  let value ← readKey "PKCS-1" "RSAPrivateKey" own rules
  let number (name : String) : Result Nat := part value name >>= natural
  let others ← optional value "otherPrimeInfos" (each fun one => do return (← natural (← part one "prime"), ← natural (← part one "exponent"), ← natural (← part one "coefficient")))
  let version ← number "version"
  if version != (if others.isSome then 1 else 0) then throw ⟨"RFC 8017, A.1.2", "the version is not the one for these primes"⟩
  let key : Rsa.PrivateKey := .crt (← number "prime1") (← number "prime2") (← number "exponent1") (← number "exponent2") (← number "coefficient") (others.getD [])
  if key.modulus != (← number "modulus") then throw ⟨"RFC 8017, A.1.2", "the modulus is not the product of the primes"⟩
  let (e, d) := (← number "publicExponent", ← number "privateExponent")
  -- "exponent1 is d mod (p - 1)", and so each of the others.
  if !key.isConsistent e d then throw ⟨"RFC 8017, 3.2", "an exponent or a coefficient is not the one of its prime"⟩
  return .rsa use e d key

/-- ECPrivateKey (RFC 5915, 3; SEC 1, C.4): "version specifies the syntax version number of the elliptic curve private key structure. For this version of the document, it SHALL be set to ecPrivkeyVer1, […] whose value is one
(1)", which the type of the module has as a constraint. -/
def ecPrivateKeyOf (own : ByteArray) (rules : Rules := .distinguished) : Result EcPrivateKey := do
  let type ← keyModules.get.type? "ECPrivateKey" "ECPrivateKey"
  -- The module of RFC 5912 leaves only names of curves for the parameters; SEC 1's lets them be written out, too (C.4).
  let value ← match read? keyModules.get rules type own with
    | .ok value => pure value
    | .error _ => readIn "SEC1-v1-9" "ECPrivateKey" own rules
  -- [SEC 1: C.4/7, 8]
  if (← integer (← part value "version")) != 1 then throw ⟨"RFC 5915, 3", "the version has to be 1"⟩
  -- [SEC 1: C.4/10, 12]
  let parameters ← optional value "parameters" fun
    | .choice "namedCurve" id | .choice "named" id => .named <$> arcs id
    | .choice "specified" own => writtenParameters own
    -- [SEC 1: C.4/12]
    | _ => return .inherited
  -- [SEC 1: C.4/13]
  let publicKey ← optional value "publicKey" fun own => do
    let own ← bits own
    if own.length % 8 != 0 then throw ⟨"RFC 5480, 2.2", "the key is not made of whole octets"⟩
    return bytesOfBits own
  return { octets := ← octets (← part value "privateKey"), parameters, publicKey }

/-- The number of a private key, where the curve is here: it has as many octets as the order of the curve (RFC 5915, 3), and "Elliptic curve private keys are integers in a certain range", from 1 to n - 1 (SEC 1, 3.10.3 and
3.2.1). -/
def EcPrivateKey.number? (own : EcPrivateKey) (domain : Ec.Domain) : Option Nat := do
  -- [SEC 1: C.4/2]
  let d := toNatBE own.octets
  -- [SEC 1: C.4/9]
  guard (own.octets.size = Number.ceilDiv (Number.len domain.n) 8 ∧ 0 < d ∧ d < domain.n)
  return d

/-- The seed, the expanded key or both of ML-DSA or ML-KEM, by the type of the parameter set in the module, which has their lengths. -/
def seededKeyOf (module type : String) (own : ByteArray) (rules : Rules := .distinguished) : Result SeededKey := do
  let value ← readKey module type own rules
  if !(← belongs keyModules.get keyModules.get.fuel [] (← keyModules.get.type? module type) value) then throw ⟨"RFC 9881, 6", "the seed or the key has another length"⟩
  match value with
  | .choice "seed" seed => return { seed := some (← octets seed) }
  | .choice "expandedKey" key => return { expanded := some (← octets key) }
  | .choice _ both => return { seed := some (← octets (← part both "seed")), expanded := some (← octets (← part both "expandedKey")) }
  | _ => wrongShape "a private key"

/-- PrivateKeyInfo and OneAsymmetricKey: "Backwards compatibility with the original PrivateKeyInfo is preserved via version number", and "receivers MUST support BER [X.690], which also includes DER [X.690]" (RFC 5958, 2),
which `rules := .basic` does. With a public key the version has to be the second, and without one it "should be" the first, which a reader doesn't insist on (RFC 5958, 2). -/
def privateKeyInfoOf (own : ByteArray) (rules : Rules := .distinguished) : Result PrivateKeyInfo := do
  let value ← readKey "AsymmetricKeyPackageModuleV1" "OneAsymmetricKey" own rules
  let version ← natural (← part value "version")
  let publicKey ← optional value "publicKey" bits
  if 1 < version then throw ⟨"RFC 5958, 2", "there is no such version"⟩
  if publicKey.isSome && version != 1 then throw ⟨"RFC 5958, 2", "a key with its public key is not of the second version"⟩
  let ofAttribute (one : Val) : Result (List Nat × List ByteArray) := do
    let values ← match one.component? "attrValues" with
      | some all => pure all
      | none => part one "values"
    return (← arcs (← match one.component? "attrType" with
      | some id => pure id
      | none => part one "type"), ← each encoded values)
  return { isSecondVersion := version = 1, algorithm := ← algorithmOf (← part value "privateKeyAlgorithm"), key := ← octets (← part value "privateKey")
           attributes := (← optional value "attributes" (each ofAttribute)).getD [], publicKey }

/-- The octets of a CurvePrivateKey: "the private key is wrapped in a CurvePrivateKey object and wrapped by the OCTET STRING of the "privateKey" field" (RFC 8410, 7), of the length that RFC 7748 and RFC 8032 say. -/
def curveOctetsOf (own : ByteArray) (length : Nat) (rules : Rules := .distinguished) : Result ByteArray := do
  let key ← octets (← readKey "Safecurves-pkix-18" "CurvePrivateKey" own rules)
  if key.size = length then return key else throw ⟨"RFC 8410, 7", s!"the key has {key.size} octets instead of {length}"⟩

/-- What a PrivateKeyInfo says for the algorithm that it names: `none` for one that is not here. "The interpretation of the content is defined in the registration of the private-key algorithm. For example, a DSA key is an
INTEGER, an RSA key is represented as RSAPrivateKey as defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key is represented as ECPrivateKey as defined in [RFC5915]" (RFC 5958, 2). -/
def PrivateKeyInfo.key? (own : PrivateKeyInfo) (rules : Rules := .distinguished) : Option (Result PrivateKey) :=
  let id := own.algorithm.algorithm
  let ec (use : EcUse) : Result PrivateKey := do
    let key ← ecPrivateKeyOf own.key rules
    let some curve ← (own.algorithm.parameters.mapM (ecParametersOf · rules)) | match key.parameters with
      | some curve => return .ec use curve key
      | none => throw ⟨"RFC 5480, 2.1.1", "the key has no parameters"⟩
    if key.parameters.any (· != curve) then throw ⟨"RFC 5915, 3", "the parameters are not the same in both places"⟩
    return .ec use curve key
  if id = rsaEncryption then some do
    if own.algorithm.parameters.any (· != nullParameters) then throw ⟨"RFC 3279, 2.3.1", "the parameters have to be NULL"⟩
    rsaPrivateKeyOf .any own.key rules
  else if id = idRsassaPss then some do rsaPrivateKeyOf (.pss (← own.algorithm.parameters.mapM pssParametersOf)) own.key rules
  else if id = idRsaesOaep then some do rsaPrivateKeyOf (.oaep (← own.algorithm.parameters.mapM oaepParametersOf)) own.key rules
  else if id = idDsa then some do
    let x ← natural (← readIn "PKIX1Algorithms88" "DSAPublicKey" own.key rules)
    return .dsa (← own.algorithm.parameters.mapM fun parameters => do
      let value ← readIn "PKIX1Algorithms88" "Dss-Parms" parameters rules
      return ⟨← natural (← part value "p"), ← natural (← part value "q"), ← natural (← part value "g")⟩) x
  -- An INTEGER as of DSA, for RFC 3279, 2.3.3 says it of the public key alone.
  else if id = dhPublicNumber then some do
    let some parameters := own.algorithm.parameters | throw ⟨"RFC 3279, 2.3.3", "the key has no parameters"⟩
    return .dh (← dhParametersOf parameters rules) (← natural (← readIn "PKIX1Algorithms88" "DHPublicKey" own.key rules))
  -- And so for PKCS #3, which says nothing of it.
  else if id = idDhKeyAgreement then some do return .dhKeyAgreement (← pkcs3Of own.algorithm rules) (← natural (← readIn "PKIX1Algorithms88" "DHPublicKey" own.key rules))
  -- [SEC 1: C.4/17]
  else if id = idEcPublicKey then some (ec .any)
  else if id = idEcDh then some (ec .dh)
  else if id = idEcMqv then some (ec .mqv)
  else if id = idX25519 then some do noParameters own.algorithm "RFC 8410, 3"; return .x25519 (← curveOctetsOf own.key 32 rules)
  else if id = idX448 then some do noParameters own.algorithm "RFC 8410, 3"; return .x448 (← curveOctetsOf own.key 56 rules)
  else if id = idEd25519 then some do noParameters own.algorithm "RFC 8410, 3"; return .ed25519 (← curveOctetsOf own.key 32 rules)
  else if id = idEd448 then some do noParameters own.algorithm "RFC 8410, 3"; return .ed448 (← curveOctetsOf own.key 57 rules)
  else if let some set := mlDsaSets.lookup id then some do
    noParameters own.algorithm "RFC 9881, 2"
    return .mlDsa set (← seededKeyOf "X509-ML-DSA-2025" (if set.k = 4 then "ML-DSA-44-PrivateKey" else if set.k = 6 then "ML-DSA-65-PrivateKey" else "ML-DSA-87-PrivateKey") own.key rules)
  else if let some set := mlKemSets.lookup id then some do
    noParameters own.algorithm "RFC 9935, 3"
    return .mlKem set (← seededKeyOf "X509-ML-KEM-2025" (if set.k = 2 then "ML-KEM-512-PrivateKey" else if set.k = 3 then "ML-KEM-768-PrivateKey" else "ML-KEM-1024-PrivateKey") own.key rules)
  -- "When used in a OneAsymmetricKey type, the privateKey OCTET STRING contains the raw octet string encoding of the private key", 4 n octets (RFC 9909, 7).
  else if let some set := slhDsaSets.lookup id then some do
    noParameters own.algorithm "RFC 9909, 5"
    if own.key.size = 4 * set.n then return .slhDsa set own.key else throw ⟨"RFC 9909, 7", s!"the key has {own.key.size} octets instead of {4 * set.n}"⟩
  else none

/-! ## The other half -/

/-- The expanded key of ML-DSA with its public key: "The expanded private key (and public key) is computed from the seed using ML-DSA.KeyGen_internal(ξ)" (RFC 9881, 6). "The seed consistency check consists of regenerating the
expanded form from the seed […] and ensuring it is bytewise equal to the value presented in the private key", and "If the check is done and the seed and the expandedKey are not consistent, the recipient MUST reject the private key
as malformed" (RFC 9881, 8.2). An expanded key alone has to go with the public key that is computed from it (RFC 9881, C.4). -/
def SeededKey.mlDsa? (own : SeededKey) (set : MlDsa.Params) : Option (ByteArray × ByteArray) := do
  match own.seed with
  | some seed =>
    let (pk, sk) ← MlDsa.keyGen set seed
    guard (own.expanded.all (· == sk))
    return (pk, sk)
  | none =>
    let sk ← own.expanded
    return (← MlDsa.publicKeyOf? set sk, sk)

/-- The same for ML-KEM, whose seed is d and z: "using the first 32 octets as _d_ and the remaining 32 octets as _z_" (RFC 9935, 6). "When receiving a private key that contains an expandedKey, [FIPS203] stipulates in Section
7.3 that before use, a "hash check" MUST be performed" (RFC 9935, 8): the digest of the encapsulation key inside of it. One without its seed is a key only where what is encapsulated with its public half is decapsulated. -/
def SeededKey.mlKem? (own : SeededKey) (set : MlKem.Params) : Option (ByteArray × ByteArray) := do
  match own.seed with
  | some seed =>
    let (ek, dk) ← MlKem.keyGen set (seed.extract 0 32) (seed.extract 32 64)
    guard (own.expanded.all (· == dk))
    return (ek, dk)
  | none =>
    let dk ← own.expanded
    let ek := dk.extract (384 * set.k) (768 * set.k + 32)
    -- "[T]he public key fails to match private" is for "a pairwise consistency check" to find (RFC 9935, C.4.1), for which any message does.
    guard (MlKem.isKeyPair set ek dk none (zeros 32))
    return (ek, dk)

/-- The public key of a private one, where it can be computed or stands in it: "Given the private key and the parameters, the public key can always be recomputed" (RFC 5915, 3), and "RSA public keys are included in
RSAPrivateKey (i.e., n and e are present)" (RFC 5958, 2). -/
def PrivateKey.publicKey? : PrivateKey → Option PublicKey
  | .rsa use e _ key => some (.rsa use ⟨key.modulus, e⟩)
  | .dsa domain x => do return .dsa domain (← Dsa.publicKey (← domain) x)
  | .dh own x => some (.dh own (Group.Domain.publicKey ⟨own.p, own.q, own.g⟩ x))
  | .dhKeyAgreement own x => if own.canBeValid then some (.dhKeyAgreement own (Group.Domain.publicKey ⟨own.p, 0, own.g⟩ x)) else none
  | .ec use curve key => do
    let domain ← curve.domain?
    return .ec use curve (domain.encode .uncompressed (← domain.publicKey (← key.number? domain)))
  | .x25519 own => (X25519.derive own X25519.basePoint).map .x25519
  | .x448 own => (X448.derive own X448.basePoint).map .x448
  | .ed25519 own => (Ed25519.publicKey own).map .ed25519
  | .ed448 own => (Ed448.publicKey own).map .ed448
  | .mlDsa set own => do return .mlDsa set (← own.mlDsa? set).1
  | .slhDsa set own => (SlhDsa.PrivateKey.read? set own).map fun key => .slhDsa set (key.seed ++ key.root)
  | .mlKem set own => do return .mlKem set (← own.mlKem? set).1
  | .hybridKem label own => do return .hybridKem label (← (← Hybrid.named.lookup label).kem.publicOf own)

end Crypto.Pkix
