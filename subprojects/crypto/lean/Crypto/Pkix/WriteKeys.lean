import Crypto.Pkix.PrivateKeys

/-!
# Writing keys

SubjectPublicKeyInfo (RFC 5280, 4.1.2.7), PrivateKeyInfo (RFC 5958, 2) and EncryptedPrivateKeyInfo (RFC 5958, 3) from the keys of `Crypto.Pkix.Keys` and `Crypto.Pkix.PrivateKeys`, by DER, each as the text of its algorithm
has it: "generators SHOULD use DER [X.690]" (RFC 5958, 2).
-/

namespace Crypto.Pkix

open Crypto.Asn1 Crypto.Ber

/-- A value of a type of some modules, by DER. -/
def writeAs (spec : Spec) (module type : String) (own : Val) : Result ByteArray := do write spec .distinguished (← spec.type? module type) own

/-- The same for a message that goes to somebody else, which has to be one that its type allows, such as one with no empty set of attributes. -/
def writeAllowed (spec : Spec) (module type : String) (own : Val) : Result ByteArray := do
  checkAllowed spec (← spec.type? module type) own
  writeAs spec module type own

def number (own : Nat) : Val := .integer own

/-- The bits of some octets, the most significant one of each first. -/
def bitsOfOctets (own : ByteArray) : List Bool := own.toList.flatMap fun one => bitsOf 8 one.toNat

/-- An AlgorithmIdentifier as a value: its parameters are the octets of theirs. -/
def algorithmValue (own : AlgorithmIdentifier) : Val :=
  .components (("algorithm", .arcs own.algorithm) :: (own.parameters.map fun own => ("parameters", Val.encoded own)).toList)

/-! ## Parameters -/

/-- The AlgorithmIdentifier of a hash function in the parameters of RSASSA-PSS and RSAES-OAEP: "the following algorithm identifiers are used when a NULL parameter MUST be present" (RFC 4055, 2.1), which its defaults and examples have. -/
def digestIdentifier (own : Rsa.DigestAlgorithm) : AlgorithmIdentifier := { algorithm := own.oid, parameters := some nullParameters }

def writeAlgorithm (own : AlgorithmIdentifier) : Result ByteArray := writeAs certificates.get "PKIX1Explicit88" "AlgorithmIdentifier" (algorithmValue own)

/-- MGF1 with its hash function (RFC 4055, 2.2). -/
def maskIdentifier (own : Rsa.DigestAlgorithm) : Result AlgorithmIdentifier := do return { algorithm := idMgf1, parameters := some (← writeAlgorithm (digestIdentifier own)) }

/-- The parameters of RSASSA-PSS. "Implementations that perform signature generation MUST omit the hashAlgorithm field when SHA-1 is used", "the maskGenAlgorithm field when MGF1 with SHA-1 is used" and "the trailerField
field, indicating that the default […] was used" (RFC 4055, 3.1), and DER leaves out a salt of 20 octets, the default (X.690, 11.5). -/
def writePss (own : PssParameters) : Result ByteArray := do
  let isDefault (hash : Rsa.DigestAlgorithm) : Bool := hash.oid == Rsa.DigestAlgorithm.sha1.oid
  let mask := algorithmValue (← maskIdentifier own.maskHash)
  writeAs algorithmModules.get "PKIX1-PSS-OAEP-Algorithms" "RSASSA-PSS-params" (.components (
    (if isDefault own.hash then [] else [("hashAlgorithm", algorithmValue (digestIdentifier own.hash))]) ++
    (if isDefault own.maskHash then [] else [("maskGenAlgorithm", mask)]) ++
    (if own.saltLength = 20 then [] else [("saltLength", number own.saltLength)])))

/-- The algorithm of a signature for whoever signs, who leaves the parameters of RSA's identifiers in, though a reader takes them without: "the parameters MUST be NULL" (RFC 4055, 5), and for MD5 and SHA-1 "the parameters component of that type SHALL be the ASN.1 type NULL" (RFC 3279, 2.2.1). Those of RSASSA-PSS are as `writePss` has them, without what is the default. -/
def signatureAlgorithmToWrite (own : AlgorithmIdentifier) : Option (Result SignatureAlgorithm) :=
  if own.parameters.isNone && (pkcs1Algorithms.lookup own.algorithm).isSome then some (throw ⟨"RFC 4055, 5", "the parameters have to be NULL"⟩)
  else (signatureAlgorithmOf own).map fun algorithm => do
    let algorithm ← algorithm
    if let .pss parameters := algorithm then if own.parameters ≠ some (← writePss parameters) then throw ⟨"RFC 4055, 3.1", "whoever signs leaves out what is the default, and nothing else"⟩
    return algorithm

/-- Those of RSAES-OAEP. "Implementations that perform encryption MUST omit the hashFunc field when SHA-1 is used", "the maskGenFunc field when MGF1 with SHA-1 is used", and "the pSourceFunc field when a zero length P value
is used" (RFC 4055, 4.1). -/
def writeOaep (own : OaepParameters) : Result ByteArray := do
  let isDefault (hash : Rsa.DigestAlgorithm) : Bool := hash.oid == Rsa.DigestAlgorithm.sha1.oid
  let mask := algorithmValue (← maskIdentifier own.maskHash)
  let label ← writeAs algorithmModules.get "PKIX1Algorithms88" "FieldElement" (.octets own.label)
  writeAs algorithmModules.get "PKIX1-PSS-OAEP-Algorithms" "RSAES-OAEP-params" (.components (
    (if isDefault own.hash then [] else [("hashFunc", algorithmValue (digestIdentifier own.hash))]) ++
    (if isDefault own.maskHash then [] else [("maskGenFunc", mask)]) ++
    (if own.label.size = 0 then [] else [("pSourceFunc", algorithmValue { algorithm := idPSpecified, parameters := some label })])))

/-- The FieldID of a field (RFC 3279, 2.3.5): a prime, or the degree with the middle terms of a trinomial or a pentanomial. -/
def fieldValue (own : Ec.BaseField) : Result Val := do
  -- What stands for a type that an identifier says is the octets of its value.
  let of (type : String) (own : Val) : Result Val := .encoded <$> writeAs algorithmModules.get "SEC1-v1-9" type own
  match own with
  | .prime p => return .components [("fieldType", .arcs [1, 2, 840, 10045, 1, 1]), ("parameters", ← of "Prime-p" (number p))]
  | .binary m f =>
    let middle := (List.range m).filter fun i => 0 < i && f.testBit i
    let (basis, parameters) ← match middle with
      | [k] => do pure (2, ← of "Trinomial" (number k))
      | [k1, k2, k3] => do pure (3, ← of "Pentanomial" (.components [("k1", number k1), ("k2", number k2), ("k3", number k3)]))
      | _ => wrongShape "a field with a trinomial or a pentanomial"
    return .components [("fieldType", .arcs [1, 2, 840, 10045, 1, 2]),
      ("parameters", ← of "Characteristic-two" (.components [("m", number m), ("basis", .arcs [1, 2, 840, 10045, 1, 2, 3, basis]), ("parameters", parameters)]))]

/-- A curve that is written out (SEC 1, C.2), as version 1, or as the second with its seed: "If version is ecdpVer2, then the curve and the base point shall be generated verifiably at random, and curve.seed shall be present".
A seed beside version 1 is what RFC 3279, 2.3.5 has. -/
def writtenValue (own : Ec.Domain) (hasCofactor : Bool := true) : Result Val := do
  let field ← fieldValue own.field
  let seed := own.seed.map fun own => ("seed", Val.bits (bitsOfOctets own))
  return .components ([("version", number 1), ("fieldID", field),
    ("curve", .components ([("a", .octets (own.field.encode own.a)), ("b", .octets (own.field.encode own.b))] ++ seed.toList)),
    ("base", .octets (own.encode .uncompressed own.base)), ("order", number own.n)] ++ if hasCofactor then [("cofactor", number own.h)] else [])

def writeEcParameters : EcParameters → Result ByteArray
  | .named id => writeAs algorithmModules.get "PKIX1Algorithms88" "EcpkParameters" (.choice "namedCurve" (.arcs id))
  | .written own hasCofactor => do writeAs algorithmModules.get "SEC1-v1-9" "SpecifiedECDomain" (← writtenValue own hasCofactor)
  | .inherited => return nullParameters

/-! ## Public keys -/

def EcUse.identifier : EcUse → List Nat
  | .any => idEcPublicKey
  | .dh => idEcDh
  | .mqv => idEcMqv

/-- The identifier of a parameter set in a list of them. -/
def setIdentifier {α : Type} (all : List (List Nat × α)) (is : α → Bool) : List Nat := ((all.find? fun (_, set) => is set).map (·.1)).getD []

def RsaUse.algorithm : RsaUse → Result AlgorithmIdentifier
  -- [RFC 3370: 3.2/5]
  | .any => return { algorithm := rsaEncryption, parameters := some nullParameters }
  | .pss own => do return { algorithm := idRsassaPss, parameters := ← own.mapM writePss }
  | .oaep own => do return { algorithm := idRsaesOaep, parameters := ← own.mapM writeOaep }

/-- [RFC 3370: 3.1/8] -/
def writeDss (own : Dsa.Domain) : Result ByteArray := writeAs algorithmModules.get "PKIX1Algorithms88" "Dss-Parms" (.components [("p", number own.p), ("q", number own.q), ("g", number own.g)])

def writeDh (own : DhParameters) : Result ByteArray :=
  writeAs algorithmModules.get "PKIX1Algorithms88" "DomainParameters" (.components ([("p", number own.p), ("g", number own.g), ("q", number own.q)] ++ (own.j.map fun j => ("j", number j)).toList ++
    (own.validation.map fun (seed, counter) => ("validationParms", Val.components [("seed", .bits seed), ("pgenCounter", number counter)])).toList))

/-- DHParameter: "The dhKeyAgreement object identifier is intended to be used in the algorithm field of a value of type AlgorithmIdentifier" (PKCS #3, 9), with these parameters. -/
def writePkcs3 (own : Group.Pkcs3) : Result AlgorithmIdentifier := do
  let parameters ← writeAs pkcs3Module.get "Pieces" "DHParameter" (.components ([("prime", number own.p), ("base", number own.g)] ++ (own.l.map fun l => ("privateValueLength", number l)).toList))
  return { algorithm := idDhKeyAgreement, parameters := some parameters }

/-- The SubjectPublicKeyInfo of a key: its algorithm and its string of bits. -/
def PublicKey.info (own : PublicKey) : Result SubjectPublicKeyInfo := do
  let bare (algorithm : List Nat) (key : ByteArray) : SubjectPublicKeyInfo := { algorithm := { algorithm }, key := bitsOfOctets key }
  let integer (n : Nat) : Result (List Bool) := do return bitsOfOctets (← writeAs algorithmModules.get "PKIX1Algorithms88" "DSAPublicKey" (number n))
  match own with
  | .rsa use key =>
    let key ← writeAs algorithmModules.get "PKIX1Algorithms88" "RSAPublicKey" (.components [("modulus", number key.n), ("publicExponent", number key.e)])
    return { algorithm := ← use.algorithm, key := bitsOfOctets key }
  | .dsa domain y => return { algorithm := { algorithm := idDsa, parameters := ← domain.mapM writeDss }, key := ← integer y }
  | .dh parameters y => return { algorithm := { algorithm := dhPublicNumber, parameters := some (← writeDh parameters) }, key := ← integer y }
  | .dhKeyAgreement parameters y => return { algorithm := ← writePkcs3 parameters, key := ← integer y }
  | .ec use curve point => return { algorithm := { algorithm := use.identifier, parameters := some (← writeEcParameters curve) }, key := bitsOfOctets point }
  | .x25519 own => return bare idX25519 own
  | .x448 own => return bare idX448 own
  | .ed25519 own => return bare idEd25519 own
  | .ed448 own => return bare idEd448 own
  | .mlDsa set own => return bare (setIdentifier mlDsaSets (·.k == set.k)) own
  | .slhDsa set own => return bare (setIdentifier slhDsaSets (· == set)) own
  | .mlKem set own => return bare (setIdentifier mlKemSets (·.k == set.k)) own
  | .hybridKem label _ => throw ⟨"draft-irtf-cfrg-concrete-hybrid-kems, 4", s!"{label} has no identifier for its keys"⟩

def keyInfoValue (own : SubjectPublicKeyInfo) : Val := .components [("algorithm", algorithmValue own.algorithm), ("subjectPublicKey", .bits own.key)]

def SubjectPublicKeyInfo.write (own : SubjectPublicKeyInfo) : Result ByteArray := writeAs certificates.get "PKIX1Explicit88" "SubjectPublicKeyInfo" (keyInfoValue own)

/-- A SubjectPublicKeyInfo from its octets. -/
def SubjectPublicKeyInfo.read (own : ByteArray) (rules : Rules := .distinguished) : Result SubjectPublicKeyInfo := do keyInfoOf (← readAs "SubjectPublicKeyInfo" own rules)

/-! ## Private keys -/

/-- RSAPrivateKey: "version is the version number", 0 for two primes and 1 for more, whose `otherPrimeInfos` "contains the information for the additional primes r_3, ..., r_u, in order" (RFC 8017, A.1.2). A key without
its primes has no such form. -/
def writeRsaPrivateKey (e d : Nat) : Rsa.PrivateKey → Result ByteArray
  | .exponent .. => wrongShape "the primes"
  | .crt p q dP dQ qInv others => writeAs keyModules.get "PKCS-1" "RSAPrivateKey" (.components ([("version", number (if others.isEmpty then 0 else 1)),
      ("modulus", number (Rsa.PrivateKey.crt p q dP dQ qInv others).modulus), ("publicExponent", number e), ("privateExponent", number d), ("prime1", number p), ("prime2", number q), ("exponent1", number dP),
      ("exponent2", number dQ), ("coefficient", number qInv)] ++ if others.isEmpty then [] else [("otherPrimeInfos", .list (others.map fun (r, d, t) =>
        .components [("prime", number r), ("exponent", number d), ("coefficient", number t)]))]))

/-- ECPrivateKey (RFC 5915, 3): "implementations that conform to this document MUST always include the parameters field" and "SHOULD always include the publicKey field"; what the key has not is left out, for in a
PrivateKeyInfo the parameters stand beside it. -/
def writeEcPrivateKey (own : EcPrivateKey) : Result ByteArray := do
  let parameters ← own.parameters.mapM fun
    | .named id => return ("parameters", Val.choice "named" (.arcs id))
    | .written domain hasCofactor => do return ("parameters", .choice "specified" (← writtenValue domain hasCofactor))
    | .inherited => return ("parameters", .choice "implicitCA" .null)
  -- [SEC 1: C.4/9]
  writeAs algorithmModules.get "SEC1-v1-9" "ECPrivateKey" (.components ([("version", number 1), ("privateKey", .octets own.octets)] ++ parameters.toList ++
    (own.publicKey.map fun own => ("publicKey", Val.bits (bitsOfOctets own))).toList))

/-- One of the three forms of a key that comes from a seed: "any of these three formats may be used, though the seed format is RECOMMENDED for storage efficiency" (RFC 9881, 6). -/
def writeSeeded (module type : String) (own : SeededKey) : Result ByteArray := do
  let value ← match own.seed, own.expanded with
    | some seed, none => pure (Val.choice "seed" (.octets seed))
    | none, some key => pure (.choice "expandedKey" (.octets key))
    | some seed, some key => pure (.choice "both" (.components [("seed", .octets seed), ("expandedKey", .octets key)]))
    | none, none => wrongShape "a seed or a key"
  writeAs keyModules.get module type value

/-- The algorithm and the octets of a private key in a PrivateKeyInfo. -/
def PrivateKey.parts (own : PrivateKey) : Result (AlgorithmIdentifier × ByteArray) := do
  let curve (algorithm : List Nat) (key : ByteArray) : Result (AlgorithmIdentifier × ByteArray) := do return ({ algorithm }, ← writeAs keyModules.get "Safecurves-pkix-18" "CurvePrivateKey" (.octets key))
  let integer (n : Nat) : Result ByteArray := writeAs algorithmModules.get "PKIX1Algorithms88" "DSAPublicKey" (number n)
  match own with
  | .rsa use e d key => return (← use.algorithm, ← writeRsaPrivateKey e d key)
  | .dsa domain x => return ({ algorithm := idDsa, parameters := ← domain.mapM writeDss }, ← integer x)
  | .dh parameters x => return ({ algorithm := dhPublicNumber, parameters := some (← writeDh parameters) }, ← integer x)
  | .dhKeyAgreement parameters x => return (← writePkcs3 parameters, ← integer x)
  | .ec use parameters key => return ({ algorithm := use.identifier, parameters := some (← writeEcParameters parameters) }, ← writeEcPrivateKey key)
  | .x25519 own => curve idX25519 own
  | .x448 own => curve idX448 own
  | .ed25519 own => curve idEd25519 own
  | .ed448 own => curve idEd448 own
  | .mlDsa set own => return ({ algorithm := setIdentifier mlDsaSets (·.k == set.k) },
      ← writeSeeded "X509-ML-DSA-2025" (if set.k = 4 then "ML-DSA-44-PrivateKey" else if set.k = 6 then "ML-DSA-65-PrivateKey" else "ML-DSA-87-PrivateKey") own)
  | .slhDsa set own => return ({ algorithm := setIdentifier slhDsaSets (· == set) }, own)
  | .mlKem set own => return ({ algorithm := setIdentifier mlKemSets (·.k == set.k) },
      ← writeSeeded "X509-ML-KEM-2025" (if set.k = 2 then "ML-KEM-512-PrivateKey" else if set.k = 3 then "ML-KEM-768-PrivateKey" else "ML-KEM-1024-PrivateKey") own)
  | .hybridKem label _ => throw ⟨"draft-irtf-cfrg-concrete-hybrid-kems, 4", s!"{label} has no identifier for its keys"⟩

/-- A PrivateKeyInfo, of the second version when the public key stands beside it: "If publicKey is present, then version is set to v2 else version is set to v1" (RFC 5958, 2). -/
def PrivateKeyInfo.write (own : PrivateKeyInfo) : Result ByteArray :=
  let attributes := if own.attributes.isEmpty then [] else [("attributes", Val.bag (own.attributes.map fun (id, values) => .components [("attrType", .arcs id), ("attrValues", .bag (values.map .encoded))]))]
  writeAs keyModules.get "AsymmetricKeyPackageModuleV1" "OneAsymmetricKey" (.components ([("version", number (if own.publicKey.isSome then 1 else 0)), ("privateKeyAlgorithm", algorithmValue own.algorithm),
    ("privateKey", .octets own.key)] ++ attributes ++ (own.publicKey.map fun own => ("publicKey", Val.bits own)).toList))

/-- The PrivateKeyInfo of a key. -/
def PrivateKey.info (own : PrivateKey) (publicKey : Option (List Bool) := none) : Result PrivateKeyInfo := do
  let (algorithm, key) ← own.parts
  return { isSecondVersion := publicKey.isSome, algorithm, key, publicKey }

/-! ## Encrypted private keys -/

/-- EncryptedPrivateKeyInfo (RFC 5958, 3; RFC 5208, 6): "encryptionAlgorithm identifies the algorithm under which the private-key information is encrypted", and "encryptedData is the result of encrypting the private-key
information (i.e., the PrivateKeyInfo)". -/
structure EncryptedPrivateKeyInfo where
  algorithm : AlgorithmIdentifier
  data : ByteArray
deriving DecidableEq

def EncryptedPrivateKeyInfo.read (own : ByteArray) (rules : Rules := .distinguished) : Result EncryptedPrivateKeyInfo := do
  let value ← readKey "AsymmetricKeyPackageModuleV1" "EncryptedPrivateKeyInfo" own rules
  return { algorithm := ← algorithmOf (← part value "encryptionAlgorithm"), data := ← octets (← part value "encryptedData") }

def EncryptedPrivateKeyInfo.write (own : EncryptedPrivateKeyInfo) : Result ByteArray :=
  writeAs keyModules.get "AsymmetricKeyPackageModuleV1" "EncryptedPrivateKeyInfo" (.components [("encryptionAlgorithm", algorithmValue own.algorithm), ("encryptedData", .octets own.data)])

end Crypto.Pkix
