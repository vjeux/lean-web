import Crypto.Encoding.Base
import Crypto.Encoding.Json
import Crypto.Jose.Algorithms
import Crypto.Pkix.Profile
import Crypto.Pkix.Signatures

/-!
# JSON Web Keys (RFC 7517)

A key as an object of JSON, with what each type of key has: `RSA`, `EC` and `oct` (RFC 7518, 6), `OKP` (RFC 8037, 2) and `AKP` (RFC 9964, 3), and the way back. What a number or a string of octets is written as is the text's own
rule, and strict: base64url "without the inclusion of any line breaks, whitespace, or other additional characters" and without pads (RFC 7515, 2), numbers in "the minimum number of octets" (RFC 7518, 2), coordinates in "the
full size of a coordinate for the curve" (RFC 7518, 6.2.1.2). Node and browsers are laxer in places, so that what they let through is an argument.
-/

namespace Crypto.Jose

open Crypto.Asn1 (Result Fault)
open Crypto.Pkix Crypto.Encoding

/-- What a reader of keys lets through that RFC 7518 does not. -/
structure KeyRule where
  base64 : Leniency := {}
  /-- Numbers with zero octets in front of them: "implementers have found that some cryptographic libraries prefix an extra zero-valued octet to the modulus representations they return" (RFC 7518, 6.3.1.1). -/
  takesLeadingZeros : Bool := false
  /-- RSA keys with more than two primes: "If the consumer of a JWK does not support private keys with more than two primes and it encounters a private key that includes the "oth" parameter, then it MUST NOT use the key" (RFC 7518,
  6.3.2.7). -/
  takesMorePrimes : Bool := true
  /-- An RSA key with d and without its primes, which is a key by RFC 7518, 6.3.2: "The others enable optimizations and SHOULD be included". -/
  takesNoPrimes : Bool := true

/-- "Base64 encoding using the URL- and filename-safe character set defined in Section 5 of RFC 4648 […], with all trailing '=' characters omitted" (RFC 7515, 2). -/
def base64urlOf (own : ByteArray) : String := (base64url (hasPads := false)).encode own
def octetsOf (own : String) (rule : KeyRule := {}) : Option ByteArray := (base64url (hasPads := false)).decode own rule.base64

/-- A member that has to be there as octets. -/
def octetsAt (own : Json) (name : String) (rule : KeyRule) : Result ByteArray :=
  match own.get? name with
  | none => .error ⟨"RFC 7518, 6", s!"the key has no \"{name}\""⟩
  | some value => match value.text.bind (octetsOf · rule) with
    | some octets => .ok octets
    | none => .error ⟨"RFC 7515, 2", s!"\"{name}\" is no base64url"⟩

/-- Base64urlUInt: "The representation of a positive or zero integer value as the base64url encoding of the value's unsigned big-endian representation as an octet sequence. The octet sequence MUST utilize the minimum number of
octets needed to represent the value. Zero is represented as BASE64URL(single zero-valued octet), which is "AA"" (RFC 7518, 2). -/
def numberOfOctets (own : ByteArray) (rule : KeyRule) : Option Nat :=
  let n := toNatBE own
  if rule.takesLeadingZeros || own.size = max 1 (Rsa.byteLength n) then some n else none

def numberAt (own : Json) (name : String) (rule : KeyRule) : Result Nat := do
  match numberOfOctets (← octetsAt own name rule) rule with
  | some n => return n
  | none => throw ⟨"RFC 7518, 2", s!"\"{name}\" has not the fewest octets"⟩

def numberMember (n : Nat) : Json := .string (base64urlOf (ofNatBE (max 1 (Rsa.byteLength n)) n))
def octetsMember (own : ByteArray) : Json := .string (base64urlOf own)

/-- What is in a key: a public one, a private one with the public half beside it, or a symmetric one. -/
inductive Material where
  | publicKey (own : PublicKey)
  | privateKey (own : PrivateKey) (publicKey : PublicKey)
  | symmetric (own : ByteArray)

/-- The public key of a private one, and the key itself of a public one. -/
def Material.public? : Material → Option PublicKey
  | .publicKey own | .privateKey _ own => some own
  | .symmetric _ => none

/-- The key that checks what this one makes. -/
def Material.verificationKey : Material → Key
  | .publicKey own | .privateKey _ own => .publicKey own
  | .symmetric own => .symmetric own

def Material.signingKey? : Material → Option SigningKey
  | .publicKey _ => none
  | .privateKey own _ => some (.privateKey own)
  | .symmetric own => some (.symmetric own)

/-- What an operation asks of a key: "Values defined by this specification are" these eight (RFC 7517, 4.3). -/
inductive KeyOperation where
  | sign | verify | encrypt | decrypt | wrapKey | unwrapKey | deriveKey | deriveBits
  | other (own : String)
deriving DecidableEq, Repr

def keyOperations : List (String × KeyOperation) := [("sign", .sign), ("verify", .verify), ("encrypt", .encrypt), ("decrypt", .decrypt), ("wrapKey", .wrapKey), ("unwrapKey", .unwrapKey), ("deriveKey", .deriveKey),
  ("deriveBits", .deriveBits)]

/-- "Other values MAY be used. The key operation values are case-sensitive strings" (RFC 7517, 4.3). -/
def KeyOperation.ofName (own : String) : KeyOperation := (keyOperations.lookup own).getD (.other own)

/-- A key with the members that every type can have (RFC 7517, 4.2 to 4.9). -/
structure WebKey where
  material : Material
  /-- "sig" or "enc": "Other values MAY be used", and it "is employed to indicate whether a public key is used for encrypting data or verifying the signature on data" (RFC 7517, 4.2). -/
  use : Option String := none
  operations : Option (List KeyOperation) := none
  algorithm : Option String := none
  id : Option String := none
  /-- "a URI [RFC3986] that refers to a resource for an X.509 public key certificate or certificate chain" (RFC 7517, 4.6), which somebody else has to get. -/
  certificatesAt : Option String := none
  /-- "a chain of one or more PKIX certificates" (RFC 7517, 4.7), each in DER. -/
  certificates : List Pkix.Certificate := []
  /-- "base64url-encoded SHA-1 thumbprint (a.k.a. digest) of the DER encoding of an X.509 certificate" and the same with SHA-256 (RFC 7517, 4.8 and 4.9). -/
  thumbprint : Option ByteArray := none
  thumbprint256 : Option ByteArray := none
  /-- Web Crypto's own member, `ext`: whether scripts may get the key again (see Web Cryptography API Level 2, `JsonWebKey`). -/
  isExtractable : Option Bool := none

/-! ## The material by "kty" -/

/-- An EC key (RFC 7518, 6.2). The coordinates and the private key have to be of full size: "The length of this octet string MUST be the full size of a coordinate for the curve specified in the "crv" parameter" (6.2.1.2), and
"MUST be ceiling(log-base-2(n)/8) octets (where n is the order of the curve)" (6.2.2.1). A point that is not on its curve is none, and a private key that is not that of the point is refused. -/
def ecMaterial (own : Json) (rule : KeyRule) : Result Material := do
  let some name := own.text? "crv" | throw ⟨"RFC 7518, 6.2.1", "the key has no \"crv\""⟩
  let some (_, _, id) := curves.find? (·.1 == name) | throw ⟨"RFC 7518, 6.2.1.1", s!"no curve is called {name}"⟩
  let parameters := EcParameters.named id
  let some domain := parameters.domain? | throw ⟨"RFC 7518, 6.2.1.1", s!"the curve {name} is not here"⟩
  let (x, y) := (← octetsAt own "x" rule, ← octetsAt own "y" rule)
  if x.size != domain.field.bytes || y.size != domain.field.bytes then throw ⟨"RFC 7518, 6.2.1.2", "a coordinate has not the size of the curve's"⟩
  let some point := domain.decode (ByteArray.mk #[4] ++ x ++ y) | throw ⟨"RFC 7518, 6.2.1", "the point is not on the curve"⟩
  let key := PublicKey.ec .any parameters (domain.encode .uncompressed point)
  if (own.get? "d").isNone then return .publicKey key
  let private_ : EcPrivateKey := { octets := ← octetsAt own "d" rule }
  match (private_.number? domain).bind domain.publicKey with
  | none => throw ⟨"RFC 7518, 6.2.2.1", "the private key has another size, or is no number from 1 to n - 1"⟩
  | some of => if of = point then return .privateKey (.ec .any parameters private_) key else throw ⟨"RFC 7518, 6.2.2", "the private key is that of another point"⟩

/-- An RSA key (RFC 7518, 6.3). "The parameter "d" is REQUIRED for RSA private keys. […] If the producer includes any of the other private key parameters, then all of the others MUST be present, with the exception of "oth", which
MUST only be present when more than two prime factors were used" (6.3.2). The primes have to be those of the modulus. -/
def rsaMaterial (own : Json) (rule : KeyRule) : Result Material := do
  let key : Rsa.PublicKey := ⟨← numberAt own "n" rule, ← numberAt own "e" rule⟩
  -- "The semantics of the parameters defined below are the same as those defined in Sections 3.1 and 3.2 of RFC 3447" (6.3).
  if !key.canBeValid then throw ⟨"RFC 8017, 3.1", "no key has this modulus and this exponent"⟩
  let names := ["p", "q", "dp", "dq", "qi"]
  if (own.get? "d").isNone then
    if (own.get? "oth").isSome || names.any fun name => (own.get? name).isSome then throw ⟨"RFC 7518, 6.3.2", "the key has private members and no \"d\""⟩
    return .publicKey (.rsa .any key)
  let d ← numberAt own "d" rule
  if names.all fun name => (own.get? name).isNone then
    if (own.get? "oth").isSome then throw ⟨"RFC 7518, 6.3.2", "the key has more primes and not the first two"⟩
    if !rule.takesNoPrimes then throw ⟨"RFC 7518, 6.3.2", "the key has no primes"⟩
    if !(Rsa.PrivateKey.exponent key.n d).isConsistent key.e d then throw ⟨"RFC 8017, 3.2", "the private exponent is not below the modulus"⟩
    return .privateKey (.rsa .any key.e d (.exponent key.n d)) (.rsa .any key)
  let others ← match own.get? "oth" with
    | none => pure []
    -- "When only two primes have been used (the normal case), this parameter MUST be omitted" (6.3.2.7): an empty array says nothing.
    | some (.array []) => throw ⟨"RFC 7518, 6.3.2.7", "\"oth\" is there and empty"⟩
    | some (.array all) =>
      if !rule.takesMorePrimes then throw ⟨"RFC 7518, 6.3.2.7", "the key has more than two primes"⟩
      all.mapM fun one => do
        if !one.hasOneOfEach then throw ⟨"RFC 7517, 4", "a member of \"oth\" is there twice"⟩
        return (← numberAt one "r" rule, ← numberAt one "d" rule, ← numberAt one "t" rule)
    | some _ => throw ⟨"RFC 7518, 6.3.2.7", "\"oth\" is no array"⟩
  let secret : Rsa.PrivateKey := .crt (← numberAt own "p" rule) (← numberAt own "q" rule) (← numberAt own "dp" rule) (← numberAt own "dq" rule) (← numberAt own "qi" rule) others
  if secret.modulus != key.n then throw ⟨"RFC 7518, 6.3.2", "the modulus is not the product of the primes"⟩
  if !secret.isConsistent key.e d then throw ⟨"RFC 8017, 3.2", "an exponent or a coefficient is not the one of its prime"⟩
  return .privateKey (.rsa .any key.e d secret) (.rsa .any key)

/-- The public key of one of the curves whose keys are octets, by its name (RFC 8037, 2). -/
def octetKey (name : String) (own : ByteArray) : Option PublicKey := do
  guard ((octetCurves.find? (·.1 == name)).any (·.2.2 = own.size))
  match name with
  | "X25519" => some (.x25519 own)
  | "X448" => some (.x448 own)
  | "Ed25519" => some (.ed25519 own)
  | "Ed448" => some (.ed448 own)
  | _ => none

def octetPrivateKey (name : String) (own : ByteArray) : Option PrivateKey := do
  guard ((octetCurves.find? (·.1 == name)).any (·.2.2 = own.size))
  match name with
  | "X25519" => some (.x25519 own)
  | "X448" => some (.x448 own)
  | "Ed25519" => some (.ed25519 own)
  | "Ed448" => some (.ed448 own)
  | _ => none

/-- The octets of such a key with the name of its curve. -/
def octetsOfPublic : PublicKey → Option (String × ByteArray)
  | .x25519 own => some ("X25519", own)
  | .x448 own => some ("X448", own)
  | .ed25519 own => some ("Ed25519", own)
  | .ed448 own => some ("Ed448", own)
  | _ => none

def octetsOfPrivate : PrivateKey → Option (String × ByteArray)
  | .x25519 own => some ("X25519", own)
  | .x448 own => some ("X448", own)
  | .ed25519 own => some ("Ed25519", own)
  | .ed448 own => some ("Ed448", own)
  | _ => none

/-- A key of the type OKP (RFC 8037, 2): "The parameter "crv" MUST be present and contain the subtype of the key", ""x" MUST be present and contain the public key", and ""d" MUST be present for private keys". -/
def octetMaterial (own : Json) (rule : KeyRule) : Result Material := do
  let some name := own.text? "crv" | throw ⟨"RFC 8037, 2", "the key has no \"crv\""⟩
  let some key := octetKey name (← octetsAt own "x" rule) | throw ⟨"RFC 8037, 2", s!"\"x\" is no public key of {name}"⟩
  if (own.get? "d").isNone then return .publicKey key
  let some secret := octetPrivateKey name (← octetsAt own "d" rule) | throw ⟨"RFC 8037, 2", s!"\"d\" is no private key of {name}"⟩
  if (secret.publicKey?.bind octetsOfPublic) == octetsOfPublic key then return .privateKey secret key else throw ⟨"RFC 8037, 2", "the private key is that of another public key"⟩

/-- The parameter sets that the type AKP names by its "alg": ML-DSA's (RFC 9964, 5) and, as the pinned Web Crypto's newer algorithms register them, ML-KEM's and SLH-DSA's and the hybrid mechanisms of draft-irtf-cfrg-concrete-hybrid-kems. -/
inductive ParameterSet where
  | mlDsa (own : MlDsa.Params)
  | mlKem (own : MlKem.Params)
  | slhDsa (own : SlhDsa.Params)
  | hybridKem (label : String) (own : Kem)

def parameterSets : List (String × ParameterSet) := [("ML-DSA-44", .mlDsa MlDsa.mlDsa44), ("ML-DSA-65", .mlDsa MlDsa.mlDsa65), ("ML-DSA-87", .mlDsa MlDsa.mlDsa87), ("ML-KEM-512", .mlKem MlKem.mlKem512),
  ("ML-KEM-768", .mlKem MlKem.mlKem768), ("ML-KEM-1024", .mlKem MlKem.mlKem1024)] ++ (SlhDsa.sets.map fun (name, set, _, _) => (name, .slhDsa set)) ++ Hybrid.named.map fun (label, own) => (label, .hybridKem label own.kem)

/-- A public key of a parameter set, where the octets are as many as it has: "Some algorithms may require or recommend additional structure or length checks for associated key type parameters" (RFC 9964, 3). For ML-KEM that is the
check of its text (FIPS 203, 7.2). A hybrid mechanism checks its two parts when something is encapsulated. -/
def ParameterSet.publicKey? (own : ParameterSet) (key : ByteArray) : Option PublicKey := match own with
  | .mlDsa set => if key.size = set.publicKeySize then some (.mlDsa set key) else none
  | .mlKem set => if MlKem.isEncapsulationKey set key then some (.mlKem set key) else none
  | .slhDsa set => if key.size = 2 * set.n then some (.slhDsa set key) else none
  | .hybridKem label own => if key.size = own.publicSize then some (.hybridKem label key) else none

/-- A private key of a parameter set: "For the ML-DSA private keys described in this document, the priv parameter MUST be the seed and MUST have a length of 32 bytes" (RFC 9964, 4), and so for ML-KEM with its seed of 64;
SLH-DSA has no seed, so that its whole private key stands there. -/
def ParameterSet.privateKey? (own : ParameterSet) (key : ByteArray) : Option PrivateKey := match own with
  | .mlDsa set => if key.size = 32 then some (.mlDsa set { seed := some key }) else none
  | .mlKem set => if key.size = 64 then some (.mlKem set { seed := some key }) else none
  | .slhDsa set => if key.size = 4 * set.n then some (.slhDsa set key) else none
  | .hybridKem label own => if key.size = own.privateSize then some (.hybridKem label key) else none

/-- The name of the set and the octets of a key that has one. -/
def setOfPublic : PublicKey → Option (String × ByteArray)
  | .mlDsa set own => (parameterSets.find? fun (_, one) => match one with | .mlDsa other => other.k = set.k | _ => false).map fun (name, _) => (name, own)
  | .mlKem set own => (parameterSets.find? fun (_, one) => match one with | .mlKem other => other.k = set.k | _ => false).map fun (name, _) => (name, own)
  | .slhDsa set own => (parameterSets.find? fun (_, one) => match one with | .slhDsa other => other = set | _ => false).map fun (name, _) => (name, own)
  | .hybridKem label own => some (label, own)
  | _ => none

/-- The octets of a private key that AKP has: none for one of ML-DSA or ML-KEM without its seed: "This specification intentionally does not define a means of utilizing the expanded private key representation" (RFC 9964, 4). -/
def secretOf : PrivateKey → Option ByteArray
  | .mlDsa _ own | .mlKem _ own => own.seed
  | .slhDsa _ own | .hybridKem _ own => some own
  | _ => none

/-- A key of the type AKP (RFC 9964, 3): "The alg JSON Web Key (JWK) parameter or COSE Key Common parameter is REQUIRED for all AKP keys. The pub parameter contains public information and is REQUIRED. The priv parameter contains
private information and MUST NOT be present in public keys." The public key has to be that of the private one: "When an AKP algorithm requires or encourages that a key be validated before being used, all algorithm-related key
parameters MUST be validated" (RFC 9964, 7.3). -/
def algorithmMaterial (algorithm : Option String) (public_ : Result ByteArray) (private_ : Option (Result ByteArray)) : Result Material := do
  let some name := algorithm | throw ⟨"RFC 9964, 3", "the key has no algorithm"⟩
  let some set := parameterSets.lookup name | throw ⟨"RFC 9964, 3", s!"no parameter set is called {name}"⟩
  let some key := set.publicKey? (← public_) | throw ⟨"RFC 9964, 3", s!"this is no public key of {name}"⟩
  let some secret := private_ | return .publicKey key
  let some secret := set.privateKey? (← secret) | throw ⟨"RFC 9964, 4", s!"this is no private key of {name}"⟩
  if (secret.publicKey?.bind setOfPublic) == setOfPublic key then return .privateKey secret key else throw ⟨"RFC 9964, 7.3", "the private key is that of another public key"⟩

/-- The key of an object by its "kty": "This member MUST be present in a JWK", and is "a case-sensitive string" (RFC 7517, 4.1). -/
def materialOf (own : Json) (rule : KeyRule) : Result Material := do
  match own.text? "kty" with
  | some "EC" => ecMaterial own rule
  | some "RSA" => rsaMaterial own rule
  -- "When the JWK "kty" member value is "oct" (octet sequence), the member "k" […] is used to represent a symmetric key" (RFC 7518, 6.4).
  | some "oct" => return .symmetric (← octetsAt own "k" rule)
  | some "OKP" => octetMaterial own rule
  | some "AKP" => algorithmMaterial (own.text? "alg") (octetsAt own "pub" rule) ((own.get? "priv").map fun _ => octetsAt own "priv" rule)
  | some other => throw ⟨"RFC 7517, 4.1", s!"no type of key is called {other}"⟩
  | none => throw ⟨"RFC 7517, 4.1", "the key has no \"kty\""⟩

/-! ## The members of every key -/

/-- A member that is a string where it is there. -/
def stringAt (own : Json) (name : String) (rule : String) : Result (Option String) := match own.get? name with
  | none => .ok none
  | some (.string own) => .ok (some own)
  | some _ => .error ⟨rule, s!"\"{name}\" is no string"⟩

/-- A member that is a URI where it is there, one with a scheme (see RFC 3986, 3). -/
def uriAt (own : Json) (name : String) (rule : String) : Result (Option String) := do
  let found ← stringAt own name rule
  if found.any fun one => (uriScheme? one).isNone || !hasUriCharacters one then throw ⟨rule, s!"\"{name}\" is no URI"⟩
  return found

/-- Whether certificates are a chain: "This MAY be followed by additional certificates, with each subsequent certificate being the one used to certify the previous one" (RFC 7517, 4.7; RFC 7515, 4.1.6). -/
def isChain : List Pkix.Certificate → Bool
  | own :: next :: more => own.issuer == next.subject && isChain (next :: more) && match publicKeyOf next.key, signatureAlgorithmOf own.outerAlgorithm with
    | some (.ok key), some (.ok algorithm) => verifies {} key algorithm own.signed own.signature
    | _, _ => false
  | _ => true

/-- The certificates of "x5c": "a JSON array of certificate value strings. Each string in the array is a base64-encoded (Section 4 of [RFC4648] -- not base64url-encoded) DER [ITU.X690.1994] PKIX certificate value"
(RFC 7517, 4.7; RFC 7515, 4.1.6), each signed with the key of the one behind it. -/
def certificatesOf (own : Json) : Result (List Pkix.Certificate) := match own.get? "x5c" with
  | none => .ok []
  | some (.array []) => .error ⟨"RFC 7517, 4.7", "the chain has no certificate"⟩
  | some (.array all) => do
    let all ← all.mapM fun one => match one.text.bind (base64.decode ·) with
      | some octets => Pkix.Certificate.read octets
      | none => throw ⟨"RFC 7517, 4.7", "a certificate is no base64"⟩
    if isChain all then return all else throw ⟨"RFC 7517, 4.7", "a certificate is not signed with the key of the next one"⟩
  | some _ => .error ⟨"RFC 7517, 4.7", "\"x5c\" is no array"⟩

/-- A digest of a certificate, of so many octets (RFC 7517, 4.8 and 4.9; RFC 7515, 4.1.7 and 4.1.8). -/
def thumbprintOf (own : Json) (name : String) (length : Nat) : Result (Option ByteArray) := do
  let some written ← stringAt own name "RFC 7517, 4.8" | return none
  match octetsOf written with
  | some octets => if octets.size = length then return some octets else throw ⟨"RFC 7517, 4.8", s!"\"{name}\" has {octets.size} octets"⟩
  | none => throw ⟨"RFC 7517, 4.8", s!"\"{name}\" is no base64url"⟩

/-- What the operations of "key_ops" and the use of "use" say together: "if both are used, the information they convey MUST be consistent" (RFC 7517, 4.3). Signatures and codes are "sig", and what encrypts, wraps or agrees is
"enc" (RFC 7517, 4.2). -/
def isConsistent (use : String) (operations : List KeyOperation) : Bool :=
  let isSignature (one : KeyOperation) : Bool := one = .sign || one = .verify
  let isKnown (one : KeyOperation) : Bool := match one with | .other _ => false | _ => true
  if use == "sig" then operations.all fun one => !isKnown one || isSignature one
  else if use == "enc" then operations.all fun one => !isKnown one || !isSignature one else true

/-- Whether one public key is another: the same numbers or octets, whatever else a certificate says of its use. -/
def samePublicKey (a b : PublicKey) : Bool := match a, b with
  | .rsa _ a, .rsa _ b => a == b
  | .ec _ c p, .ec _ d q => c == d && (match c.domain? with
    | some domain => (domain.decode p).isSome && domain.decode p == domain.decode q
    | none => p == q)
  | .dsa _ a, .dsa _ b => a = b
  | .dh _ a, .dh _ b | .dhKeyAgreement _ a, .dhKeyAgreement _ b => a = b
  | a, b => (octetsOfPublic a).isSome && octetsOfPublic a == octetsOfPublic b || (setOfPublic a).isSome && setOfPublic a == setOfPublic b

/-- What is wrong between a key and the certificate beside it: "The key in the first certificate MUST match the public key represented by other members of the JWK"; "If other members are present, the contents of those members
MUST be semantically consistent with the related fields in the first certificate. For instance, if the "use" member is present, then it MUST correspond to the usage that is specified in the certificate, when it includes this
information. Similarly, if the "alg" member is present, it MUST correspond to the algorithm specified in the certificate" (RFC 7517, 4.6 and 4.7). -/
def wrongCertificate? (material : Material) (use algorithm : Option String) (certificate : Pkix.Certificate) : Option Fault :=
  match publicKeyOf certificate.key, material.public? with
  | some (.ok key), some own =>
    if !samePublicKey key own then some ⟨"RFC 7517, 4.7", "the first certificate is for another key"⟩
    else if (algorithm.bind ofName).any (!·.isForKey key) then some ⟨"RFC 7517, 4.6", "\"alg\" is no algorithm for the certificate's key"⟩
    else
      let signs := certificate.keyUsage.map fun uses => uses.any fun one => [KeyUse.digitalSignature, .nonRepudiation, .keyCertSign, .cRLSign].contains one
      let encrypts := certificate.keyUsage.map fun uses => uses.any fun one => [KeyUse.keyEncipherment, .dataEncipherment, .keyAgreement].contains one
      if use == some "sig" && signs == some false || use == some "enc" && encrypts == some false then some ⟨"RFC 7517, 4.6", "\"use\" is another one than the certificate's"⟩ else none
  | some (.error why), _ => some why
  | _, _ => some ⟨"RFC 7517, 4.7", "the first certificate is for no key of this kind"⟩

/-- A key from its object. "The member names within a JWK MUST be unique; JWK parsers MUST either reject JWKs with duplicate member names or use a JSON parser that returns only the lexically last duplicate member name": this
one refuses them. "Additional members can be present in the JWK; if not understood by implementations encountering them, they MUST be ignored" (RFC 7517, 4). -/
def WebKey.of (own : Json) (rule : KeyRule := {}) : Result WebKey := do
  match own with
  | .object _ => pure ()
  | _ => throw ⟨"RFC 7517, 4", "a key is an object"⟩
  if !own.hasOneOfEach then throw ⟨"RFC 7517, 4", "a member is there twice"⟩
  let material ← materialOf own rule
  let use ← stringAt own "use" "RFC 7517, 4.2"
  let operations ← match own.get? "key_ops" with
    | none => pure none
    | some (.array all) => match all.mapM Json.text with
      -- "Duplicate key operation values MUST NOT be present in the array" (RFC 7517, 4.3).
      | some names => if names.eraseDups.length = names.length then pure (some (names.map KeyOperation.ofName)) else throw ⟨"RFC 7517, 4.3", "an operation is there twice"⟩
      | none => throw ⟨"RFC 7517, 4.3", "an operation is no string"⟩
    | some _ => throw ⟨"RFC 7517, 4.3", "\"key_ops\" is no array"⟩
  if let (some use, some operations) := (use, operations) then
    if !isConsistent use operations then throw ⟨"RFC 7517, 4.3", "\"use\" and \"key_ops\" say different things"⟩
  let algorithm ← stringAt own "alg" "RFC 7517, 4.4"
  let certificates ← certificatesOf own
  if let first :: _ := certificates then
    if let some why := wrongCertificate? material use algorithm first then throw why
  let (thumbprint, thumbprint256) := (← thumbprintOf own "x5t" 20, ← thumbprintOf own "x5t#S256" 32)
  if let first :: _ := certificates then
    if thumbprint.any (· != Hash.sha1.digest first.encoded) || thumbprint256.any (· != Hash.sha256.digest first.encoded) then throw ⟨"RFC 7517, 4.8", "the thumbprint is that of another certificate"⟩
  let isExtractable ← match own.get? "ext" with
    | none => pure none
    | some (.bool own) => pure (some own)
    | some _ => throw ⟨"RFC 7517, 4", "\"ext\" is no boolean"⟩
  return { material, use, operations, algorithm, isExtractable, id := ← stringAt own "kid" "RFC 7517, 4.5", certificatesAt := ← uriAt own "x5u" "RFC 7517, 4.6", certificates, thumbprint, thumbprint256 }

/-- A key from its text. -/
def WebKey.read (own : String) (rule : KeyRule := {}) : Result WebKey := match Json.read own with
  | some own => WebKey.of own rule
  | none => .error ⟨"RFC 7517, 4", "this is no JSON"⟩

/-- The keys of a JWK Set: "The JSON object MUST have a "keys" member, with its value being an array of JWKs. […] Implementations SHOULD ignore JWKs within a JWK Set that use "kty" (key type) values that are not understood by
them, that are missing required members, or for which values are out of the supported ranges" (RFC 7517, 5). Each comes with why it is none. -/
def webKeySet (own : String) (rule : KeyRule := {}) : Result (List (Result WebKey)) := match Json.read own with
  | some own => if !own.hasOneOfEach then .error ⟨"RFC 7517, 5", "a member is there twice"⟩ else match own.get? "keys" with
    | some (.array all) => .ok (all.map (WebKey.of · rule))
    | _ => .error ⟨"RFC 7517, 5", "there is no array \"keys\""⟩
  | none => .error ⟨"RFC 7517, 5", "this is no JSON"⟩

/-- Whether a key may do something: what "use" and "key_ops" say, where they say anything (RFC 7517, 4.2 and 4.3). -/
def WebKey.allows (own : WebKey) (operation : KeyOperation) : Bool :=
  own.operations.all (·.contains operation) && own.use.all fun use => isConsistent use [operation]

/-- Whether a key may make signatures or codes with an algorithm: it is for no other one, and for signing where it says what it is for: "If the "key_ops" field is present, it MUST include "sign" when creating an ECDSA signature" (RFC 8812, 3.2). -/
def WebKey.canSign (own : WebKey) (algorithm : String) : Bool := own.algorithm.all (· == algorithm) && own.allows .sign
/-- And whether it may check those of an algorithm: "it MUST include "verify" when verifying an ECDSA signature" (RFC 8812, 3.2). -/
def WebKey.canVerify (own : WebKey) (algorithm : String) : Bool := own.algorithm.all (· == algorithm) && own.allows .verify

/-! ## Writing -/

/-- The members of a public key by its type (RFC 7518, 6; RFC 8037, 2; RFC 9964, 3), or `none` for a key that JOSE has no type for. -/
def publicMembers (own : PublicKey) : Option (List (String × Json)) := match own with
  | .rsa _ key => some [("kty", .string "RSA"), ("n", numberMember key.n), ("e", numberMember key.e)]
  | .ec _ parameters point => do
    let name ← curveName parameters
    guard (curves.any (·.1 == name))
    let domain ← parameters.domain?
    let .affine x y ← domain.decode point | none
    return [("kty", .string "EC"), ("crv", .string name), ("x", octetsMember (domain.field.encode x)), ("y", octetsMember (domain.field.encode y))]
  | own => match octetsOfPublic own, setOfPublic own with
    | some (name, octets), _ => some [("kty", .string "OKP"), ("crv", .string name), ("x", octetsMember octets)]
    | _, some (name, octets) => some [("kty", .string "AKP"), ("alg", .string name), ("pub", octetsMember octets)]
    | _, _ => none

/-- The members that a private key has besides. "If the producer includes any of the other private key parameters, then all of the others MUST be present, with the exception of "oth", which MUST only be present when more than two
prime factors were used" (RFC 7518, 6.3.2). -/
def privateMembers (own : PrivateKey) : Option (List (String × Json)) := match own with
  | .rsa _ _ d (.exponent ..) => some [("d", numberMember d)]
  | .rsa _ _ d (.crt p q dP dQ qInv others) => some ([("d", numberMember d), ("p", numberMember p), ("q", numberMember q), ("dp", numberMember dP), ("dq", numberMember dQ), ("qi", numberMember qInv)] ++
      if others.isEmpty then [] else [("oth", .array (others.map fun (r, d, t) => .object [("r", numberMember r), ("d", numberMember d), ("t", numberMember t)]))])
  | .ec _ _ key => some [("d", octetsMember key.octets)]
  | own => match octetsOfPrivate own, secretOf own with
    | some (_, octets), _ => some [("d", octetsMember octets)]
    | _, some octets => some [("priv", octetsMember octets)]
    | _, _ => none

def Material.members : Material → Option (List (String × Json))
  | .publicKey own => publicMembers own
  | .privateKey own half => do return (← publicMembers half) ++ (← privateMembers own)
  | .symmetric own => some [("kty", .string "oct"), ("k", octetsMember own)]

def KeyOperation.name : KeyOperation → String
  | .other own => own
  | own => ((keyOperations.find? (·.2 = own)).map (·.1)).getD ""

/-- A key as an object. -/
def WebKey.write (own : WebKey) : Option Json := do
  let members ← own.material.members
  let text (name : String) (value : Option String) : List (String × Json) := (value.map fun value => (name, Json.string value)).toList
  let hasAlgorithm := members.any (·.1 == "alg")
  return .object (members ++ text "use" own.use ++ (own.operations.map fun all => ("key_ops", Json.array (all.map fun one => .string one.name))).toList ++ (if hasAlgorithm then [] else text "alg" own.algorithm) ++
    text "kid" own.id ++ text "x5u" own.certificatesAt ++ (if own.certificates.isEmpty then [] else [("x5c", .array (own.certificates.map fun one => .string (base64.encode one.encoded)))]) ++
    text "x5t" (own.thumbprint.map base64urlOf) ++ text "x5t#S256" (own.thumbprint256.map base64urlOf) ++ (own.isExtractable.map fun own => ("ext", Json.bool own)).toList)

/-- What a thumbprint of a key is the digest of (RFC 7638, 3): "a JSON object […] containing only the required members of a JWK representing the key and with no whitespace or line breaks before or after any syntactic elements and with
the required members ordered lexicographically by the Unicode […] code points of the member names". These are "crv", "kty", "x" and "y", or "e", "kty" and "n", or "k" and "kty" (3.2), "crv", "kty" and "x" of an octet key pair
(RFC 8037, 2), and "alg", "kty" and "pub" of an AKP key (RFC 9964, 6). That of a private key is that of its public key (3.2.1), and "a key need not be in JWK format to create a JWK Thumbprint of it" (RFC 7638, 3.5). None of these members has
a character that JSON escapes, and none is a number or an object (3.3): `Json.sorted` is ready for those. -/
def Material.thumbprintInput (own : Material) : Option String := do
  let members ← match own.public? with
    | some own => publicMembers own
    | none => own.members
  return (Json.object members).sorted.write

/-- The thumbprint: "Hash the octets of the UTF-8 representation of this JSON object with a cryptographic hash function H", which "must be chosen by an application" (RFC 7638, 3 and 3.4). As "kid" it stands in base64url. -/
def Material.thumbprint (own : Material) (hash : Hash) : Option ByteArray := own.thumbprintInput.map fun written => hash.digest written.toUTF8

end Crypto.Jose
