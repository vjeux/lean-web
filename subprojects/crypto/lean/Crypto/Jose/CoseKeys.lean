import Crypto.Encoding.Cbor
import Crypto.Jose.Keys

/-!
# Keys of COSE (RFC 9052, 7)

A key as a map of CBOR, which is what an authenticator of Web Authentication gives: with the types OKP, EC2 and Symmetric (RFC 9053, 7), AKP (RFC 9964, 3) and RSA (RFC 8230, 4), and what an algorithm
asks of the key that it is used with.
-/

namespace Crypto.Jose

open Crypto.Asn1 (Result Fault)
open Crypto.Pkix Crypto.Encoding

/-- The operations that a key is for, by their numbers (RFC 9052, 7.1, table 5): "The set of values matches that in [RFC7517] and [W3C.WebCrypto]", with two for codes that JOSE has as signatures. -/
def coseOperations : List (Int × KeyOperation) := [(1, .sign), (2, .verify), (3, .encrypt), (4, .decrypt), (5, .wrapKey), (6, .unwrapKey), (7, .deriveKey), (8, .deriveBits), (9, .other "MAC create"), (10, .other "MAC verify")]

/-- "label = int / tstr" (RFC 9052, 1.5). -/
abbrev Label := Int ⊕ String

def labelOf : Cbor.Item → Option Label
  | .integer own => some (.inl own)
  | .text own => some (.inr own)
  | _ => none

/-- A key with its common parameters (RFC 9052, 7.1, table 4). -/
structure CoseKey where
  material : Material
  id : Option ByteArray := none
  /-- "This parameter is used to restrict the algorithm that is used with the key." -/
  algorithm : Option Label := none
  operations : Option (List Label) := none
  baseIv : Option ByteArray := none
  /-- Whether the point of an EC2 key is there without y: "Compressed point encoding is also supported" (RFC 9053, 7.1.1), and Web Authentication's keys "MUST NOT use the compressed point form" (Web Authentication, 5.8.5). -/
  isCompressed : Bool := false

/-- The names that AKP's parameter sets have as algorithms of COSE (RFC 9964, 8.1.1). -/
def setNumbers : List (Int × String) := [(-48, "ML-DSA-44"), (-49, "ML-DSA-65"), (-50, "ML-DSA-87")]

def bytesAt (own : Cbor.Item) (label : Int) (what : String) : Result ByteArray := match own.get? (.inl label) with
  | some (.bytes own) => .ok own
  | some _ => .error ⟨"RFC 9053, 7", s!"{what} is no byte string"⟩
  | none => .error ⟨"RFC 9053, 7", s!"the key has no {what}"⟩

/-- An EC2 key (RFC 9053, 7.1.1): "For public keys, it is REQUIRED that "crv", "x", and "y" be present in the structure. For private keys, it is REQUIRED that "crv" and "d" be present in the structure", where x and y "can be
recomputed from the required elements". "Leading-zero octets MUST be preserved." With a boolean for y it is the sign bit: "If the sign bit is zero, then encode y as a CBOR false value; otherwise, encode y as a CBOR true value." -/
def ec2Material (own : Cbor.Item) : Result (Material × Bool) := do
  let some (.integer number) := own.get? (.inl (-1)) | throw ⟨"RFC 9053, 7.1.1", "the key has no curve"⟩
  -- "Applications MUST check that the curve and the key type are consistent and reject a key if they are not" (RFC 9053, 7.1).
  let some (_, _, id) := curves.find? (·.2.1 = number) | throw ⟨"RFC 9053, 7.1", s!"the curve {number} is none of this type"⟩
  let parameters := EcParameters.named id
  let some domain := parameters.domain? | throw ⟨"RFC 9053, 7.1", s!"the curve {number} is not here"⟩
  let size := domain.field.bytes
  let point ← match own.get? (.inl (-2)), own.get? (.inl (-3)) with
    | none, none => pure none
    | _, some (.bytes y) => do
      let x ← bytesAt own (-2) "x"
      if x.size != size || y.size != size then throw ⟨"RFC 9053, 7.1.1", "a coordinate has not the size of the curve's"⟩
      match domain.decode (ByteArray.mk #[4] ++ x ++ y) with
      | some point => pure (some (point, false))
      | none => throw ⟨"RFC 9053, 7.1.1", "the point is not on the curve"⟩
    | some _, none => throw ⟨"RFC 9053, 7.1.1", "the key has no y"⟩
    | _, some y => do
      let some isOdd := y.bool? | throw ⟨"RFC 9053, 7.1.1", "y is neither a byte string nor a boolean"⟩
      let x ← bytesAt own (-2) "x"
      if x.size != size then throw ⟨"RFC 9053, 7.1.1", "a coordinate has not the size of the curve's"⟩
      match domain.decode (ByteArray.mk #[if isOdd then 3 else 2] ++ x) with
      | some point => pure (some (point, true))
      | none => throw ⟨"RFC 9053, 7.1.1", "no point has this x"⟩
  let keyOf (point : Ec.Point) : PublicKey := .ec .any parameters (domain.encode .uncompressed point)
  if (own.get? (.inl (-4))).isNone then match point with
    | some (point, isCompressed) => return (.publicKey (keyOf point), isCompressed)
    | none => throw ⟨"RFC 9053, 7.1.1", "the key has neither a point nor a private key"⟩
  let secret : EcPrivateKey := { octets := ← bytesAt own (-4) "d" }
  let some of := (secret.number? domain).bind domain.publicKey | throw ⟨"RFC 9053, 7.1.1", "the private key has another size, or is no number from 1 to n - 1"⟩
  if point.any (·.1 != of) then throw ⟨"RFC 9053, 7.1.1", "the private key is that of another point"⟩
  return (.privateKey (.ec .any parameters secret) (keyOf of), point.any (·.2))

/-- An octet key pair (RFC 9053, 7.2): "For public keys, it is REQUIRED that "crv" and "x" be present in the structure. For private keys, it is REQUIRED that "crv" and "d" be present in the structure." -/
def okpMaterial (own : Cbor.Item) : Result Material := do
  let some (.integer number) := own.get? (.inl (-1)) | throw ⟨"RFC 9053, 7.2", "the key has no curve"⟩
  let some (name, _, _) := octetCurves.find? (·.2.1 = number) | throw ⟨"RFC 9053, 7.1", s!"the curve {number} is none of this type"⟩
  let given ← match own.get? (.inl (-2)) with
    | none => pure none
    | some _ => do match octetKey name (← bytesAt own (-2) "x") with
      | some key => pure (some key)
      | none => throw ⟨"RFC 9053, 7.2", s!"x is no public key of {name}"⟩
  if (own.get? (.inl (-4))).isNone then match given with
    | some key => return .publicKey key
    | none => throw ⟨"RFC 9053, 7.2", "the key has neither x nor d"⟩
  let some secret := octetPrivateKey name (← bytesAt own (-4) "d") | throw ⟨"RFC 9053, 7.2", s!"d is no private key of {name}"⟩
  let some key := secret.publicKey? | throw ⟨"RFC 9053, 7.2", s!"d is no private key of {name}"⟩
  if given.any fun one => octetsOfPublic one != octetsOfPublic key then throw ⟨"RFC 9053, 7.2", "the private key is that of another public key"⟩
  return .privateKey secret key

/-- An RSA key (RFC 8230, 4): "For public keys, the fields 'n' and 'e' MUST be present. All other fields defined in the following table below MUST be absent"; "For private keys with two primes, the fields 'other', 'r_i', 'd_i', and
't_i' MUST be absent; all other fields MUST be present"; and with more primes the others are an array, "each of the primes is represented as a map containing the fields 'r_i', 'd_i', and 't_i'". Each number is a byte string with
"the minimum number of octets needed to represent the value". An authenticator gives the first two only, `-1` for the modulus and `-2` for the exponent (Web Authentication Level 3, 6.5.1.1). -/
def coseRsaMaterial (own : Cbor.Item) : Result Material := do
  let number (own : Cbor.Item) (label : Int) (what : String) : Result Nat := do
    match numberOfOctets (← bytesAt own label what) {} with
    | some n => return n
    | none => throw ⟨"RFC 8230, 4", s!"{what} has zero octets in front"⟩
  let key : Rsa.PublicKey := ⟨← number own (-1) "n", ← number own (-2) "e"⟩
  if !key.canBeValid then throw ⟨"RFC 8017, 3.1", "no key has this modulus and this exponent"⟩
  if [-10, -11, -12].any fun label => (own.get? (.inl label)).isSome then throw ⟨"RFC 8230, 4", "a field of the other primes stands in the key itself"⟩
  if [-3, -4, -5, -6, -7, -8, -9].all fun label => (own.get? (.inl label)).isNone then return .publicKey (.rsa .any key)
  let others ← match own.get? (.inl (-9)) with
    | none => pure []
    | some (.array []) => throw ⟨"RFC 8230, 4", "`other` is there and empty"⟩
    | some (.array all) => all.mapM fun one => do return (← number one (-10) "r_i", ← number one (-11) "d_i", ← number one (-12) "t_i")
    | some _ => throw ⟨"RFC 8230, 4", "`other` is no array"⟩
  let d ← number own (-3) "d"
  let secret : Rsa.PrivateKey := .crt (← number own (-4) "p") (← number own (-5) "q") (← number own (-6) "dP") (← number own (-7) "dQ") (← number own (-8) "qInv") others
  if secret.modulus != key.n then throw ⟨"RFC 8230, 4", "the modulus is not the product of the primes"⟩
  if !secret.isConsistent key.e d then throw ⟨"RFC 8017, 3.2", "an exponent or a coefficient is not the one of its prime"⟩
  return .privateKey (.rsa .any key.e d secret) (.rsa .any key)

/-- The name of the parameter set that an AKP key has in its "alg". In COSE they have numbers and no names (RFC 9964, 8.1.1). -/
def setOfLabel : Label → Option String
  | .inl number => setNumbers.lookup number
  | .inr _ => none

/-- A key from its item: "The element "kty" is a required element in a COSE_Key map" (RFC 9052, 7), of the types of RFC 9053, 7, table 17, and RFC 9964, 8.1.2: 1 OKP, 2 EC2, 4 Symmetric, 7 AKP, and 3 RSA. -/
def CoseKey.of (own : Cbor.Item) : Result CoseKey := do
  match own with
  | .map all => if all.any fun (label, _) => (labelOf label).isNone then throw ⟨"RFC 9052, 1.5", "a label is neither a number nor a text"⟩
  | _ => throw ⟨"RFC 9052, 7", "a key is a map"⟩
  -- "Applications MUST NOT parse and process messages with the same label used twice as a key in a single map" (RFC 9052, 9).
  if !own.isValid then throw ⟨"RFC 9052, 9", "a label is there twice"⟩
  let algorithm ← match own.get? (.inl 3) with
    | none => pure none
    | some value => match labelOf value with
      | some label => pure (some label)
      | none => throw ⟨"RFC 9052, 7.1", "the algorithm is neither a number nor a text"⟩
  let (material, isCompressed) ← match own.get? (.inl 1) with
    | some (.integer 1) => do pure (← okpMaterial own, false)
    | some (.integer 2) => ec2Material own
    | some (.integer 3) => do pure (← coseRsaMaterial own, false)
    -- "For symmetric keys, it is REQUIRED that "k" be present in the structure" (RFC 9053, 7.3).
    | some (.integer 4) => do pure (.symmetric (← bytesAt own (-1) "k"), false)
    | some (.integer 7) => do pure (← algorithmMaterial (algorithm.bind setOfLabel) (bytesAt own (-1) "pub") ((own.get? (.inl (-2))).map fun _ => bytesAt own (-2) "priv"), false)
    | some _ => throw ⟨"RFC 9053, 7", "the type of the key is none of these"⟩
    | none => throw ⟨"RFC 9052, 7", "the key has no type"⟩
  let operations ← match own.get? (.inl 4) with
    | none => pure none
    -- "? 4 => [+ (tstr / int) ]" (RFC 9052, 7): at least one.
    | some (.array []) => throw ⟨"RFC 9052, 7", "the list of operations is empty"⟩
    | some (.array all) => match all.mapM labelOf with
      | some all => pure (some all)
      | none => throw ⟨"RFC 9052, 7", "an operation is neither a number nor a text"⟩
    | some _ => throw ⟨"RFC 9052, 7", "the operations are no array"⟩
  let bytes? (label : Int) (what : String) : Result (Option ByteArray) := match own.get? (.inl label) with
    | none => .ok none
    | some _ => some <$> bytesAt own label what
  return { material, id := ← bytes? 2 "kid", algorithm, operations, baseIv := ← bytes? 5 "Base IV", isCompressed }

/-- A key from its bytes, all of them. -/
def CoseKey.read (own : ByteArray) : Result CoseKey := match Cbor.decode own with
  | some own => CoseKey.of own
  | none => .error ⟨"RFC 8949, 3", "this is no CBOR"⟩

/-- The keys of a COSE_KeySet: "A COSE Key Set MUST have at least one element in the array", and "If one element in a COSE Key Set is either malformed or uses a key that is not understood by an application, that key is ignored,
and the other keys are processed normally" (RFC 9052, 7). Each comes with why it is none. -/
def coseKeySet (own : ByteArray) : Result (List (Result CoseKey)) := match Cbor.decode own with
  | some (.array []) => .error ⟨"RFC 9052, 7", "a set has at least one key"⟩
  | some (.array all) => .ok (all.map CoseKey.of)
  | _ => .error ⟨"RFC 9052, 7", "this is no array"⟩

/-- Whether a key may be used with an algorithm for one of COSE's operations: "If this parameter is present in the key structure, the application MUST verify that this algorithm matches the algorithm for which the key is being
used" (RFC 9052, 7.1), and "If the "key_ops" field is present, it MUST include "sign" when creating an ECDSA signature" and ""verify" when verifying" one (RFC 9053, 2.1 and 2.2). -/
def CoseKey.allows (own : CoseKey) (algorithm : Int) (operation : Int) : Bool :=
  own.algorithm.all (· == .inl algorithm) && own.operations.all fun all => all.contains (.inl operation) || ((coseOperations.lookup operation).any fun one => all.contains (.inr one.name))

/-- Whether something is a signature of a message by a key and an algorithm of COSE. -/
def CoseKey.verifies (own : CoseKey) (algorithm : Int) (message signature : ByteArray) : Bool :=
  own.allows algorithm 2 && (ofNumber algorithm).any fun one => one.verifies own.material.verificationKey message signature

/-- A signature or a code of a message by a key and an algorithm of COSE, which the key has to allow. `random` is what the algorithm draws. -/
def CoseKey.sign (own : CoseKey) (algorithm : Int) (message : ByteArray) (random : ByteArray := .empty) : Option ByteArray := do
  guard (own.allows algorithm 1)
  (← ofNumber algorithm).sign (← own.material.signingKey?) message random

/-- Whether a key is one that a credential of Web Authentication can have: a public one with an algorithm and no other parameter that it need not have (see Web Authentication Level 3, 6.5.1), of the type that the algorithm is for, whose point on an elliptic
curve is there with both coordinates, and on the curve that Web Authentication ties to the algorithm where COSE leaves it open (see Web Authentication Level 3, 5.8.5). Of an algorithm that is not here only the first is known. -/
def CoseKey.isForCredentials (own : CoseKey) : Bool :=
  match own.material, own.algorithm with
  | .publicKey key, some (.inl number) =>
    let curve : Option String := match key with
      | .ec _ parameters _ => curveName parameters
      | key => (octetsOfPublic key).map (·.1)
    own.id.isNone && own.operations.isNone && own.baseIv.isNone && !own.isCompressed && (ofNumber number).all (·.isForKey key)
      && (([(-7, "P-256"), (-35, "P-384"), (-36, "P-521"), (-8, "Ed25519")] : List (Int × String)).lookup number).all fun name => curve == some name
  | _, _ => false

/-! ## Writing -/

/-- The parameters of a public key by its type, without the common ones. -/
def coseMembers (own : PublicKey) : Option (List (Cbor.Item × Cbor.Item)) := match own with
  | .rsa _ key => some [(.integer 1, .integer 3), (.integer (-1), .bytes (ofNatBE (Rsa.byteLength key.n) key.n)), (.integer (-2), .bytes (ofNatBE (Rsa.byteLength key.e) key.e))]
  | .ec _ parameters point => do
    let (_, number, _) ← curves.find? fun (name, _) => curveName parameters == some name
    let domain ← parameters.domain?
    let .affine x y ← domain.decode point | none
    return [(.integer 1, .integer 2), (.integer (-1), .integer number), (.integer (-2), .bytes (domain.field.encode x)), (.integer (-3), .bytes (domain.field.encode y))]
  | own => match octetsOfPublic own, setOfPublic own with
    | some (name, octets), _ => do
      let (_, number, _) ← octetCurves.find? (·.1 == name)
      return [(.integer 1, .integer 1), (.integer (-1), .integer number), (.integer (-2), .bytes octets)]
    | _, some (name, octets) => do
      let (number, _) ← setNumbers.find? (·.2 == name)
      return [(.integer 1, .integer 7), (.integer 3, .integer number), (.integer (-1), .bytes octets)]
    | _, _ => none

/-- A public key as a map, with its algorithm: what an authenticator gives for a new credential, "using the CTAP2 canonical CBOR encoding form" (Web Authentication Level 3, 6.5.1). -/
def writeCoseKey (own : PublicKey) (algorithm : Option Int := none) : Option ByteArray := do
  let members ← coseMembers own
  let own := if members.any fun (label, _) => match label with | .integer 3 => true | _ => false then members else members ++ (algorithm.map fun own => (Cbor.Item.integer 3, Cbor.Item.integer own)).toList
  Cbor.encode (.map own) .majorFirst

end Crypto.Jose
