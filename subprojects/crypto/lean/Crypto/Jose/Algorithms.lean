import Crypto.Curve.EcdsaNist
import Crypto.Mac.Hmac
import Crypto.Pkix.WriteKeys

/-!
# Signature algorithms by the names of JOSE and COSE

What a value of "alg" names in JSON Web Signature (RFC 7518, 3; RFC 8037, 3.1; RFC 8812, 3; RFC 9864, 2; RFC 9964, 5) and what a number does in COSE (RFC 8230, 2; RFC 8812, 2; RFC 9053, 2; RFC 9864, 2; RFC 9964, 8.1.1), with what each of them asks of its key and
of the form of a signature. Both name the same algorithms with other limits: "The COSE algorithm registrations for ECDSA are polymorphic, since they do not specify the curve used. […] (The corresponding JOSE registrations in
[RFC7518] are fully specified.)" (RFC 9864, 2.1).
-/

namespace Crypto.Jose

open Crypto.Pkix

/-- An algorithm of signatures or codes. -/
inductive Algorithm where
  | hmac (hash : Hash)
  | rsaPkcs1 (hash : Rsa.DigestAlgorithm)
  | rsaPss (hash : Rsa.DigestAlgorithm)
  /-- With the curves that it is for. -/
  | ecdsa (hash : Hash) (curves : List String)
  | ed25519
  | ed448
  /-- "The EdDSA variant used is determined by the subtype of the key" (RFC 8037, 3.1). -/
  | edDsa
  | mlDsa (set : MlDsa.Params)
  /-- "An Unsecured JWS uses the "alg" value "none"" (RFC 7518, 3.6). -/
  | none

/-- The three curves that ECDSA has in both: "This document defines ECDSA as working only with the curves P-256, P-384, and P-521" (RFC 9053, 2.1). -/
def nistCurves : List String := ["P-256", "P-384", "P-521"]

/-- The names in "alg" (RFC 7518, 3.1; RFC 8037, 3.1; RFC 8812, 4.3; RFC 9864, 2.2; RFC 9964, 8.1.4), and the numbers of COSE (RFC 8230, 2; RFC 8812, 2 and 3.2; RFC 9053, 2.1 and 2.2; RFC 9864, 2.1 and 2.2; RFC 9964, 8.1.1).
"[T]he secp256k1 curve MUST be used only with the "ES256K" algorithm identifier and not any others, including not with the COSE "ES256" identifier" (RFC 8812, 3.3). An algorithm that one of the two has alone has
no name in the other. -/
def algorithms : List (Option String × Option Int × Algorithm) := [
  (some "HS256", Option.none, .hmac .sha256), (some "HS384", Option.none, .hmac .sha384), (some "HS512", Option.none, .hmac .sha512),
  (some "RS256", some (-257), .rsaPkcs1 .sha256), (some "RS384", some (-258), .rsaPkcs1 .sha384), (some "RS512", some (-259), .rsaPkcs1 .sha512), (Option.none, some (-65535), .rsaPkcs1 .sha1),
  (some "PS256", some (-37), .rsaPss .sha256), (some "PS384", some (-38), .rsaPss .sha384), (some "PS512", some (-39), .rsaPss .sha512),
  (some "ES256K", some (-47), .ecdsa .sha256 ["secp256k1"]), (some "ES256", Option.none, .ecdsa .sha256 ["P-256"]), (some "ES384", Option.none, .ecdsa .sha384 ["P-384"]), (some "ES512", Option.none, .ecdsa .sha512 ["P-521"]),
  (Option.none, some (-7), .ecdsa .sha256 nistCurves), (Option.none, some (-35), .ecdsa .sha384 nistCurves), (Option.none, some (-36), .ecdsa .sha512 nistCurves),
  (some "EdDSA", some (-8), .edDsa), (some "none", Option.none, .none),
  (Option.none, some (-9), .ecdsa .sha256 ["P-256"]), (Option.none, some (-51), .ecdsa .sha384 ["P-384"]), (Option.none, some (-52), .ecdsa .sha512 ["P-521"]),
  (Option.none, some (-265), .ecdsa .sha256 ["brainpoolP256r1"]), (Option.none, some (-266), .ecdsa .sha384 ["brainpoolP320r1"]), (Option.none, some (-267), .ecdsa .sha384 ["brainpoolP384r1"]),
  (Option.none, some (-268), .ecdsa .sha512 ["brainpoolP512r1"]),
  (some "Ed25519", some (-19), .ed25519), (some "Ed448", some (-53), .ed448),
  (some "ML-DSA-44", some (-48), .mlDsa MlDsa.mlDsa44), (some "ML-DSA-65", some (-49), .mlDsa MlDsa.mlDsa65), (some "ML-DSA-87", some (-50), .mlDsa MlDsa.mlDsa87)]

/-- The algorithm of a value of "alg": "a case-sensitive ASCII string" (RFC 7515, 4.1.1). -/
def ofName (own : String) : Option Algorithm := (algorithms.find? (·.1 == some own)).map (·.2.2)
/-- The algorithm of a number in COSE. -/
def ofNumber (own : Int) : Option Algorithm := (algorithms.find? (·.2.1 == some own)).map (·.2.2)

/-! ## Curves -/

/-- The curves by their name in "crv" (RFC 7518, 6.2.1.1; RFC 8812, 4.4), and by their number in COSE (RFC 9053, 7.1, table 18; RFC 8812, 4.2), with the identifier that certificates have. -/
def curves : List (String × Int × List Nat) := [("P-256", 1, [1, 2, 840, 10045, 3, 1, 7]), ("P-384", 2, [1, 3, 132, 0, 34]), ("P-521", 3, [1, 3, 132, 0, 35]), ("secp256k1", 8, [1, 3, 132, 0, 10])]

/-- The curves whose keys are strings of octets (RFC 8037, 2 and 3.1; RFC 9053, 7.1), with the size of their keys (RFC 7748, 5; RFC 8032, 5.1.5 and 5.2.5). -/
def octetCurves : List (String × Int × Nat) := [("X25519", 4, 32), ("X448", 5, 56), ("Ed25519", 6, 32), ("Ed448", 7, 57)]

/-- The name of a curve that a key is on, where it is one of `curves` or of RFC 9864's. -/
def curveName (own : EcParameters) : Option String := match own with
  | .named id => match curves.find? (·.2.2 = id) with
    | some (name, _) => some name
    | Option.none => ([([1, 3, 36, 3, 3, 2, 8, 1, 1, 7], "brainpoolP256r1"), ([1, 3, 36, 3, 3, 2, 8, 1, 1, 9], "brainpoolP320r1"), ([1, 3, 36, 3, 3, 2, 8, 1, 1, 11], "brainpoolP384r1"),
        ([1, 3, 36, 3, 3, 2, 8, 1, 1, 13], "brainpoolP512r1")] : List (List Nat × String)).lookup id
  | _ => Option.none

/-! ## Signatures and codes -/

/-- A key that a signature or a code is checked with. -/
inductive Key where
  | symmetric (own : ByteArray)
  | publicKey (own : PublicKey)

/-- r and s "in big-endian order, with each array being […] 32 octets long", or 48 or 66, "in the order R and then S" (RFC 7518, 3.4; RFC 9053, 2.1): as many octets as the order of the curve takes. -/
def pairOctets (domain : Ec.Domain) (rs : Nat × Nat) : ByteArray :=
  let size := Number.ceilDiv (Number.len domain.n) 8
  ofNatBE size rs.1 ++ ofNatBE size rs.2

/-- The two numbers of a signature: "The JWS Signature value MUST be a 64-octet sequence. If it is not a 64-octet sequence, the validation has failed" (RFC 7518, 3.4), with 96 and 132 octets for the other two curves. -/
def pairOf (domain : Ec.Domain) (own : ByteArray) : Option (Nat × Nat) :=
  let size := Number.ceilDiv (Number.len domain.n) 8
  if own.size = 2 * size then some (toNatBE (own.extract 0 size), toNatBE (own.extract size (2 * size))) else Option.none

/-- Whether a modulus has the 2,048 bits that every algorithm with RSA has to have here: "A key of size 2048 bits or larger MUST be used with these algorithms" (RFC 7518, 3.3 and 3.5; RFC 8230, 6.1; RFC 8812, 2). -/
def isLongEnough (n : Nat) : Bool := 2048 ≤ Number.len n

/-- Whether an algorithm can be used with a public key: its type, its curve or its parameter set, and what the key says that it is for. An RSA key in a certificate can be for RSASSA-PSS alone, or for RSAES-OAEP (RFC 4055, 1.2). -/
def Algorithm.isForKey (own : Algorithm) (key : PublicKey) : Bool := match own, key with
  | .rsaPkcs1 _, .rsa .any _ => true
  | .rsaPss _, .rsa .any _ | .rsaPss _, .rsa (.pss Option.none) _ => true
  | .rsaPss hash, .rsa (.pss (some parameters)) _ => parameters.hash.oid == hash.oid && parameters.maskHash.oid == hash.oid && parameters.saltLength ≤ hash.hash.outputSize
  | .ecdsa _ names, .ec .any curve _ => (curveName curve).any names.contains
  | .ed25519, .ed25519 _ | .edDsa, .ed25519 _ | .ed448, .ed448 _ | .edDsa, .ed448 _ => true
  | .mlDsa set, .mlDsa of _ => set.k = of.k
  | _, _ => false

/-- Whether something is the signature or the code of a message by an algorithm and a key: `false` also where the key is not for the algorithm. "A key of the same size as the hash output (for instance, 256 bits for "HS256") or
larger MUST be used" (RFC 7518, 3.2). The salt of RSASSA-PSS "is the same size as the hash function output" (RFC 7518, 3.5), and "The ctx parameter MUST be the empty string for ML-DSA-44, ML-DSA-65, and ML-DSA-87"
(RFC 9964, 5). -/
def Algorithm.verifies (own : Algorithm) (key : Key) (message signature : ByteArray) : Bool :=
  match own, key with
  | .hmac hash, .symmetric key => hash.outputSize ≤ key.size && Crypto.hmac hash key message == signature
  | .rsaPkcs1 hash, .publicKey (.rsa .any key) => isLongEnough key.n && Rsa.pkcs1Verify key hash message signature
  | .rsaPss hash, .publicKey (.rsa .any key) => isLongEnough key.n && Rsa.pssVerify key hash.hash (.mgf1 hash.hash) message signature hash.hash.outputSize
  | .ecdsa hash names, .publicKey (.ec _ curve point) => match curveName curve, curve.domain? with
    | some name, some domain => names.contains name && match domain.decode point, pairOf domain signature with
      | some point, some (r, s) => ecdsaVerify domain point hash message r s
      | _, _ => false
    | _, _ => false
  | .ed25519, .publicKey (.ed25519 key) | .edDsa, .publicKey (.ed25519 key) => Ed25519.verify .rfc key message signature
  | .ed448, .publicKey (.ed448 key) | .edDsa, .publicKey (.ed448 key) => Ed448.verify key message signature
  | .mlDsa set, .publicKey (.mlDsa own key) => set.k = own.k && MlDsa.verify set key message .empty signature
  | _, _ => false

/-- A key that a signature or a code is made with. -/
inductive SigningKey where
  | symmetric (own : ByteArray)
  | privateKey (own : PrivateKey)

/-- The signature or the code of a message, or `none` where the key is not for the algorithm. `random` is what the algorithm draws: the number k of ECDSA, from 1 to n - 1, as octets, the salt of RSASSA-PSS, and the 32 octets
of ML-DSA; the others draw nothing (spec 063 FR14). -/
def Algorithm.sign (own : Algorithm) (key : SigningKey) (message random : ByteArray) : Option ByteArray :=
  match own, key with
  | .hmac hash, .symmetric key => if hash.outputSize ≤ key.size then some (Crypto.hmac hash key message) else Option.none
  | .rsaPkcs1 hash, .privateKey (.rsa .any _ _ key) => if isLongEnough key.modulus then Rsa.pkcs1Sign key hash message else Option.none
  | .rsaPss hash, .privateKey (.rsa .any _ _ key) =>
    if isLongEnough key.modulus && random.size = hash.hash.outputSize then Rsa.pssSign key hash.hash (.mgf1 hash.hash) message random else Option.none
  | .ecdsa hash names, .privateKey (.ec _ curve key) => do
    guard (names.contains (← curveName curve))
    let domain ← curve.domain?
    pairOctets domain <$> Ec.Ecdsa.sign domain hash (← key.number? domain) (toNatBE random) message
  | .ed25519, .privateKey (.ed25519 key) | .edDsa, .privateKey (.ed25519 key) => Ed25519.sign key message
  | .ed448, .privateKey (.ed448 key) | .edDsa, .privateKey (.ed448 key) => Ed448.sign key message
  | .mlDsa set, .privateKey (.mlDsa own key) => do
    guard (set.k = own.k)
    MlDsa.sign set (← key.mlDsa? set).2 message .empty random
  | _, _ => Option.none

end Crypto.Jose
