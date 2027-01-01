import Crypto.Lattice.Bits
import Crypto.Lattice.MlDsa
import Crypto.Lattice.MlKem
import Crypto.Run.Request

/-! # ML-KEM and ML-DSA -/

namespace Crypto.Run

open Protocol (Json)
open Request

/-- What a request asks of ML-KEM with the parameter set that it names. -/
def withKem (r : Json) (f : MlKem.Params → Answer) : Answer := do
  match ← string r "set" with
  | "ML-KEM-512" => f MlKem.mlKem512
  | "ML-KEM-768" => f MlKem.mlKem768
  | "ML-KEM-1024" => f MlKem.mlKem1024
  | other => throw s!"no parameter set `{other}`"

/-- The key pair of the random d and z, which are one string in a seed (FIPS 203, 3.3 and 7.1). -/
def kemKeyPair (r : Json) : Answer := withKem r fun P => do
  match MlKem.keyGen P (← bytes r "d") (← bytes r "z") with
  | some (ek, dk) => return .obj [("ek", Json.ofHex ek), ("dk", Json.ofHex dk)]
  | none => return failed "a seed of another length"

def kemEncapsulate (r : Json) : Answer := withKem r fun P => do
  match MlKem.encaps P (← bytes r "ek") (← bytes r "m") with
  | some (secret, ciphertext) => return .obj [("secret", Json.ofHex secret), ("ciphertext", Json.ofHex ciphertext)]
  | none => return failed "an encapsulation key that does not pass the checks"

/-- With the decapsulation key, or with the d and z that make it. -/
def kemDecapsulate (r : Json) : Answer := withKem r fun P => do
  let ciphertext ← bytes r "ciphertext"
  let dk ← (if (r.field? "dk").isSome then return some (← bytes r "dk")
    else return (MlKem.keyGen P (← bytes r "d") (← bytes r "z")).map (·.2) : Except String (Option ByteArray))
  return value? "secret" (dk.bind (MlKem.decaps P · ciphertext)) "a key or a ciphertext that does not pass the checks"

/-- Whether a key passes the checks (FIPS 203, 7.2 and 7.3). -/
def kemCheck (r : Json) : Answer := withKem r fun P => do
  if (r.field? "ek").isSome then return .obj [("valid", .bool (MlKem.isEncapsulationKey P (← bytes r "ek")))]
  return .obj [("valid", .bool (MlKem.isDecapsulationKey P (← bytes r "dk")))]

/-- What a request asks of ML-DSA with the parameter set that it names. -/
def withDsa (r : Json) (f : MlDsa.Params → Answer) : Answer := do
  match ← string r "set" with
  | "ML-DSA-44" => f MlDsa.mlDsa44
  | "ML-DSA-65" => f MlDsa.mlDsa65
  | "ML-DSA-87" => f MlDsa.mlDsa87
  | other => throw s!"no parameter set `{other}`"

/-- The key pair of a seed ξ. -/
def dsaKeyPair (r : Json) : Answer := withDsa r fun P => do
  match MlDsa.keyGen P (← bytes r "seed") with
  | some (pk, sk) => return .obj [("pk", Json.ofHex pk), ("sk", Json.ofHex sk)]
  | none => return failed "a seed of another length"

/-- What a request signs or verifies: a message representative μ (FIPS 204, Algorithm 7, step 6), a formatted message M', or a message
with its context, as the μ that it has for a key with the digest `tr`. `none` for a context that is too long. -/
def dsaRepresentative (r : Json) (tr : ByteArray) : Except String (Option ByteArray) := do
  if (r.field? "mu").isSome then return some (← bytes r "mu")
  if (r.field? "formatted message").isSome then return some (MlDsa.representative tr (← bytes r "formatted message"))
  let context ← bytes r "context"
  let message ← bytes r "message"
  return if context.size ≤ 255 then some (MlDsa.representative tr (MlDsa.header context ++ message)) else none

/-- A signature by a private key, or by the one that a seed makes. -/
def dsaSign (r : Json) : Answer := withDsa r fun P => do
  let rnd ← bytes r "rnd"
  let sk ← (if (r.field? "sk").isSome then return some (← bytes r "sk")
    else return (MlDsa.keyGen P (← bytes r "seed")).map (·.2) : Except String (Option ByteArray))
  let some sk := sk | return failed "a seed of another length"
  if (r.field? "message").isSome then
    return value? "signature" (MlDsa.sign P sk (← bytes r "message") (← bytes r "context") rnd) "no signature"
  match MlDsa.Secret.decode P sk with
  | none => return failed "a malformed private key"
  | some secret =>
    let mu ← dsaRepresentative r secret.tr
    return value? "signature" (mu.bind fun mu => MlDsa.signRepresentative P secret mu rnd) "no signature"

def dsaVerify (r : Json) : Answer := withDsa r fun P => do
  let pk ← bytes r "pk"
  let signature ← bytes r "signature"
  if (r.field? "message").isSome then
    return .obj [("valid", .bool (MlDsa.verify P pk (← bytes r "message") (← bytes r "context") signature))]
  let mu ← dsaRepresentative r (MlDsa.H pk 64)
  return .obj [("valid", .bool (mu.any fun mu => MlDsa.verifyRepresentative P pk mu signature))]

/-- The message representative for a public key. -/
def dsaMu (r : Json) : Answer := do
  return value? "mu" (← dsaRepresentative r (MlDsa.H (← bytes r "pk") 64)) "a context of more than 255 bytes"

/-- The bits of a string of bytes and the bytes of these bits, and a number with so many bits and the number of these (FIPS 203, Algorithms 3 and 4; FIPS 204, Algorithms 9, 10, 12 and 13). -/
def latticeBits (r : Json) : Answer := do
  let own ← bytes r "bytes"
  let (n, count) := (← nat r "number", ← nat r "bits")
  let text (bits : List Bool) : Json := .str (String.ofList (bits.map fun bit => if bit then '1' else '0'))
  let (ofBytes, ofNumber) := (Lattice.bytesToBits own, Lattice.integerToBits n count)
  return .obj [("bits of the bytes", text ofBytes), ("bytes again", .ofHex (Lattice.bitsToBytes ofBytes)), ("bits of the number", text ofNumber), ("number again", .num (Lattice.bitsToInteger ofNumber))]

/-- MontgomeryReduce (FIPS 204, Algorithm 49). -/
def montgomery (r : Json) : Answer := do return .obj [("r", .num (MlDsa.montgomeryReduce (← r.get "a" Json.int?)))]

end Crypto.Run
