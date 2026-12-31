import Crypto.HashBased.SlhDsa
import Crypto.Run.Request

/-! # SLH-DSA -/

namespace Crypto.Run

open Protocol (Json)
open Request

/-- What a request asks of SLH-DSA with the parameter set that it names. -/
def withSlh (r : Json) (f : SlhDsa.Params → Answer) : Answer := do
  let name ← string r "set"
  match SlhDsa.sets.lookup name with
  | some (P, _) => f P
  | none => return Protocol.unsupported s!"parameter set {name}"

/-- The key pair of SK.seed, SK.prf and PK.seed. -/
def slhKeyPair (r : Json) : Answer := withSlh r fun P => do
  match SlhDsa.keyGen P (← bytes r "secret") (← bytes r "prf") (← bytes r "seed") with
  | some (pk, sk) => return .obj [("pk", Json.ofHex pk), ("sk", Json.ofHex sk)]
  | none => return failed "a seed of another length"

/-- A signature of a message with its context, or of a formatted message M′; with `random` as addrnd, or by the deterministic variant. -/
def slhSign (r : Json) : Answer := withSlh r fun P => do
  let sk ← bytes r "sk"
  let random := (r.field? "random").bind Json.hex?
  if (r.field? "formatted message").isSome then
    let message ← bytes r "formatted message"
    return value? "signature" ((SlhDsa.PrivateKey.read? P sk).map fun key => SlhDsa.signInternal P message key random) "a private key of another length"
  return value? "signature" (SlhDsa.sign P sk (← bytes r "message") (← bytes r "context") random) "no signature"

def slhVerify (r : Json) : Answer := withSlh r fun P => do
  let pk ← bytes r "pk"
  let signature ← bytes r "signature"
  if (r.field? "formatted message").isSome then
    let message ← bytes r "formatted message"
    return .obj [("valid", .bool ((SlhDsa.PublicKey.read? P pk).any (SlhDsa.verifyInternal P message signature)))]
  return .obj [("valid", .bool (SlhDsa.verify P pk (← bytes r "message") (← bytes r "context") signature))]

/-- Whether a private key passes the check of whoever owns it (FIPS 205, 3.1). -/
def slhCheck (r : Json) : Answer := withSlh r fun P => do
  return .obj [("valid", .bool (SlhDsa.isPrivateKey P (← bytes r "sk")))]

/-- What there is to ask of SLH-DSA. -/
def ofSlhDsa : List (String × (Json → Answer)) :=
  [("slh-dsa key pair", slhKeyPair), ("slh-dsa sign", slhSign), ("slh-dsa verify", slhVerify), ("slh-dsa check", slhCheck)]

end Crypto.Run
