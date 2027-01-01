import Crypto.Kdf.Hkdf
import Crypto.Curve.Ed448
import Crypto.Curve.Gen.Brainpool
import Crypto.Curve.Gen.Fips186
import Crypto.Curve.Gen.OpenSsl
import Crypto.Curve.Gen.Sec2
import Crypto.Curve.Gen.Sec2V1
import Crypto.Curve.Gen.Sm2
import Crypto.Curve.Gen.Sp800186
import Crypto.Curve.Gen.Wtls
import Crypto.Curve.General
import Crypto.Run.Request

/-!
# Curves of any parameters: points, keys, ECDH and ECDSA

What `Crypto.Run.Curves` asks of the three curves of Web Crypto, for every other curve that a text prints or that OpenSSL has by name (spec 063 FR19), and Ed448. A curve that nobody has is
`unsupported` by its name (spec 063 FR18).
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Ec

/-- The curves by the names that their texts give them, and those of OpenSSL by its own. It has all of these, 20 more of ANSI X9.62's, which nobody can read for
free, and the two of RFC 2409, which prints them without n. -/
def allCurves : List (String × Domain) :=
  ([Sp800186.curves, Fips186.curves, Sec2.curves, Sec2V1.curves, Brainpool.curves, Sm2.curves, Wtls.curves].flatten.map fun own => (own.name, own.domain)) ++ OpenSsl.curves

/-- A curve by its name, or by its object identifier in numbers with a point between them, as OpenSSL has it. -/
def curveNamed (name : String) : Option Domain :=
  let ofId := (OpenSsl.identifiers.find? fun (_, id) => ".".intercalate (id.map toString) == name).map (·.1)
  allCurves.lookup (ofId.getD name)

/-- What runs on the curve that a request names. -/
def withDomain (r : Json) (run : Domain → Answer) : Answer := do
  let name ← string r "curve"
  match curveNamed name with
  | some own => run own
  | none => return Protocol.unsupported s!"curve {name}"

/-- A number in hexadecimal digits, without zeros in front. -/
def ofNumber (n : Nat) : Json := .str (String.ofList (Nat.toDigits 16 n))

/-- A number from hexadecimal digits, which come in pairs. -/
def number (r : Json) (name : String) : Except String Nat := return toNatBE (← bytes r name)

/-- The public key of a request: a point in `public` as its string of bytes, or its coordinates in `x` and `y`, whether it is one of the curve or not. -/
def pointOf (T : Domain) (r : Json) : Except String (Option Ec.Point) := do
  if (r.field? "public").isSome then return T.decode (← bytes r "public")
  return some (.affine (← number r "x") (← number r "y"))

def shownPoint : Ec.Point → Json
  | .infinity => .obj [("infinity", .bool true)]
  | .affine x y => .obj [("x", ofNumber x), ("y", ofNumber y)]

/-- The public key of a private key (see SEC 1, 3.2.1). -/
def domainPublicKey (r : Json) : Answer := withDomain r fun T => do
  match T.publicKey (← number r "d") with
  | some own => return shownPoint own
  | none => return failed "no private key"

/-- Whether a public key is valid, by the full check (see SEC 1, 3.2.2.1), or with `partial` by the one without the multiple by n (see SEC 1, 3.2.3.1). -/
def domainCheck (r : Json) : Answer := withDomain r fun T => do
  let isValid := if flag r "partial" then T.isPublicKeyInPart else T.isPublicKey
  return .obj [("valid", .bool ((← pointOf T r).any isValid))]

/-- The point of a string of bytes (see SEC 1, 2.3.4), which with `hybrid` can have the third form of X9.62. -/
def domainDecode (r : Json) : Answer := withDomain r fun T => do
  match T.decode (← bytes r "public") (allowHybrid := flag r "hybrid") with
  | some own => return shownPoint own
  | none => return failed "no point"

/-- The strings of bytes of a point (see SEC 1, 2.3.3), in each of the three forms that Node's `ECDH.convertKey` has: `public` can be in any of them. -/
def domainEncode (r : Json) : Answer := withDomain r fun T => do
  let own ← if (r.field? "public").isSome then pure (T.decode (← bytes r "public") (allowHybrid := true)) else pointOf T r
  match own with
  | some own => return .obj [("uncompressed", .ofHex (T.encode .uncompressed own)), ("compressed", .ofHex (T.encode .compressed own)), ("hybrid", .ofHex (T.encode .hybrid own))]
  | none => return failed "no point"

/-- The parameters of a curve (see SEC 1, 3.1.1 and 3.1.2), with the coefficients and coordinates as strings of bytes. -/
def domainOf (r : Json) : Answer := withDomain r fun T => do
  let element (n : Nat) : Json := .ofHex (T.field.encode n)
  let field := match T.field with
    | .prime p => p
    | .binary _ f => f
  return .obj [("field", ofNumber field), ("a", element T.a), ("b", element T.b), ("gx", element T.gx), ("gy", element T.gy), ("n", ofNumber T.n), ("h", ofNumber T.h)]

/-- The shared secret of ECDH, with a public key that has to be valid: the primitive with the cofactor (see SEC 1, 3.3.2; SP 800-56A, 5.7.1.2), or with `plain` the one without it (see SEC 1, 3.3.1). -/
def domainEcdh (r : Json) : Answer := withDomain r fun T => do
  let d ← number r "d"
  let some own ← pointOf T r | return failed "no point"
  if !T.isPublicKey own then return failed "no valid public key"
  return value? "secret" (T.agree d own (cofactor := !flag r "plain")) "the point at infinity"

def shownSignature : Option (Nat × Nat) → Json
  | some (r, s) => .obj [("r", ofNumber r), ("s", ofNumber s)]
  | none => failed "no signature"

/-- The hash functions that signatures take, by name. -/
def signatureHash (r : Json) : Except String Hash := do
  match ← string r "hash" with
  | "SHAKE128" => return .shake128_256
  | "SHAKE256" => return .shake256_512
  | _ => return (← hash r).1

/-- The Ephemeral Unified Model with the other side's public key in the request, if that is there (SP 800-56A, 6.1.2.2): the secret itself, or with a `hash` what HKDF makes of it in `length` octets with `info`. -/
def domainEphemeral (r : Json) : Answer := withDomain r fun T => do
  let theirs ← if (r.field? "public").isSome || (r.field? "x").isSome then pointOf T r else pure none
  let method : ByteArray → Option ByteArray ← if (r.field? "hash").isSome then do
      let (own, info, length) := (← signatureHash r, ← bytes r "info", ← nat r "length")
      pure fun z => Hkdf.derive own z .empty info length
    else pure some
  return value? "secret" (T.ephemeralUnified (← number r "d") (fun _ => theirs) method) "no secret"

/-- The number of the digest of a request: of `message` with its hash function, or the digest that `digest` is. -/
def digestIn (n : Nat) (r : Json) : Except String Nat := do
  if (r.field? "digest").isSome then return Crypto.Ecdsa.leftmostBits n (← bytes r "digest")
  return Crypto.Ecdsa.leftmostBits n ((← signatureHash r).digest (← bytes r "message"))

def domainSign (r : Json) : Answer := withDomain r fun T => do
  return shownSignature (Ec.Ecdsa.signNumber T (← digestIn T.n r) (← number r "d") (← number r "k"))

/-- A signature of deterministic ECDSA, with the number k that it computed. -/
def domainSignDeterministic (r : Json) : Answer := withDomain r fun T => do
  let (h, d, message) := (← signatureHash r, ← number r "d", ← bytes r "message")
  match Crypto.Ecdsa.deterministicNumber T.n h d message with
  | none => return failed "no number"
  | some k => match Ec.Ecdsa.sign T h d k message with
    | some (r, s) => return .obj [("k", ofNumber k), ("r", ofNumber r), ("s", ofNumber s)]
    | none => return failed "no signature"

/-- Whether a signature, as r and s or in the encoding of IEEE 1363, is one of a message by a public key that is one. -/
def domainVerify (r : Json) : Answer := withDomain r fun T => do
  let some own ← pointOf T r | return .obj [("valid", .bool false)]
  let rs ← if (r.field? "signature").isSome then pure (Crypto.Ecdsa.readP1363 T.n (← bytes r "signature")) else pure (some (← number r "r", ← number r "s"))
  let e ← digestIn T.n r
  return .obj [("valid", .bool (T.isPublicKey own && rs.any fun (rr, ss) => Ec.Ecdsa.verifyNumber T e own rr ss))]

/-! ## Ed448 -/

def ed448PublicKey (r : Json) : Answer := do
  return value? "public" (Ed448.publicKey (← bytes r "private")) "a key of another length"

/-- The context of a request, which is empty where it has none (see RFC 8032, 5.2). -/
def contextOfEd448 (r : Json) : Except String ByteArray := do
  if (r.field? "context").isSome then bytes r "context" else return .empty

def ed448Sign (r : Json) : Answer := do
  return value? "signature" (Ed448.sign (← bytes r "private") (← bytes r "message") (← contextOfEd448 r) (flag r "hashed")) "a key or context of another length"

/-- Whether a signature is one, by the equation with the cofactor, or without it for `strict` (see RFC 8032, 5.2.7, step 3). -/
def ed448Verify (r : Json) : Answer := do
  return .obj [("valid", .bool (Ed448.verify (← bytes r "public") (← bytes r "message") (← bytes r "signature") (← contextOfEd448 r) (!flag r "strict") (flag r "hashed")))]

/-- Whether bytes are a public key of Ed448: a point that decodes (see RFC 8032, 5.2.3). -/
def ed448Check (r : Json) : Answer := do
  return .obj [("valid", .bool (Ed448.decode (← bytes r "public")).isSome)]

/-- What there is to ask of all curves and not of the three alone, and of Ed448. -/
def ofAllCurves : List (String × (Json → Answer)) :=
  [("ecdh ephemeral", domainEphemeral), ("ec domain", domainOf), ("ec encode", domainEncode), ("ed448 public key", ed448PublicKey), ("ed448 sign", ed448Sign), ("ed448 verify", ed448Verify), ("ed448 check", ed448Check)]

end Crypto.Run
