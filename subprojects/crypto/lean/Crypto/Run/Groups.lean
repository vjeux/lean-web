import Crypto.Curve.Gen.Groups
import Crypto.Dsa.Dsa
import Crypto.Run.AllCurves

/-!
# Groups modulo a prime, asked by a request

A request names a group, `{"group": "modp14"}`, or has its numbers in hexadecimal digits: the prime `p`, the base `g`, and the order `q`, or for PKCS #3 the length `l` of a private value, if there is one.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Group

/-- What is asked of a group, by its name or its numbers. -/
def withGroup (r : Json) (answer : Domain → Answer) : Answer := do
  if (r.field? "group").isNone then return ← answer ⟨← number r "p", ← number r "q", ← number r "g"⟩
  match named? (← string r "group") with
  | some own => answer own.domain
  | none => return failed "no group has this name"

/-- A group that has a name: its numbers, and whether the digits that its text prints are those of its formula. -/
def groupNamed (r : Json) : Answer := do
  match named? (← string r "group") with
  | some own => return .obj [("number", .num own.number), ("p", ofNumber own.p), ("g", ofNumber own.g), ("q", ofNumber own.domain.q), ("holds", .bool own.isRight)]
  | none => return failed "no group has this name"

/-- The public key of a private one (RFC 2631, 2.1.1). -/
def groupPublicKey (r : Json) : Answer := withGroup r fun own => do return .obj [("y", ofNumber (own.publicKey (← number r "x")))]

/-- Whether a public key `y` is valid (SP 800-56A, 5.6.2.3.1), and with a private key `x` in the request the one of that. -/
def groupCheck (r : Json) : Answer := withGroup r fun own => do
  let y ← number r "y"
  let isOf ← if (r.field? "x").isSome then pure (own.publicKey (← number r "x") == y) else pure true
  return .obj [("valid", .bool (own.isPublicKey y && isOf))]

/-- The secret of a private key and another's public key, which has to be valid: by the full check, or with `in part` by its range alone, for a group of a safe prime (SP 800-56A, 5.6.2.3.1, 5.6.2.3.2 and 5.7.1.1). -/
def groupAgreement (r : Json) : Answer := withGroup r fun own => do
  let (x, y) := (← number r "x", ← number r "y")
  if !(if flag r "in part" then isInRange own.p y else own.isPublicKey y) then return failed "no valid public key"
  return value? "secret" (own.agree x y) "no secret"

def pkcs3In (r : Json) : Except String Pkcs3 := do
  if (r.field? "group").isSome then match named? (← string r "group") with
    | some own => return own.pkcs3
    | none => throw "no group has this name"
  return { p := ← number r "p", g := ← number r "g", l := ← if (r.field? "l").isSome then some <$> nat r "l" else pure none }

/-- PKCS #3's first phase (see PKCS #3, 7): the public value of a private one. -/
def pkcs3First (r : Json) : Answer := do return value? "public" ((← pkcs3In r).publicValue (← number r "x")) "no public value"

/-- Its second phase (see PKCS #3, 8): the secret key from the other side's public value. -/
def pkcs3Second (r : Json) : Answer := do return value? "secret" ((← pkcs3In r).secretKey (← number r "x") (← bytes r "public")) "no secret key"

def dsaDomain (r : Json) : Except String Dsa.Domain := return ⟨← number r "p", ← number r "q", ← number r "g"⟩

/-- The public key of a private one (FIPS 186-4, 4.1). -/
def dsaPublicKey (r : Json) : Answer := do
  match Dsa.publicKey (← dsaDomain r) (← number r "x") with
  | some y => return .obj [("y", ofNumber y)]
  | none => return failed "no private key"

/-- Whether r and s are a signature of a message (FIPS 186-4, 4.7). -/
def dsaVerifyNumbers (r : Json) : Answer := do
  return .obj [("valid", .bool (Dsa.verify (← dsaDomain r) (← signatureHash r) (← number r "y") (← bytes r "message") (← number r "r", ← number r "s")))]

def ofGroups : List (String × (Json → Answer)) := [("group", groupNamed), ("group public key", groupPublicKey), ("group check", groupCheck), ("group agreement", groupAgreement), ("pkcs3 public value", pkcs3First), ("pkcs3 secret key", pkcs3Second),
  ("dsa public key", dsaPublicKey), ("dsa verify", dsaVerifyNumbers)]

end Crypto.Run
