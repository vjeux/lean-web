import Crypto.Hash.Xof
import Crypto.Kdf.Hkdf
import Crypto.Kdf.Pbkdf2
import Crypto.Mac.Poly1305
import Crypto.Run.Request

/-! # Hash functions, message authentication codes and key derivation -/

namespace Crypto.Run

open Protocol (Json)
open Request

/-- The digest of a message, or of its first `length` bits. -/
def digest (r : Json) : Answer := do
  -- A hash function by its object identifier, a list of numbers.
  if let some oid := (r.field? "oid").bind Json.arr? then
    let message ← bytes r "message"
    return value? "digest" ((Hash.identifiers.lookup (oid.filterMap Json.nat?)).map (·.digest message)) "no function with this identifier"
  let (h, onBits) ← hash r
  let message ← bytes r "message"
  let length ← lengthOf r message
  return value "digest" (if (nat? r "length").isSome then onBits message length else h.digest message)

/-- Lengths of pieces that are `whole` together: these, the last one over and over, and what is left at the end. -/
def cutInto (whole : Nat) (lengths : List Nat) : List Nat := go (whole + 1) whole lengths
where
  go : (fuel : Nat) → (left : Nat) → List Nat → List Nat
    | 0, _, _ => []
    | _, 0, _ => []
    | _, left, [] => [left]
    | fuel + 1, left, n :: more => if n = 0 then 0 :: go fuel left more else min n left :: go fuel (left - n) (if more.isEmpty then [n] else more)

/-- An extendable-output function by its name: of a message, how many bits of output, and how many bits of the message. -/
def xofOf (r : Json) : Except String (ByteArray → Nat → Nat → ByteArray) := do
  match ← string r "function" with
  | "SHAKE128" => return fun m bits length => Sha3.shake128 m bits length
  | "SHAKE256" => return fun m bits length => Sha3.shake256 m bits length
  | "RawSHAKE128" => return fun m bits length => Sha3.rawShake 168 m bits length
  | "RawSHAKE256" => return fun m bits length => Sha3.rawShake 136 m bits length
  | other => throw s!"no function `{other}`"

/-- An output of SHAKE. With `pieces`, a list of lengths, the message is absorbed and the output squeezed in pieces as long as that, the last one over and over (FIPS 203, 4.1; FIPS 204, 3.7). -/
def xof (r : Json) : Answer := do
  let message ← bytes r "message"
  if let some lengths := (r.field? "pieces").bind Json.arr? then
    let lengths := lengths.filterMap Json.nat?
    let wanted := (← nat r "bits") / 8
    -- An empty message has an octet in some files, for which the length says that it is none.
    let message := message.extract 0 ((← lengthOf r message) / 8)
    let start ← match ← string r "function" with
      | "SHAKE128" => pure Sha3.Xof.init128
      | "SHAKE256" => pure Sha3.Xof.init256
      | other => throw s!"no function `{other}`"
    return value "output" (start.inPieces ((cutInto message.size lengths).foldl (fun (at_, all) n => (at_ + n, all ++ [message.extract at_ (at_ + n)])) (0, [])).2 (cutInto wanted lengths))
  return value "output" ((← xofOf r) message (← nat r "bits") (← lengthOf r message))

/-- The checkpoint after a seed in the tests of pseudorandomly generated messages (SHAVS, 6.4; SHA3VS, 6.2.3). -/
def digestChain (r : Json) : Answer := do
  let (h, _) ← hash r
  let seed ← bytes r "seed"
  let mut (a, b, c) := (seed, seed, seed)
  if (← string r "hash").startsWith "SHA3" then
    for _ in [0 : 1000] do c := h.digest c
  else
    for _ in [0 : 1000] do (a, b, c) := (b, c, h.digest (a ++ b ++ c))
  return value "digest" c

/-- The same for extendable-output functions (SHA3VS, 6.3.3): each message is the first 128 bits of the output before it,
whose last 16 bits say how long the next one is. -/
def xofChain (r : Json) : Answer := do
  let f ← xofOf r
  let least ← nat r "least"
  let range := (← nat r "most") - least + 1
  let mut output ← bytes r "seed"
  let mut size ← nat r "size"
  for _ in [0 : 1000] do
    output := f (output.extract 0 16 ++ zeros (16 - output.size)) (8 * size) 128
    size := least + toNatBE (output.extract (output.size - 2) output.size) % range
  return value "output" output

/-- The code of a text, whole or the first `bits` bits of it. -/
def macOf (r : Json) : Except String (Option ByteArray) := do
  let (h, key, text) := ((← hash r).1, ← bytes r "key", ← bytes r "text")
  return match nat? r "bits" with
    | none => some (hmac h key text)
    | some bits => (hmacTruncated h bits key text).map Bits.bytes

def mac (r : Json) : Answer := return value? "mac" (← macOf r) "the code has fewer bits"

/-- Whether a code is the one of a text. -/
def macVerify (r : Json) : Answer := do
  return .obj [("valid", .bool ((← macOf r) == some (← bytes r "mac")))]

def hkdf (r : Json) : Answer := do
  let key := Hkdf.derive (← hash r).1 (← bytes r "ikm") (← bytes r "salt") (← bytes r "info") (← nat r "size")
  return value? "key" key "too long"

/-- HKDF-Extract and HKDF-Expand by themselves. -/
def hkdfExtract (r : Json) : Answer := do
  return value "key" (Hkdf.extract (← hash r).1 (← bytes r "salt") (← bytes r "ikm"))
@[inherit_doc hkdfExtract] def hkdfExpand (r : Json) : Answer := do
  return value? "key" (Hkdf.expand (← hash r).1 (← bytes r "ikm") (← bytes r "info") (← nat r "size")) "too long"

def poly1305 (r : Json) : Answer := do
  return value? "mac" (Poly1305.mac (← bytes r "key") (← bytes r "message")) "no key of 32 bytes"

/-- The two steps of HKDF apart: one key is extracted, and expanded for each of the `uses`. -/
def hkdfSteps (r : Json) : Answer := do
  let (h, _) ← hash r
  let prk := Hkdf.extract h (← bytes r "salt") (← bytes r "ikm")
  let uses ← r.get "uses" Json.arr?
  let keys ← uses.mapM fun use => return Hkdf.expand h prk (← bytes use "info") (← nat use "size")
  return match keys.mapM id with
    | some keys => .obj [("keys", .arr (keys.map Json.ofHex))]
    | none => failed "too long"

def pbkdf2 (r : Json) : Answer := do
  let key := Pbkdf2.derive (← hash r).1 (← bytes r "password") (← bytes r "salt") (← nat r "iterations") (← nat r "size")
  return value? "key" key "too long, or no iterations, or no length"

end Crypto.Run
