import Crypto.Curve.Gen.Sp800186
import Crypto.Curve.Shapes
import Crypto.Hash.Sha3

/-!
# Ed448

Ed448 of RFC 8032 over the curve edwards448, whose numbers are those that SP 800-186 prints; RFC 7748 has the same. Points are pairs of coordinates below p, and
sums are done in the coordinates of RFC 8032, 5.2.4. Ed448ph, which signs a digest, is left out (spec 063 DEC-3).
-/

namespace Crypto.Ed448

open Crypto.Ec

/-- The curve: "a" is 1, "d" is -39081, and the cofactor 4, whose logarithm is "c" (see RFC 8032, 5.2, table 2). -/
def curve : Edwards := Sp800186.edwards448.domain

def p : Nat := curve.p
def L : Nat := curve.n

/-- dom4(x, y) (see RFC 8032, 2): "The octet string "SigEd448" || octet(x) || octet(OLEN(y)) || y, where x is in range 0-255 and y is an octet string of at most 255 octets." The flag is 0 for Ed448 and 1 for Ed448ph. -/
def dom4 (context : ByteArray) (isHashed : Bool := false) : ByteArray := (("SigEd448".toUTF8.push (if isHashed then 1 else 0)).push context.size.toUInt8) ++ context

/-- 114 octets of SHAKE256, which is H without its prefix (see RFC 8032, 5.2, table 2). -/
def shake (own : ByteArray) : ByteArray := Sha3.shake256 own (8 * 114)

/-- PH: 64 octets of SHAKE256 of the message for Ed448ph, and the message itself for Ed448 (see RFC 8032, 5.2, table 2). -/
def preHash (isHashed : Bool) (message : ByteArray) : ByteArray := if isHashed then Sha3.shake256 message (8 * 64) else message

/-- "First, encode the y-coordinate as a little-endian string of 57 octets. The final octet is always zero. To form the encoding of the point, copy the least significant bit of the x-coordinate to
the most significant bit of the final octet." (see RFC 8032, 5.2.2) -/
def encode (q : Nat × Nat) : ByteArray := ofNatLE 57 (q.2 + 2 ^ 455 * (q.1 % 2))

/-- The point of 57 octets (see RFC 8032, 5.2.3). Step 1: "Bit 455 of this number is the least significant bit of the x-coordinate, and denote this value x_0. The y-coordinate is recovered simply by
clearing this bit. If the resulting value is >= p, decoding fails." Steps 2 and 3: the candidate root is "x = u^3 v (u^5 v^3)^((p-3)/4)", and "If v * x^2 = u, the recovered x-coordinate is x.
Otherwise, no square root exists, and the decoding fails." Step 4: "If x = 0, and x_0 = 1, decoding fails. Otherwise, if x_0 != x mod 2, set x <-- p - x." -/
def decode (bytes : ByteArray) : Option (Nat × Nat) := do
  guard (bytes.size = 57)
  let n := toNatLE bytes
  let (y, x0) := (n % 2 ^ 455, n / 2 ^ 455)
  guard (y < p)
  let F := curve.field
  let (u, v) := (F.sub (F.square y) 1, F.sub (F.mul curve.d (F.square y)) 1)
  let (cube, fifth) := (F.mul (F.square u) u, F.mul (F.square (F.square u)) u)
  let x := F.mul (F.mul cube v) (Nat.powMod (F.mul fifth (F.mul (F.square v) v)) ((p - 3) / 4) p)
  guard (F.mul v (F.square x) = u)
  guard (!(x = 0 && x0 = 1))
  return (if x0 = x % 2 then x else p - x, y)

/-- "Prune the buffer: The two least significant bits of the first octet are cleared, all eight bits the last octet are cleared, and the highest bit of the second to last octet is set. […] Interpret
the buffer as the little-endian integer, forming a secret scalar s." (see RFC 8032, 5.2.5, steps 2 and 3) -/
def secretScalar (h : ByteArray) : Nat :=
  toNatLE (tabulate 57 fun i => if i = 0 then h[0]! &&& 252 else if i = 55 then h[55]! ||| 128 else if i = 56 then 0 else h[i]!)

def mulBase (k : Nat) : Nat × Nat := curve.mul k curve.base

/-- The public key of a private key, which "is 57 octets" (see RFC 8032, 5.2.5). -/
def publicKey (secret : ByteArray) : Option ByteArray := if secret.size = 57 then some (encode (mulBase (secretScalar (shake secret)))) else none

/-- A signature (see RFC 8032, 5.2.6) with "context C of at most 255 octets"; "the default is empty string" (see RFC 8032, 5.2). Step 2 has r, 3 R, 4 k, and 5 "S = (r + k * s) mod L"; the signature is R and
S behind each other. `none` when the key or the context has another length. -/
def sign (secret message : ByteArray) (context : ByteArray := .empty) (isHashed : Bool := false) : Option ByteArray :=
  if secret.size = 57 ∧ context.size ≤ 255 then
    let (message, dom) := (preHash isHashed message, dom4 context isHashed)
    let h := shake secret
    let s := secretScalar h
    let A := encode (mulBase s)
    let r := toNatLE (shake (dom ++ h.extract 57 114 ++ message))
    let R := encode (mulBase (r % L))
    let k := toNatLE (shake (dom ++ R ++ A ++ message))
    some (R ++ ofNatLE 57 ((r + k * s) % L))
  else none

/-- Whether a signature is one of a message by a public key (see RFC 8032, 5.2.7). Step 1: "first split the signature into two 57-octet halves. Decode the first half as a point R, and the second half as an
integer S, in the range 0 <= s < L. Decode the public key A as point A'. If any of the decodings fail (including S being out of range), the signature is invalid." Step 3: "Check the group equation
[4][S]B = [4]R + [4][k]A'. It's sufficient, but not required, to instead check [S]B = R + [k]A'", which `isCofactored := false` does. -/
def verify (key message signature : ByteArray) (context : ByteArray := .empty) (isCofactored : Bool := true) (isHashed : Bool := false) : Bool :=
  if signature.size = 114 ∧ context.size ≤ 255 then
    let half := signature.extract 0 57
    let S := toNatLE (signature.extract 57 114)
    match decode half, decode key with
    | some R, some A =>
      let k := toNatLE (shake (dom4 context isHashed ++ half ++ key ++ preHash isHashed message))
      let (left, right) := (mulBase S, curve.add R (curve.mul k A))
      decide (S < L) && if isCofactored then curve.mul 4 left == curve.mul 4 right else left == right
    | _, _ => false
  else false

end Crypto.Ed448
