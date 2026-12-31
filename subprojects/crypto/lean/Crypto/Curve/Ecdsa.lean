import Crypto.Curve.Ecdh
import Crypto.Curve.Nonce

/-!
# ECDSA

FIPS 186-5, 6.4: signatures with the curves' groups. The number `k` that deterministic ECDSA computes is in `Crypto.Curve.Nonce`. Numbers modulo
n are elements of `Field c.n`, whose inverses do not need n to be known as prime; the theorems about signatures do.
-/

namespace Crypto

instance (c : Curve) : NeZero c.n := ⟨by have := c.one_lt; omega⟩

namespace Ecdsa

/-- How many bits the order has, len(n). -/
def nlen (c : Curve) : Nat := bitsOf c.n

/-- The number of the leftmost len(n) bits of a string of bytes (`leftmostBits`), for the order of this curve. -/
def leftmost (c : Curve) (bytes : ByteArray) : Nat := leftmostBits c.n bytes

/-- The integer e of a message's digest (FIPS 186-5, 6.4.1, step 2). -/
def digestNumber (c : Curve) (hash : Hash) (message : ByteArray) : Nat := leftmost c (hash.digest message)

/-- A signature (r, s) of the number `e` of a digest with the private key `d` and the number `k` (FIPS 186-5, 6.4.1, steps 3
to 12). `none` when `d` or `k` is not from 1 to n - 1, or when r or s is 0: the standard draws another k then, and for
deterministic ECDSA it fails (step 11). -/
def signNumber (c : Curve) (e d k : Nat) : Option (Nat × Nat) :=
  if 0 < d ∧ d < c.n ∧ 0 < k ∧ k < c.n then
    match (Point.base c).mul k with
    | .infinity => none
    | .affine x _ _ =>
      let r := x.val % c.n
      let s : Field c.n := (k : Field c.n)⁻¹ * ((e : Field c.n) + (r : Field c.n) * (d : Field c.n))
      if r = 0 ∨ s = 0 then none else some (r, s.val)
  else none

/-- A signature of a message (FIPS 186-5, 6.4.1). -/
def sign (c : Curve) (hash : Hash) (d k : Nat) (message : ByteArray) : Option (Nat × Nat) :=
  signNumber c (digestNumber c hash message) d k

/-- Whether (r, s) is a signature of the number `e` of a digest by the public key Q (FIPS 186-5, 6.4.2, steps 1 and 4 to 9). -/
def verifyNumber (c : Curve) (e : Nat) (q : Point c) (r s : Nat) : Bool :=
  if 0 < r ∧ r < c.n ∧ 0 < s ∧ s < c.n then
    let w := (s : Field c.n)⁻¹
    let u := ((e : Field c.n) * w).val
    let v := ((r : Field c.n) * w).val
    match (Point.base c).mul u + q.mul v with
    | .infinity => false
    | .affine x _ _ => x.val % c.n == r
  else false

/-- Whether (r, s) is a signature of a message by the public key Q (FIPS 186-5, 6.4.2). -/
def verify (c : Curve) (hash : Hash) (q : Point c) (message : ByteArray) (r s : Nat) : Bool :=
  verifyNumber c (digestNumber c hash message) q r s

/-- Whether (r, s) is a signature that `sign` gives with the private key `d` for some `k` (spec 063 FR14). There is one `k` that
it can be: k = s⁻¹ (e + r d) mod n. -/
def isSignature (c : Curve) (hash : Hash) (d : Nat) (message : ByteArray) (r s : Nat) : Bool :=
  if 0 < s ∧ s < c.n then
    let k : Field c.n := (s : Field c.n)⁻¹ * ((digestNumber c hash message : Field c.n) + (r : Field c.n) * (d : Field c.n))
    sign c hash d k.val message == some (r, s)
  else false

/-! ## Deterministic ECDSA -/

/-- The number k of deterministic ECDSA for a private key and a message (`deterministicNumber`), by the order of this curve. -/
def deterministicNonce (c : Curve) (hash : Hash) (d : Nat) (message : ByteArray) (fuel : Nat := 2 ^ 64) : Option Nat :=
  deterministicNumber c.n hash d message fuel

/-- A signature of deterministic ECDSA (FIPS 186-5, 6.4.1 with A.3.3). -/
def signDeterministic (c : Curve) (hash : Hash) (d : Nat) (message : ByteArray) : Option (Nat × Nat) :=
  (deterministicNonce c hash d message).bind fun k => sign c hash d k message

/-! ## Encodings of signatures -/

/-- r and s one after the other (`writeP1363`), by the order of this curve. -/
def encodeP1363 (c : Curve) (rs : Nat × Nat) : ByteArray := writeP1363 c.n rs

/-- r and s from that encoding (`readP1363`). -/
def decodeP1363 (c : Curve) (bytes : ByteArray) : Option (Nat × Nat) := readP1363 c.n bytes

end Ecdsa

end Crypto
