import Crypto.Curve.General
import Crypto.Hash.Function
import Crypto.Number.Secrets

/-!
# SM2's signatures

GB/T 32918.2, with the hash function as an argument: the text has SM3, and its first examples stand on other curves than the one of GB/T 32918.5 that TLS and Node use. Who signs has an identifier, which is
hashed with the public key and the curve in front of the message.
-/

namespace Crypto.Ec

namespace Sm2

/-- Z_A: the hash of who signs, by an identifier of less than 2^13 bytes, of the curve and of the public key (GB/T 32918.2, 5.5). -/
def identity (T : Domain) (hash : Hash) (id : ByteArray) (q : Point) : Option ByteArray :=
  match q with
  | .infinity => none
  | .affine x y =>
    if id.size < 2 ^ 13 then
      let F := T.field
      some (hash.digest (ofNatBE 2 (8 * id.size) ++ id ++ [T.a, T.b, T.gx, T.gy, x, y].foldl (fun bytes n => bytes ++ F.encode n) .empty))
    else none

/-- The number e of a message (GB/T 32918.2, 6.1, steps A1 and A2, and 7.1, steps B3 and B4). -/
def number (T : Domain) (hash : Hash) (id : ByteArray) (q : Point) (message : ByteArray) : Option Nat :=
  (identity T hash id q).map fun z => toNatBE (hash.digest (z ++ message))

/-- A signature of the number e with the private key d and the number k (GB/T 32918.2, 6.1, steps A3 to A7), or `none` where another k is drawn. -/
def signNumber (T : Domain) (e d k : Nat) : Option (Nat × Nat) :=
  if 0 < d ∧ d < T.n - 1 ∧ 0 < k ∧ k < T.n then
    match T.mul k T.base, Number.inverse (1 + d) T.n with
    | .affine x _, some inverse =>
      let r := (e + x) % T.n
      let s := inverse * (k + (T.n - r * d % T.n)) % T.n
      if r = 0 ∨ r + k = T.n ∨ s = 0 then none else some (r, s)
    | _, _ => none
  else none

/-- Whether (r, s) is a signature of the number e by the public key P (GB/T 32918.2, 7.1). -/
def verifyNumber (T : Domain) (e : Nat) (q : Point) (r s : Nat) : Bool :=
  let t := (r + s) % T.n
  if 0 < r ∧ r < T.n ∧ 0 < s ∧ s < T.n ∧ t ≠ 0 then
    match T.add (T.mul s T.base) (T.mul t q) with
    | .infinity => false
    | .affine x _ => (e + x) % T.n == r
  else false

/-- A key pair from a generator's numbers: d is from 1 to n - 2, so that 1 + d has an inverse, and the public key is [d]G (see GB/T 32918.1, 6.1). -/
def keyPair (T : Domain) : Draws (Option (Nat × Point)) := Number.keyPair (T.n - 1) (fun n => decide (2 ≤ n)) true T.publicKey

def sign (T : Domain) (hash : Hash) (id : ByteArray) (d k : Nat) (message : ByteArray) : Option (Nat × Nat) := do
  signNumber T (← number T hash id (← T.publicKey d) message) d k

def verify (T : Domain) (hash : Hash) (id : ByteArray) (q : Point) (message : ByteArray) (r s : Nat) : Bool :=
  (number T hash id q message).any fun e => verifyNumber T e q r s

end Sm2

end Crypto.Ec
