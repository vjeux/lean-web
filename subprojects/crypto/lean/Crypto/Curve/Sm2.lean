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

/-- Z_A: the hash of who signs, by an identifier of less than 2^13 bytes, of the curve and of the public key (GB/T 32918.2, 5.5). [GB/T 32918.2: Part 2, 5.5/1; Part 2, A.1/7, 8; GB/T 32918.5: Part 5, A.1/7] -/
def identity (T : Domain) (hash : Hash) (id : ByteArray) (q : Point) : Option ByteArray :=
  match q with
  | .infinity => none
  | .affine x y =>
    if id.size < 2 ^ 13 then
      let F := T.field
      -- [GB/T 32918.2: Part 2, 5.5/2, 4, 5; Part 2, A.1/9; Part 2, A.2/23 to 25; Part 2, A.3/21 to 23; GB/T 32918.5: Part 5, A.1/8; Part 5, A.2/18 to 20]
      some (hash.digest (ofNatBE 2 (8 * id.size) ++ id ++ [T.a, T.b, T.gx, T.gy, x, y].foldl (fun bytes n => bytes ++ F.encode n) .empty))
    else none

/-- The number e of a message (GB/T 32918.2, 6.1, steps A1 and A2, and 7.1, steps B3 and B4). -/
def number (T : Domain) (hash : Hash) (id : ByteArray) (q : Point) (message : ByteArray) : Option Nat :=
  -- [GB/T 32918.2: Part 2, 5.1/7, 8; Part 2, 6.1/4 to 6; Part 2, 7.1/5 to 7; Part 2, A.2/27 to 31; Part 2, A.3/25 to 29; GB/T 32918.5: Part 5, A.2/22 to 25]
  (identity T hash id q).map fun z => toNatBE (hash.digest (z ++ message))

/-- A signature of the number e with the private key d and the number k (GB/T 32918.2, 6.1, steps A3 to A7), or `none` where another k is drawn. -/
def signNumber (T : Domain) (e d k : Nat) : Option (Nat × Nat) :=
  -- [GB/T 32918.2: Part 2, 6.1/7]
  if 0 < d ∧ d < T.n - 1 ∧ 0 < k ∧ k < T.n then
    -- [GB/T 32918.2: Part 2, 6.1/8; Part 2, A.2/34 to 38, 41, 42; Part 2, A.3/32 to 36, 39, 40; GB/T 32918.5: Part 5, A.2/28 to 31, 34]
    match T.mul k T.base, Number.inverse (1 + d) T.n with
    | .affine x _, some inverse =>
      -- [GB/T 32918.2: Part 2, 6.1/8 to 10; Part 2, A.2/39, 40; Part 2, A.3/37, 38; GB/T 32918.5: Part 5, A.2/32, 33]
      let r := (e + x) % T.n
      -- [GB/T 32918.2: Part 2, 6.1/11; Part 2, A.2/43, 44; Part 2, A.3/41, 42; GB/T 32918.5: Part 5, A.2/35]
      let s := inverse * (k + (T.n - r * d % T.n)) % T.n
      -- [GB/T 32918.2: Part 2, 6.1/10, 11; Part 2, A.2/45 to 49; Part 2, A.3/43 to 46; GB/T 32918.5: Part 5, A.2/36 to 39]
      if r = 0 ∨ r + k = T.n ∨ s = 0 then none else some (r, s)
    | _, _ => none
  else none

/-- Whether (r, s) is a signature of the number e by the public key P (GB/T 32918.2, 7.1). -/
def verifyNumber (T : Domain) (e : Nat) (q : Point) (r s : Nat) : Bool :=
  -- [GB/T 32918.2: Part 2, 7.1/9; Part 2, A.2/52, 53; Part 2, A.3/50, 51; GB/T 32918.5: Part 5, A.2/43, 44]
  let t := (r + s) % T.n
  -- [GB/T 32918.2: Part 2, 7.1/3, 4, 9]
  if 0 < r ∧ r < T.n ∧ 0 < s ∧ s < T.n ∧ t ≠ 0 then
    -- [GB/T 32918.2: Part 2, 7.1/10; Part 2, A.2/54 to 68; Part 2, A.3/52 to 66; GB/T 32918.5: Part 5, A.2/45 to 57]
    match T.add (T.mul s T.base) (T.mul t q) with
    | .infinity => false
    -- [GB/T 32918.2: Part 2, 7.1/11 to 15; Part 2, A.2/69, 70; Part 2, A.3/67, 68; GB/T 32918.5: Part 5, A.2/58, 59]
    | .affine x _ => (e + x) % T.n == r
  -- [GB/T 32918.2: Part 2, 7.1/15]
  else false

/-- A key pair from a generator's numbers: d is from 1 to n - 2, so that 1 + d has an inverse, and the public key is [d]G (see GB/T 32918.1, 6.1). [GB/T 32918.1: Part 1, 6.1/1 to 3, 5] -/
def keyPair (T : Domain) : Draws (Option (Nat × Point)) := Number.keyPair (T.n - 1) (fun n => decide (2 ≤ n)) true T.publicKey

/-- [GB/T 32918.2: Part 2, 6.1/1; Part 2, A.2/3 to 18, 32, 33; Part 2, A.3/3 to 15, 30, 31; GB/T 32918.5: Part 5, A.2/3 to 15, 26, 27] -/
def sign (T : Domain) (hash : Hash) (id : ByteArray) (d k : Nat) (message : ByteArray) : Option (Nat × Nat) := do
  -- [GB/T 32918.2: Part 2, 5.5/3; Part 2, 6.1/14]
  signNumber T (← number T hash id (← T.publicKey d) message) d k

def verify (T : Domain) (hash : Hash) (id : ByteArray) (q : Point) (message : ByteArray) (r s : Nat) : Bool :=
  -- [GB/T 32918.2: Part 2, 5.5/3; Part 2, A.2/51, 52; Part 2, A.3/48, 49; GB/T 32918.5: Part 5, A.2/41, 42]
  (number T hash id q message).any fun e => verifyNumber T e q r s

/-- r and s as strings of bytes, one after the other, each as long as the order of the curve: the text has them as bytes and doesn't say how long they are (GB/T 32918.2, 6.1, step A7). -/
def octetsOf (T : Domain) (signature : Nat × Nat) : ByteArray :=
  let size := Number.ceilDiv (Number.len T.n) 8
  -- [GB/T 32918.2: Part 2, 6.1/12, 13]
  ofNatBE size signature.1 ++ ofNatBE size signature.2

/-- The numbers r and s of such a string, and `none` for one of another length (GB/T 32918.2, 7.1, step B5). -/
def ofOctets? (T : Domain) (signature : ByteArray) : Option (Nat × Nat) :=
  let size := Number.ceilDiv (Number.len T.n) 8
  -- [GB/T 32918.2: Part 2, 7.1/8]
  if signature.size = 2 * size then some (toNatBE (signature.extract 0 size), toNatBE (signature.extract size (2 * size))) else none

end Sm2

end Crypto.Ec
