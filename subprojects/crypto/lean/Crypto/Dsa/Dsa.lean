import Crypto.Hash.Function
import Crypto.Number.Modular

/-!
# The Digital Signature Algorithm (FIPS 186-4, 4)

Signatures with a key whose domain parameters are p, q and g. FIPS 186-5 has taken the algorithm out for new signatures, so that this text is the one that says it; certificates, PDFs and Node still
have it (RFC 3279, 2.2.2; spec 063 FR19).
-/

namespace Crypto.Dsa

open Crypto.Number

/-- "p a prime modulus, where 2^{L–1} < p < 2^L", "q a prime divisor of (p – 1), where 2^{N–1} < q < 2^N", and "g a generator of a subgroup of order q in the multiplicative group of GF(p), such that
1 < g < p" (FIPS 186-4, 4.1). -/
structure Domain where
  (p q g : Nat)
deriving DecidableEq, Repr

/-- The pairs of lengths L and N (FIPS 186-4, 4.2). -/
def lengths : List (Nat × Nat) := [(1024, 160), (2048, 224), (2048, 256), (3072, 256)]

/-- What can be told of domain parameters without asking whether p and q are primes: their lengths, that q divides p – 1, and that g generates a subgroup of the order q, which for a prime q is so when g isn't 1 and g^q is. -/
def Domain.canBeValid (T : Domain) : Bool :=
  lengths.contains (len T.p, len T.q) && (T.p - 1) % T.q = 0 && 1 < T.g && T.g < T.p && Nat.powMod T.g T.q T.p = 1

/-- "x the private key", "in the range [1, q–1]", and "y the public key, where y = g^x mod p" (FIPS 186-4, 4.1). -/
def publicKey (T : Domain) (x : Nat) : Option Nat := if 0 < x ∧ x < T.q then some (Nat.powMod T.g x T.p) else none

/-- "z = the leftmost min(N, outlen) bits of Hash(M)", which "shall be converted to an integer" (FIPS 186-4, 4.6 and 4.7), where N is the bit length of q. -/
def leftmost (T : Domain) (digest : ByteArray) : Nat := toNatBE digest >>> (8 * digest.size - len T.q)

/-- The signature of the number z with the secret number k of this message: "r = (g^k mod p) mod q" and "s = (k^{−1}(z + xr)) mod q" (FIPS 186-4, 4.6). "If either r = 0 or s = 0, a new value of k
shall be generated, and the signature shall be recalculated": then, and where k is not "in the range [1, q–1]", there is `none`. -/
def signNumber (T : Domain) (z x k : Nat) : Option (Nat × Nat) := do
  guard (0 < x ∧ x < T.q ∧ 0 < k ∧ k < T.q)
  let r := Nat.powMod T.g k T.p % T.q
  let s := (← inverse k T.q) * (z + x * r) % T.q
  guard (r ≠ 0 ∧ s ≠ 0)
  return (r, s)

/-- Whether r and s are a signature of the number z by the public key y (FIPS 186-4, 4.7). "The verifier shall check that 0 < r′ < q and 0 < s′ < q; if either condition is violated, the signature
shall be rejected as invalid." Then w, u1, u2 and v are as the text has them, and "If v = r′, then the signature is verified." -/
def verifyNumber (T : Domain) (z y : Nat) (signature : Nat × Nat) : Bool :=
  let (r, s) := signature
  if 0 < r ∧ r < T.q ∧ 0 < s ∧ s < T.q then
    match inverse s T.q with
    | none => false
    | some w =>
      let (u1, u2) := (z * w % T.q, r * w % T.q)
      Nat.powMod T.g u1 T.p * Nat.powMod y u2 T.p % T.p % T.q == r
  else false

def sign (T : Domain) (hash : Hash) (x k : Nat) (message : ByteArray) : Option (Nat × Nat) := signNumber T (leftmost T (hash.digest message)) x k

def verify (T : Domain) (hash : Hash) (y : Nat) (message : ByteArray) (signature : Nat × Nat) : Bool := verifyNumber T (leftmost T (hash.digest message)) y signature

end Crypto.Dsa
