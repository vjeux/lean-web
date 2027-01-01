import Crypto.Basic.Bytes
import Crypto.Number.Modular

/-!
# Diffie-Hellman in groups modulo a prime

The check of a public key and the shared secret of SP 800-56A (5.6.2.3.1 and 5.7.1.1), with X9.42's as RFC 2631 has it (2.1.1 and 2.1.5). The prime p, the order q of the group and its generator g are arguments.
-/

namespace Crypto.Group

/-- The domain parameters (p, q, g) of a group: g generates the numbers modulo p whose q-th power is 1. -/
structure Domain where
  (p q g : Nat)
deriving DecidableEq

/-- FFC full public-key validation (SP 800-56A, 5.6.2.3.1): 2 ≤ y ≤ p - 2, and 1 = y^q mod p. -/
def Domain.isPublicKey (own : Domain) (y : Nat) : Bool := 2 ≤ y && y ≤ own.p - 2 && Nat.powMod y own.q own.p = 1

/-- The public key of a private one, y = g^x mod p (RFC 2631, 2.1.1). -/
def Domain.publicKey (own : Domain) (x : Nat) : Nat := Nat.powMod own.g x own.p

/-- The FFC DH primitive (SP 800-56A, 5.7.1.1): z = y_B^{x_A} mod p, as as many octets as p has. `none` is the error indicator, for z ≤ 1 and z = p - 1. Whoever asks has checked the public key. -/
def Domain.agree (own : Domain) (x y : Nat) : Option ByteArray :=
  let z := Nat.powMod y x own.p
  if z ≤ 1 ∨ z = own.p - 1 then none else some (ofNatBE (ceilDiv8 (Number.len own.p)) z)
where
  ceilDiv8 (n : Nat) : Nat := (n + 7) / 8

end Crypto.Group
