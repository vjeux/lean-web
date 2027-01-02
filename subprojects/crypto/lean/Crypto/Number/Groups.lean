import Crypto.Basic.Bytes
import Crypto.Number.Modular

/-!
# Diffie-Hellman in groups modulo a prime

The checks of a public key and the shared secret of SP 800-56A (5.6.2.3.1, 5.6.2.3.2 and 5.7.1.1), with X9.42's as RFC 2631 has it (2.1.1 and 2.1.5), and the two phases of PKCS #3, whose parameters do not say of which order the
group is. The numbers are arguments; `Crypto.Curve.Gen.Groups` has the groups that texts give names to.
-/

namespace Crypto.Group

open Crypto.Number

/-- The domain parameters (p, q, g) of a group: g generates the numbers modulo p whose q-th power is 1. -/
structure Domain where
  -- [RFC 2631: 2.1.1/6]
  (p q g : Nat)
deriving DecidableEq

/-- "Verify that 2 ≤ y ≤ p − 2" (SP 800-56A, 5.6.2.3.2): all that is asked of "a candidate FFC public key" where the parameters are "safe", p = 2q + 1, for then the order of y is q or 2q. Peers of TLS ask the same "by ensuring that
1 < Y < p-1" (RFC 7919, 5.1). [RFC 2631: 2.1.5/3] -/
def isInRange (p y : Nat) : Bool := 2 ≤ y && y ≤ p - 2

/-- FFC full public-key validation (SP 800-56A, 5.6.2.3.1): 2 ≤ y ≤ p - 2, and 1 = y^q mod p. [RFC 2631: 2.1.5/1, 4, 6, 7] -/
def Domain.isPublicKey (own : Domain) (y : Nat) : Bool := isInRange own.p y && Nat.powMod y own.q own.p = 1

/-- The public key of a private one, y = g^x mod p (RFC 2631, 2.1.1). [RFC 2631: 2.1.1/6] -/
def Domain.publicKey (own : Domain) (x : Nat) : Nat := Nat.powMod own.g x own.p

/-- The FFC DH primitive (SP 800-56A, 5.7.1.1): z = y_B^{x_A} mod p, as as many octets as p has. `none` is the error indicator, for z ≤ 1 and z = p - 1. Whoever asks has checked the public key. -/
def Domain.agree (own : Domain) (x y : Nat) : Option ByteArray :=
  -- [RFC 2631: 2.1.1/2, 4]
  let z := Nat.powMod y x own.p
  -- [RFC 2631: 2.1.2/5]
  if z ≤ 1 ∨ z = own.p - 1 then none else some (ofNatBE (ceilDiv (len own.p) 8) z)

/-- spec 063 FR19: both sides have the same secret: "z = (y')^x = (g^{x'})^x = (g^x)^{x'} = y^{x'} mod p" (PKCS #3, 8.2). -/
theorem Domain.agree_publicKey (own : Domain) (x y : Nat) : own.agree x (own.publicKey y) = own.agree y (own.publicKey x) := by
  have same : Nat.powMod (Nat.powMod own.g y own.p) x own.p = Nat.powMod (Nat.powMod own.g x own.p) y own.p := by
    simp only [Nat.powMod_def, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm]
  exact congrArg (fun z => if z ≤ 1 ∨ z = own.p - 1 then none else some (ofNatBE (ceilDiv (len own.p) 8) z)) same

/-! ## PKCS #3 -/

/-- The parameters of PKCS #3, 6 and 9: "prime is the prime p", "base is the base g" and "privateValueLength is the optional private-value length l". -/
structure Pkcs3 where
  p : Nat
  g : Nat
  l : Option Nat := none
deriving DecidableEq

namespace Pkcs3

/-- What can be told of parameters without asking whether p is a prime: "A central authority shall select an odd prime p. The central authority shall also select an integer g, the base, that satisfies 0 < g < p. The central
authority may optionally select an integer l, the private-value length in bits, that satisfies 2^{l-1} ≤ p" (PKCS #3, 6), which is so when l is at most the length of p. -/
def canBeValid (own : Pkcs3) : Bool := own.p % 2 = 1 && 0 < own.g && own.g < own.p && own.l.all (· ≤ len own.p)

/-- "The length of the prime p in octets is the integer k satisfying" 2^{8(k−1)} ≤ p < 2^{8k} (PKCS #3, 6). -/
def size (own : Pkcs3) : Nat := ceilDiv (len own.p) 8

/-- What a private value has to be: "This integer shall satisfy 0 < x < p−1, unless the central authority specifies a private-value length l, in which case the integer shall satisfy 2^{l-1} ≤ x < 2^l" (PKCS #3, 7.1), so
that it has l bits. -/
def isPrivateValue (own : Pkcs3) (x : Nat) : Bool := 0 < x && match own.l with
  | none => x < own.p - 1
  | some l => len x = l

/-- The first phase: "The input to the first phase shall be the Diffie-Hellman parameters. The output from the first phase shall be an octet string PV, the public value; and an integer x, the private value" (PKCS #3, 7). "An integer
x, the private value, shall be generated privately and randomly" (PKCS #3, 7.1): whoever asks gives it. "The base g shall be raised to the private value x modulo p to give an integer y, the integer public value", y = g^x mod p with
0 < y < p (PKCS #3, 7.2), which "shall be converted to an octet string PV of length k, the public value", the most significant octet first (PKCS #3, 7.3). -/
def publicValue (own : Pkcs3) (x : Nat) : Option ByteArray :=
  let y := Nat.powMod own.g x own.p
  if own.canBeValid && own.isPrivateValue x && 0 < y then some (ofNatBE own.size y) else none

/-- The second phase: "The input to the second phase shall be the Diffie-Hellman parameters; an octet string PV', the other entity's public value; and the private value x. The output from the second phase shall be an octet string SK,
the agreed-upon secret key" (PKCS #3, 8). "The other entity's public value PV' shall be converted to an integer y', the other entity's integer public value", the first of its k octets the most significant one (PKCS #3, 8.1). "The
other entity's integer public value y' shall be raised to the private integer x modulo p to give an integer z, the integer secret key" (PKCS #3, 8.2), which "shall be converted to an octet string SK, the secret key, of length k"
(PKCS #3, 8.3). What x has to be is said where it is made, and not here. The text asks nothing of y': here it has to be in the range that SP 800-56A, 5.6.2.3.2 and RFC 7919, 5.1 say, and the secret is none of those that the primitive of
SP 800-56A, 5.7.1.1 refuses, as in OpenSSL. -/
def secretKey (own : Pkcs3) (x : Nat) (theirs : ByteArray) : Option ByteArray :=
  let y := toNatBE theirs
  if own.canBeValid && theirs.size = own.size && isInRange own.p y then Domain.agree ⟨own.p, 0, own.g⟩ x y else none

end Pkcs3

end Crypto.Group
