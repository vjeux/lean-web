import Crypto.Cipher.Aes

/-!
# The tables of AES

They are what their definitions give. Bytes are numbers below 256 here, with the coefficient of x^i the bit of 2^i (FIPS 197, 4).
-/

namespace Crypto.Test.Aes

/-- The product of two bytes as polynomials modulo x^8 + x^4 + x^3 + x + 1 (4.2), one bit of the second one after the other. -/
def product (a b : Nat) : Nat := go 8 a b 0
where
  /-- `sum` and the products of `a` with the next `n` bits of `b`. The bit of `a` for x^7 becomes one for x^8, and the modulus
  takes it away. -/
  go : (n a b sum : Nat) → Nat
    | 0, _, _, sum => sum
    | n + 1, a, b, sum => go n (2 * a ^^^ a / 128 * 0b100011011) (b / 2) (sum ^^^ b % 2 * a)

/-- The bits of a byte, moved to the right by `n` places; those that fall out come back on the left. -/
def turned (b n : Nat) : Nat := (b / 2 ^ n + b * 2 ^ (8 - n)) % 256

/-- The affine transformation of 5.1.1 (5.3): each bit with the ones 4, 5, 6 and 7 places after it, and {01100011}. -/
def mix (b : Nat) : Nat := b ^^^ turned b 4 ^^^ turned b 5 ^^^ turned b 6 ^^^ turned b 7 ^^^ 0b01100011

/-- What undoes the affine transformation. That it does is part of what `sbox_values` checks. -/
def unmix (b : Nat) : Nat := turned b 2 ^^^ turned b 5 ^^^ turned b 7 ^^^ 0b00000101

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the S-box of AES is the one that FIPS 197, 5.1.1 defines: the affine transformation of the inverse of a byte,
or of {00} for {00}. -/
theorem sbox_values : ∀ b < 256, ∃ inverse,
    (if b = 0 then inverse = 0 else product b inverse = 1) ∧ (Crypto.Aes.sbox b.toUInt8).toNat = mix inverse := by
  have : ∀ b < 256, (if b = 0 then unmix (Crypto.Aes.sbox b.toUInt8).toNat = 0 else product b (unmix (Crypto.Aes.sbox b.toUInt8).toNat) = 1) ∧
      (Crypto.Aes.sbox b.toUInt8).toNat = mix (unmix (Crypto.Aes.sbox b.toUInt8).toNat) := by decide +kernel
  exact fun b h => ⟨_, this b h⟩

/-- A power of a byte, the exponent bit by bit from the least significant one on. -/
def power (b : Nat) : (exponent fuel : Nat) → Nat
  | _, 0 => 1
  | n, fuel + 1 => product (if n % 2 = 1 then b else 1) (power (product b b) (n / 2) fuel)

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the inverse of a byte is its power 254 (FIPS 197, 4.4), so that the S-box is the affine transformation of that. -/
theorem sbox_power : ∀ b < 256, (Crypto.Aes.sbox b.toUInt8).toNat = mix (power b 254 8) := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR5: XTIMES() is the product with {02} (4.2, 4.5). -/
theorem xtimes_product : ∀ b < 256, (Crypto.Aes.xtimes b.toUInt8).toNat = product b 0x02 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the second table undoes the first one: it takes each value back to its place (FIPS 197, 5.3.2). -/
theorem invSbox_values : Crypto.Aes.sboxTable.data.toList.map Crypto.Aes.invSbox = (List.range 256).map Nat.toUInt8 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the first table undoes the second one. -/
theorem sbox_invSbox_values : Crypto.Aes.invSboxTable.data.toList.map Crypto.Aes.sbox = (List.range 256).map Nat.toUInt8 := by decide +kernel

end Crypto.Test.Aes
