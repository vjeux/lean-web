import Crypto.Basic.Lemmas
import Crypto.Number.Modular

/-!
# Strings of bits that end with their bytes

SEC 1, 2.3.1 and 2.3.2, and GB/T 32918.1, 4.2.3 and 4.2.4: the last bit of a string is the last one of its last byte, and what is missing of the first byte are bits 0. A BIT STRING of ASN.1 begins with its bytes instead
(`Crypto.Bits`).
-/

namespace Crypto.Number

/-- The bytes of a string of bits (see SEC 1, 2.3.1; GB/T 32918.1, 4.2.3). [GB/T 32918.1: Part 1, 4.2.3/1 to 5; SEC 1: 2.3.1/1, 4 to 8, 10, 13, 14] -/
def octetsOfBits (bits : List Bool) : ByteArray := ofNatBE (ceilDiv bits.length 8) (ofBits bits)

/-- The bits of a string of bytes, all eight of each (see SEC 1, 2.3.2; GB/T 32918.1, 4.2.4). [GB/T 32918.1: Part 1, 4.2.4/1 to 5; SEC 1: 2.3.2/1, 4 to 6, 9, 13, 14] -/
def bitsOfOctets (octets : ByteArray) : List Bool := toBits (8 * octets.size) (toNatBE octets)

/-- spec 063 FR19: the bytes of the bits of some bytes are these bytes. -/
theorem octetsOfBits_bitsOfOctets (octets : ByteArray) : octetsOfBits (bitsOfOctets octets) = octets := by
  have length : ∀ n c, (toBits n c).length = n := by
    intro n c
    induction n with
    | zero => rfl
    | succ n ih => simp [toBits, ih]
  have small : toNatBE octets < 2 ^ (8 * octets.size) := by rw [Nat.pow_mul]; exact toNatBE_lt octets
  rw [octetsOfBits, bitsOfOctets, length, ofBits_toBits, Nat.mod_eq_of_lt small, show ceilDiv (8 * octets.size) 8 = octets.size by unfold ceilDiv; omega, ofNatBE_toNatBE]

end Crypto.Number
