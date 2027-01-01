import Crypto.Cipher.Block

/-!
# Doubling a block

A string of 128 bits, or of 64, is a polynomial over GF(2) whose first bit is the coefficient of the highest power. CMAC's subkeys, OCB's offsets and S2V multiply it by u, and XTS does with the
bytes in the other order (SP 800-38B, 5.3; RFC 7253, 2; RFC 5297, 2.3).
-/

namespace Crypto

/-- What more the modes need of blocks that CMAC works on. -/
class DoubleType (B : Type) extends BlockType B where
  /-- The string moved by one bit to the left, with R_b added when the bit that falls out is 1 (SP 800-38B, 6.1, steps 2 and 3). -/
  double : B → B

/-- R_128 is 0^120 10000111 (SP 800-38B, 5.3). -/
@[inline] def Block.double (b : Block) : Block :=
  ⟨b.high <<< 1 ||| b.low >>> 63, if b.high >>> 63 = 1 then b.low <<< 1 ^^^ 0x87 else b.low <<< 1⟩

/-- R_64 is 0^59 11011 (SP 800-38B, 5.3). -/
instance : DoubleType UInt64 where
  double b := if b >>> 63 = 1 then b <<< 1 ^^^ 0x1b else b <<< 1

instance : DoubleType Block where
  double := Block.double

/-- The 16 bytes of a block in the other order. -/
@[inline] def Block.reverse (b : Block) : Block := ⟨reverse64 b.low, reverse64 b.high⟩

end Crypto
