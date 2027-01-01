import Crypto.Cipher.Aes
import Crypto.Cipher.Cbc
import Crypto.Cipher.Ctr
import Crypto.Test.Aes

/-!
# Examples of the modes CBC and CTR

Examples that the standards publish, computed by the kernel, and a case on each side of each limit. NIST's and Wycheproof's vectors
run in the suites `crypto/cavp` and `crypto/wycheproof`.
-/

namespace Crypto.Test.Modes

open Crypto
open Crypto.Test.Aes (block)

/-- spec 063 FR2: CBC with AES-128 (SP 800-38A, F.2.1, the first two blocks). -/
theorem cbc_example :
    ((Crypto.Aes.withKey (ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c)).bind fun c =>
      Cbc.encrypt c (block 0x000102030405060708090a0b0c0d0e0f)
        (ofNatBE 32 0x6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51)) =
      some (ofNatBE 32 0x7649abac8119b246cee98e9b12e9197d5086cb9b507219ee95db113a917678b2) := by decide +kernel

/-- spec 063 FR2: CTR with AES-256 on a block and a half: a carry out of the last byte of the counter block, and the first bytes of
an output block (SP 800-38A, F.5.5, the first 24 bytes). -/
theorem ctr_example :
    ((Crypto.Aes.withKey (ofNatBE 32 0x603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4)).bind fun c =>
      Ctr.apply c 128 (block 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff) (ofNatBE 24 0x6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c)) =
      some (ofNatBE 24 0x601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59a) := by decide +kernel

/-- spec 063 FR15: CBC takes whole blocks (SP 800-38A, 5.2), and with padding any string, whose ciphertext is not empty
(RFC 5652, 6.3). -/
theorem cbc_limits (c : BlockCipher) (iv : Block) :
    (Cbc.encrypt c iv (zeros 32)).isSome ∧ Cbc.encrypt c iv (zeros 31) = none ∧ Cbc.decrypt c iv (zeros 17) = none ∧
      (Cbc.encryptPadded c iv .empty).size = 16 ∧ Cbc.decryptPadded c iv .empty = none := by
  have size : BlockType.size Block = 16 := rfl
  refine ⟨by simp [Cbc.encrypt, size], by simp [Cbc.encrypt, size], by simp [Cbc.decrypt, size], by simp [Cbc.encryptPadded, Cbc.pad, size], ?_⟩
  simp [Cbc.decryptPadded, Cbc.decrypt, Cbc.decryptBlocks, Cbc.unpad?, size]

/-- spec 063 FR15: a padding is 1 to 16 bytes that each say how many they are (RFC 5652, 6.3). -/
theorem padding_limits :
    Cbc.unpad? (ofNatBE 16 0x00112233445566778899aabbccddee01) = some (ofNatBE 15 0x00112233445566778899aabbccddee) ∧
      Cbc.unpad? (ofNatBE 16 0x10101010101010101010101010101010) = some .empty ∧
      Cbc.unpad? (ofNatBE 16 0x00112233445566778899aabbccddee00) = none ∧
      Cbc.unpad? (ofNatBE 32 0x1111111111111111111111111111111111111111111111111111111111111111) = none ∧
      Cbc.unpad? (ofNatBE 16 0x00112233445566778899aabbcc030203) = none := by decide +kernel

/-- spec 063 FR2: a counter of 32 bits, and a text of 9 bits: the first case of NIST's `ACVP-AES-CTR-1.0`. -/
theorem ctr_bits_example :
    ((Crypto.Aes.withKey (ofNatBE 16 0x15e82beba243a77e466bc9a7fc7f58cd)).bind fun c =>
      Ctr.applyBits c 32 (block 0x70d5931e75c4f63d32c932c200000001) ⟨ofNatBE 2 0x7a80, 7⟩).map (·.bytes) =
      some (ofNatBE 2 0x0400) := by decide +kernel

/-- spec 063 FR15: the last 1 to 128 bits of a counter block count, and a text has no more blocks than they do, however many bits
the last one has (SP 800-38A, B.1). -/
theorem ctr_limits (c : BlockCipher) (counter : Block) :
    Ctr.apply c 0 counter .empty = none ∧ (Ctr.apply c 1 counter (zeros 32)).isSome ∧ Ctr.apply c 1 counter (zeros 33) = none ∧
      (Ctr.apply c 128 counter .empty).isSome ∧ Ctr.apply c 129 counter .empty = none ∧
      (Ctr.applyBits c 1 counter ⟨zeros 32, 7⟩).isSome ∧ Ctr.applyBits c 1 counter ⟨zeros 33, 7⟩ = none := by
  simp [Ctr.applyBits, Ctr.apply, Ctr.blockCount]

end Crypto.Test.Modes
