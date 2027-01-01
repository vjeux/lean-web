import Crypto.Basic.Bits
import Crypto.Cipher.Block

/-!
# Output feedback

SP 800-38A, 6.4.
-/

namespace Crypto.Ofb

open BlockType (size)

variable {B : Type} [BlockType B]

/-- `stream`, and the output blocks O_j for `n` input blocks from `input` on, of which each is the output block before it. -/
@[specialize] def keyStream (cipher : CipherOn B) : (n : Nat) → (input : B) → (stream : ByteArray) → ByteArray
  | 0, _, stream => stream
  | n + 1, input, stream =>
    let o := cipher.encrypt input
    keyStream cipher n o (BlockType.push o stream)

/-- OFB encryption, and decryption, which is the same (6.4). Of the output block for the last block, which may be a partial one, only the first bytes count. -/
@[specialize] def apply (cipher : CipherOn B) (iv : B) (text : ByteArray) : ByteArray :=
  xor text (keyStream cipher ((text.size + size B - 1) / size B) iv .empty)

/-- The same for a text of any number of bits (6.4): "the most significant u bits of the last output block are used". -/
def applyBits (cipher : CipherOn B) (iv : B) (text : Bits) : Bits := { text with bytes := apply cipher iv text.bytes }.clear

@[simp] theorem size_keyStream (cipher : CipherOn B) (n : Nat) (input : B) (stream : ByteArray) :
    (keyStream cipher n input stream).size = stream.size + n * size B := by
  induction n generalizing input stream with
  | zero => simp [keyStream]
  | succ n ih => rw [keyStream, ih, BlockType.size_push, Nat.succ_mul]; omega

theorem size_le_stream (n : Nat) : n ≤ (n + size B - 1) / size B * size B := by
  have pos := BlockType.size_pos (B := B)
  have := Nat.lt_div_mul_add (a := n + size B - 1) pos
  omega

@[simp] theorem size_apply (cipher : CipherOn B) (iv : B) (text : ByteArray) : (apply cipher iv text).size = text.size := by
  have := size_le_stream (B := B) text.size
  simp [apply]; omega

/-- spec 063 FR5: what is encrypted is decrypted. -/
theorem apply_apply (cipher : CipherOn B) (iv : B) (text : ByteArray) : apply cipher iv (apply cipher iv text) = text := by
  rw [apply, size_apply, apply]
  exact xor_xor_self (by rw [size_keyStream, ByteArray.size_empty, Nat.zero_add]; exact size_le_stream _)

/-- spec 063 FR5: what is encrypted is decrypted, for texts of any number of bits. -/
theorem applyBits_applyBits (cipher : CipherOn B) (iv : B) (text : Bits) : applyBits cipher iv (applyBits cipher iv text) = text.clear := by
  have : (applyBits cipher iv text).bytes.size = text.bytes.size := by simp [applyBits]
  rw [applyBits, apply, this, applyBits, apply]
  exact Bits.clear_xor_clear_xor text (by rw [size_keyStream, ByteArray.size_empty, Nat.zero_add]; exact size_le_stream _)

end Crypto.Ofb
