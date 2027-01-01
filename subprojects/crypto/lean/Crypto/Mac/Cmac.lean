import Crypto.Basic.Bits
import Crypto.Cipher.Double

/-!
# CMAC

SP 800-38B: a message authentication code from a block cipher, whose blocks have 128 bits or 64.
-/

namespace Crypto.Cmac

open BlockType (size)

variable {B : Type} [DoubleType B]

/-- The subkeys K1 and K2, in this order (6.1). -/
@[specialize] def subkeys (cipher : CipherOn B) : B × B :=
  let l := cipher.encrypt BlockType.zero
  let k1 := DoubleType.double l
  (k1, DoubleType.double k1)

/-- The steps of the cipher block chaining (6.2, step 6) for `n` blocks, the first at a place in a text. -/
@[specialize] def chain (cipher : CipherOn B) (text : ByteArray) : (n i : Nat) → (c : B) → B
  | 0, _, c => c
  | n + 1, i, c => chain cipher text n (i + size B) (cipher.encrypt (BlockType.xor c (BlockType.read text i)))

/-- The whole code C_n of a message of any number of bits (6.2): all blocks but the last, and then the last one with a subkey, K1 when it is complete, and K2 when a bit 1 and bits 0 fill it. -/
@[specialize] def whole (cipher : CipherOn B) (message : Bits) : B :=
  let (k1, k2) := subkeys cipher
  let n := (message.length + 8 * size B - 1) / (8 * size B)
  let before := n - 1
  let c := chain cipher message.bytes before 0 BlockType.zero
  if message.length ≠ 0 ∧ message.length % (8 * size B) = 0 then
    cipher.encrypt (BlockType.xor c (BlockType.xor k1 (BlockType.read message.bytes (before * size B))))
  else
    let last := fillTo (size B) (Bits.close ⟨message.bytes.extract (before * size B) message.bytes.size, message.unused⟩)
    cipher.encrypt (BlockType.xor c (BlockType.xor k2 (BlockType.read last 0)))

/-- CMAC(K, M) with all its bits. -/
@[specialize] def mac (cipher : CipherOn B) (message : ByteArray) : ByteArray := BlockType.bytes (whole cipher ⟨message, 0⟩)

/-- CMAC(K, M, Tlen) (6.2, step 7): the `tlen` most significant bits; `none` when the code has fewer. -/
def generate (cipher : CipherOn B) (message : Bits) (tlen : Nat) : Option Bits :=
  if tlen ≤ 8 * size B then some (.first tlen (BlockType.bytes (whole cipher message))) else none

/-- VER(K, M, T′) (6.3). -/
def verify (cipher : CipherOn B) (message received : Bits) : Bool :=
  (generate cipher message received.length).any (·.bytes == received.clear.bytes)

@[simp] theorem size_mac (cipher : CipherOn B) (message : ByteArray) : (mac cipher message).size = size B := by simp [mac, BlockType.bytes]

end Crypto.Cmac
