import Crypto.Basic.BitList
import Crypto.Cipher.Double

/-!
# XTS

The mode for data units of storage that SP 800-38E approves for AES, and for which it refers to IEEE Std 1619-2007. Each data unit has a tweak, and each block of it another one. A data unit has any number of bits from 128 on.
The Chinese standard GB/T 17964-2021 has the same mode with another order of bits in the multiplication, and Node offers both for SM4.
-/

namespace Crypto.Xts

/-- Whose multiplication of a tweak by the primitive element α: that of IEEE's standard, or that of GB/T 17964-2021. -/
inductive Standard where
  | ieee | gb
deriving DecidableEq

/-- The product of a tweak with α. In IEEE's standard the first byte has the lowest coefficients, and in each byte the last bit is the lowest. In GB/T 17964 the first bit of all is the lowest, as in GCM. -/
@[inline] def timesAlpha (standard : Standard) (t : Block) : Block :=
  match standard with
  | .ieee => t.reverse.double.reverse
  | .gb => ⟨if t.low &&& 1 = 1 then t.high >>> 1 ^^^ 0xe100000000000000 else t.high >>> 1, t.low >>> 1 ||| t.high <<< 63⟩

/-- A block under a tweak: it is added before the cipher and behind it. -/
@[inline] def crypt (f : Block → Block) (t b : Block) : Block := (f (b.xor t)).xor t

/-- `n` blocks, the first at a place in the text, each with its tweak from `t` on. What comes back is the next tweak too. -/
@[specialize] def blocks (standard : Standard) (f : Block → Block) (text : ByteArray) : (n i : Nat) → (t : Block) → ByteArray → Block × ByteArray
  | 0, _, t, output => (t, output)
  | n + 1, i, t, output => blocks standard f text n (i + 16) (timesAlpha standard t) ((crypt f t (Block.read text i)).push output)

/-- The bits of a block, and a block from 128 bits. -/
def bitsOf (b : Block) : List Bool := Bits.toList { bytes := b.bytes }
@[inherit_doc bitsOf] def ofBits (bits : List Bool) : Block := Block.read (Bits.ofList bits).bytes 0

/-- The data units that there are (SP 800-38E, 4): of 128 bits at least, for there is no stealing from less than a block, and of 2^20 blocks at most. -/
def supported (bits : Nat) : Bool := 128 ≤ bits && bits ≤ 2 ^ 20 * 128

/-- A data unit encrypted with `data`, the cipher under the first half of the key, where `tweak` is its tweak value under the second half. When it doesn't end with a block, the last whole block gives the bits that the end lacks. -/
def encryptUnit (standard : Standard) (data : BlockCipher) (tweak : Block) (text : Bits) : Option Bits :=
  if !supported text.length then none else
    let (m, b) := (text.length / 128, text.length % 128)
    if b = 0 then some { bytes := (blocks standard data.encrypt text.bytes m 0 tweak .empty).2 }
    else
      let (t, start) := blocks standard data.encrypt text.bytes (m - 1) 0 tweak .empty
      let cc := bitsOf (crypt data.encrypt t (Block.read text.bytes (16 * (m - 1))))
      let pp := ofBits ((text.toList.drop (128 * m)) ++ cc.drop b)
      let last := crypt data.encrypt (timesAlpha standard t) pp
      some { bytes := last.push start ++ (Bits.ofList (cc.take b)).bytes, unused := (8 - b % 8) % 8 }

/-- Its decryption. -/
def decryptUnit (standard : Standard) (data : BlockCipher) (tweak : Block) (text : Bits) : Option Bits :=
  if !supported text.length then none else
    let (m, b) := (text.length / 128, text.length % 128)
    if b = 0 then some { bytes := (blocks standard data.decrypt text.bytes m 0 tweak .empty).2 }
    else
      let (t, start) := blocks standard data.decrypt text.bytes (m - 1) 0 tweak .empty
      let pp := bitsOf (crypt data.decrypt (timesAlpha standard t) (Block.read text.bytes (16 * (m - 1))))
      let cc := ofBits ((text.toList.drop (128 * m)) ++ pp.drop b)
      let last := crypt data.decrypt t cc
      some { bytes := last.push start ++ (Bits.ofList (pp.take b)).bytes, unused := (8 - b % 8) % 8 }

/-- A key for XTS: two keys of one cipher, one after the other. OpenSSL, and so Node, refuses the same key twice when it encrypts with AES, and takes it when it decrypts, and with SM4; `takesEqual` is for these. -/
def withKey (cipher : ByteArray → Option BlockCipher) (key : ByteArray) (takesEqual : Bool := false) : Option (BlockCipher × BlockCipher) := do
  let half := key.size / 2
  let (key1, key2) := (key.extract 0 half, key.extract half key.size)
  if key.size % 2 ≠ 0 ∨ (key1 = key2 ∧ !takesEqual) then none
  return (← cipher key1, ← cipher key2)

end Crypto.Xts
