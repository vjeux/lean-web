import Crypto.Basic.Lemmas

/-!
# Block ciphers

What the modes of operation need of a block cipher, whose blocks have 128 bits, as those of AES, or 64, as those of Triple DES.
-/

namespace Crypto

/-- A string of 128 bits: the first 64, and the last 64, each with its first bit the most significant. -/
structure Block where
  (high low : UInt64)
deriving DecidableEq

namespace Block

/-- 128 bits 0. -/
def zero : Block := ⟨0, 0⟩

@[inline] def xor (a b : Block) : Block := ⟨a.high ^^^ b.high, a.low ^^^ b.low⟩

/-- The 16 bytes from a place on, which have to be there. -/
@[inline] def read (bytes : ByteArray) (i : Nat) : Block := ⟨read64BE bytes i, read64BE bytes (i + 8)⟩

/-- Bytes, and then the 16 of a block. -/
@[inline] def push (b : Block) (bytes : ByteArray) : ByteArray := push64BE (push64BE bytes b.high) b.low

/-- The 16 bytes of a block. -/
def bytes (b : Block) : ByteArray := b.push .empty

@[simp] theorem size_push (b : Block) (bytes : ByteArray) : (b.push bytes).size = bytes.size + 16 := by simp [push]

@[simp] theorem size_bytes (b : Block) : b.bytes.size = 16 := by simp [bytes]

/-- The bits of a block, moved to the left by `n` places, 0 ≤ n < 128; those that fall out come back on the right. -/
def rotl (b : Block) (n : Nat) : Block :=
  let b := if n < 64 then b else ⟨b.low, b.high⟩
  let m := (n % 64).toUInt64
  if m = 0 then b else ⟨b.high <<< m ||| b.low >>> (64 - m), b.low <<< m ||| b.high >>> (64 - m)⟩

/-- The same to the right, for 0 < n. -/
def rotr (b : Block) (n : Nat) : Block := b.rotl (128 - n)

theorem xor_comm (a b : Block) : a.xor b = b.xor a := by simp [xor, UInt64.xor_comm]

theorem xor_xor_self (a b : Block) : (a.xor b).xor b = a := by
  simp [xor, UInt64.xor_assoc]

theorem push_eq_append (b : Block) (bytes : ByteArray) : b.push bytes = bytes ++ b.bytes := by
  rw [Block.bytes, push, push, push64BE_eq_append, push64BE_eq_append bytes, push64BE_eq_append (push64BE .empty _),
    ByteArray.append_assoc]

theorem read_append_left {a b : ByteArray} {i : Nat} (h : i + 16 ≤ a.size) : read (a ++ b) i = read a i := by
  rw [read, read, read64BE_append_left (by omega), read64BE_append_left (by omega)]

theorem read_append_right {a b : ByteArray} {i : Nat} (h : i + 16 ≤ b.size) : read (a ++ b) (a.size + i) = read b i := by
  rw [read, read, read64BE_append_right (by omega), Nat.add_assoc, read64BE_append_right (by omega)]

/-- A block is read back from its bytes. -/
@[simp] theorem read_bytes (b : Block) : read b.bytes 0 = b := by
  have low : read64BE b.bytes 8 = b.low := by
    rw [bytes, push, push64BE_eq_append]
    exact (read64BE_append_right (a := push64BE .empty b.high) (i := 0) (by simp)).trans (read64BE_push64BE _)
  have high : read64BE b.bytes 0 = b.high := by
    rw [bytes, push, push64BE_eq_append, read64BE_append_left (by simp), read64BE_push64BE]
  rw [read, low, high]

/-- The bytes of a block that was read are those it was read from. -/
theorem bytes_read {bytes : ByteArray} {i : Nat} (h : i + 16 ≤ bytes.size) : (read bytes i).bytes = bytes.extract i (i + 16) := by
  rw [Block.bytes, push, read, push64BE_eq_append, push64BE_read64BE (by omega), push64BE_read64BE (by omega),
    ← ByteArray.extract_eq_extract_append_extract (i + 8) (by omega) (by omega)]

end Block

/-- What the modes ask of a kind of blocks: how many bytes one has, and how it is read from bytes and written to them. -/
class BlockType (B : Type) where
  size : Nat
  zero : B
  xor : B → B → B
  read : (bytes : ByteArray) → (i : Nat) → B
  push : B → ByteArray → ByteArray
  size_pos : 0 < size
  size_le : size ≤ 16
  xor_xor_self : ∀ a b, xor (xor a b) b = a
  size_bytes : ∀ b, (push b .empty).size = size
  push_eq_append : ∀ b bytes, push b bytes = bytes ++ push b .empty
  read_append_left : ∀ {a b : ByteArray} {i : Nat}, i + size ≤ a.size → read (a ++ b) i = read a i
  read_append_right : ∀ {a b : ByteArray} {i : Nat}, i + size ≤ b.size → read (a ++ b) (a.size + i) = read b i
  read_bytes : ∀ b, read (push b .empty) 0 = b
  bytes_read : ∀ {bytes : ByteArray} {i : Nat}, i + size ≤ bytes.size → push (read bytes i) .empty = bytes.extract i (i + size)

attribute [simp] BlockType.size_bytes BlockType.read_bytes

/-- The bytes of a block. -/
@[inline] def BlockType.bytes {B : Type} [BlockType B] (b : B) : ByteArray := BlockType.push b .empty

@[simp] theorem BlockType.size_push {B : Type} [BlockType B] (b : B) (bytes : ByteArray) :
    (BlockType.push b bytes).size = bytes.size + BlockType.size B := by
  rw [BlockType.push_eq_append, ByteArray.size_append, BlockType.size_bytes]

instance : BlockType Block where
  size := 16
  zero := .zero
  xor := Block.xor
  read := Block.read
  push := Block.push
  size_pos := by decide
  size_le := by decide
  xor_xor_self := Block.xor_xor_self
  size_bytes := Block.size_bytes
  push_eq_append := Block.push_eq_append
  read_append_left := Block.read_append_left
  read_append_right := Block.read_append_right
  read_bytes := Block.read_bytes
  bytes_read := Block.bytes_read

/-- Blocks of 64 bits, each with its first bit the most significant. -/
instance : BlockType UInt64 where
  size := 8
  zero := 0
  xor := (· ^^^ ·)
  read := read64BE
  push b bytes := push64BE bytes b
  size_pos := by decide
  size_le := by decide
  xor_xor_self a b := by simp [UInt64.xor_assoc]
  size_bytes b := by simp
  push_eq_append b bytes := push64BE_eq_append bytes b
  read_append_left := read64BE_append_left
  read_append_right := read64BE_append_right
  read_bytes := read64BE_push64BE
  bytes_read := push64BE_read64BE

/-- A block cipher under some key: a permutation of blocks and its inverse. -/
structure CipherOn (B : Type) where
  encrypt : B → B
  decrypt : B → B
  decrypt_encrypt : ∀ b, decrypt (encrypt b) = b
  encrypt_decrypt : ∀ b, encrypt (decrypt b) = b

/-- A block cipher with blocks of 128 bits. -/
abbrev BlockCipher := CipherOn Block

/-- The inverse as a cipher of its own. -/
def CipherOn.inverse {B : Type} (cipher : CipherOn B) : CipherOn B :=
  ⟨cipher.decrypt, cipher.encrypt, cipher.encrypt_decrypt, cipher.decrypt_encrypt⟩

@[simp] theorem BlockType.size_block : BlockType.size Block = 16 := rfl
@[simp] theorem BlockType.size_word : BlockType.size UInt64 = 8 := rfl

end Crypto
