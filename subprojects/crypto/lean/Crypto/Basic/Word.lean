/-!
# Words

Words of 32 and 64 bits, as hash functions and ciphers compute with them: how bytes are read as words and written back,
with the first byte the most significant (`BE`) or the least significant one (`LE`), and rotations.
-/

namespace Crypto

/-- The word that four bytes stand for, the first one the most significant. -/
@[inline] def wordBE (a b c d : UInt8) : UInt32 :=
  a.toUInt32 <<< 24 ||| b.toUInt32 <<< 16 ||| c.toUInt32 <<< 8 ||| d.toUInt32

/-- The word of 32 bits at a place in bytes, which have to go on for four from there. -/
@[inline] def read32BE (bytes : ByteArray) (i : Nat) : UInt32 :=
  wordBE (bytes[i]!) (bytes[i + 1]!) (bytes[i + 2]!) (bytes[i + 3]!)

@[inline, inherit_doc read32BE] def read32LE (bytes : ByteArray) (i : Nat) : UInt32 :=
  wordBE (bytes[i + 3]!) (bytes[i + 2]!) (bytes[i + 1]!) (bytes[i]!)

/-- The word of 64 bits at a place in bytes, which have to go on for eight from there. -/
@[inline] def read64BE (bytes : ByteArray) (i : Nat) : UInt64 :=
  (read32BE bytes i).toUInt64 <<< 32 ||| (read32BE bytes (i + 4)).toUInt64

@[inline, inherit_doc read64BE] def read64LE (bytes : ByteArray) (i : Nat) : UInt64 :=
  (read32LE bytes (i + 4)).toUInt64 <<< 32 ||| (read32LE bytes i).toUInt64

/-- Bytes, and then those of a word of 32 bits. -/
@[inline] def push32BE (bytes : ByteArray) (w : UInt32) : ByteArray :=
  (((bytes.push (w >>> 24).toUInt8).push (w >>> 16).toUInt8).push (w >>> 8).toUInt8).push w.toUInt8

@[inline, inherit_doc push32BE] def push32LE (bytes : ByteArray) (w : UInt32) : ByteArray :=
  (((bytes.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

/-- Bytes, and then those of a word of 64 bits. -/
@[inline] def push64BE (bytes : ByteArray) (w : UInt64) : ByteArray :=
  push32BE (push32BE bytes (w >>> 32).toUInt32) w.toUInt32

@[inline, inherit_doc push64BE] def push64LE (bytes : ByteArray) (w : UInt64) : ByteArray :=
  push32LE (push32LE bytes w.toUInt32) (w >>> 32).toUInt32

/-- The bits of a word, moved to the left by `n` places, 0 < n < 32; those that fall out come back on the right. -/
@[inline] def rotl32 (x n : UInt32) : UInt32 := x <<< n ||| x >>> (32 - n)

/-- The bits of a word, moved to the right by `n` places, 0 < n < 32; those that fall out come back on the left. -/
@[inline] def rotr32 (x n : UInt32) : UInt32 := x >>> n ||| x <<< (32 - n)

/-- The bits of a word, moved to the left by `n` places, 0 ≤ n < 64; those that fall out come back on the right. -/
@[inline] def rotl64 (x n : UInt64) : UInt64 := x <<< n ||| x >>> (64 - n)

/-- The bits of a word, moved to the right by `n` places, 0 < n < 64; those that fall out come back on the left. -/
@[inline] def rotr64 (x n : UInt64) : UInt64 := x >>> n ||| x <<< (64 - n)

/-- The word with its eight bytes in the other order. -/
@[inline] def reverse64 (w : UInt64) : UInt64 :=
  let w := (w &&& 0x00ff00ff00ff00ff) <<< 8 ||| (w >>> 8 &&& 0x00ff00ff00ff00ff)
  let w := (w &&& 0x0000ffff0000ffff) <<< 16 ||| (w >>> 16 &&& 0x0000ffff0000ffff)
  w <<< 32 ||| w >>> 32

@[simp] theorem size_push32BE (bytes : ByteArray) (w : UInt32) : (push32BE bytes w).size = bytes.size + 4 := by
  simp [push32BE]

@[simp] theorem size_push32LE (bytes : ByteArray) (w : UInt32) : (push32LE bytes w).size = bytes.size + 4 := by
  simp [push32LE]

@[simp] theorem size_push64BE (bytes : ByteArray) (w : UInt64) : (push64BE bytes w).size = bytes.size + 8 := by
  simp [push64BE]

@[simp] theorem size_push64LE (bytes : ByteArray) (w : UInt64) : (push64LE bytes w).size = bytes.size + 8 := by
  simp [push64LE]

end Crypto
