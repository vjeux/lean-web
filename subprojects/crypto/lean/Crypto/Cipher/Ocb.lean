import Crypto.Cipher.Aead
import Crypto.Cipher.Double

/-!
# OCB

RFC 7253: authenticated encryption in one pass.
-/

namespace Crypto.Ocb

/-- The variables that a key gives: L_* and L_$, and L_0, of which each L_i is the double of the one before (4.1). -/
structure Offsets where
  (star dollar zero : Block)

def Offsets.of (cipher : BlockCipher) : Offsets :=
  let star := cipher.encrypt .zero
  ⟨star, star.double, star.double.double⟩

/-- L_i with i = ntz(n) (2, 4.1): the double of `l` for each 0 at the end of the binary digits of `n`, which is not 0. -/
def atNtz : (fuel : Nat) → (l : Block) → (n : Nat) → Block
  | 0, l, _ => l
  | fuel + 1, l, n => if n % 2 = 1 then l else atNtz fuel l.double (n / 2)

/-- What is left of a string, a bit 1 and zeros that make a block of it: `A_* || 1 || zeros(127-bitlen(A_*))` (4.1). -/
def filled (rest : ByteArray) : Block := Block.read (fillTo 16 (rest.push 0x80)) 0

/-- The steps of HASH for `n` whole blocks (4.1), the first of them the block number `i` + 1. -/
def hashBlocks (cipher : BlockCipher) (l : Offsets) (a : ByteArray) : (n i : Nat) → (offset sum : Block) → Block × Block
  | 0, _, offset, sum => (offset, sum)
  | n + 1, i, offset, sum =>
    let offset := offset.xor (atNtz 64 l.zero (i + 1))
    hashBlocks cipher l a n (i + 1) offset (sum.xor (cipher.encrypt ((Block.read a (16 * i)).xor offset)))

/-- HASH(K, A) (4.1). -/
def hash (cipher : BlockCipher) (l : Offsets) (a : ByteArray) : Block :=
  let m := a.size / 16
  let (offset, sum) := hashBlocks cipher l a m 0 .zero .zero
  if a.size % 16 = 0 then sum
  else sum.xor (cipher.encrypt ((filled (a.extract (16 * m) a.size)).xor (offset.xor l.star)))

/-- Offset_0 of a nonce (4.2): `Nonce` is the length of the tag modulo 128 in seven bits, zeros, a bit 1 and N. Its last six bits say how far the stretched output of the cipher is moved. -/
def firstOffset (cipher : BlockCipher) (tagSize : Nat) (n : ByteArray) : Block :=
  let nonce := Block.read (ofNatBE 16 (8 * tagSize % 128 * 2 ^ 121 + 2 ^ (8 * n.size) + toNatBE n)) 0
  let bottom := (nonce.low &&& 63).toNat
  let ktop := cipher.encrypt ⟨nonce.high, nonce.low &&& 0xffffffffffffffc0⟩
  let more := ktop.high ^^^ (ktop.high <<< 8 ||| ktop.low >>> 56)
  let b := bottom.toUInt64
  if bottom = 0 then ktop else ⟨ktop.high <<< b ||| ktop.low >>> (64 - b), ktop.low <<< b ||| more >>> (64 - b)⟩

/-- The whole blocks (4.2, 4.3): `n` of them, the first the block number `i` + 1, each through `f` between two additions of its offset. -/
@[specialize] def blocks (f : Block → Block) (l : Offsets) (text : ByteArray) : (n i : Nat) → (offset : Block) → ByteArray → Block × ByteArray
  | 0, _, offset, output => (offset, output)
  | n + 1, i, offset, output =>
    let offset := offset.xor (atNtz 64 l.zero (i + 1))
    blocks f l text n (i + 1) offset ((offset.xor (f ((Block.read text (16 * i)).xor offset))).push output)

/-- Checksum_m (4.2): the sum of the whole blocks of the plaintext. -/
def checksum (plaintext : ByteArray) (m : Nat) : Block := (List.range m).foldl (fun sum i => sum.xor (Block.read plaintext (16 * i))) .zero

/-- What a text becomes, and what its tag needs: the offset and the text. `f` is the cipher or its inverse; what is left behind the whole blocks is combined with Pad in both directions (4.2, 4.3). -/
def crypt (cipher : BlockCipher) (f : Block → Block) (l : Offsets) (offset : Block) (text : ByteArray) : Block × ByteArray :=
  let m := text.size / 16
  let (offset, output) := blocks f l text m 0 offset .empty
  if text.size % 16 = 0 then (offset, output)
  else
    let offset := offset.xor l.star
    (offset, output ++ xor (text.extract (16 * m) text.size) (cipher.encrypt offset).bytes)

/-- The whole tag of a plaintext (4.2), with the offset behind its last block. -/
def tag (cipher : BlockCipher) (l : Offsets) (offset : Block) (plaintext a : ByteArray) : ByteArray :=
  let m := plaintext.size / 16
  let sum := checksum plaintext m
  let sum := if plaintext.size % 16 = 0 then sum else sum.xor (filled (plaintext.extract (16 * m) plaintext.size))
  ((cipher.encrypt ((sum.xor offset).xor l.dollar)).xor (hash cipher l a)).bytes

/-- The lengths of a tag and of a nonce in bytes: TAGLEN is at most 128 bits (3), and a nonce has up to 120 bits (4.2), and here a byte at least, as RFC 7253, 3.1 and Node have it. -/
def supported (tagSize nonce : Nat) : Bool := 1 ≤ tagSize && tagSize ≤ 16 && 1 ≤ nonce && nonce ≤ 15

/-- OCB-ENCRYPT (4.2): the ciphertext and its tag of `tagSize` bytes. -/
def encrypt (cipher : BlockCipher) (tagSize : Nat) (n plaintext a : ByteArray) : Option ByteArray :=
  if supported tagSize n.size then
    let l := Offsets.of cipher
    let (offset, c) := crypt cipher cipher.encrypt l (firstOffset cipher tagSize n) plaintext
    some (c ++ (tag cipher l offset plaintext a).extract 0 tagSize)
  else none

/-- OCB-DECRYPT (4.3): `none` is INVALID. -/
def decrypt (cipher : BlockCipher) (tagSize : Nat) (n ciphertext a : ByteArray) : Option ByteArray :=
  let size := ciphertext.size - tagSize
  if tagSize ≤ ciphertext.size ∧ supported tagSize n.size then
    let l := Offsets.of cipher
    let (offset, p) := crypt cipher cipher.decrypt l (firstOffset cipher tagSize n) (ciphertext.extract 0 size)
    if ciphertext.extract size ciphertext.size = (tag cipher l offset p a).extract 0 tagSize then some p else none
  else none

/-! ## What is encrypted is decrypted -/

theorem xor_sandwich (a b : Block) : a.xor (a.xor b) = b := by simp [Block.xor, ← UInt64.xor_assoc]

theorem blocks_eq_append (f : Block → Block) (l : Offsets) (text : ByteArray) (n i : Nat) (offset : Block) (output : ByteArray) :
    blocks f l text n i offset output = ((blocks f l text n i offset .empty).1, output ++ (blocks f l text n i offset .empty).2) := by
  induction n generalizing i offset output with
  | zero => simp [blocks]
  | succ n ih => simp only [blocks]; rw [ih, ih (output := Block.push _ .empty), Block.push_eq_append _ output, ByteArray.append_assoc]; rfl

theorem size_blocks (f : Block → Block) (l : Offsets) (text : ByteArray) (n i : Nat) (offset : Block) (output : ByteArray) :
    (blocks f l text n i offset output).2.size = output.size + 16 * n := by
  induction n generalizing i offset output with
  | zero => simp [blocks]
  | succ n ih => rw [blocks, ih, Block.size_push]; omega

/-- The offsets do not come from the text, and the blocks come back. -/
theorem blocks_blocks {f g : Block → Block} (h : ∀ b, g (f b) = b) (l : Offsets) (text after : ByteArray) (n i : Nat) (le : 16 * (i + n) ≤ text.size) (offset : Block)
    (before output : ByteArray) (place : before.size = 16 * i) :
    blocks g l (before ++ (blocks f l text n i offset .empty).2 ++ after) n i offset output =
      ((blocks f l text n i offset .empty).1, output ++ text.extract (16 * i) (16 * (i + n))) := by
  induction n generalizing i offset before output with
  | zero => simp [blocks]
  | succ n ih =>
    simp only [blocks]
    generalize offset.xor (atNtz 64 l.zero (i + 1)) = offset
    rw [blocks_eq_append f]
    generalize hc : offset.xor (f ((Block.read text (16 * i)).xor offset)) = c
    have read : Block.read (before ++ (c.push .empty ++ (blocks f l text n (i + 1) offset .empty).2) ++ after) (16 * i) = c := by
      rw [← ByteArray.append_assoc, ByteArray.append_assoc, ← place]
      rw [Block.read_append_left (by simp)]
      exact (Block.read_append_right (i := 0) (by simp)).trans (Block.read_bytes c)
    have plain : offset.xor (g (c.xor offset)) = Block.read text (16 * i) := by
      have : c.xor offset = f ((Block.read text (16 * i)).xor offset) := by rw [← hc, Block.xor_comm, xor_sandwich]
      rw [this, h, Block.xor_comm, Block.xor_xor_self]
    rw [read, plain, ← ByteArray.append_assoc, ih (i + 1) (by omega) offset (before ++ c.push .empty) _ (by simp [place]; omega), Block.push_eq_append,
      Block.bytes_read (by omega), ByteArray.append_assoc, show 16 * (i + 1) = 16 * i + 16 by omega,
      ← ByteArray.extract_eq_extract_append_extract (16 * i + 16) (by omega) (by omega), show i + 1 + n = i + (n + 1) by omega]

theorem size_crypt (cipher : BlockCipher) (f : Block → Block) (l : Offsets) (offset : Block) (text : ByteArray) : (crypt cipher f l offset text).2.size = text.size := by
  simp only [crypt]
  split
  · rw [size_blocks]; simp; omega
  · rw [ByteArray.size_append, size_blocks]; simp; omega

/-- A text that is encrypted and decrypted is the same again, and both end with the same offset. -/
theorem crypt_crypt (cipher : BlockCipher) {f g : Block → Block} (h : ∀ b, g (f b) = b) (l : Offsets) (offset : Block) (text : ByteArray) :
    crypt cipher g l offset (crypt cipher f l offset text).2 = ((crypt cipher f l offset text).1, text) := by
  have size := size_crypt cipher f l offset text
  rw [crypt, size]
  by_cases whole : text.size % 16 = 0
  · have back := blocks_blocks h l text .empty (text.size / 16) 0 (by omega) offset .empty .empty rfl
    rw [ByteArray.append_empty, ByteArray.empty_append, ByteArray.empty_append] at back
    simp only [crypt, whole, ite_true, back]
    rw [Nat.zero_add, Nat.mul_zero, show 16 * (text.size / 16) = text.size by omega, ByteArray.extract_zero_size]
  · simp only [crypt, whole, ite_false]
    generalize hp : (cipher.encrypt ((blocks f l text (text.size / 16) 0 offset .empty).1.xor l.star)).bytes = pad
    have sp : pad.size = 16 := by rw [← hp]; simp
    have back := blocks_blocks h l text (xor (text.extract (16 * (text.size / 16)) text.size) pad) (text.size / 16) 0 (by omega) offset .empty .empty rfl
    rw [ByteArray.empty_append, ByteArray.empty_append, Nat.zero_add, Nat.mul_zero] at back
    have start : (blocks f l text (text.size / 16) 0 offset .empty).2.size = 16 * (text.size / 16) := by rw [size_blocks]; simp
    have own : (text.extract (16 * (text.size / 16)) text.size).size = text.size % 16 := by simp; omega
    have rest : ((blocks f l text (text.size / 16) 0 offset .empty).2 ++ xor (text.extract (16 * (text.size / 16)) text.size) pad).extract (16 * (text.size / 16)) text.size =
        xor (text.extract (16 * (text.size / 16)) text.size) pad :=
      ByteArray.extract_append_eq_right start.symm (by rw [start, size_xor, own]; omega)
    simp only [back, rest, hp]
    rw [xor_xor_self (by omega), ← ByteArray.extract_eq_extract_append_extract _ (by omega) (by omega), ByteArray.extract_zero_size]

@[simp] theorem size_tag (cipher : BlockCipher) (l : Offsets) (offset : Block) (plaintext a : ByteArray) : (tag cipher l offset plaintext a).size = 16 := by simp [tag]

theorem size_encrypt {cipher : BlockCipher} {tagSize : Nat} {n plaintext a ciphertext : ByteArray} (h : encrypt cipher tagSize n plaintext a = some ciphertext) :
    ciphertext.size = plaintext.size + tagSize := by
  unfold encrypt at h
  split at h
  · next allowed =>
    simp only [supported, Bool.and_eq_true, decide_eq_true_eq] at allowed
    simp only [Option.some.injEq] at h
    rw [← h, ByteArray.size_append, size_crypt, ByteArray.size_extract, size_tag]; omega
  · simp at h

/-- spec 063 FR5: what is encrypted is decrypted, for every length of a tag and of a nonce. -/
theorem decrypt_encrypt {cipher : BlockCipher} {tagSize : Nat} {n plaintext a ciphertext : ByteArray} (h : encrypt cipher tagSize n plaintext a = some ciphertext) :
    decrypt cipher tagSize n ciphertext a = some plaintext := by
  have size := size_encrypt h
  unfold encrypt at h
  split at h
  · next allowed =>
    have small : tagSize ≤ 16 := by simp only [supported, Bool.and_eq_true, decide_eq_true_eq] at allowed; omega
    simp only [Option.some.injEq] at h
    have parts := extract_append_tag (text := (crypt cipher cipher.encrypt (.of cipher) (firstOffset cipher tagSize n) plaintext).2)
      (tag := (tag cipher (.of cipher) (crypt cipher cipher.encrypt (.of cipher) (firstOffset cipher tagSize n) plaintext).1 plaintext a).extract 0 tagSize) (size := tagSize) (by simp; omega)
    rw [h] at parts
    simp only [decrypt, parts.1, parts.2, crypt_crypt cipher cipher.decrypt_encrypt]
    rw [ite_eq_left ⟨by omega, allowed⟩, ite_eq_left trivial]
  · simp at h

/-- spec 063 FR5: only what is encrypted is decrypted. -/
theorem encrypt_decrypt {cipher : BlockCipher} {tagSize : Nat} {n plaintext a ciphertext : ByteArray} (h : decrypt cipher tagSize n ciphertext a = some plaintext) :
    encrypt cipher tagSize n plaintext a = some ciphertext := by
  simp only [decrypt] at h
  split at h
  · next allowed =>
    split at h
    · next right =>
      simp only [Option.some.injEq] at h
      have back := crypt_crypt cipher cipher.encrypt_decrypt (.of cipher) (firstOffset cipher tagSize n) (ciphertext.extract 0 (ciphertext.size - tagSize))
      rw [h] at back right
      simp only [encrypt, allowed.2, ite_true, back, ← right, append_extract_tag allowed.1]
    · simp at h
  · simp at h

/-- OCB with nonces and tags of fixed sizes (3.1): AEAD_AES_128_OCB_TAGLEN128 and the others, with nonces of 1 to 15 bytes. -/
def aead (cipher : BlockCipher) (nonceSize : Nat := 12) (tagSize : Nat := 16) : Aead where
  nonceSize := nonceSize
  tagSize := tagSize
  encrypt nonce plaintext aad := if nonce.size = nonceSize then encrypt cipher tagSize nonce plaintext aad else none
  decrypt nonce ciphertext aad := if nonce.size = nonceSize then decrypt cipher tagSize nonce ciphertext aad else none
  size_encrypt h := by
    split at h
    · exact size_encrypt h
    · simp at h
  decrypt_encrypt h := by
    split at h
    · next size => rw [ite_eq_left size, decrypt_encrypt h]
    · simp at h
  encrypt_decrypt h := by
    split at h
    · next size => rw [ite_eq_left size, encrypt_decrypt h]
    · simp at h

end Crypto.Ocb
