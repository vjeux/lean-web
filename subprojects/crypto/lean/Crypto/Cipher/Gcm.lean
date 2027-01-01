import Crypto.Cipher.Aead
import Crypto.Cipher.Ctr

/-!
# Galois/Counter Mode

SP 800-38D: authenticated encryption with additional data.
-/

namespace Crypto.Gcm

/-- The last `n` steps of the multiplication of blocks (6.3, Algorithm 1). What is left of X is in `x1 x2` from its first bit
on; Z is `z1 z2` and V is `v1 v2`. -/
def multiplySteps : (n : Nat) → (x1 x2 z1 z2 v1 v2 : UInt64) → Block
  | 0, _, _, z1, z2, _, _ => ⟨z1, z2⟩
  | n + 1, x1, x2, z1, z2, v1, v2 =>
    let add := x1 >>> 63 = 1
    let reduce := v2 &&& 1 = 1
    multiplySteps n (x1 <<< 1 ||| x2 >>> 63) (x2 <<< 1)
      (if add then z1 ^^^ v1 else z1) (if add then z2 ^^^ v2 else z2)
      (if reduce then v1 >>> 1 ^^^ 0xe100000000000000 else v1 >>> 1) (v2 >>> 1 ||| v1 <<< 63)

/-- X • Y (6.3). -/
def multiply (x y : Block) : Block := multiplySteps 128 x.high x.low 0 0 y.high y.low

/-- The `n` steps of GHASH (6.4, step 3) from the block at a place in the string on. -/
def ghashBlocks (h : Block) (string : ByteArray) : (n i : Nat) → (y : Block) → Block
  | 0, _, y => y
  | n + 1, i, y => ghashBlocks h string n (i + 16) (multiply (y.xor (Block.read string i)) h)

/-- GHASH (6.4, Algorithm 2) of a string of whole blocks. -/
def ghash (h : Block) (string : ByteArray) : Block := ghashBlocks h string (string.size / 16) 0 .zero

/-- A length in bits, as a number of 64 bits. -/
def lengthOf (string : ByteArray) : ByteArray := ofNatBE 8 (8 * string.size)

/-- The pre-counter block J₀ (7.1, step 2). -/
def preCounter (h : Block) (iv : ByteArray) : Block :=
  if iv.size = 12 then Block.read (iv ++ ofNatBE 4 1) 0 else ghash h (fillTo 16 iv ++ zeros 8 ++ lengthOf iv)

/-- The whole tag, of 128 bits, of a ciphertext and additional data (7.1, steps 4 to 6). -/
def tag (cipher : BlockCipher) (h j0 : Block) (aad ciphertext : ByteArray) : ByteArray :=
  let s := ghash h (fillTo 16 aad ++ fillTo 16 ciphertext ++ lengthOf aad ++ lengthOf ciphertext)
  Ctr.combine cipher 32 j0 s.bytes

/-- The lengths in bytes that a tag can have: 128, 120, 112, 104, 96, 64 and 32 bits (5.2.1.2). -/
def tagSizes : List Nat := [16, 15, 14, 13, 12, 8, 4]

/-- Whether these lengths in bytes are those that GCM has (5.2.1.1): an initialization vector of a byte at least, and data of
2^39 - 256 bits at most, which is fewer than the 2^32 blocks that the counter tells apart. -/
def supported (iv data aad tagSize : Nat) : Bool :=
  iv ≠ 0 && 8 * iv < 2 ^ 64 && 8 * data ≤ 2 ^ 39 - 256 && 8 * aad < 2 ^ 64 && tagSizes.contains tagSize

/-- spec 063 FR15: the lengths in bits that a text can have, on either side of each limit (5.2.1.1): `len(P) ≤ 2^39 - 256`, `len(A) ≤ 2^64 - 1` and `1 ≤ len(IV) ≤ 2^64 - 1`, with a tag of one of
the seven lengths of 5.2.1.2. -/
theorem lengths (iv data aad tagSize : Nat) : supported iv data aad tagSize = true ↔
    (1 ≤ 8 * iv ∧ 8 * iv ≤ 2 ^ 64 - 1) ∧ 8 * data ≤ 2 ^ 39 - 256 ∧ 8 * aad ≤ 2 ^ 64 - 1 ∧
      tagSize * 8 ∈ [128, 120, 112, 104, 96, 64, 32] := by
  simp only [supported, tagSizes, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- Tables 1 and 2 (C): for a tag of 4 or 8 bytes, each row with the most bytes that the ciphertext and the additional data of a packet may have together, and how many times the authenticated decryption may be called with one key. -/
def shortTags (tagSize : Nat) : List (Nat × Nat) :=
  if tagSize = 4 then [(2 ^ 5, 2 ^ 22), (2 ^ 6, 2 ^ 20), (2 ^ 7, 2 ^ 18), (2 ^ 8, 2 ^ 15), (2 ^ 9, 2 ^ 13), (2 ^ 10, 2 ^ 11)]
  else if tagSize = 8 then [(2 ^ 15, 2 ^ 32), (2 ^ 17, 2 ^ 29), (2 ^ 19, 2 ^ 26), (2 ^ 21, 2 ^ 23), (2 ^ 23, 2 ^ 20), (2 ^ 25, 2 ^ 17)]
  else []

/-- Whether a key may go on after `calls` decryptions whose longest packet had `bytes` bytes: "one of the rows in Table 1 or Table 2, respectively, shall be enforced" (C), and no row is there for a longer tag. Who counts the calls is who has the key. -/
def isWithinRow (tagSize bytes calls : Nat) : Bool :=
  (shortTags tagSize).isEmpty || (shortTags tagSize).any fun (most, times) => bytes ≤ most && calls ≤ times

/-- GCM-AE (7.1): the ciphertext, and after it its tag of `tagSize` bytes; `none` for lengths that GCM does not have. -/
def encrypt (cipher : BlockCipher) (iv plaintext aad : ByteArray) (tagSize : Nat) : Option ByteArray :=
  if supported iv.size plaintext.size aad.size tagSize then
    let h := cipher.encrypt .zero
    let j0 := preCounter h iv
    let ciphertext := Ctr.combine cipher 32 (j0.increment 32) plaintext
    some (ciphertext ++ (tag cipher h j0 aad ciphertext).extract 0 tagSize)
  else none

/-- GCM-AD (7.2) of a ciphertext with its tag of `tagSize` bytes after it: the plaintext, or `none` for FAIL. -/
def decrypt (cipher : BlockCipher) (iv sealed aad : ByteArray) (tagSize : Nat) : Option ByteArray :=
  let size := sealed.size - tagSize
  if tagSize ≤ sealed.size ∧ supported iv.size size aad.size tagSize then
    let h := cipher.encrypt .zero
    let j0 := preCounter h iv
    let ciphertext := sealed.extract 0 size
    if sealed.extract size sealed.size = (tag cipher h j0 aad ciphertext).extract 0 tagSize then
      some (Ctr.combine cipher 32 (j0.increment 32) ciphertext)
    else none
  else none

/-! ## What is encrypted is decrypted -/

@[simp] theorem size_tag (cipher : BlockCipher) (h j0 : Block) (aad ciphertext : ByteArray) :
    (tag cipher h j0 aad ciphertext).size = 16 := by simp [tag]

/-- A tag is no longer than a block. -/
theorem tagSize_le {iv data aad tagSize : Nat} (h : supported iv data aad tagSize) : tagSize ≤ 16 := by
  simp only [supported, tagSizes, Bool.and_eq_true, List.contains_iff_mem] at h
  have := h.2
  simp at this
  omega

theorem size_encrypt {cipher : BlockCipher} {iv plaintext aad sealed : ByteArray} {tagSize : Nat}
    (h : encrypt cipher iv plaintext aad tagSize = some sealed) : sealed.size = plaintext.size + tagSize := by
  unfold encrypt at h
  split at h
  · next allowed =>
    have := tagSize_le allowed
    simp only [Option.some.injEq] at h
    subst h
    simp
    omega
  · simp at h

/-- spec 063 FR5: what is encrypted is decrypted, under any key, for every length that a tag can have. -/
theorem decrypt_encrypt {cipher : BlockCipher} {iv plaintext aad sealed : ByteArray} {tagSize : Nat}
    (h : encrypt cipher iv plaintext aad tagSize = some sealed) : decrypt cipher iv sealed aad tagSize = some plaintext := by
  have size := size_encrypt h
  unfold encrypt at h
  split at h
  · next allowed =>
    have := tagSize_le allowed
    simp only [Option.some.injEq] at h
    subst h
    have parts := extract_append_tag (text := Ctr.combine cipher 32 ((preCounter (cipher.encrypt .zero) iv).increment 32) plaintext)
      (tag := (tag cipher (cipher.encrypt .zero) (preCounter (cipher.encrypt .zero) iv) aad
        (Ctr.combine cipher 32 ((preCounter (cipher.encrypt .zero) iv).increment 32) plaintext)).extract 0 tagSize)
      (size := tagSize) (by simp; omega)
    simp only [decrypt, parts.1, parts.2, Ctr.combine_combine]
    rw [size, Nat.add_sub_cancel, ite_eq_left ⟨by omega, allowed⟩, ite_eq_left trivial]
  · simp at h

/-- spec 063 FR5: only what is encrypted is decrypted: a ciphertext, a tag and additional data that belong together. -/
theorem encrypt_decrypt {cipher : BlockCipher} {iv plaintext aad sealed : ByteArray} {tagSize : Nat}
    (h : decrypt cipher iv sealed aad tagSize = some plaintext) : encrypt cipher iv plaintext aad tagSize = some sealed := by
  simp only [decrypt] at h
  split at h
  · next allowed =>
    split at h
    · next right =>
      simp only [Option.some.injEq] at h
      subst h
      have size : (sealed.extract 0 (sealed.size - tagSize)).size = sealed.size - tagSize := by simp
      simp only [encrypt, Ctr.size_combine, Ctr.combine_combine, size, allowed.2, ite_true, ← right,
        append_extract_tag allowed.1]
    · simp at h
  · simp at h

/-- AES-GCM as protocols have it: AEAD_AES_128_GCM and AEAD_AES_256_GCM (RFC 5116, 5.1 and 5.2), with nonces of 12 bytes and
whole tags. The RFC allows a plaintext of 2^36 - 31 bytes, one more than SP 800-38D, 5.2.1.1 does and than the counter reaches;
the limit here is the standard's. -/
def aead (cipher : BlockCipher) : Aead where
  nonceSize := 12
  tagSize := 16
  encrypt nonce plaintext aad := if nonce.size = 12 then encrypt cipher nonce plaintext aad 16 else none
  decrypt nonce ciphertext aad := if nonce.size = 12 then decrypt cipher nonce ciphertext aad 16 else none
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

end Crypto.Gcm
