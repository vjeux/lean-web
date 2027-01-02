import Crypto.Cipher.Aead
import Crypto.Cipher.Block

/-!
# Cipher block chaining

SP 800-38A, 6.2, and the padding of RFC 5652, 6.3, which makes whole blocks of any string of bytes. Both are for blocks of any size.
-/

namespace Crypto.Cbc

open BlockType (size)

variable {B : Type} [BlockType B]

/-- CBC encryption of `n` blocks, the first at a place in the plaintext, where `previous` is the ciphertext before them. -/
@[specialize] def encryptBlocks (cipher : CipherOn B) (plaintext : ByteArray) : (n i : Nat) → (previous : B) → ByteArray → ByteArray
  | 0, _, _, output => output
  | n + 1, i, previous, output =>
    let c := cipher.encrypt (BlockType.xor (BlockType.read plaintext i) previous)
    encryptBlocks cipher plaintext n (i + size B) c (BlockType.push c output)

/-- CBC decryption of `n` blocks, the first at a place in the ciphertext, where `previous` is the ciphertext before them. -/
@[specialize] def decryptBlocks (cipher : CipherOn B) (ciphertext : ByteArray) : (n i : Nat) → (previous : B) → ByteArray → ByteArray
  | 0, _, _, output => output
  | n + 1, i, previous, output =>
    let c := BlockType.read ciphertext i
    decryptBlocks cipher ciphertext n (i + size B) c (BlockType.push (BlockType.xor (cipher.decrypt c) previous) output)

/-- CBC encryption (6.2) with an initialization vector; `none` when the plaintext is not whole blocks. -/
@[specialize] def encrypt (cipher : CipherOn B) (iv : B) (plaintext : ByteArray) : Option ByteArray :=
  -- [RFC 5652: 6.3/5]
  if plaintext.size % size B = 0 then some (encryptBlocks cipher plaintext (plaintext.size / size B) 0 iv .empty) else none

/-- CBC decryption (6.2) with an initialization vector; `none` when the ciphertext is not whole blocks. -/
@[specialize] def decrypt (cipher : CipherOn B) (iv : B) (ciphertext : ByteArray) : Option ByteArray :=
  -- [RFC 3217: 4.2/4]
  if ciphertext.size % size B = 0 then some (decryptBlocks cipher ciphertext (ciphertext.size / size B) 0 iv .empty) else none

/-- The input with its padding (RFC 5652, 6.3), for a cipher whose blocks have `k` bytes: 1 to `k` bytes that each say how many they are. -/
def pad (input : ByteArray) (k : Nat := 16) : ByteArray :=
  -- [RFC 5652: 6/19; 6.3/6]
  let n := k - input.size % k
  -- [RFC 5652: 6.3/6]
  input ++ tabulate n fun _ => n.toUInt8

/-- What has this padding, without it. -/
def unpad? (padded : ByteArray) (k : Nat := 16) : Option ByteArray :=
  if padded.size = 0 then none else
    let n := padded[padded.size - 1]!.toNat
    if padded.size % k = 0 ∧ 1 ≤ n ∧ n ≤ k ∧ padded.extract (padded.size - n) padded.size = tabulate n fun _ => n.toUInt8 then
      some (padded.extract 0 (padded.size - n))
    else none

/-- CBC encryption of any string of bytes, with padding. -/
@[specialize] def encryptPadded (cipher : CipherOn B) (iv : B) (plaintext : ByteArray) : ByteArray :=
  let padded := pad plaintext (size B)
  encryptBlocks cipher padded (padded.size / size B) 0 iv .empty

/-- CBC decryption that takes the padding away; `none` when the ciphertext is empty or not whole blocks, or the padding is
wrong. -/
@[specialize] def decryptPadded (cipher : CipherOn B) (iv : B) (ciphertext : ByteArray) : Option ByteArray :=
  (decrypt cipher iv ciphertext).bind (unpad? · (size B))

/-! ## What is encrypted is decrypted -/

theorem encryptBlocks_eq_append (cipher : CipherOn B) (plaintext : ByteArray) (n i : Nat) (previous : B) (output : ByteArray) :
    encryptBlocks cipher plaintext n i previous output = output ++ encryptBlocks cipher plaintext n i previous .empty := by
  induction n generalizing i previous output with
  | zero => simp [encryptBlocks]
  | succ n ih =>
    rw [encryptBlocks, encryptBlocks, ih, ih (output := BlockType.push _ .empty), BlockType.push_eq_append _ output, ByteArray.append_assoc]

@[simp] theorem size_encryptBlocks (cipher : CipherOn B) (plaintext : ByteArray) (n i : Nat) (previous : B)
    (output : ByteArray) : (encryptBlocks cipher plaintext n i previous output).size = output.size + n * size B := by
  induction n generalizing i previous output with
  | zero => simp [encryptBlocks]
  | succ n ih => rw [encryptBlocks, ih, BlockType.size_push, Nat.succ_mul]; omega

theorem decryptBlocks_eq_append (cipher : CipherOn B) (ciphertext : ByteArray) (n i : Nat) (previous : B)
    (output : ByteArray) :
    decryptBlocks cipher ciphertext n i previous output = output ++ decryptBlocks cipher ciphertext n i previous .empty := by
  induction n generalizing i previous output with
  | zero => simp [decryptBlocks]
  | succ n ih =>
    rw [decryptBlocks, decryptBlocks, ih, ih (output := BlockType.push _ .empty), BlockType.push_eq_append _ output, ByteArray.append_assoc]

@[simp] theorem size_decryptBlocks (cipher : CipherOn B) (ciphertext : ByteArray) (n i : Nat) (previous : B)
    (output : ByteArray) : (decryptBlocks cipher ciphertext n i previous output).size = output.size + n * size B := by
  induction n generalizing i previous output with
  | zero => simp [decryptBlocks]
  | succ n ih => rw [decryptBlocks, ih, BlockType.size_push, Nat.succ_mul]; omega

/-- A block after some bytes and before others is read back. -/
theorem read_between (before after : ByteArray) (b : B) : BlockType.read (before ++ BlockType.push b .empty ++ after) before.size = b := by
  rw [BlockType.read_append_left (by simp)]
  exact (BlockType.read_append_right (i := 0) (by simp)).trans (BlockType.read_bytes b)

/-- The decryption of blocks after `before` gives the plaintext they were made of. -/
theorem decryptBlocks_encryptBlocks (cipher : CipherOn B) (plaintext : ByteArray) (n i : Nat) (h : i + n * size B ≤ plaintext.size)
    (previous : B) (before output : ByteArray) :
    decryptBlocks cipher (before ++ encryptBlocks cipher plaintext n i previous .empty) n before.size previous output =
      output ++ plaintext.extract i (i + n * size B) := by
  induction n generalizing i previous before output with
  | zero => simp [decryptBlocks]
  | succ n ih =>
    rw [Nat.succ_mul] at h ⊢
    simp only [encryptBlocks]
    generalize hc : cipher.encrypt (BlockType.xor (BlockType.read plaintext i) previous) = c
    have plain : BlockType.xor (cipher.decrypt c) previous = BlockType.read plaintext i := by
      rw [← hc, cipher.decrypt_encrypt, BlockType.xor_xor_self]
    rw [encryptBlocks_eq_append, ← ByteArray.append_assoc]
    simp only [decryptBlocks, read_between, plain]
    rw [show before.size + size B = (before ++ BlockType.push c .empty).size by simp, ih _ (by omega), BlockType.push_eq_append,
      BlockType.bytes_read (by omega), ByteArray.append_assoc,
      ← ByteArray.extract_eq_extract_append_extract (i + size B) (by omega) (by omega)]
    congr 2
    omega

/-- A number of bytes that is whole blocks is that many blocks. -/
theorem div_mul_size {n : Nat} (whole : n % size B = 0) : n / size B * size B = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)

/-- What is encrypted is decrypted, under any key and initialization vector. -/
theorem decrypt_encrypt {cipher : CipherOn B} {iv : B} {plaintext ciphertext : ByteArray}
    (h : encrypt cipher iv plaintext = some ciphertext) : decrypt cipher iv ciphertext = some plaintext := by
  unfold encrypt at h
  split at h
  · next whole =>
    simp only [Option.some.injEq] at h
    subst h
    have size := div_mul_size (B := B) whole
    have := decryptBlocks_encryptBlocks cipher plaintext (plaintext.size / BlockType.size B) 0 (by omega) iv .empty .empty
    simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add, size, ByteArray.extract_zero_size] at this
    simp [decrypt, size, whole, this]
  · simp at h

/-- The encryption of blocks after `before` gives the ciphertext they were made of. -/
theorem encryptBlocks_decryptBlocks (cipher : CipherOn B) (ciphertext : ByteArray) (n i : Nat)
    (h : i + n * size B ≤ ciphertext.size) (previous : B) (before output : ByteArray) :
    encryptBlocks cipher (before ++ decryptBlocks cipher ciphertext n i previous .empty) n before.size previous output =
      output ++ ciphertext.extract i (i + n * size B) := by
  induction n generalizing i previous before output with
  | zero => simp [encryptBlocks]
  | succ n ih =>
    rw [Nat.succ_mul] at h ⊢
    simp only [decryptBlocks]
    generalize hc : (BlockType.read ciphertext i : B) = c
    generalize hp : BlockType.xor (cipher.decrypt c) previous = p
    have again : cipher.encrypt (BlockType.xor p previous) = c := by rw [← hp, BlockType.xor_xor_self, cipher.encrypt_decrypt]
    rw [decryptBlocks_eq_append, ← ByteArray.append_assoc]
    simp only [encryptBlocks, read_between, again]
    rw [show before.size + size B = (before ++ BlockType.push p .empty).size by simp, ih _ (by omega), BlockType.push_eq_append, ← hc,
      BlockType.bytes_read (by omega), ByteArray.append_assoc,
      ← ByteArray.extract_eq_extract_append_extract (i + size B) (by omega) (by omega)]
    congr 2
    omega

/-- What is decrypted is encrypted to the same ciphertext again. -/
theorem encrypt_decrypt {cipher : CipherOn B} {iv : B} {plaintext ciphertext : ByteArray}
    (h : decrypt cipher iv ciphertext = some plaintext) : encrypt cipher iv plaintext = some ciphertext := by
  unfold decrypt at h
  split at h
  · next whole =>
    simp only [Option.some.injEq] at h
    subst h
    have size := div_mul_size (B := B) whole
    have := encryptBlocks_decryptBlocks cipher ciphertext (ciphertext.size / BlockType.size B) 0 (by omega) iv .empty .empty
    simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add, size, ByteArray.extract_zero_size] at this
    simp [encrypt, size, whole, this]
  · simp at h

/-- How many bytes the padding has. -/
theorem padding_bounds (n : Nat) {k : Nat} (h : 0 < k) : 1 ≤ k - n % k ∧ k - n % k ≤ k := by
  have := Nat.mod_lt n h
  omega

/-- With its padding, a string has whole blocks. -/
theorem size_pad_mod (input : ByteArray) {k : Nat} (h : 0 < k) : (pad input k).size % k = 0 := by
  have less := Nat.mod_lt input.size h
  have parts := Nat.div_add_mod input.size k
  have size : (pad input k).size = k * (input.size / k + 1) := by simp [pad, Nat.mul_add]; omega
  rw [size, Nat.mul_mod_right]

/-- The padding of a string is taken away. -/
theorem unpad?_pad (input : ByteArray) {k : Nat} (h : 0 < k) (most : k ≤ 255) : unpad? (pad input k) k = some input := by
  have whole' := size_pad_mod input h
  generalize hn : k - input.size % k = n
  have bounds : 1 ≤ n ∧ n ≤ k := hn ▸ padding_bounds input.size h
  have pad : pad input k = input ++ tabulate n fun _ => n.toUInt8 := by simp [pad, hn]
  have size : (Cbc.pad input k).size = input.size + n := by simp [pad]
  have last : ((Cbc.pad input k)[(Cbc.pad input k).size - 1]!).toNat = n := by
    rw [size, pad, show input.size + n - 1 = input.size + (n - 1) by omega, getElem!_append_right (by simp; omega),
      getElem!_tabulate _ (by omega)]
    simp
    omega
  have start : input.size + n - n = input.size := by omega
  have padded : (Cbc.pad input k).extract input.size (input.size + n) = tabulate n fun _ => n.toUInt8 := by
    rw [pad, ByteArray.extract_append_eq_right rfl (by simp)]
  have whole : (Cbc.pad input k).extract 0 input.size = input := by rw [pad, ByteArray.extract_append_eq_left rfl]
  rw [size] at last whole'
  simp only [unpad?, size, last, start, padded, whole]
  rw [ite_eq_right (by omega)]
  exact ite_eq_left ⟨whole', bounds.1, bounds.2, trivial⟩

theorem size_le_255 : size B ≤ 255 := Nat.le_trans BlockType.size_le (by decide)

/-- spec 063 FR5: what is encrypted with padding is decrypted, for every string of bytes. -/
theorem decryptPadded_encryptPadded (cipher : CipherOn B) (iv : B) (plaintext : ByteArray) :
    decryptPadded cipher iv (encryptPadded cipher iv plaintext) = some plaintext := by
  have whole : (pad plaintext (size B)).size % size B = 0 := size_pad_mod plaintext BlockType.size_pos
  have : encrypt cipher iv (pad plaintext (size B)) = some (encryptPadded cipher iv plaintext) := by simp [encrypt, encryptPadded, whole]
  rw [decryptPadded, decrypt_encrypt this, Option.bind_some, unpad?_pad plaintext BlockType.size_pos size_le_255]

/-- Only the padding of a string is taken away. -/
theorem pad_unpad? {padded input : ByteArray} {k : Nat} (h : unpad? padded k = some input) : pad input k = padded := by
  simp only [unpad?] at h
  split at h
  · simp at h
  generalize padded[padded.size - 1]!.toNat = n at h
  split at h
  · next nonempty right =>
    simp only [Option.some.injEq] at h
    subst h
    have ⟨whole, least, most, same⟩ := right
    have size : (padded.extract 0 (padded.size - n)).size = padded.size - n := by simp
    have parts := Nat.div_add_mod padded.size k
    rw [whole, Nat.add_zero] at parts
    have some_block : 1 ≤ padded.size / k := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro none
      rw [none, Nat.mul_zero] at parts
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le some_block
    have split : padded.size = k * m + k := by rw [← parts, hm, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have count : k - (padded.size - n) % k = n := by
      by_cases all : n = k
      · rw [split, all, Nat.add_sub_cancel, Nat.mul_mod_right, Nat.sub_zero]
      · rw [split, show k * m + k - n = k * m + (k - n) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
    simp only [pad, size, count]
    rw [← same]
    exact append_extract_tag (by rw [split]; omega)
  · simp at h

/-- spec 063 FR5: only what is encrypted with padding is decrypted. -/
theorem encryptPadded_decryptPadded {cipher : CipherOn B} {iv : B} {plaintext ciphertext : ByteArray}
    (h : decryptPadded cipher iv ciphertext = some plaintext) : encryptPadded cipher iv plaintext = ciphertext := by
  rw [decryptPadded, Option.bind_eq_some_iff] at h
  have ⟨padded, decrypted, unpadded⟩ := h
  have same := encrypt_decrypt decrypted
  have whole : padded.size % size B = 0 := by
    apply Classical.byContradiction
    intro part
    simp [encrypt, part] at same
  rw [encryptPadded, pad_unpad? unpadded]
  simpa [encrypt, whole] using same

end Crypto.Cbc
