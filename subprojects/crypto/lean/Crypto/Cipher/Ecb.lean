import Crypto.Cipher.Cbc

/-!
# The electronic codebook

SP 800-38A, 6.1: each block by itself. As bytes that is a CBC without a chain, and its padding is the same (RFC 5652, 6.3).
-/

namespace Crypto.Ecb

open BlockType (size)

variable {B : Type} [BlockType B]

/-- A function of blocks on `n` blocks, the first at a place in a text. -/
@[specialize] def blocks (f : B → B) (text : ByteArray) : (n i : Nat) → ByteArray → ByteArray
  | 0, _, output => output
  | n + 1, i, output => blocks f text n (i + size B) (BlockType.push (f (BlockType.read text i)) output)

/-- A function of blocks on a text; `none` when it is not whole blocks. -/
@[specialize] def onBlocks (f : B → B) (text : ByteArray) : Option ByteArray :=
  if text.size % size B = 0 then some (blocks f text (text.size / size B) 0 .empty) else none

/-- ECB encryption and decryption (6.1). -/
@[inline] def encrypt (cipher : CipherOn B) (plaintext : ByteArray) : Option ByteArray := onBlocks cipher.encrypt plaintext
@[inline, inherit_doc encrypt] def decrypt (cipher : CipherOn B) (ciphertext : ByteArray) : Option ByteArray := onBlocks cipher.decrypt ciphertext

/-- With the padding of RFC 5652, 6.3, as Node has it for this mode too. -/
def encryptPadded (cipher : CipherOn B) (plaintext : ByteArray) : Option ByteArray := encrypt cipher (Cbc.pad plaintext (size B))
@[inherit_doc encryptPadded] def decryptPadded (cipher : CipherOn B) (ciphertext : ByteArray) : Option ByteArray :=
  (decrypt cipher ciphertext).bind (Cbc.unpad? · (size B))

/-! ## What is encrypted is decrypted -/

theorem blocks_eq_append (f : B → B) (text : ByteArray) (n i : Nat) (output : ByteArray) :
    blocks f text n i output = output ++ blocks f text n i .empty := by
  induction n generalizing i output with
  | zero => simp [blocks]
  | succ n ih => rw [blocks, blocks, ih, ih (output := BlockType.push _ .empty), BlockType.push_eq_append _ output, ByteArray.append_assoc]

@[simp] theorem size_blocks (f : B → B) (text : ByteArray) (n i : Nat) (output : ByteArray) :
    (blocks f text n i output).size = output.size + n * size B := by
  induction n generalizing i output with
  | zero => simp [blocks]
  | succ n ih => rw [blocks, ih, BlockType.size_push, Nat.succ_mul]; omega

theorem blocks_blocks {f g : B → B} (h : ∀ b, g (f b) = b) (text : ByteArray) (n i : Nat) (le : i + n * size B ≤ text.size) (before output : ByteArray) :
    blocks g (before ++ blocks f text n i .empty) n before.size output = output ++ text.extract i (i + n * size B) := by
  induction n generalizing i before output with
  | zero => simp [blocks]
  | succ n ih =>
    rw [Nat.succ_mul] at le ⊢
    simp only [blocks]
    rw [blocks_eq_append f, ← ByteArray.append_assoc]
    simp only [Cbc.read_between, h]
    rw [show before.size + size B = (before ++ BlockType.push (f (BlockType.read text i)) .empty).size by simp, ih _ (by omega), BlockType.push_eq_append,
      BlockType.bytes_read (by omega), ByteArray.append_assoc, ← ByteArray.extract_eq_extract_append_extract (i + size B) (by omega) (by omega)]
    congr 2
    omega

theorem onBlocks_onBlocks {f g : B → B} (h : ∀ b, g (f b) = b) {text result : ByteArray} (is : onBlocks f text = some result) : onBlocks g result = some text := by
  unfold onBlocks at is
  split at is
  · next whole =>
    simp only [Option.some.injEq] at is
    subst is
    have size := Cbc.div_mul_size (B := B) whole
    have := blocks_blocks h text (text.size / BlockType.size B) 0 (by omega) .empty .empty
    simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add, size, ByteArray.extract_zero_size] at this
    simp [onBlocks, size, whole, this]
  · simp at is

/-- spec 063 FR5: what is encrypted is decrypted, and nothing else is. -/
theorem decrypt_iff {cipher : CipherOn B} {plaintext ciphertext : ByteArray} : decrypt cipher ciphertext = some plaintext ↔ encrypt cipher plaintext = some ciphertext :=
  ⟨onBlocks_onBlocks cipher.encrypt_decrypt, onBlocks_onBlocks cipher.decrypt_encrypt⟩

end Crypto.Ecb
