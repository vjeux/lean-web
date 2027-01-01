import Crypto.Cipher.Aead
import Crypto.Cipher.ChaCha20
import Crypto.Mac.Poly1305

/-!
# AEAD_CHACHA20_POLY1305

RFC 8439, 2.8: authenticated encryption with additional data.
-/

namespace Crypto.ChaCha20Poly1305

/-- What Poly1305 reads (2.8): the additional data and the ciphertext, each with zeros up to sixteen bytes, and their lengths. -/
def tagInput (aad ciphertext : ByteArray) : ByteArray := fillTo 16 aad ++ fillTo 16 ciphertext ++ ofNatLE 8 aad.size ++ ofNatLE 8 ciphertext.size

/-- The tag of a ciphertext and additional data (2.8), under the one-time key that the block for the counter 0 gives (2.6). -/
def tag (key nonce aad ciphertext : ByteArray) : ByteArray :=
  let oneTimeKey := (ChaCha20.block key 0 nonce).extract 0 32
  Poly1305.tag oneTimeKey (tagInput aad ciphertext)

/-- Whether these lengths in bytes are those that the algorithm has (2.8): a key of 32, a nonce of 12, a text that the block
counter reaches, of 2^32 - 1 blocks of 64 at most, and additional data whose length is a word of 64 bits. -/
def supported (key nonce text aad : Nat) : Bool :=
  key = 32 && nonce = 12 && text ≤ (2 ^ 32 - 1) * 64 && aad < 2 ^ 64

/-- Encryption (2.8): the ciphertext, and after it its tag of 16 bytes; `none` for lengths that the algorithm does not have. -/
def encrypt (key nonce plaintext aad : ByteArray) : Option ByteArray :=
  if supported key.size nonce.size plaintext.size aad.size then
    let ciphertext := ChaCha20.combine key 1 nonce plaintext
    some (ciphertext ++ tag key nonce aad ciphertext)
  else none

/-- Decryption (2.8) of a ciphertext with its tag after it: the plaintext, or `none` when the tag is another one. -/
def decrypt (key nonce sealed aad : ByteArray) : Option ByteArray :=
  let size := sealed.size - 16
  if 16 ≤ sealed.size ∧ supported key.size nonce.size size aad.size then
    let ciphertext := sealed.extract 0 size
    if sealed.extract size sealed.size = tag key nonce aad ciphertext then some (ChaCha20.combine key 1 nonce ciphertext) else none
  else none

/-! ## What is encrypted is decrypted -/

@[simp] theorem size_tag (key nonce aad ciphertext : ByteArray) : (tag key nonce aad ciphertext).size = 16 := by simp [tag]

theorem size_encrypt {key nonce plaintext aad sealed : ByteArray} (h : encrypt key nonce plaintext aad = some sealed) :
    sealed.size = plaintext.size + 16 := by
  unfold encrypt at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp
  · simp at h

/-- spec 063 FR5: what is encrypted is decrypted, under any key. -/
theorem decrypt_encrypt {key nonce plaintext aad sealed : ByteArray} (h : encrypt key nonce plaintext aad = some sealed) :
    decrypt key nonce sealed aad = some plaintext := by
  have size := size_encrypt h
  unfold encrypt at h
  split at h
  · next allowed =>
    simp only [Option.some.injEq] at h
    subst h
    have parts := extract_append_tag (text := ChaCha20.combine key 1 nonce plaintext)
      (tag := tag key nonce aad (ChaCha20.combine key 1 nonce plaintext)) (size := 16) (by simp)
    simp only [decrypt, parts.1, parts.2, ChaCha20.combine_combine]
    rw [size, Nat.add_sub_cancel, ite_eq_left ⟨by omega, allowed⟩, ite_eq_left trivial]
  · simp at h

/-- spec 063 FR5: only what is encrypted is decrypted: a ciphertext, a tag and additional data that belong together. -/
theorem encrypt_decrypt {key nonce plaintext aad sealed : ByteArray} (h : decrypt key nonce sealed aad = some plaintext) :
    encrypt key nonce plaintext aad = some sealed := by
  simp only [decrypt] at h
  split at h
  · next allowed =>
    split at h
    · next right =>
      simp only [Option.some.injEq] at h
      subst h
      have size : (sealed.extract 0 (sealed.size - 16)).size = sealed.size - 16 := by simp
      simp only [encrypt, ChaCha20.size_combine, ChaCha20.combine_combine, size, allowed.2, ite_true, ← right,
        append_extract_tag allowed.1]
    · simp at h
  · simp at h

/-- The algorithm under a key (RFC 8439, 2.8). With a key that is not of 32 bytes it encrypts nothing. -/
def aead (key : ByteArray) : Aead where
  nonceSize := 12
  tagSize := 16
  encrypt := encrypt key
  decrypt := decrypt key
  size_encrypt := size_encrypt
  decrypt_encrypt := decrypt_encrypt
  encrypt_decrypt := encrypt_decrypt

end Crypto.ChaCha20Poly1305
