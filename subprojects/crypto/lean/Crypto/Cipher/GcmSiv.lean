import Crypto.Cipher.Aes
import Crypto.Cipher.Double
import Crypto.Cipher.Gcm

/-!
# AES-GCM-SIV

RFC 8452: authenticated encryption that stays safe when a nonce comes twice. Its polynomial authenticator POLYVAL reads strings with the bits in the other order than GCM's GHASH does.
-/

namespace Crypto.GcmSiv

/-- mulX_GHASH (A): an element of GHASH's field times x. -/
def mulX (h : Block) : Block := ⟨if h.low &&& 1 = 1 then h.high >>> 1 ^^^ 0xe100000000000000 else h.high >>> 1, h.low >>> 1 ||| h.high <<< 63⟩

/-- POLYVAL (3) of a string of whole blocks, by GHASH: POLYVAL(H, X_1, …) = ByteReverse(GHASH(mulX_GHASH(ByteReverse(H)), ByteReverse(X_1), …)) (A). -/
def polyval (h : Block) (string : ByteArray) : Block :=
  (go (mulX h.reverse) (string.size / 16) 0 .zero).reverse
where
  go (key : Block) : (n i : Nat) → Block → Block
    | 0, _, y => y
    | n + 1, i, y => go key n (i + 16) (Gcm.multiply (y.xor (Block.read string i).reverse) key)

/-- derive_keys (4): the key for the authenticator and the cipher under the key for the message, from a key-generating key of 16 or 32 bytes and a nonce. Of each of the four or six blocks that are encrypted the first eight bytes count. With `takes192`
a key of 24 bytes is one too, which the text does not have: of five blocks then. OpenSSL's `aes-192-gcm-siv`, and so Node's, is that. -/
def messageKeys (key nonce : ByteArray) (takes192 : Bool := false) : Option (ByteArray × ByteArray) := do
  if key.size ≠ 16 ∧ key.size ≠ 32 ∧ ¬(takes192 ∧ key.size = 24) then none
  let generator ← Aes.withKey key
  let own := fun (i : Nat) => (generator.encrypt (Block.read (ofNatLE 4 i ++ nonce) 0)).bytes.extract 0 8
  return (own 0 ++ own 1, own 2 ++ own 3 ++ (if key.size = 32 then own 4 ++ own 5 else if key.size = 24 then own 4 else .empty))

@[inherit_doc messageKeys] def deriveKeys (key nonce : ByteArray) (takes192 : Bool := false) : Option (Block × BlockCipher) := do
  let (own, message) ← messageKeys key nonce takes192
  return (Block.read own 0, ← Aes.withKey message)

/-- What POLYVAL reads (4): the additional data and the plaintext, each with zeros up to whole blocks, and the length block. -/
def tagInput (plaintext aad : ByteArray) : ByteArray := fillTo 16 aad ++ fillTo 16 plaintext ++ ofNatLE 8 (8 * aad.size) ++ ofNatLE 8 (8 * plaintext.size)

/-- "XOR the first twelve bytes of S_s with the nonce" (4). -/
def withNonce (s : Block) (nonce : ByteArray) : Block := s.xor (Block.read (nonce ++ zeros 4) 0)

/-- "[C]lear the most significant bit of the last byte" (4). -/
def clearBit (s : Block) : Block := ⟨s.high, s.low &&& 0xffffffffffffff7f⟩

/-- The tag of a plaintext (4): what POLYVAL gives, with the nonce added to its first twelve bytes and its last byte's first bit cleared, encrypted. -/
def tag (h : Block) (cipher : BlockCipher) (nonce plaintext aad : ByteArray) : ByteArray :=
  (cipher.encrypt (clearBit (withNonce (polyval h (tagInput plaintext aad)) nonce))).bytes

/-- The key stream of AES_CTR (4): the first four bytes of the counter block are a number with its lowest byte first, which grows modulo 2^32. -/
def keyStream (cipher : BlockCipher) : (n : Nat) → (counter : Block) → (stream : ByteArray) → ByteArray
  | 0, _, stream => stream
  | n + 1, counter, stream =>
    let count := (reverse64 counter.high).toUInt32 + 1
    keyStream cipher n ⟨reverse64 (reverse64 counter.high &&& 0xffffffff00000000 ||| count.toUInt64), counter.low⟩ ((cipher.encrypt counter).push stream)

/-- "The initial counter block is the tag with the most significant bit of the last byte set to one." (4) -/
def firstCounter (tag : ByteArray) : Block :=
  let t := Block.read tag 0
  ⟨t.high, t.low ||| 0x80⟩

/-- A text combined with the key stream of a tag (4). -/
def combine (cipher : BlockCipher) (tag text : ByteArray) : ByteArray :=
  xor text (keyStream cipher (Ctr.blockCount text) (firstCounter tag) .empty)

/-- The lengths that there are (4, 6): a nonce of twelve bytes, and a plaintext and additional data of 2^36 bytes at most. -/
def supported (nonce plaintext aad : Nat) : Bool := nonce = 12 && plaintext ≤ 2 ^ 36 && aad ≤ 2 ^ 36

/-- encrypt (4): the ciphertext and its tag. `none` for a key or a length that there is not. -/
def encrypt (key nonce plaintext aad : ByteArray) (takes192 : Bool := false) : Option ByteArray :=
  if supported nonce.size plaintext.size aad.size then
    (deriveKeys key nonce takes192).map fun (h, cipher) =>
      let t := tag h cipher nonce plaintext aad
      combine cipher t plaintext ++ t
  else none

/-- decrypt (5): `none` is fail(). -/
def decrypt (key nonce ciphertext aad : ByteArray) (takes192 : Bool := false) : Option ByteArray :=
  let size := ciphertext.size - 16
  if 16 ≤ ciphertext.size ∧ supported nonce.size size aad.size then
    (deriveKeys key nonce takes192).bind fun (h, cipher) =>
      let t := ciphertext.extract size ciphertext.size
      let plaintext := combine cipher t (ciphertext.extract 0 size)
      if t = tag h cipher nonce plaintext aad then some plaintext else none
  else none

/-! ## What is encrypted is decrypted -/

@[simp] theorem size_keyStream (cipher : BlockCipher) (n : Nat) (counter : Block) (stream : ByteArray) : (keyStream cipher n counter stream).size = stream.size + 16 * n := by
  induction n generalizing counter stream with
  | zero => simp [keyStream]
  | succ n ih => rw [keyStream, ih, Block.size_push]; omega

@[simp] theorem size_combine (cipher : BlockCipher) (t text : ByteArray) : (combine cipher t text).size = text.size := by
  simp [combine, Ctr.blockCount]; omega

theorem combine_combine (cipher : BlockCipher) (t text : ByteArray) : combine cipher t (combine cipher t text) = text := by
  have count : Ctr.blockCount (combine cipher t text) = Ctr.blockCount text := by simp [Ctr.blockCount]
  rw [combine, count, combine]
  exact xor_xor_self (by simp [Ctr.blockCount]; omega)

@[simp] theorem size_tag (h : Block) (cipher : BlockCipher) (nonce plaintext aad : ByteArray) : (tag h cipher nonce plaintext aad).size = 16 := by simp [tag]

theorem size_encrypt {key nonce plaintext aad ciphertext : ByteArray} {takes192 : Bool} (h : encrypt key nonce plaintext aad takes192 = some ciphertext) : ciphertext.size = plaintext.size + 16 := by
  unfold encrypt at h
  split at h
  · cases hk : deriveKeys key nonce takes192 with
    | none => simp [hk] at h
    | some own => simp only [hk, Option.map_some, Option.some.injEq] at h; rw [← h]; simp
  · simp at h

/-- spec 063 FR5: what is encrypted is decrypted. -/
theorem decrypt_encrypt {key nonce plaintext aad ciphertext : ByteArray} {takes192 : Bool} (h : encrypt key nonce plaintext aad takes192 = some ciphertext) :
    decrypt key nonce ciphertext aad takes192 = some plaintext := by
  have size := size_encrypt h
  unfold encrypt at h
  split at h
  · next allowed =>
    cases hk : deriveKeys key nonce takes192 with
    | none => simp [hk] at h
    | some own =>
      obtain ⟨hash, cipher⟩ := own
      simp only [hk, Option.map_some, Option.some.injEq] at h
      have parts := extract_append_tag (text := combine cipher (tag hash cipher nonce plaintext aad) plaintext) (size_tag hash cipher nonce plaintext aad)
      rw [h] at parts
      have less : ciphertext.size - 16 = plaintext.size := by omega
      simp only [decrypt, hk, Option.bind_some, parts.1, parts.2, combine_combine]
      rw [less, ite_eq_left ⟨by omega, allowed⟩, ite_eq_left trivial]
  · simp at h

/-- spec 063 FR5: only what is encrypted is decrypted. -/
theorem encrypt_decrypt {key nonce plaintext aad ciphertext : ByteArray} {takes192 : Bool} (h : decrypt key nonce ciphertext aad takes192 = some plaintext) :
    encrypt key nonce plaintext aad takes192 = some ciphertext := by
  simp only [decrypt] at h
  split at h
  · next allowed =>
    cases hk : deriveKeys key nonce takes192 with
    | none => simp [hk] at h
    | some own =>
      obtain ⟨hash, cipher⟩ := own
      simp only [hk, Option.bind_some] at h
      split at h
      · next right =>
        simp only [Option.some.injEq] at h
        have size : plaintext.size = ciphertext.size - 16 := by rw [← h]; simp
        have back : combine cipher (ciphertext.extract (ciphertext.size - 16) ciphertext.size) plaintext = ciphertext.extract 0 (ciphertext.size - 16) := by
          rw [← h, combine_combine]
        rw [h] at right
        simp only [encrypt, hk, Option.map_some, ← right, back, size, allowed.2, ite_true, append_extract_tag allowed.1]
      · simp at h
  · simp at h

/-- AEAD_AES_128_GCM_SIV and AEAD_AES_256_GCM_SIV (6), by the size of the key-generating key. -/
def aead (key : ByteArray) : Aead where
  nonceSize := 12
  tagSize := 16
  encrypt := (encrypt key · · ·)
  decrypt := (decrypt key · · ·)
  size_encrypt := size_encrypt
  decrypt_encrypt := decrypt_encrypt
  encrypt_decrypt := encrypt_decrypt

end Crypto.GcmSiv
