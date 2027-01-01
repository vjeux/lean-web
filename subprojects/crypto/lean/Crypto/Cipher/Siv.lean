import Crypto.Cipher.Aead
import Crypto.Cipher.Ctr
import Crypto.Mac.Cmac

/-!
# Synthetic initialization vectors

RFC 5297: authenticated encryption that is deterministic, where the initialization vector is a code of all that goes in.
-/

namespace Crypto.Siv

/-- dbl of a string of 16 bytes (2.3). -/
def double (d : ByteArray) : ByteArray := (Block.read d 0).double.bytes

/-- `a` with `b` added to its last 16 bytes: xorend (2.1). -/
def xorEnd (a b : ByteArray) : ByteArray := a.extract 0 (a.size - b.size) ++ xor (a.extract (a.size - b.size) a.size) b

/-- S2V (2.4) under a key for CMAC, of a vector of strings. Of no string it is the code of the string <one>. -/
def s2v (cipher : BlockCipher) (strings : List ByteArray) : ByteArray :=
  match strings.reverse with
  | [] => Cmac.mac cipher (zeros 15 |>.push 1)
  | last :: before =>
    let d := before.reverse.foldl (fun d s => xor (double d) (Cmac.mac cipher s)) (Cmac.mac cipher (zeros 16))
    let t := if 16 ≤ last.size then xorEnd last d else xor (double d) (fillTo 16 (last.push 0x80))
    Cmac.mac cipher t

/-- The counter block of a synthetic vector: its bits 31 and 63 are cleared, where the last bit is the bit 0 (2.5, 2.6). -/
def counter (v : ByteArray) : Block :=
  let b := Block.read v 0
  ⟨b.high, b.low &&& 0x7fffffff7fffffff⟩

/-- How many strings of associated data there can be (2.6, 7): 126, of which a nonce is one. -/
def mostData : Nat := 126

/-- SIV-ENCRYPT (2.6) under the two halves of a key: V, and the ciphertext after it. -/
def encrypt (k1 k2 : BlockCipher) (data : List ByteArray) (plaintext : ByteArray) : Option ByteArray :=
  if data.length ≤ mostData then
    let v := s2v k1 (data ++ [plaintext])
    some (v ++ Ctr.combine k2 128 (counter v) plaintext)
  else none

/-- SIV-DECRYPT (2.7): `none` is FAIL, and what there is for less than the 16 bytes of V. -/
def decrypt (k1 k2 : BlockCipher) (data : List ByteArray) (z : ByteArray) : Option ByteArray :=
  if 16 ≤ z.size ∧ data.length ≤ mostData then
    let v := z.extract 0 16
    let plaintext := Ctr.combine k2 128 (counter v) (z.extract 16 z.size)
    if s2v k1 (data ++ [plaintext]) = v then some plaintext else none
  else none

/-- The two ciphers of a key (2.6): "K1 = leftmost(K, len(K)/2) and K2 = rightmost(K, len(K)/2)". The cipher is AES there, with keys of 128, 192 or 256 bits each. -/
def withKey (cipher : ByteArray → Option BlockCipher) (key : ByteArray) : Option (BlockCipher × BlockCipher) := do
  let half := key.size / 2
  if key.size % 2 ≠ 0 then none
  return (← cipher (key.extract 0 half), ← cipher (key.extract half key.size))

/-! ## What is encrypted is decrypted -/

@[simp] theorem size_s2v (cipher : BlockCipher) (strings : List ByteArray) : (s2v cipher strings).size = 16 := by
  rw [s2v]; split <;> simp [BlockType.size]

/-- spec 063 FR5: what is encrypted is decrypted. -/
theorem decrypt_encrypt {k1 k2 : BlockCipher} {data : List ByteArray} {plaintext z : ByteArray} (h : encrypt k1 k2 data plaintext = some z) :
    decrypt k1 k2 data z = some plaintext := by
  unfold encrypt at h
  split at h
  · next few =>
    simp only [Option.some.injEq] at h
    generalize hv : s2v k1 (data ++ [plaintext]) = v at h
    have size : v.size = 16 := by rw [← hv, size_s2v]
    have first : z.extract 0 16 = v := by rw [← h]; exact ByteArray.extract_append_eq_left size.symm
    have rest : z.extract 16 z.size = Ctr.combine k2 128 (counter v) plaintext := by
      rw [← h]; exact ByteArray.extract_append_eq_right size.symm (by simp [size])
    have long : 16 ≤ z.size := by rw [← h]; simp [size]
    simp only [decrypt, first, rest, Ctr.combine_combine, hv]
    rw [ite_eq_left ⟨long, few⟩, ite_eq_left trivial]
  · simp at h

/-- spec 063 FR5: only what is encrypted is decrypted. -/
theorem encrypt_decrypt {k1 k2 : BlockCipher} {data : List ByteArray} {plaintext z : ByteArray} (h : decrypt k1 k2 data z = some plaintext) :
    encrypt k1 k2 data plaintext = some z := by
  simp only [decrypt] at h
  split at h
  · next allowed =>
    split at h
    · next right =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [encrypt, right, allowed.2, ite_true, Ctr.combine_combine, Option.some.injEq]
      rw [← ByteArray.extract_eq_extract_append_extract 16 (by omega) allowed.1, ByteArray.extract_zero_size]
    · simp at h
  · simp at h

theorem size_encrypt {k1 k2 : BlockCipher} {data : List ByteArray} {plaintext z : ByteArray} (h : encrypt k1 k2 data plaintext = some z) : z.size = plaintext.size + 16 := by
  unfold encrypt at h
  split at h
  · simp only [Option.some.injEq] at h
    rw [← h]; simp; omega
  · simp at h

/-- AEAD_AES_SIV_CMAC_256, _384 and _512 (6.1 to 6.3): the associated data and the nonce are the two strings before the plaintext. A nonce has a byte at least, and here `nonceSize` of them. -/
def aead (k1 k2 : BlockCipher) (nonceSize : Nat) : Aead where
  nonceSize := nonceSize
  tagSize := 16
  encrypt nonce plaintext aad := if nonce.size = nonceSize then encrypt k1 k2 [aad, nonce] plaintext else none
  decrypt nonce ciphertext aad := if nonce.size = nonceSize then decrypt k1 k2 [aad, nonce] ciphertext else none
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

end Crypto.Siv
