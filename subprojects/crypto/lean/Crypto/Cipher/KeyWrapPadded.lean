import Crypto.Cipher.KeyWrap

/-!
# AES key wrap with padding

SP 800-38F, 6.3, and RFC 5649: key wrap for key data of any number of bytes from 1 on.
-/

namespace Crypto.KeyWrapPadded

/-- The integrity check value ICV2 (SP 800-38F, 6.3, Algorithm 5, step 1), the first half of the alternative initial value (RFC 5649, 3). -/
def icv2 : UInt32 := 0xa65959a6

/-- KWP-AE (SP 800-38F, Algorithm 5): what is wrapped is the value, the length of the plaintext in bytes, the plaintext and zeros. `none` for no byte and for 2^32 or more (SP 800-38F, 5.3.1). -/
def wrap (cipher : BlockCipher) (plaintext : ByteArray) (icv2 : UInt32 := icv2) : Option ByteArray :=
  if 1 ≤ plaintext.size ∧ plaintext.size < 2 ^ 32 then
    let a := icv2.toUInt64 <<< 32 ||| plaintext.size.toUInt64
    let r := KeyWrap.words (fillTo 8 plaintext)
    if plaintext.size ≤ 8 then some (cipher.encrypt ⟨a, r.getD 0 0⟩).bytes
    else
      let (a, r) := KeyWrap.wrapSteps cipher (6 * r.size) 0 a r
      some (push64BE .empty a ++ KeyWrap.bytes r)
  else none

/-- What the steps back give (Algorithm 6, step 4): the first semiblock and the others. -/
def unwrapped (cipher : BlockCipher) (ciphertext : ByteArray) : UInt64 × ByteArray :=
  if ciphertext.size = 16 then
    let b := cipher.decrypt (Block.read ciphertext 0)
    (b.high, push64BE .empty b.low)
  else
    let r := KeyWrap.words (ciphertext.extract 8 ciphertext.size)
    let (a, r) := KeyWrap.unwrapSteps cipher (6 * r.size) (read64BE ciphertext 0) r
    (a, KeyWrap.bytes r)

/-- KWP-AD (SP 800-38F, Algorithm 6): `none` is FAIL. The value has to be there, the length has to be one that the semiblocks can have, and what stands behind it has to be zeros (RFC 5649, 3, the three checks). -/
def unwrap (cipher : BlockCipher) (ciphertext : ByteArray) (icv2 : UInt32 := icv2) : Option ByteArray :=
  if ciphertext.size % 8 = 0 ∧ 16 ≤ ciphertext.size then
    let (a, padded) := unwrapped cipher ciphertext
    let size := a.toUInt32.toNat
    if (a >>> 32).toUInt32 = icv2 ∧ size ≤ padded.size ∧ padded.size < size + 8 ∧ padded.extract size padded.size = zeros (padded.size - size) then
      some (padded.extract 0 size)
    else none
  else none

/-! ## What is wrapped is unwrapped -/

theorem size_fillTo (n : Nat) (h : 0 < n) (bytes : ByteArray) : (fillTo n bytes).size % n = 0 ∧ bytes.size ≤ (fillTo n bytes).size ∧ (fillTo n bytes).size < bytes.size + n := by
  have lt := Nat.mod_lt bytes.size h
  have parts := Nat.div_add_mod bytes.size n
  have size : (fillTo n bytes).size = bytes.size + (n - bytes.size % n) % n := by simp [fillTo]
  by_cases whole : bytes.size % n = 0
  · rw [size, whole, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; omega
  · have less : (n - bytes.size % n) % n = n - bytes.size % n := Nat.mod_eq_of_lt (by omega)
    rw [size, less]
    refine ⟨?_, by omega, by omega⟩
    have : bytes.size + (n - bytes.size % n) = n * (bytes.size / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]

/-- spec 063 FR5: what is wrapped is unwrapped, for every number of bytes. -/
theorem unwrap_wrap {cipher : BlockCipher} {plaintext ciphertext : ByteArray} {icv2 : UInt32} (h : wrap cipher plaintext icv2 = some ciphertext) :
    unwrap cipher ciphertext icv2 = some plaintext := by
  have ⟨whole, enough, less⟩ := size_fillTo 8 (by decide) plaintext
  unfold wrap at h
  split at h
  · next allowed =>
    have high : ((icv2.toUInt64 <<< 32 ||| plaintext.size.toUInt64) >>> 32).toUInt32 = icv2 := by
      have : plaintext.size.toUInt64 = (plaintext.size.toUInt32).toUInt64 := by
        apply UInt64.toNat_inj.mp; simp; omega
      rw [this, high_half]
    have low : (icv2.toUInt64 <<< 32 ||| plaintext.size.toUInt64).toUInt32.toNat = plaintext.size := by
      have : plaintext.size.toUInt64 = (plaintext.size.toUInt32).toUInt64 := by
        apply UInt64.toNat_inj.mp; simp; omega
      rw [this, low_half]; simp; omega
    have rest : (fillTo 8 plaintext).extract plaintext.size (fillTo 8 plaintext).size = zeros ((fillTo 8 plaintext).size - plaintext.size) := by
      rw [fillTo, ByteArray.extract_append_eq_right rfl (by simp)]; simp
    have start : (fillTo 8 plaintext).extract 0 plaintext.size = plaintext := by rw [fillTo, ByteArray.extract_append_eq_left rfl]
    have back (size : ciphertext.size % 8 = 0 ∧ 16 ≤ ciphertext.size)
        (is : unwrapped cipher ciphertext = (icv2.toUInt64 <<< 32 ||| plaintext.size.toUInt64, fillTo 8 plaintext)) : unwrap cipher ciphertext icv2 = some plaintext := by
      rw [unwrap, ite_eq_left size, is]
      simp only [high, low, rest, start]
      exact ite_eq_left ⟨trivial, enough, less, trivial⟩
    simp only at h
    split at h
    · next small =>
      simp only [Option.some.injEq] at h
      have eight : (fillTo 8 plaintext).size = 8 := by omega
      have one : push64BE .empty ((KeyWrap.words (fillTo 8 plaintext)).getD 0 0) = fillTo 8 plaintext := by
        have := KeyWrap.bytes_words whole
        have size : (KeyWrap.words (fillTo 8 plaintext)).size = 1 := by simp [KeyWrap.words, eight]
        generalize KeyWrap.words (fillTo 8 plaintext) = r at this size
        obtain ⟨list⟩ := r
        match list, size with
        | [w], _ => simpa [KeyWrap.bytes] using this
      refine back (by rw [← h]; simp) ?_
      rw [unwrapped, ite_eq_left (by rw [← h]; simp), ← h]
      simp only [Block.read_bytes, cipher.decrypt_encrypt, one]
    · next large =>
      simp only [Option.some.injEq] at h
      have size : (KeyWrap.words (fillTo 8 plaintext)).size = (fillTo 8 plaintext).size / 8 := by simp [KeyWrap.words]
      have positive : 0 < (KeyWrap.words (fillTo 8 plaintext)).size := by omega
      have steps := KeyWrap.unwrapSteps_wrapSteps cipher (6 * (KeyWrap.words (fillTo 8 plaintext)).size) 0 (icv2.toUInt64 <<< 32 ||| plaintext.size.toUInt64) _ positive
      have kept := KeyWrap.size_wrapSteps cipher (6 * (KeyWrap.words (fillTo 8 plaintext)).size) 0 (icv2.toUInt64 <<< 32 ||| plaintext.size.toUInt64)
        (KeyWrap.words (fillTo 8 plaintext))
      generalize hw : KeyWrap.wrapSteps cipher (6 * (KeyWrap.words (fillTo 8 plaintext)).size) 0 (icv2.toUInt64 <<< 32 ||| plaintext.size.toUInt64)
        (KeyWrap.words (fillTo 8 plaintext)) = out at h steps kept
      obtain ⟨a, r⟩ := out
      simp only at h steps kept
      have long : ciphertext.size = 8 + 8 * r.size := by rw [← h]; simp
      refine back (by omega) ?_
      have first : read64BE ciphertext 0 = a := by rw [← h, read64BE_append_left (by simp), read64BE_push64BE]
      have others : ciphertext.extract 8 ciphertext.size = KeyWrap.bytes r := by
        rw [← h, ByteArray.extract_append_eq_right (by simp) (by simp)]
      rw [Nat.zero_add] at steps
      rw [unwrapped, ite_eq_right (by omega), others, KeyWrap.words_bytes, first]
      simp only [kept, steps, KeyWrap.unwrapSteps, KeyWrap.bytes_words whole]
  · simp at h

end Crypto.KeyWrapPadded
