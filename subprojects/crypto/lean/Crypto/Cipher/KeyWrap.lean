import Crypto.Cipher.Block

/-!
# AES key wrap

RFC 3394, in the description that works in place: a register `A` of 64 bits, and one for each 64 bits of the key data.
-/

namespace Crypto.KeyWrap

/-- The default initial value (2.2.3.1). -/
def initialValue : UInt64 := 0xa6a6a6a6a6a6a6a6

/-- The `n` steps from the one after `t` on (2.2.1, step 2). -/
def wrapSteps (cipher : BlockCipher) : (n t : Nat) → (a : UInt64) → (r : Array UInt64) → UInt64 × Array UInt64
  | 0, _, a, r => (a, r)
  | n + 1, t, a, r =>
    let i := t % r.size
    let b := cipher.encrypt ⟨a, r.getD i 0⟩
    wrapSteps cipher n (t + 1) (b.high ^^^ (t + 1).toUInt64) (r.setIfInBounds i b.low)

/-- The steps from the one numbered `t` down to the first (2.2.2, step 2). -/
def unwrapSteps (cipher : BlockCipher) : (t : Nat) → (a : UInt64) → (r : Array UInt64) → UInt64 × Array UInt64
  | 0, a, r => (a, r)
  | t + 1, a, r =>
    let i := t % r.size
    let b := cipher.decrypt ⟨a ^^^ (t + 1).toUInt64, r.getD i 0⟩
    unwrapSteps cipher t b.high (r.setIfInBounds i b.low)

/-- The words of 64 bits that bytes are. -/
def words (bytes : ByteArray) : Array UInt64 := Array.ofFn fun i : Fin (bytes.size / 8) => read64BE bytes (8 * i)

/-- The bytes of words. -/
def bytes (words : Array UInt64) : ByteArray := words.foldl push64BE .empty

/-- Key wrap (2.2.1); `none` when the key data is not whole blocks of 64 bits, two of them at least (2). A standard can have another initial value (2.2.3.2), and Node takes any. -/
def wrap (cipher : BlockCipher) (keyData : ByteArray) (initial : UInt64 := initialValue) : Option ByteArray :=
  if keyData.size % 8 = 0 ∧ 16 ≤ keyData.size then
    let r := words keyData
    -- [RFC 3565: 2.3.2/1]
    let (a, r) := wrapSteps cipher (6 * r.size) 0 initial r
    -- [RFC 3565: 2.3.2/2]
    some (push64BE .empty a ++ bytes r)
  else none

/-- Key unwrap (2.2.2): the key data; `none` when the ciphertext is of no key data that can be wrapped, and when what comes out in
the first register is not the initial value (2.2.3). -/
def unwrap (cipher : BlockCipher) (ciphertext : ByteArray) (initial : UInt64 := initialValue) : Option ByteArray :=
  if ciphertext.size % 8 = 0 ∧ 24 ≤ ciphertext.size then
    let r := words (ciphertext.extract 8 ciphertext.size)
    let (a, r) := unwrapSteps cipher (6 * r.size) (read64BE ciphertext 0) r
    -- [RFC 3565: 2.3.2/2]
    if a = initial then some (bytes r) else none
  else none

/-! ## What is wrapped is unwrapped -/

@[simp] theorem size_wrapSteps (cipher : BlockCipher) (n t : Nat) (a : UInt64) (r : Array UInt64) :
    (wrapSteps cipher n t a r).2.size = r.size := by
  induction n generalizing t a r with
  | zero => rfl
  | succ n ih => rw [wrapSteps, ih, Array.size_setIfInBounds]

/-- The steps back undo the steps. -/
theorem unwrapSteps_wrapSteps (cipher : BlockCipher) (n t : Nat) (a : UInt64) (r : Array UInt64) (h : 0 < r.size) :
    unwrapSteps cipher (t + n) (wrapSteps cipher n t a r).1 (wrapSteps cipher n t a r).2 = unwrapSteps cipher t a r := by
  induction n generalizing t a r with
  | zero => rfl
  | succ n ih =>
    have lt : t % r.size < r.size := Nat.mod_lt _ h
    rw [wrapSteps, show t + (n + 1) = t + 1 + n by omega, ih _ _ _ (by simpa using h), unwrapSteps]
    simp only [Array.size_setIfInBounds, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_self_of_lt lt, Option.getD_some, cipher.decrypt_encrypt]
    congr 1
    apply Array.ext (by simp)
    intro i hi hi'
    simp only [Array.setIfInBounds_setIfInBounds]
    rw [Array.getElem_setIfInBounds hi']
    split
    · next eq => subst eq; simp [Array.getElem?_eq_getElem lt]
    · rfl

/-- The steps undo the steps back. -/
theorem wrapSteps_unwrapSteps (cipher : BlockCipher) (t m : Nat) (a : UInt64) (r : Array UInt64) (h : 0 < r.size) :
    wrapSteps cipher (t + m) 0 (unwrapSteps cipher t a r).1 (unwrapSteps cipher t a r).2 = wrapSteps cipher m t a r := by
  induction t generalizing m a r with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih =>
    have lt : t % r.size < r.size := Nat.mod_lt _ h
    rw [unwrapSteps, show t + 1 + m = t + (m + 1) by omega, ih _ _ _ (by simpa using h), wrapSteps]
    simp only [Array.size_setIfInBounds, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_self_of_lt lt, Option.getD_some, cipher.encrypt_decrypt]
    congr 1
    apply Array.ext (by simp)
    intro i hi hi'
    simp only [Array.setIfInBounds_setIfInBounds]
    rw [Array.getElem_setIfInBounds hi']
    split
    · next eq => subst eq; simp [Array.getElem?_eq_getElem lt]
    · rfl

@[simp] theorem size_unwrapSteps (cipher : BlockCipher) (t : Nat) (a : UInt64) (r : Array UInt64) :
    (unwrapSteps cipher t a r).2.size = r.size := by
  induction t generalizing a r with
  | zero => rfl
  | succ t ih => rw [unwrapSteps, ih, Array.size_setIfInBounds]

theorem foldl_push (l : List UInt64) (output : ByteArray) : l.foldl push64BE output = output ++ l.foldl push64BE .empty := by
  induction l generalizing output with
  | nil => simp
  | cons w l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (push64BE .empty w), push64BE_eq_append output, ByteArray.append_assoc]

theorem size_foldl_push (l : List UInt64) (output : ByteArray) : (l.foldl push64BE output).size = output.size + 8 * l.length := by
  induction l generalizing output with
  | nil => simp
  | cons w l ih => rw [List.foldl_cons, ih, size_push64BE, List.length_cons]; omega

@[simp] theorem size_bytes (r : Array UInt64) : (bytes r).size = 8 * r.size := by
  rw [bytes, ← Array.foldl_toList, size_foldl_push]
  simp

theorem read_foldl_push (l : List UInt64) (output : ByteArray) (i : Nat) (h : i < l.length) :
    read64BE (l.foldl push64BE output) (output.size + 8 * i) = l[i] := by
  induction l generalizing output i with
  | nil => simp at h
  | cons w l ih =>
    rw [List.foldl_cons]
    cases i with
    | zero =>
      rw [foldl_push, read64BE_append_left (by simp), push64BE_eq_append]
      exact (read64BE_append_right (i := 0) (by simp)).trans (read64BE_push64BE w)
    | succ i =>
      have := ih (push64BE output w) i (by simpa using h)
      rw [size_push64BE] at this
      rw [show output.size + 8 * (i + 1) = output.size + 8 + 8 * i by omega, this]
      rfl

/-- Words are read back from their bytes. -/
theorem words_bytes (r : Array UInt64) : words (bytes r) = r := by
  apply Array.ext (by simp [words])
  intro i hi hi'
  have := read_foldl_push r.toList .empty i (by simpa using hi')
  simp only [words, Array.getElem_ofFn]
  rw [bytes, ← Array.foldl_toList]
  simpa using this

/-- Two strings of whole words are the same when all their words are. -/
theorem ext_words {a b : ByteArray} (size : a.size = b.size) (whole : a.size % 8 = 0)
    (h : ∀ i < a.size / 8, read64BE a (8 * i) = read64BE b (8 * i)) : a = b := by
  refine ext_getElem! size fun k hk => ?_
  have part (c : ByteArray) (hc : 8 * (k / 8) + 8 ≤ c.size) :
      c[k]! = (push64BE .empty (read64BE c (8 * (k / 8))))[k % 8]! := by
    rw [push64BE_read64BE hc, getElem!_extract (by simp; omega), show 8 * (k / 8) + k % 8 = k by omega]
  rw [part a (by omega), part b (by omega), h _ (by omega)]

/-- The bytes of the words that bytes are. -/
theorem bytes_words {data : ByteArray} (h : data.size % 8 = 0) : bytes (words data) = data := by
  have size : (bytes (words data)).size = data.size := by simp [words]; omega
  refine ext_words size (by omega) fun i hi => ?_
  rw [size] at hi
  have := congrArg (·[i]?) (words_bytes (words data))
  simpa [words, size, hi] using this

/-- spec 063 FR5: what is wrapped is unwrapped, under any key. -/
theorem unwrap_wrap {cipher : BlockCipher} {keyData ciphertext : ByteArray} {initial : UInt64} (h : wrap cipher keyData initial = some ciphertext) :
    unwrap cipher ciphertext initial = some keyData := by
  unfold wrap at h
  split at h
  · next allowed =>
    simp only [Option.some.injEq] at h
    subst h
    have size : (words keyData).size = keyData.size / 8 := by simp [words]
    have back := unwrapSteps_wrapSteps cipher (6 * (words keyData).size) 0 initial (words keyData) (by omega)
    generalize hw : wrapSteps cipher (6 * (words keyData).size) 0 initial (words keyData) = w at back
    have size' : w.2.size = (words keyData).size := by rw [← hw, size_wrapSteps]
    have first : (push64BE .empty w.1 ++ bytes w.2).extract 8 (push64BE .empty w.1 ++ bytes w.2).size = bytes w.2 :=
      ByteArray.extract_append_eq_right (by simp) (by simp)
    have read : read64BE (push64BE .empty w.1 ++ bytes w.2) 0 = w.1 := by
      rw [read64BE_append_left (by simp), read64BE_push64BE]
    have total : (push64BE .empty w.1 ++ bytes w.2).size = 8 + keyData.size := by simp [size', size]; omega
    simp only [unwrap, first, read, words_bytes, size', Nat.zero_add] at back ⊢
    rw [ite_eq_left ⟨by omega, by omega⟩, back]
    simp [unwrapSteps, bytes_words allowed.1]
  · simp at h

/-- spec 063 FR5: only what is wrapped is unwrapped. -/
theorem wrap_unwrap {cipher : BlockCipher} {keyData ciphertext : ByteArray} {initial : UInt64} (h : unwrap cipher ciphertext initial = some keyData) :
    wrap cipher keyData initial = some ciphertext := by
  unfold unwrap at h
  split at h
  · next allowed =>
    simp only at h
    split at h
    · next first =>
      simp only [Option.some.injEq] at h
      subst h
      generalize hr : words (ciphertext.extract 8 ciphertext.size) = r at first ⊢
      have size : r.size = (ciphertext.size - 8) / 8 := by rw [← hr]; simp [words]
      have again := wrapSteps_unwrapSteps cipher (6 * r.size) 0 (read64BE ciphertext 0) r (by omega)
      rw [first, Nat.add_zero] at again
      have rest : bytes r = ciphertext.extract 8 ciphertext.size := by rw [← hr]; exact bytes_words (by simp; omega)
      have start : push64BE .empty (read64BE ciphertext 0) = ciphertext.extract 0 8 := push64BE_read64BE (by omega)
      simp only [wrap, size_bytes, size_unwrapSteps, words_bytes, again, wrapSteps, rest, start]
      rw [ite_eq_left ⟨by omega, by omega⟩, ← ByteArray.extract_eq_extract_append_extract 8 (by omega) (by omega)]
      simp
    · simp at h
  · simp at h

end Crypto.KeyWrap
