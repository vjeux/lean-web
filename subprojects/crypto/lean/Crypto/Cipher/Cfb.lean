import Crypto.Basic.BitList
import Crypto.Cipher.Block

/-!
# Cipher feedback

SP 800-38A, 6.3, with segments of any number of bits, and for segments of whole bytes, which are the usual ones, without a look at each bit.
-/

namespace Crypto.Cfb

open BlockType (size)

variable {B : Type} [BlockType B]

/-! ## Segments of whole bytes -/

/-- CFB encryption of `n` segments of `k` bytes, the first at a place in the plaintext. `input` is the input block I_j as bytes (6.3): of the one before, the first `k` bytes fall out, and the ciphertext
segment comes in at the end. -/
@[specialize] def encryptSegments (cipher : CipherOn B) (k : Nat) (plaintext : ByteArray) : (n i : Nat) → (input output : ByteArray) → ByteArray
  | 0, _, _, output => output
  | n + 1, i, input, output =>
    let c := xor (plaintext.extract i (i + k)) (BlockType.bytes (cipher.encrypt (BlockType.read input 0)))
    encryptSegments cipher k plaintext n (i + k) (input.extract k input.size ++ c) (output ++ c)

/-- CFB decryption of `n` segments of `k` bytes, the first at a place in the ciphertext. -/
@[specialize] def decryptSegments (cipher : CipherOn B) (k : Nat) (ciphertext : ByteArray) : (n i : Nat) → (input output : ByteArray) → ByteArray
  | 0, _, _, output => output
  | n + 1, i, input, output =>
    let c := ciphertext.extract i (i + k)
    decryptSegments cipher k ciphertext n (i + k) (input.extract k input.size ++ c) (output ++ xor c (BlockType.bytes (cipher.encrypt (BlockType.read input 0))))

/-- How many segments of `k` bytes a text has, the last of which can be a shorter one. -/
def count (text : ByteArray) (k : Nat) : Nat := (text.size + k - 1) / k

/-- CFB encryption with segments of `k` bytes (6.3); `none` when one has no byte or more than a block. The text asks for whole segments (A). A shorter last one, which Node takes, is combined with as many of the first
bytes of its output block, as the last block in OFB mode is (6.4). -/
@[specialize] def encrypt (cipher : CipherOn B) (k : Nat) (iv : B) (plaintext : ByteArray) : Option ByteArray :=
  if 1 ≤ k ∧ k ≤ size B then some (encryptSegments cipher k plaintext (count plaintext k) 0 (BlockType.bytes iv) .empty) else none

/-- CFB decryption with segments of `k` bytes (6.3). -/
@[specialize] def decrypt (cipher : CipherOn B) (k : Nat) (iv : B) (ciphertext : ByteArray) : Option ByteArray :=
  if 1 ≤ k ∧ k ≤ size B then some (decryptSegments cipher k ciphertext (count ciphertext k) 0 (BlockType.bytes iv) .empty) else none

/-! ## Segments of any number of bits -/

/-- The exclusive or of two strings of bits, as long as the shorter one. -/
def xorBits (a b : List Bool) : List Bool := List.zipWith (· ^^ ·) a b

/-- The forward cipher on a block of bits. -/
def onBits (cipher : CipherOn B) (input : List Bool) : List Bool :=
  (Bits.toList { bytes := BlockType.bytes (cipher.encrypt (BlockType.read (Bits.ofList input).bytes 0)) })

/-- CFB encryption of `n` segments of `s` bits (6.3), for the input block I_1. -/
def encryptList (cipher : CipherOn B) (s : Nat) : (n : Nat) → (input plaintext : List Bool) → List Bool
  | 0, _, _ => []
  | n + 1, input, plaintext =>
    let c := xorBits (plaintext.take s) (onBits cipher input)
    c ++ encryptList cipher s n (input.drop s ++ c) (plaintext.drop s)

/-- CFB decryption with segments of `s` bits (6.3). -/
def decryptList (cipher : CipherOn B) (s : Nat) : (n : Nat) → (input ciphertext : List Bool) → List Bool
  | 0, _, _ => []
  | n + 1, input, ciphertext =>
    let c := ciphertext.take s
    xorBits c (onBits cipher input) ++ decryptList cipher s n (input.drop s ++ c) (ciphertext.drop s)

/-- How many segments of `s` bits a text has, the last of which can be a shorter one. -/
def segments (length s : Nat) : Nat := (length + s - 1) / s

theorem le_segments (length : Nat) {s : Nat} (one : 1 ≤ s) : length ≤ segments length s * s := by
  have := Nat.lt_div_mul_add (a := length + s - 1) one
  unfold segments
  omega

/-- CFB encryption of a text of any number of bits with segments of `s` bits (6.3); `none` unless 1 ≤ s ≤ b. -/
def encryptBits (cipher : CipherOn B) (s : Nat) (iv : B) (plaintext : Bits) : Option Bits :=
  if 1 ≤ s ∧ s ≤ 8 * size B then some (.ofList (encryptList cipher s (segments plaintext.length s) (Bits.toList { bytes := BlockType.bytes iv }) plaintext.toList)) else none

/-- CFB decryption with segments of `s` bits (6.3). -/
def decryptBits (cipher : CipherOn B) (s : Nat) (iv : B) (ciphertext : Bits) : Option Bits :=
  if 1 ≤ s ∧ s ≤ 8 * size B then some (.ofList (decryptList cipher s (segments ciphertext.length s) (Bits.toList { bytes := BlockType.bytes iv }) ciphertext.toList)) else none

/-! ## What is encrypted is decrypted -/

theorem encryptSegments_eq_append (cipher : CipherOn B) (k : Nat) (text : ByteArray) (n i : Nat) (input output : ByteArray) :
    encryptSegments cipher k text n i input output = output ++ encryptSegments cipher k text n i input .empty := by
  induction n generalizing i input output with
  | zero => simp [encryptSegments]
  | succ n ih => rw [encryptSegments, encryptSegments, ih, ih (output := ByteArray.empty ++ _), ByteArray.empty_append, ByteArray.append_assoc]

theorem encryptSegments_past (cipher : CipherOn B) (k : Nat) (text : ByteArray) (n i : Nat) (h : text.size ≤ i) (input output : ByteArray) :
    encryptSegments cipher k text n i input output = output := by
  induction n generalizing i input output with
  | zero => rfl
  | succ n ih =>
    rw [encryptSegments, ih _ (by omega)]
    have : (xor (text.extract i (i + k)) (BlockType.bytes (cipher.encrypt (BlockType.read input 0)))).size = 0 := by simp; omega
    rw [ByteArray.size_eq_zero_iff.mp this, ByteArray.append_empty]

theorem size_encryptSegments (cipher : CipherOn B) {k : Nat} (le : k ≤ size B) (text : ByteArray) (n i : Nat) (input output : ByteArray) (h : i ≤ text.size) :
    (encryptSegments cipher k text n i input output).size = output.size + (min (i + n * k) text.size - i) := by
  induction n generalizing i input output with
  | zero => simp [encryptSegments]; omega
  | succ n ih =>
    have own : (xor (text.extract i (i + k)) (BlockType.bytes (cipher.encrypt (BlockType.read input 0)))).size = min (i + k) text.size - i := by
      rw [size_xor, BlockType.bytes, BlockType.size_bytes]; simp; omega
    rw [Nat.succ_mul]
    by_cases more : i + k ≤ text.size
    · rw [encryptSegments, ih _ _ _ more, ByteArray.size_append, own]; omega
    · rw [encryptSegments, encryptSegments_past _ _ _ _ _ (by omega), ByteArray.size_append, own]; omega

/-- The decryption of segments after `before` gives the plaintext that they were made of. -/
theorem decryptSegments_encryptSegments (cipher : CipherOn B) {k : Nat} (le : k ≤ size B) (text : ByteArray) (n i : Nat) (h : i ≤ text.size) (input before output : ByteArray) :
    decryptSegments cipher k (before ++ encryptSegments cipher k text n i input .empty) n before.size input output = output ++ text.extract i (i + n * k) := by
  induction n generalizing i input before output with
  | zero => simp [decryptSegments]
  | succ n ih =>
    simp only [encryptSegments]
    generalize ho : BlockType.bytes (cipher.encrypt (BlockType.read input 0)) = o
    have so : o.size = size B := by rw [← ho, BlockType.bytes, BlockType.size_bytes]
    generalize hc : xor (text.extract i (i + k)) o = c
    have own : (text.extract i (i + k)).size = min (i + k) text.size - i := by simp
    have sc : c.size = min (i + k) text.size - i := by rw [← hc, size_xor, own]; omega
    have plain : xor c o = text.extract i (i + k) := by rw [← hc]; exact xor_xor_self (by omega)
    rw [ByteArray.empty_append, encryptSegments_eq_append, ← ByteArray.append_assoc, Nat.succ_mul]
    by_cases more : i + k ≤ text.size
    · have here : (before ++ c ++ encryptSegments cipher k text n (i + k) (input.extract k input.size ++ c) .empty).extract before.size (before.size + k) = c := by
        have := ByteArray.extract_append_size_add (a := before) (b := c ++ encryptSegments cipher k text n (i + k) (input.extract k input.size ++ c) .empty) (i := 0) (j := k)
        rw [Nat.add_zero] at this
        rw [ByteArray.append_assoc, this, ByteArray.extract_append_eq_left (by omega)]
      simp only [decryptSegments, here, ho, plain]
      rw [show before.size + k = (before ++ c).size by rw [ByteArray.size_append]; omega, ih _ more, ByteArray.append_assoc,
        ← ByteArray.extract_eq_extract_append_extract (i + k) (by omega) (by omega)]
      congr 2; omega
    · have rest : encryptSegments cipher k text n (i + k) (input.extract k input.size ++ c) .empty = .empty := encryptSegments_past _ _ _ _ _ (by omega) _ _
      have here : (before ++ c).extract before.size (before.size + k) = c := by
        have := ByteArray.extract_append_size_add (a := before) (b := c) (i := 0) (j := k)
        rw [Nat.add_zero] at this
        rw [this]
        refine ext_getElem! (by simp; omega) fun j hj => ?_
        rw [getElem!_extract hj, Nat.zero_add]
      have past : ∀ n j input output, (before ++ c).size ≤ j → decryptSegments cipher k (before ++ c) n j input output = output := by
        intro n
        induction n with
        | zero => intros; rfl
        | succ n ih' =>
          intro j input output h
          rw [decryptSegments, ih' _ _ _ (by omega)]
          have : (xor ((before ++ c).extract j (j + k)) (BlockType.bytes (cipher.encrypt (BlockType.read input 0)))).size = 0 := by simp at h ⊢; omega
          rw [ByteArray.size_eq_zero_iff.mp this, ByteArray.append_empty]
      rw [rest, ByteArray.append_empty]
      simp only [decryptSegments, here, ho, plain]
      rw [past _ _ _ _ (by rw [ByteArray.size_append]; omega)]
      congr 1
      refine ext_getElem! (by simp; omega) fun j hj => ?_
      rw [getElem!_extract hj, getElem!_extract (by simp at hj ⊢; omega)]

/-- spec 063 FR5: what is encrypted in segments of bytes is decrypted. -/
theorem decrypt_encrypt {cipher : CipherOn B} {k : Nat} {iv : B} {plaintext ciphertext : ByteArray} (h : encrypt cipher k iv plaintext = some ciphertext) :
    decrypt cipher k iv ciphertext = some plaintext := by
  unfold encrypt at h
  split at h
  · next allowed =>
    simp only [Option.some.injEq] at h
    have enough : plaintext.size ≤ count plaintext k * k := by
      have := Nat.lt_div_mul_add (a := plaintext.size + k - 1) (b := k) (by omega)
      rw [count]; omega
    have size : ciphertext.size = plaintext.size := by
      rw [← h, size_encryptSegments cipher allowed.2 _ _ _ _ _ (Nat.zero_le _)]; simp; omega
    have same : count ciphertext k = count plaintext k := by rw [count, count, size]
    have := decryptSegments_encryptSegments cipher allowed.2 plaintext (count plaintext k) 0 (Nat.zero_le _) (BlockType.bytes iv) .empty .empty
    rw [ByteArray.empty_append, h, ByteArray.size_empty, ByteArray.empty_append, Nat.zero_add] at this
    rw [decrypt, ite_eq_left allowed, same, this]
    congr 1
    exact ext_getElem! (by simp; omega) fun j hj => by rw [getElem!_extract hj, Nat.zero_add]
  · simp at h

theorem length_onBits (cipher : CipherOn B) (input : List Bool) : (onBits cipher input).length = 8 * size B := by
  simp [onBits, Bits.length, BlockType.bytes]

theorem xorBits_xorBits : ∀ (a b : List Bool), a.length ≤ b.length → xorBits (xorBits a b) b = a
  | [], _, _ => by simp [xorBits]
  | a :: as, [], h => by simp at h
  | a :: as, b :: bs, h => by
    have := xorBits_xorBits as bs (by simpa using h)
    simp only [xorBits] at this
    simp [xorBits, this]

omit [BlockType B] in
/-- Of no text there is no ciphertext. -/
theorem encryptList_nil [BlockType B] (cipher : CipherOn B) (s n : Nat) (input : List Bool) : encryptList cipher s n input [] = [] := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih => simp only [encryptList, xorBits, List.take_nil, List.zipWith_nil_left, List.append_nil, List.drop_nil, ih]

theorem decryptList_encryptList (cipher : CipherOn B) {s : Nat} (le : s ≤ 8 * size B) (n : Nat) (input plaintext : List Bool) (enough : plaintext.length ≤ n * s) :
    decryptList cipher s n input (encryptList cipher s n input plaintext) = plaintext := by
  induction n generalizing input plaintext with
  | zero => exact (List.eq_nil_of_length_eq_zero (by rw [Nat.zero_mul] at enough; omega)).symm
  | succ n ih =>
    simp only [encryptList]
    generalize ho : onBits cipher input = o
    have so : o.length = 8 * size B := by rw [← ho, length_onBits]
    generalize hc : xorBits (plaintext.take s) o = c
    have sc : c.length = min s plaintext.length := by rw [← hc, xorBits, List.length_zipWith, List.length_take]; omega
    have plain : xorBits c o = plaintext.take s := by rw [← hc]; exact xorBits_xorBits _ _ (by rw [List.length_take]; omega)
    have empty : plaintext.length < s → encryptList cipher s n (input.drop s ++ c) (plaintext.drop s) = [] := by
      intro short
      rw [show plaintext.drop s = [] from List.drop_eq_nil_of_le (by omega), encryptList_nil]
    have here : (c ++ encryptList cipher s n (input.drop s ++ c) (plaintext.drop s)).take s = c := by
      by_cases short : plaintext.length < s
      · rw [empty short, List.append_nil, List.take_of_length_le (by omega)]
      · rw [show s = c.length by omega, List.take_left]
    have rest : (c ++ encryptList cipher s n (input.drop s ++ c) (plaintext.drop s)).drop s = encryptList cipher s n (input.drop s ++ c) (plaintext.drop s) := by
      by_cases short : plaintext.length < s
      · rw [empty short, List.append_nil, List.drop_eq_nil_of_le (by omega)]
      · rw [show s = c.length by omega, List.drop_left]
    simp only [decryptList, here, rest, ho, plain]
    rw [Nat.succ_mul] at enough
    rw [ih _ _ (by rw [List.length_drop]; omega), List.take_append_drop]

theorem length_encryptList (cipher : CipherOn B) {s : Nat} (le : s ≤ 8 * size B) (n : Nat) (input plaintext : List Bool) (enough : plaintext.length ≤ n * s) :
    (encryptList cipher s n input plaintext).length = plaintext.length := by
  induction n generalizing input plaintext with
  | zero => rw [Nat.zero_mul] at enough; simp [encryptList]; omega
  | succ n ih =>
    rw [Nat.succ_mul] at enough
    simp [encryptList, ih _ _ (show (plaintext.drop s).length ≤ n * s by rw [List.length_drop]; omega), xorBits, length_onBits]; omega

/-- spec 063 FR5: what is encrypted in segments of any number of bits is decrypted. -/
theorem decryptBits_encryptBits {cipher : CipherOn B} {s : Nat} {iv : B} {plaintext ciphertext : Bits} (proper : plaintext.IsProper)
    (h : encryptBits cipher s iv plaintext = some ciphertext) : decryptBits cipher s iv ciphertext = some plaintext.clear := by
  unfold encryptBits at h
  split at h
  · next allowed =>
    simp only [Option.some.injEq] at h
    subst h
    have enough : plaintext.toList.length ≤ segments plaintext.length s * s := by rw [Bits.length_toList]; exact le_segments _ allowed.1
    rw [decryptBits, ite_eq_left allowed, Bits.length_ofList, length_encryptList cipher allowed.2 _ _ _ enough, Bits.toList_ofList, Bits.length_toList,
      decryptList_encryptList cipher allowed.2 _ _ _ enough, Bits.ofList_toList proper]
  · simp at h

end Crypto.Cfb
