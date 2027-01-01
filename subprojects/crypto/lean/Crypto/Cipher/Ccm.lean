import Crypto.Cipher.Aead
import Crypto.Cipher.Ctr
import Crypto.Mac.Cmac

/-!
# Counter with cipher block chaining-message authentication code

SP 800-38C, with the formatting of its appendix A, which every protocol uses.
-/

namespace Crypto.Ccm

/-- The lengths that the formatting has (A.1), in bytes: of the tag `t`, of the nonce `n`, whose rest to 15 is `q`, and of the payload, which has to fit into `q` bytes; and of the associated data. -/
def supported (t n payload aad : Nat) : Bool :=
  [4, 6, 8, 10, 12, 14, 16].contains t && [7, 8, 9, 10, 11, 12, 13].contains n && payload < 2 ^ (8 * (15 - n)) && aad < 2 ^ 64

/-- The first block B_0 (A.2.1): the flags, the nonce, and how many bytes the payload has. -/
def firstBlock (t : Nat) (nonce : ByteArray) (payload aad : Nat) : ByteArray :=
  let q := 15 - nonce.size
  let flags := (if aad = 0 then 0 else 64) + 8 * ((t - 2) / 2) + (q - 1)
  ByteArray.empty.push flags.toUInt8 ++ nonce ++ ofNatBE q payload

/-- How the length of the associated data is encoded before them (A.2.2). -/
def lengthOf (a : Nat) : ByteArray :=
  if a < 2 ^ 16 - 2 ^ 8 then ofNatBE 2 a else if a < 2 ^ 32 then ofNatBE 2 0xfffe ++ ofNatBE 4 a else ofNatBE 2 0xffff ++ ofNatBE 8 a

/-- The blocks B_0 to B_r (A.2). -/
def format (t : Nat) (nonce aad payload : ByteArray) : ByteArray :=
  firstBlock t nonce payload.size aad.size ++ (if aad.size = 0 then .empty else fillTo 16 (lengthOf aad.size ++ aad)) ++ fillTo 16 payload

/-- The counter block Ctr_0 (A.3). Those behind it count up in the last `q` bytes. -/
def counter (nonce : ByteArray) : Block := Block.read (ByteArray.empty.push (14 - nonce.size).toUInt8 ++ nonce ++ zeros (15 - nonce.size)) 0

/-- The code of the formatted input (6.1, steps 1 to 4): its first `t` bytes. -/
def code (cipher : BlockCipher) (t : Nat) (nonce aad payload : ByteArray) : ByteArray :=
  let b := format t nonce aad payload
  (Cmac.chain cipher b (b.size / 16) 0 Block.zero).bytes.extract 0 t

/-- The payload or the ciphertext combined with S_1, S_2, … (6.1, step 8; 6.2, step 5). -/
def combine (cipher : BlockCipher) (nonce text : ByteArray) : ByteArray :=
  let bits := 8 * (15 - nonce.size)
  Ctr.combine cipher bits ((counter nonce).increment bits) text

/-- The code combined with S_0 (6.1, step 8; 6.2, step 6). -/
def mask (cipher : BlockCipher) (nonce code : ByteArray) : ByteArray := xor code (cipher.encrypt (counter nonce)).bytes

/-- Generation-encryption (6.1): the ciphertext, and after it the code of `t` bytes; `none` for lengths that CCM does not have. -/
def encrypt (cipher : BlockCipher) (t : Nat) (nonce payload aad : ByteArray) : Option ByteArray :=
  if supported t nonce.size payload.size aad.size then
    some (combine cipher nonce payload ++ mask cipher nonce (code cipher t nonce aad payload))
  else none

/-- Decryption-verification (6.2): the payload, or `none` for INVALID. A ciphertext that is as long as its tag has an empty payload. Step 1 calls it INVALID, but "[t]he payload may also be empty" (5.3), NIST's own
files have such ciphertexts as right ones, and RFC 5116, 5.3 lets a plaintext have no octet (docs/spec-issues/ccm-empty-payload.md). -/
def decrypt (cipher : BlockCipher) (t : Nat) (nonce sealed aad : ByteArray) : Option ByteArray :=
  let size := sealed.size - t
  if t ≤ sealed.size ∧ supported t nonce.size size aad.size then
    let payload := combine cipher nonce (sealed.extract 0 size)
    if sealed.extract size sealed.size = mask cipher nonce (code cipher t nonce aad payload) then some payload else none
  else none

@[simp] theorem size_combine (cipher : BlockCipher) (nonce text : ByteArray) : (combine cipher nonce text).size = text.size := by simp [combine]

theorem supported_le {t n payload aad : Nat} (h : supported t n payload aad) : t ≤ 16 := by
  simp only [supported, Bool.and_eq_true, List.contains_iff_mem] at h
  have := h.1.1.1
  simp at this; omega

theorem size_mask (cipher : BlockCipher) {t : Nat} (le : t ≤ 16) (nonce aad payload : ByteArray) :
    (mask cipher nonce (code cipher t nonce aad payload)).size = t := by
  simp [mask, code]; omega

theorem size_encrypt {cipher : BlockCipher} {t : Nat} {nonce payload aad sealed : ByteArray} (h : encrypt cipher t nonce payload aad = some sealed) :
    sealed.size = payload.size + t := by
  unfold encrypt at h
  split at h
  · next allowed =>
    simp only [Option.some.injEq] at h
    rw [← h, ByteArray.size_append, size_combine, size_mask cipher (supported_le allowed)]
  · simp at h

theorem combine_combine (cipher : BlockCipher) (nonce text : ByteArray) : combine cipher nonce (combine cipher nonce text) = text := Ctr.combine_combine ..

/-- spec 063 FR5: what is encrypted is decrypted, for every length of a tag and of a nonce. -/
theorem decrypt_encrypt {cipher : BlockCipher} {t : Nat} {nonce payload aad sealed : ByteArray} (h : encrypt cipher t nonce payload aad = some sealed) :
    decrypt cipher t nonce sealed aad = some payload := by
  have size := size_encrypt h
  unfold encrypt at h
  split at h
  · next allowed =>
    simp only [Option.some.injEq] at h
    have parts := extract_append_tag (text := combine cipher nonce payload) (size_mask cipher (supported_le allowed) nonce aad payload)
    rw [h] at parts
    have less : sealed.size - t = payload.size := by omega
    simp only [decrypt, parts.1, parts.2, combine_combine]
    rw [less, ite_eq_left ⟨by omega, allowed⟩, ite_eq_left trivial]
  · simp at h

/-- spec 063 FR5: only what is encrypted is decrypted. -/
theorem encrypt_decrypt {cipher : BlockCipher} {t : Nat} {nonce payload aad sealed : ByteArray} (h : decrypt cipher t nonce sealed aad = some payload) :
    encrypt cipher t nonce payload aad = some sealed := by
  simp only [decrypt] at h
  split at h
  · next allowed =>
    split at h
    · next right =>
      simp only [Option.some.injEq] at h
      subst h
      have size : (sealed.extract 0 (sealed.size - t)).size = sealed.size - t := by simp
      simp only [encrypt, size_combine, combine_combine, size, allowed.2, ite_true, ← right, append_extract_tag allowed.1]
    · simp at h
  · simp at h

/-- CCM as protocols have it: a cipher under a key, with the lengths of a nonce and a tag (RFC 5116, 5.3 and 5.4, where they are 12 and 16; RFC 6655, 6.1, where the tag has 8). -/
def aead (cipher : BlockCipher) (nonceSize : Nat := 12) (t : Nat := 16) : Aead where
  nonceSize := nonceSize
  tagSize := t
  encrypt nonce plaintext aad := if nonce.size = nonceSize then encrypt cipher t nonce plaintext aad else none
  decrypt nonce ciphertext aad := if nonce.size = nonceSize then decrypt cipher t nonce ciphertext aad else none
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

/-! ## What the formatting function has to do (5.4) -/

/-- The bytes of the middle one of three strings. -/
theorem extract_middle (a b c : ByteArray) : (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  refine ext_getElem! (by simp <;> omega) fun i hi => ?_
  have less : i < b.size := by simp at hi; omega
  rw [getElem!_extract hi, ByteArray.append_assoc, getElem!_append_right (by simp; omega), getElem!_append_left less]

theorem limits {t n payload aad : Nat} (h : supported t n payload aad) : 4 ≤ t ∧ t ≤ 16 ∧ 7 ≤ n ∧ n ≤ 13 ∧ payload < 256 ^ (15 - n) ∧ aad < 2 ^ 64 := by
  simp only [supported, Bool.and_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
  refine ⟨by omega, by omega, by omega, by omega, ?_, h.2⟩
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  exact h.1.2

theorem size_firstBlock (t : Nat) (nonce : ByteArray) (payload aad : Nat) (h : nonce.size ≤ 15) : (firstBlock t nonce payload aad).size = 16 := by
  simp [firstBlock]; omega

theorem flags (t : Nat) (nonce : ByteArray) (payload aad : Nat) (ht : t ≤ 16) (h : 7 ≤ nonce.size) :
    ((firstBlock t nonce payload aad)[0]!).toNat = (if aad = 0 then 0 else 64) + 8 * ((t - 2) / 2) + (14 - nonce.size) := by
  have first : (firstBlock t nonce payload aad)[0]! = (ByteArray.empty.push ((if aad = 0 then 0 else 64) + 8 * ((t - 2) / 2) + (15 - nonce.size - 1)).toUInt8)[0]! := by
    rw [firstBlock, ByteArray.append_assoc, getElem!_append_left (by simp)]
  rw [first, show ∀ b : UInt8, (ByteArray.empty.push b)[0]! = b from fun _ => rfl, UInt8.toNat_ofNat', show 15 - nonce.size - 1 = 14 - nonce.size by omega]
  exact Nat.mod_eq_of_lt (by split <;> omega)

/-- spec 063 FR5: the first block determines the nonce (5.4, the first property). -/
theorem nonce_of_firstBlock {t t' payload payload' aad aad' : Nat} {nonce nonce' : ByteArray} (h : supported t nonce.size payload aad) (h' : supported t' nonce'.size payload' aad')
    (same : firstBlock t nonce payload aad = firstBlock t' nonce' payload' aad') : nonce = nonce' := by
  have l := limits h
  have l' := limits h'
  have first := congrArg (fun b : ByteArray => (b[0]!).toNat) same
  simp only [flags t nonce payload aad l.2.1 l.2.2.1, flags t' nonce' payload' aad' l'.2.1 l'.2.2.1] at first
  have size : nonce.size = nonce'.size := by
    have a : ((if aad = 0 then 0 else 64) + 8 * ((t - 2) / 2) + (14 - nonce.size)) % 8 = 14 - nonce.size := by split <;> omega
    have b : ((if aad' = 0 then 0 else 64) + 8 * ((t' - 2) / 2) + (14 - nonce'.size)) % 8 = 14 - nonce'.size := by split <;> omega
    omega
  have rest (t : Nat) (nonce : ByteArray) (payload aad : Nat) : (firstBlock t nonce payload aad).extract 1 (1 + nonce.size) = nonce := extract_middle (ByteArray.empty.push _) nonce _
  rw [← rest t nonce payload aad, ← rest t' nonce' payload' aad', same, size]

theorem size_lengthOf (a : Nat) : 2 ≤ (lengthOf a).size ∧ (lengthOf a).size ≤ 10 := by
  unfold lengthOf; split <;> (try split) <;> simp

/-- The length that an encoding begins with (A.2.2, the other way). -/
def readLength (bytes : ByteArray) : Nat :=
  let w := toNatBE (bytes.extract 0 2)
  if w < 2 ^ 16 - 2 ^ 8 then w else if w = 0xfffe then toNatBE (bytes.extract 2 6) else toNatBE (bytes.extract 2 10)

theorem readLength_lengthOf {a : Nat} (h : a < 2 ^ 64) (x : ByteArray) : readLength (lengthOf a ++ x) = a := by
  have start (w n m : Nat) : (ofNatBE 2 w ++ ofNatBE n m ++ x).extract 0 2 = ofNatBE 2 w := by rw [ByteArray.append_assoc]; exact ByteArray.extract_append_eq_left (by simp)
  have rest (w n m : Nat) : (ofNatBE 2 w ++ ofNatBE n m ++ x).extract 2 (2 + n) = ofNatBE n m := by
    have := extract_middle (ofNatBE 2 w) (ofNatBE n m) x
    simpa only [size_ofNatBE] using this
  unfold lengthOf
  split
  · next c =>
    have two : (ofNatBE 2 a ++ x).extract 0 2 = ofNatBE 2 a := ByteArray.extract_append_eq_left (by simp)
    simp only [readLength, two, toNatBE_ofNatBE (show a < 256 ^ 2 by omega)]
    rw [ite_eq_left c]
  · next c =>
    split
    · next d =>
      simp only [readLength, start, toNatBE_ofNatBE (show 0xfffe < 256 ^ 2 by decide)]
      rw [ite_eq_right (by decide), ite_eq_left trivial, rest 0xfffe 4 a, toNatBE_ofNatBE (by omega)]
    · next d =>
      simp only [readLength, start, toNatBE_ofNatBE (show 0xffff < 256 ^ 2 by decide)]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), rest 0xffff 8 a, toNatBE_ofNatBE (by omega)]

/-- The first bytes determine the length that they encode. -/
theorem lengthOf_inj {a a' : Nat} {x x' : ByteArray} (h : a < 2 ^ 64) (h' : a' < 2 ^ 64) (long : 16 ≤ (lengthOf a ++ x).size) (long' : 16 ≤ (lengthOf a' ++ x').size)
    (same : ∀ i < 16, (lengthOf a ++ x)[i]! = (lengthOf a' ++ x')[i]!) : a = a' := by
  have part (i j : Nat) (less : j ≤ 16) : (lengthOf a ++ x).extract i j = (lengthOf a' ++ x').extract i j := by
    refine ext_getElem! (by rw [ByteArray.size_extract, ByteArray.size_extract]; omega) fun k hk => ?_
    have hk' := hk
    rw [ByteArray.size_extract] at hk'
    rw [getElem!_extract hk, getElem!_extract (by rw [ByteArray.size_extract]; omega), same _ (by omega)]
  rw [← readLength_lengthOf h x, ← readLength_lengthOf h' x', readLength, readLength, part 0 2 (by omega), part 2 6 (by omega), part 2 10 (by omega)]

theorem second_of_three {a b c : ByteArray} {n i : Nat} (size : a.size = n) (h : i < b.size) : (a ++ b ++ c)[n + i]! = b[i]! := by
  subst size
  rw [ByteArray.append_assoc, getElem!_append_right (by rw [ByteArray.size_append]; omega), getElem!_append_left h]

theorem fillTo_eq (n : Nat) (a : ByteArray) : fillTo n a = a ++ zeros ((n - a.size % n) % n) := rfl

/-- spec 063 FR5: what is formatted determines the payload and the associated data, and no formatted input begins another one (5.4, the second property): where the data of two inputs with the same nonce
agree as far as both go, the inputs are the same. -/
theorem format_prefix_free {t : Nat} {nonce aad aad' payload payload' : ByteArray} (h : supported t nonce.size payload.size aad.size) (h' : supported t nonce.size payload'.size aad'.size)
    (same : ∀ i < min (format t nonce aad payload).size (format t nonce aad' payload').size, (format t nonce aad payload)[i]! = (format t nonce aad' payload')[i]!) :
    payload = payload' ∧ aad = aad' := by
  have l := limits h
  have l' := limits h'
  have size (p a : Nat) := size_firstBlock t nonce p a (by omega)
  -- The first blocks are the same, and so are the sizes of the payloads, and whether there are associated data.
  have block : firstBlock t nonce payload.size aad.size = firstBlock t nonce payload'.size aad'.size := by
    refine ext_getElem! (by rw [size, size]) fun i hi => ?_
    rw [size] at hi
    have := same i (by simp only [format, ByteArray.size_append, size]; omega)
    simpa only [format, ByteArray.append_assoc, getElem!_append_left (show i < (firstBlock t nonce payload.size aad.size).size by rw [size]; exact hi),
      getElem!_append_left (show i < (firstBlock t nonce payload'.size aad'.size).size by rw [size]; exact hi)] using this
  have payloads : payload.size = payload'.size := by
    have last (p a : Nat) : (firstBlock t nonce p a).extract (1 + nonce.size) (1 + nonce.size + (15 - nonce.size)) = ofNatBE (15 - nonce.size) p := by
      have := extract_middle (ByteArray.empty.push ((if a = 0 then 0 else 64) + 8 * ((t - 2) / 2) + (15 - nonce.size - 1)).toUInt8 ++ nonce) (ofNatBE (15 - nonce.size) p) .empty
      rw [ByteArray.append_empty, ByteArray.size_append, size_ofNatBE] at this
      exact this
    have both := last payload.size aad.size
    rw [block, last payload'.size aad'.size] at both
    have value := (congrArg toNatBE both).symm
    rwa [toNatBE_ofNatBE l.2.2.2.2.1, toNatBE_ofNatBE l'.2.2.2.2.1] at value
  have first := congrArg (fun b : ByteArray => (b[0]!).toNat) block
  simp only [flags t nonce _ _ l.2.1 l.2.2.1] at first
  have both : aad.size = 0 ↔ aad'.size = 0 := by constructor <;> (intro zero; by_cases c : aad.size = 0 <;> by_cases c' : aad'.size = 0 <;> simp_all)
  -- So are the sizes of the associated data.
  have sizes : aad.size = aad'.size := by
    by_cases zero : aad.size = 0
    · rw [zero, both.mp zero]
    · have zero' : ¬aad'.size = 0 := fun c => zero (both.mpr c)
      have long (a : ByteArray) : 16 ≤ (fillTo 16 (lengthOf a.size ++ a)).size := by
        have := size_lengthOf a.size
        rw [fillTo_eq, ByteArray.size_append, size_zeros]
        have : (lengthOf a.size ++ a).size ≠ 0 := by rw [ByteArray.size_append]; omega
        omega
      refine lengthOf_inj (x := aad ++ zeros ((16 - (lengthOf aad.size ++ aad).size % 16) % 16)) (x' := aad' ++ zeros ((16 - (lengthOf aad'.size ++ aad').size % 16) % 16)) l.2.2.2.2.2 l'.2.2.2.2.2
        (by rw [← ByteArray.append_assoc]; exact long aad) (by rw [← ByteArray.append_assoc]; exact long aad') fun i hi => ?_
      have at_ (a p : ByteArray) (c : ¬a.size = 0) (long : 16 ≤ (fillTo 16 (lengthOf a.size ++ a)).size) : (format t nonce a p)[16 + i]! = (fillTo 16 (lengthOf a.size ++ a))[i]! := by
        rw [format, ite_eq_right c]; exact second_of_three (size p.size a.size) (by omega)
      have := same (16 + i) (by simp only [format, ByteArray.size_append, size, ite_eq_right zero, ite_eq_right zero']; have := long aad; have := long aad'; omega)
      rw [at_ aad payload zero (long aad), at_ aad' payload' zero' (long aad'), fillTo_eq, fillTo_eq, ByteArray.append_assoc, ByteArray.append_assoc] at this
      exact this
  have whole : format t nonce aad payload = format t nonce aad' payload' := by
    have equal : (format t nonce aad payload).size = (format t nonce aad' payload').size := by
      simp only [format, ByteArray.size_append, size, ← sizes, fillTo_eq, size_zeros, ← payloads]
      split <;> simp [sizes]
    exact ext_getElem! equal fun i hi => same i (by omega)
  -- The same string in the same places.
  have middle : (if aad.size = 0 then ByteArray.empty else fillTo 16 (lengthOf aad.size ++ aad)) = (if aad'.size = 0 then ByteArray.empty else fillTo 16 (lengthOf aad'.size ++ aad')) ∧
      fillTo 16 payload = fillTo 16 payload' := by
    have parts {a a' b b' c c' : ByteArray} (x : a.size = a'.size) (y : b.size = b'.size) (eq : a ++ b ++ c = a' ++ b' ++ c') : b = b' ∧ c = c' := by
      refine ⟨by rw [← extract_middle a b c, ← extract_middle a' b' c', eq, x, y], ?_⟩
      have z : c.size = c'.size := by have := congrArg ByteArray.size eq; simp only [ByteArray.size_append] at this; omega
      have u := extract_middle (a ++ b) c .empty
      have v := extract_middle (a' ++ b') c' .empty
      rw [ByteArray.append_empty] at u v
      rw [← u, ← v, eq, ByteArray.size_append, ByteArray.size_append, x, y, z]
    exact parts (by rw [size, size]) (by simp only [← sizes]; split <;> simp [fillTo_eq, sizes]) whole
  have cut {a a' : ByteArray} (x : a.size = a'.size) (eq : fillTo 16 a = fillTo 16 a') : a = a' := by
    have u : (fillTo 16 a).extract 0 a.size = a := ByteArray.extract_append_eq_left rfl
    have v : (fillTo 16 a').extract 0 a'.size = a' := ByteArray.extract_append_eq_left rfl
    rw [← u, ← v, eq, x]
  refine ⟨cut payloads middle.2, ?_⟩
  by_cases zero : aad.size = 0
  · rw [ByteArray.size_eq_zero_iff.mp zero, ByteArray.size_eq_zero_iff.mp (both.mp zero)]
  · have eq := middle.1
    rw [ite_eq_right zero, ite_eq_right (fun c => zero (both.mpr c)), ← sizes] at eq
    have joined := cut (by simp [sizes]) eq
    have u := extract_middle (lengthOf aad.size) aad .empty
    have v := extract_middle (lengthOf aad.size) aad' .empty
    rw [ByteArray.append_empty] at u v
    rw [← u, ← v, joined, sizes]

theorem high_increment (b : Block) {m : Nat} (h : m ≤ 64) : (b.increment m).high = b.high := by
  have none : lastBits (m - 64) = 0 := by rw [show m - 64 = 0 by omega]; decide
  simp [Block.increment, none]

/-- The counter block `Ctr_i` (A.3). -/
def counterBlock (nonce : ByteArray) : Nat → Block
  | 0 => counter nonce
  | i + 1 => (counterBlock nonce i).increment (8 * (15 - nonce.size))

theorem first_byte (b : Block) : b.bytes[0]! = (push64BE .empty b.high)[0]! := by
  rw [Block.bytes, Block.push, push64BE_eq_append, getElem!_append_left (by simp)]

theorem first_byte_of_counter {nonce : ByteArray} (h : 7 ≤ nonce.size) (h' : nonce.size ≤ 13) : ((counter nonce).bytes[0]!).toNat = 14 - nonce.size := by
  have size : (ByteArray.empty.push (14 - nonce.size).toUInt8 ++ nonce ++ zeros (15 - nonce.size)).size = 16 := by simp; omega
  have head (b : UInt8) (rest : ByteArray) : (ByteArray.empty.push b ++ rest)[0]! = b := by rw [getElem!_append_left (by simp)]; rfl
  have bytes : (counter nonce).bytes = ByteArray.empty.push (14 - nonce.size).toUInt8 ++ nonce ++ zeros (15 - nonce.size) := by
    unfold counter
    generalize ByteArray.empty.push (14 - nonce.size).toUInt8 ++ nonce ++ zeros (15 - nonce.size) = own at size ⊢
    rw [Block.bytes_read (by omega), Nat.zero_add, ← size]
    exact ByteArray.extract_zero_size
  have first : (counter nonce).bytes[0]! = (14 - nonce.size).toUInt8 := by rw [bytes, ByteArray.append_assoc, head]
  rw [first, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- spec 063 FR5: the first block is another one than every counter block under the same key (5.4, the third property; A.3): its first byte is at least 8, and that of a counter block is less. -/
theorem firstBlock_ne_counter {t t' payload payload' aad aad' : Nat} {nonce nonce' : ByteArray} (h : supported t nonce.size payload aad) (h' : supported t' nonce'.size payload' aad') (i : Nat) :
    firstBlock t nonce payload aad ≠ (counterBlock nonce' i).bytes := by
  have l := limits h
  have l' := limits h'
  have high : (counterBlock nonce' i).high = (counter nonce').high := by
    induction i with
    | zero => rfl
    | succ i ih => rw [counterBlock, high_increment _ (by omega), ih]
  intro same
  have first : ((firstBlock t nonce payload aad)[0]!).toNat = ((counterBlock nonce' i).bytes[0]!).toNat := by rw [same]
  rw [flags t nonce payload aad l.2.1 l.2.2.1, first_byte, high, ← first_byte, first_byte_of_counter l'.2.2.1 l'.2.2.2.1] at first
  split at first <;> omega

end Crypto.Ccm
