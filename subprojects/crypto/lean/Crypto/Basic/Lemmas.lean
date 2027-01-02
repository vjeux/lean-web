import Crypto.Basic.Bytes
import Crypto.Basic.Word

/-!
# What is written is read back

Strings of bytes byte by byte, and words that are written to them and read from them. The proofs that a cipher decrypts what it
encrypts rest on these.
-/

namespace Crypto

/-! ## Bytes -/

theorem getElem!_eq_getElem {bytes : ByteArray} {i : Nat} (h : i < bytes.size) : bytes[i]! = bytes[i] := getElem!_pos bytes i h

/-- Two strings of the same length with the same bytes are the same. -/
theorem ext_getElem! {a b : ByteArray} (size : a.size = b.size) (h : ∀ i < a.size, a[i]! = b[i]!) : a = b :=
  ByteArray.ext_getElem size fun i hi hi' => by rw [← getElem!_eq_getElem hi, ← getElem!_eq_getElem hi', h i hi]

theorem getElem!_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_eq_getElem h, getElem!_eq_getElem (by rw [ByteArray.size_append]; omega), ByteArray.getElem_append_left h]

theorem getElem!_append_right {a b : ByteArray} {i : Nat} (h : i < b.size) : (a ++ b)[a.size + i]! = b[i]! := by
  rw [getElem!_eq_getElem h, getElem!_eq_getElem (by rw [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right (Nat.le_add_right ..)]
  simp

theorem getElem!_extract {bytes : ByteArray} {i j k : Nat} (h : k < (bytes.extract i j).size) :
    (bytes.extract i j)[k]! = bytes[i + k]! := by
  rw [getElem!_eq_getElem h, getElem!_eq_getElem (by rw [ByteArray.size_extract] at h; omega), ByteArray.getElem_extract]

theorem getElem!_go (f : Nat → UInt8) (n i : Nat) (bytes : ByteArray) :
    (∀ k < bytes.size, (tabulate.go f n i bytes)[k]! = bytes[k]!) ∧
      ∀ k < n, (tabulate.go f n i bytes)[bytes.size + k]! = f (i + k) := by
  induction n generalizing i bytes with
  | zero => exact ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have ⟨before, after⟩ := ih (i + 1) (bytes.push (f i))
    rw [ByteArray.size_push] at before after
    refine ⟨fun k h => ?_, fun k h => ?_⟩
    · rw [tabulate.go, before k (by omega), ByteArray.getElem!_push_lt _ _ _ h]
    · rw [tabulate.go]
      cases k with
      | zero => exact (before _ (Nat.lt_succ_self _)).trans (ByteArray.getElem!_push_eq ..)
      | succ k => rw [show bytes.size + (k + 1) = bytes.size + 1 + k by omega, after k (by omega),
          show i + 1 + k = i + (k + 1) by omega]

@[simp] theorem getElem!_tabulate {n i : Nat} (f : Nat → UInt8) (h : i < n) : (tabulate n f)[i]! = f i := by
  have := (getElem!_go f n 0 .empty).2 i h
  simpa [tabulate] using this

theorem getElem!_xor {a b : ByteArray} {i : Nat} (h : i < min a.size b.size) : (xor a b)[i]! = a[i]! ^^^ b[i]! :=
  getElem!_tabulate _ h

/-- What is added to the same bytes is the same where the sums are, as far as those bytes go. -/
theorem xor_left_cancel {a b c : ByteArray} (hb : b.size = a.size) (hc : c.size = a.size) (h : xor a b = xor a c) : b = c := by
  refine ext_getElem! (by rw [hb, hc]) fun i hi => ?_
  have at_ : (xor a b)[i]! = (xor a c)[i]! := by rw [h]
  rw [getElem!_xor (by omega), getElem!_xor (by omega)] at at_
  have := congrArg (a[i]! ^^^ ·) at_
  simpa only [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor] using this

/-- Combining with the same string twice changes nothing, if it is long enough. -/
theorem xor_xor_self {a b : ByteArray} (h : a.size ≤ b.size) : xor (xor a b) b = a := by
  have size : (xor a b).size = a.size := by rw [size_xor, Nat.min_eq_left h]
  refine ext_getElem! (by rw [size_xor, size, Nat.min_eq_left h]) fun i hi => ?_
  rw [size_xor, size, Nat.min_eq_left h] at hi
  rw [getElem!_xor (by omega), getElem!_xor (by omega), UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-! ## Numbers as bytes -/

theorem toNatLE_go_ofNatLE (length n : Nat) (m i : Nat) (h : i + m ≤ length) :
    toNatLE.go (ofNatLE length n) m i = (n >>> (8 * i)) % 256 ^ m := by
  induction m generalizing i with
  | zero => rw [toNatLE.go, Nat.pow_zero, Nat.mod_one]
  | succ m ih =>
    rw [toNatLE.go, ih (i + 1) (by omega), ofNatLE, getElem!_tabulate _ (by omega), Nat.toUInt8, UInt8.toNat_ofNat',
      show 8 * (i + 1) = 8 * i + 8 by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (n >>> (8 * i)) 8,
      show 256 ^ (m + 1) = 256 * 256 ^ m by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul]

/-- The bytes of a number that has room in them are read back as the number. -/
theorem toNatLE_ofNatLE {length n : Nat} (h : n < 256 ^ length) : toNatLE (ofNatLE length n) = n := by
  rw [toNatLE, size_ofNatLE, toNatLE_go_ofNatLE length n length 0 (by omega), Nat.mul_zero, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt h]

theorem toNatLE_go_lt (bytes : ByteArray) (m i : Nat) : toNatLE.go bytes m i < 256 ^ m := by
  induction m generalizing i with
  | zero => rw [toNatLE.go]; exact Nat.one_pos
  | succ m ih =>
    rw [toNatLE.go, Nat.pow_succ]
    have := bytes[i]!.toNat_lt
    have := ih (i + 1)
    omega

/-- The number that bytes stand for has room in as many bytes. -/
theorem toNatLE_lt (bytes : ByteArray) : toNatLE bytes < 256 ^ bytes.size := toNatLE_go_lt bytes _ _

theorem toNatLE_go_shift (bytes : ByteArray) (k m i : Nat) (h : k < m) :
    (toNatLE.go bytes m i >>> (8 * k)) % 256 = bytes[i + k]!.toNat := by
  induction k generalizing m i with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have := bytes[i]!.toNat_lt
    rw [toNatLE.go, Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero i]
    omega
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have := bytes[i]!.toNat_lt
    rw [toNatLE.go, show 8 * (k + 1) = 8 + 8 * k by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 8,
      show (bytes[i]!.toNat + 256 * toNatLE.go bytes m (i + 1)) / 2 ^ 8 = toNatLE.go bytes m (i + 1) by omega,
      ih m (i + 1) (by omega), show i + 1 + k = i + (k + 1) by omega]

/-- The bytes that a number was read from are its bytes. -/
theorem ofNatLE_toNatLE (bytes : ByteArray) : ofNatLE bytes.size (toNatLE bytes) = bytes := by
  refine ext_getElem! (size_ofNatLE _ _) fun i hi => ?_
  rw [size_ofNatLE] at hi
  apply UInt8.toNat_inj.mp
  rw [ofNatLE, getElem!_tabulate _ hi, Nat.toUInt8, UInt8.toNat_ofNat', toNatLE, toNatLE_go_shift bytes i bytes.size 0 hi,
    Nat.zero_add]

theorem toNatBE_go_ofNatBE (length n : Nat) (m i before : Nat) (h : i + m = length) :
    toNatBE.go (ofNatBE length n) m i before = before * 256 ^ m + n % 256 ^ m := by
  induction m generalizing i before with
  | zero => rw [toNatBE.go, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.add_zero]
  | succ m ih =>
    have split : n % 256 ^ (m + 1) = n % 256 ^ m + 256 ^ m * (n / 256 ^ m % 256) := by rw [Nat.pow_succ]; exact Nat.mod_mul
    rw [toNatBE.go, ih (i + 1) _ (by omega), ofNatBE, getElem!_tabulate _ (by omega), Nat.toUInt8, UInt8.toNat_ofNat',
      show length - 1 - i = m by omega, Nat.shiftRight_eq_div_pow, show 2 ^ (8 * m) = 256 ^ m by rw [Nat.pow_mul], split]
    show (before * 256 + n / 256 ^ m % 256) * 256 ^ m + n % 256 ^ m = _
    rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256, Nat.mul_comm (n / 256 ^ m % 256)]
    omega

/-- The bytes of a number that has room in them are read back as the number: OS2IP undoes I2OSP (RFC 8017, 4). [SEC 1: 2.3.7/5, 6] -/
theorem toNatBE_ofNatBE {length n : Nat} (h : n < 256 ^ length) : toNatBE (ofNatBE length n) = n := by
  rw [toNatBE, size_ofNatBE, toNatBE_go_ofNatBE length n length 0 0 (by omega), Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt h]

theorem toNatBE_go_eq (bytes : ByteArray) (m i before : Nat) :
    toNatBE.go bytes m i before = before * 256 ^ m + toNatBE.go bytes m i 0 ∧ toNatBE.go bytes m i 0 < 256 ^ m := by
  induction m generalizing i before with
  | zero => simp [toNatBE.go]
  | succ m ih =>
    have lt := bytes[i]!.toNat_lt
    obtain ⟨e, _⟩ := ih (i + 1) (before * 256 + bytes[i]!.toNat)
    obtain ⟨e0, small⟩ := ih (i + 1) (0 * 256 + bytes[i]!.toNat)
    rw [toNatBE.go, toNatBE.go, e, e0, Nat.pow_succ]
    generalize toNatBE.go bytes m (i + 1) 0 = rest at small ⊢
    generalize 256 ^ m = power at small ⊢
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc, Nat.mul_comm 256 power]; omega
    · have := Nat.mul_le_mul_right power (show bytes[i]!.toNat ≤ 255 by omega)
      rw [Nat.zero_mul, Nat.zero_add]; omega

/-- The number that bytes stand for has room in as many bytes. -/
theorem toNatBE_lt (bytes : ByteArray) : toNatBE bytes < 256 ^ bytes.size := (toNatBE_go_eq bytes _ _ 0).2

theorem toNatBE_go_shift (bytes : ByteArray) (m i before k : Nat) (h : k < m) :
    (toNatBE.go bytes m i before >>> (8 * (m - 1 - k))) % 256 = bytes[i + k]!.toNat := by
  induction m generalizing i before k with
  | zero => omega
  | succ m ih =>
    rw [toNatBE.go]
    cases k with
    | zero =>
      have lt := bytes[i]!.toNat_lt
      obtain ⟨e, small⟩ := toNatBE_go_eq bytes m (i + 1) (before * 256 + bytes[i]!.toNat)
      rw [e, show m + 1 - 1 - 0 = m by omega, Nat.shiftRight_eq_div_pow, show 2 ^ (8 * m) = 256 ^ m by rw [Nat.pow_mul],
        Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt small, Nat.add_zero i]
      omega
    | succ k => rw [show m + 1 - 1 - (k + 1) = m - 1 - k by omega, ih (i + 1) _ k (by omega), show i + 1 + k = i + (k + 1) by omega]

/-- The bytes that a number was read from are its bytes: I2OSP undoes OS2IP. -/
theorem ofNatBE_toNatBE (bytes : ByteArray) : ofNatBE bytes.size (toNatBE bytes) = bytes := by
  refine ext_getElem! (size_ofNatBE _ _) fun i hi => ?_
  rw [size_ofNatBE] at hi
  apply UInt8.toNat_inj.mp
  rw [ofNatBE, getElem!_tabulate _ hi, Nat.toUInt8, UInt8.toNat_ofNat', toNatBE, toNatBE_go_shift bytes bytes.size 0 0 i hi, Nat.zero_add]

/-! ## Words of 32 bits -/

@[simp] theorem wordBE_bytes (w : UInt32) :
    wordBE (w >>> 24).toUInt8 (w >>> 16).toUInt8 (w >>> 8).toUInt8 w.toUInt8 = w := by
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp [wordBE, UInt32.toBitVec_or, -UInt32.toUInt32_toUInt8]
  grind

/-- The bytes that a word is made of. -/
theorem bytes_wordBE (a b c d : UInt8) :
    (wordBE a b c d >>> 24).toUInt8 = a ∧ (wordBE a b c d >>> 16).toUInt8 = b ∧ (wordBE a b c d >>> 8).toUInt8 = c ∧
      (wordBE a b c d).toUInt8 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply UInt8.toBitVec_inj.mp; ext i hi; simp [wordBE, UInt32.toBitVec_or]) <;> grind

/-- The halves of a word of 64 bits. -/
@[simp] theorem halves (w : UInt64) : (w >>> 32).toUInt32.toUInt64 <<< 32 ||| w.toUInt32.toUInt64 = w := by
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp [-UInt64.toUInt64_toUInt32]
  grind

@[simp] theorem high_half (a b : UInt32) : ((a.toUInt64 <<< 32 ||| b.toUInt64) >>> 32).toUInt32 = a := by
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp
  try grind

@[simp] theorem low_half (a b : UInt32) : (a.toUInt64 <<< 32 ||| b.toUInt64).toUInt32 = b := by
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp
  try grind

theorem push_eq_append (bytes : ByteArray) (b : UInt8) : bytes.push b = bytes ++ ByteArray.empty.push b := by
  rw [← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton, ByteArray.empty_append]

theorem push32BE_eq_append (bytes : ByteArray) (w : UInt32) : push32BE bytes w = bytes ++ push32BE .empty w := by
  simp only [push32BE, ← ByteArray.append_toByteArray_singleton, ByteArray.empty_append, ByteArray.append_assoc]

theorem push64BE_eq_append (bytes : ByteArray) (w : UInt64) : push64BE bytes w = bytes ++ push64BE .empty w := by
  simp only [push64BE]
  rw [push32BE_eq_append, push32BE_eq_append bytes, push32BE_eq_append (push32BE .empty _), ByteArray.append_assoc]

/-! ## Words of 64 bits -/

theorem read64BE_append_left {a b : ByteArray} {i : Nat} (h : i + 8 ≤ a.size) : read64BE (a ++ b) i = read64BE a i := by
  simp only [read64BE, read32BE]
  repeat rw [getElem!_append_left (by omega)]

theorem read64BE_append_right {a b : ByteArray} {i : Nat} (h : i + 8 ≤ b.size) :
    read64BE (a ++ b) (a.size + i) = read64BE b i := by
  simp only [read64BE, read32BE, Nat.add_assoc]
  repeat rw [getElem!_append_right (by omega)]

/-- The word that eight bytes are. -/
theorem read64BE_eight (a b c d e f g h : UInt8) :
    read64BE ((((((((ByteArray.empty.push a).push b).push c).push d).push e).push f).push g).push h) 0 =
      (wordBE a b c d).toUInt64 <<< 32 ||| (wordBE e f g h).toUInt64 := rfl

/-- A word is read back from its bytes. -/
@[simp] theorem read64BE_push64BE (w : UInt64) : read64BE (push64BE .empty w) 0 = w := by
  simp only [push64BE, push32BE]
  rw [read64BE_eight, wordBE_bytes, wordBE_bytes, halves]

/-- The bytes of a word that was read are those it was read from. -/
theorem push64BE_read64BE {bytes : ByteArray} {i : Nat} (h : i + 8 ≤ bytes.size) :
    push64BE .empty (read64BE bytes i) = bytes.extract i (i + 8) := by
  have size : (bytes.extract i (i + 8)).size = 8 := by simp; omega
  refine ext_getElem! (by simp [size]) fun k hk => ?_
  rw [getElem!_extract (by simp at hk; omega)]
  simp only [push64BE, read64BE, high_half, low_half, read32BE, push32BE, bytes_wordBE, Nat.add_assoc, Nat.reduceAdd]
  simp at hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Crypto
