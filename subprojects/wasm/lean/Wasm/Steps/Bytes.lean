import Wasm.Numbers
import Wasm.Machine.Config

/-!
# Bytes as numbers

The source spells a number by its bits and their bytes, and the machine reads and writes it as a natural number (spec 016 FR16).
-/

namespace Wasm.Machine

open Numbers

/-- The number that some bytes spell, the least one first. -/
def spelt : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * spelt bs

theorem spelt_append : ∀ xs ys : List Byte, spelt (xs ++ ys) = spelt xs + 256 ^ xs.length * spelt ys
  | [], ys => by simp [spelt]
  | x :: xs, ys => by
    simp only [List.cons_append, spelt, spelt_append xs ys, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ _)]; omega

theorem spelt_lt : ∀ bs : List Byte, spelt bs < 256 ^ bs.length
  | [] => by simp [spelt]
  | b :: bs => by
    have := spelt_lt bs
    have := b.toNat_lt
    simp only [spelt, List.length_cons, Nat.pow_succ]; omega

theorem spelt_inj : ∀ {xs ys : List Byte}, xs.length = ys.length → spelt xs = spelt ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, l, h => by
    have a := x.toNat_lt
    have b := y.toNat_lt
    simp only [spelt] at h
    have e : x.toNat = y.toNat := by omega
    have e' : spelt xs = spelt ys := by omega
    rw [spelt_inj (by simpa using l) e', UInt8.toNat_inj.mp e]
  | [], _ :: _, l, _ => by simp at l
  | _ :: _, [], l, _ => by simp at l

theorem number_append : ∀ xs ys : List Bit, Spec.number (xs ++ ys) = 2 ^ ys.length * Spec.number xs + Spec.number ys
  | [], ys => by simp [Spec.number]
  | x :: xs, ys => by
    simp only [List.cons_append, Spec.number, number_append xs ys, List.length_append, Nat.pow_add]
    rw [Nat.mul_add, ← Nat.mul_assoc x.toNat, Nat.mul_comm (x.toNat * 2 ^ xs.length), Nat.add_assoc]

/-- The bits of these bytes, as a number. -/
theorem number_littleendian : ∀ bs : List Byte, Spec.number (Spec.inv_littleendian bs) = spelt bs
  | [] => rfl
  | b :: bs => by
    have := b.toNat_lt
    rw [Spec.inv_littleendian, number_append, number_littleendian bs, number_highbits, highbits_length, spelt, Nat.mod_eq_of_lt this]; omega

/-- spec 016 FR16: the bytes of a number are those that spell it. -/
theorem ibytes_spelt {N : Nat} {i : iN N} {bs : List Byte} : Spec.ibytes_ N i = some bs ↔ 8 * bs.length = N ∧ spelt bs = i.toNat := by
  rw [← inv_ibytes_iff, Spec.inv_ibytes_, inv_ibits_iff, ibits_iff, inv_littleendian_length, number_littleendian]

/-- The `n` bytes that spell a number, or its rest where it is larger. -/
def spelled : Nat → Nat → List Byte
  | 0, _ => []
  | n + 1, v => UInt8.ofNat v :: spelled n (v / 256)

@[simp] theorem length_spelled : ∀ n v : Nat, (spelled n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [spelled, length_spelled n]

theorem spelt_spelled : ∀ n v : Nat, spelt (spelled n v) = v % 256 ^ n
  | 0, v => by simp [spelled, spelt, Nat.mod_one]
  | n + 1, v => by
    have byte : (UInt8.ofNat v).toNat = v % 256 := UInt8.toNat_ofNat'
    rw [spelled, spelt, spelt_spelled n, byte, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

theorem spelled_spelt (bs : List Byte) : spelled bs.length (spelt bs) = bs :=
  spelt_inj (length_spelled _ _) (by rw [spelt_spelled, Nat.mod_eq_of_lt (spelt_lt bs)])

/-! ## Byte arrays -/

/-- The list of an array of bytes. -/
abbrev bytesIn (b : ByteArray) : List Byte := b.data.toList

theorem length_bytesIn (b : ByteArray) : (bytesIn b).length = b.size := Array.length_toList

theorem getElem!_bytes {b : ByteArray} {i : Nat} (h : i < b.size) : b[i]! = (bytesIn b)[i]'(by rw [length_bytesIn]; exact h) := by
  rw [getElem!_pos b i h]; rfl

/-- What is read is the number of the bytes there. -/
theorem natAt_eq {b : ByteArray} : ∀ {n i : Nat}, i + n ≤ b.size → natAt b i n = spelt (((bytesIn b).drop i).take n)
  | 0, _, _ => by simp [natAt, spelt]
  | n + 1, i, h => by
    have less : i < (bytesIn b).length := by rw [length_bytesIn]; omega
    rw [natAt, natAt_eq (by omega), getElem!_bytes (by omega), List.drop_eq_getElem_cons less, List.take_succ_cons, spelt]

theorem natAt_lt {b : ByteArray} {n i : Nat} (h : i + n ≤ b.size) : natAt b i n < 256 ^ n := by
  rw [natAt_eq h]
  have := spelt_lt (((bytesIn b).drop i).take n)
  have l : (((bytesIn b).drop i).take n).length = n := by rw [List.length_take, List.length_drop, length_bytesIn]; omega
  rwa [l] at this

theorem size_putByte {b : ByteArray} {i : Nat} {x : Byte} : (putByte b i x).size = b.size := by
  unfold putByte
  split
  · exact Array.size_set _
  · rfl

theorem bytes_putByte {b : ByteArray} {i : Nat} {x : Byte} (h : i < b.size) : bytesIn (putByte b i x) = (bytesIn b).take i ++ x :: (bytesIn b).drop (i + 1) := by
  have less : i < (bytesIn b).length := by rw [length_bytesIn]; exact h
  unfold putByte
  rw [dite_eq_left h]
  show (b.data.set i x h).toList = _
  rw [Array.toList_set, List.set_eq_take_append_cons_drop, ite_eq_left less]

theorem size_putNat : ∀ {n : Nat} {b : ByteArray} {i v : Nat}, (putNat b i n v).size = b.size
  | 0, _, _, _ => rfl
  | n + 1, b, i, v => by rw [putNat, size_putNat, size_putByte]

/-- What is written are the bytes that spell the number. -/
theorem bytes_putNat : ∀ {n : Nat} {b : ByteArray} {i v : Nat}, i + n ≤ b.size → bytesIn (putNat b i n v) = (bytesIn b).take i ++ spelled n v ++ (bytesIn b).drop (i + n)
  | 0, b, i, v, h => by simp [putNat, spelled]
  | n + 1, b, i, v, h => by
    have len := length_bytesIn b
    rw [putNat, bytes_putNat (by rw [size_putByte]; omega), bytes_putByte (by omega), spelled]
    have l : ((bytesIn b).take i).length = i := by rw [List.length_take]; omega
    rw [List.take_append, List.drop_append, l]
    simp only [show i + 1 - i = 1 by omega, show i + 1 + n - i = n + 1 by omega, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_drop]
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    simp [show i + 1 + n = i + (n + 1) by omega]

end Wasm.Machine
