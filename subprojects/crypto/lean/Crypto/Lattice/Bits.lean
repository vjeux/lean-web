import Crypto.Lattice.Pack

/-!
# Strings of bits

FIPS 203 (4.2.1) and FIPS 204 (7.1) write numbers as bits, and bits as bytes, the least significant one first in both. `pack` and `unpack` do that with one large
number; here they are the algorithms of the texts, bit by bit (`pack_eq`, `unpack_eq`).
-/

namespace Crypto.Lattice

/-- BitsToBytes (FIPS 203, Algorithm 3; FIPS 204, Algorithm 12). A last byte that is not full has zeros behind the bits. -/
def bitsToBytes (bits : List Bool) : ByteArray :=
  tabulate ((bits.length + 7) / 8) fun i => ((List.range 8).foldl (fun n j => n + (bits.getD (8 * i + j) false).toNat * 2 ^ j) 0).toUInt8

/-- BytesToBits (FIPS 203, Algorithm 4; FIPS 204, Algorithm 13). -/
def bytesToBits (B : ByteArray) : List Bool := (List.range (8 * B.size)).map fun i => B[i / 8]!.toNat.testBit (i % 8)

/-- IntegerToBits (FIPS 204, Algorithm 9): the first `count` bits of a number. -/
def integerToBits (x count : Nat) : List Bool := (List.range count).map x.testBit

/-- BitsToInteger (FIPS 204, Algorithm 10). -/
def bitsToInteger (bits : List Bool) : Nat := bits.foldr (fun b n => 2 * n + b.toNat) 0

theorem length_integerToBits (x count : Nat) : (integerToBits x count).length = count := by simp [integerToBits]

theorem testBit_bitsToInteger (bits : List Bool) (k : Nat) : (bitsToInteger bits).testBit k = bits.getD k false := by
  induction bits generalizing k with
  | nil => simp [bitsToInteger]
  | cons b rest ih =>
    rw [show bitsToInteger (b :: rest) = 2 * bitsToInteger rest + b.toNat from rfl]
    cases k with
    | zero => cases b <;> simp [Nat.testBit_zero]
    | succ k =>
      rw [Nat.testBit_add_one, show (2 * bitsToInteger rest + b.toNat) / 2 = bitsToInteger rest by cases b <;> simp <;> omega, ih]
      simp

theorem getD_integerToBits (x count k : Nat) : (integerToBits x count).getD k false = (decide (k < count) && x.testBit k) := by
  by_cases h : k < count <;> simp [integerToBits, h]

/-- BitsToInteger reads what IntegerToBits writes. -/
theorem bitsToInteger_integerToBits (x count : Nat) : bitsToInteger (integerToBits x count) = x % 2 ^ count :=
  Nat.eq_of_testBit_eq fun k => by rw [testBit_bitsToInteger, getD_integerToBits, Nat.testBit_mod_two_pow]

theorem bitsToInteger_append (a b : List Bool) : bitsToInteger (a ++ b) = bitsToInteger b * 2 ^ a.length + bitsToInteger a := by
  induction a with
  | nil => simp [bitsToInteger]
  | cons c rest ih =>
    rw [show bitsToInteger (c :: rest ++ b) = 2 * bitsToInteger (rest ++ b) + c.toNat from rfl, ih,
      show bitsToInteger (c :: rest) = 2 * bitsToInteger rest + c.toNat from rfl, List.length_cons, Nat.pow_succ]
    generalize 2 ^ rest.length = p
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (bitsToInteger b), Nat.mul_assoc, Nat.mul_comm 2 p, Nat.add_assoc]

/-- A byte is the sum of its bits. -/
theorem byte_eq (n : Nat) : (List.range 8).foldl (fun s j => s + (n.testBit j).toNat * 2 ^ j) 0 = n % 256 := by
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl, Nat.toNat_testBit]
  omega

/-- BitsToBytes gives the bytes of the number that BitsToInteger gives, the least significant one first. -/
theorem bitsToBytes_eq (bits : List Bool) : bitsToBytes bits = ofNatLE ((bits.length + 7) / 8) (bitsToInteger bits) := by
  refine ext_getElem! (by simp [bitsToBytes]) fun i hi => ?_
  rw [bitsToBytes, size_tabulate] at hi
  rw [bitsToBytes, ofNatLE, getElem!_tabulate _ hi, getElem!_tabulate _ hi]
  have := byte_eq (bitsToInteger bits >>> (8 * i))
  simp only [Nat.testBit_shiftRight, testBit_bitsToInteger] at this
  rw [this]
  exact UInt8.toNat_inj.mp (by simp [Nat.toUInt8, UInt8.toNat_ofNat'])

theorem length_flatMap_integerToBits (d : Nat) (l : List Nat) : (l.flatMap (integerToBits · d)).length = l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, length_integerToBits, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem bitsToInteger_flatMap (d : Nat) (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ d) : bitsToInteger (l.flatMap (integerToBits · d)) = join d l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, bitsToInteger_append, ih fun y hy => h y (List.mem_cons_of_mem _ hy), length_integerToBits, bitsToInteger_integerToBits,
      Nat.mod_eq_of_lt (h x List.mem_cons_self), join_cons]

/-- spec 063 FR7: `pack` is ByteEncode_d (FIPS 203, Algorithm 5) and SimpleBitPack (FIPS 204, Algorithm 16): the bytes of the bits of all numbers. -/
theorem pack_eq (d : Nat) (F : Vector Nat 256) (h : ∀ i (hi : i < 256), F[i] < 2 ^ d) : pack d F = bitsToBytes (F.toList.flatMap (integerToBits · d)) := by
  have small : ∀ x ∈ F.toList, x < 2 ^ d := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i (by simpa using hi)
    simpa using this
  rw [bitsToBytes_eq, bitsToInteger_flatMap d _ small, length_flatMap_integerToBits, Vector.length_toList, pack]
  congr 1
  omega

theorem testBit_toNatLE_go (B : ByteArray) (n i k : Nat) : (toNatLE.go B n i).testBit k = (decide (k < 8 * n) && B[i + k / 8]!.toNat.testBit (k % 8)) := by
  induction n generalizing i k with
  | zero => simp [toNatLE.go]
  | succ n ih =>
    have small := B[i]!.toNat_lt
    rw [toNatLE.go, Nat.add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ (by simpa using small)]
    by_cases h : k < 8
    · rw [ite_eq_left h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, decide_eq_true (by omega), Bool.true_and, Nat.add_zero]
    · rw [ite_eq_right h, ih, show i + 1 + (k - 8) / 8 = i + k / 8 by omega, show (k - 8) % 8 = k % 8 by omega]
      congr 1
      exact decide_eq_decide.mpr (by omega)

theorem testBit_toNatLE (B : ByteArray) (k : Nat) : (toNatLE B).testBit k = (bytesToBits B).getD k false := by
  rw [toNatLE, testBit_toNatLE_go, Nat.zero_add]
  by_cases h : k < 8 * B.size <;> simp [bytesToBits, h]

/-- spec 063 FR7: `unpack` is ByteDecode_d (FIPS 203, Algorithm 6), but for the last step for d = 12, and SimpleBitUnpack (FIPS 204, Algorithm 18): each number is that
of its d bits. -/
theorem unpack_eq (d : Nat) (B : ByteArray) {i : Nat} (hi : i < 256) : (unpack d B)[i] = bitsToInteger (((bytesToBits B).drop (i * d)).take d) := by
  simp only [unpack, Vector.getElem_ofFn]
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_toNatLE, testBit_bitsToInteger, Nat.mul_comm d i]
  by_cases h : k < d <;> simp [h, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]

end Crypto.Lattice
