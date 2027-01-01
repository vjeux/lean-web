import Crypto.Basic.Bits

/-!
# Strings of bits, bit by bit

Where a standard cuts a string between two bits of a byte, as ciphertext stealing and CFB with segments of a few bits do, the string is a list of its bits here.
-/

namespace Crypto

/-- The byte of eight bits, the first one the most significant. -/
def byteOf (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : UInt8 :=
  let own := fun (b : Bool) => if b then (1 : UInt8) else 0
  own b0 <<< 7 ||| own b1 <<< 6 ||| own b2 <<< 5 ||| own b3 <<< 4 ||| own b4 <<< 3 ||| own b5 <<< 2 ||| own b6 <<< 1 ||| own b7

/-- The bit `i` of a byte, where the first one is the most significant. -/
@[inline] def bitOf (b : UInt8) (i : Nat) : Bool := b >>> (7 - i).toUInt8 &&& 1 == 1

/-- The bit `i` of a string of bytes. -/
@[inline] def bitAt (bytes : ByteArray) (i : Nat) : Bool := bitOf bytes[i / 8]! (i % 8)

namespace Bits

/-- The bits of a string, in order. -/
def toList (bits : Bits) : List Bool := (List.range bits.length).map (bitAt bits.bytes)

/-- The string of a list of bits. What is left of its last byte are bits 0. -/
def ofList (list : List Bool) : Bits where
  bytes := tabulate ((list.length + 7) / 8) fun i =>
    let b := fun k => list.getD (8 * i + k) false
    byteOf (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  unused := (8 - list.length % 8) % 8

/-- The bytes of a list of bits, from one walk along it: compiled code uses it, for `ofList` goes to a place in the list for each bit. -/
def pack : List Bool → ByteArray → ByteArray
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, bytes => pack rest (bytes.push (byteOf b0 b1 b2 b3 b4 b5 b6 b7))
  | [], bytes => bytes
  | some', bytes =>
    let b := fun k => some'.getD k false
    bytes.push (byteOf (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7))

theorem pack_eq (list : List Bool) (bytes : ByteArray) : pack list bytes = tabulate.go (fun i =>
    let b := fun k => list.getD (8 * i + k) false
    byteOf (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)) ((list.length + 7) / 8) 0 bytes := by
  -- What the bytes from a place on are, of a list with eight bits more in front.
  have shift (f : Nat → UInt8) : ∀ (n i : Nat) (bytes : ByteArray), tabulate.go f n (i + 1) bytes = tabulate.go (fun j => f (j + 1)) n i bytes := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih => intro i bytes; rw [tabulate.go, tabulate.go, ih]
  fun_induction pack list bytes with
  | case1 b0 b1 b2 b3 b4 b5 b6 b7 rest bytes ih =>
    have length : ((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length + 7) / 8 = (rest.length + 7) / 8 + 1 := by simp only [List.length_cons]; omega
    have place (i k : Nat) : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).getD (8 * (i + 1) + k) false = rest.getD (8 * i + k) false := by
      rw [show 8 * (i + 1) + k = 8 * i + k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      simp only [List.getD_cons_succ]
    rw [length, tabulate.go, shift, ih]
    simp only [place]
    rfl
  | case2 bytes => rfl
  | case3 some' bytes few none =>
    have length : (some'.length + 7) / 8 = 1 := by
      match some', few, none with
      | [], _, none => exact absurd rfl none
      | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ | [_, _, _, _], _, _ | [_, _, _, _, _], _, _ | [_, _, _, _, _, _], _, _ | [_, _, _, _, _, _, _], _, _ => simp
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, few, _ => exact absurd rfl (few b0 b1 b2 b3 b4 b5 b6 b7 rest)
    rw [length, tabulate.go, tabulate.go]

/-- `ofList` with these bytes. -/
def ofListByWalk (list : List Bool) : Bits := { bytes := pack list .empty, unused := (8 - list.length % 8) % 8 }

/-- spec 063 FR5: the string of a list from one walk along it is that string. -/
@[csimp] theorem ofList_eq_ofListByWalk : @ofList = @ofListByWalk := by
  funext list
  simp only [ofList, ofListByWalk, pack_eq, tabulate]

@[simp] theorem length_toList (bits : Bits) : bits.toList.length = bits.length := by simp [toList]

@[simp] theorem size_ofList (list : List Bool) : (ofList list).bytes.size = (list.length + 7) / 8 := by simp [ofList]

@[simp] theorem length_ofList (list : List Bool) : (ofList list).length = list.length := by
  simp only [length, size_ofList]; simp only [ofList]; omega

theorem bitOf_byteOf (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : (List.range 8).map (bitOf (byteOf b0 b1 b2 b3 b4 b5 b6 b7)) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

theorem bitAt_ofList (list : List Bool) {i : Nat} (h : i < list.length) : bitAt (ofList list).bytes i = list.getD i false := by
  have place : i = 8 * (i / 8) + i % 8 := by omega
  have small : i % 8 < 8 := by omega
  rw [bitAt, ofList, getElem!_tabulate _ (by omega)]
  have all := bitOf_byteOf (list.getD (8 * (i / 8) + 0) false) (list.getD (8 * (i / 8) + 1) false) (list.getD (8 * (i / 8) + 2) false) (list.getD (8 * (i / 8) + 3) false)
    (list.getD (8 * (i / 8) + 4) false) (list.getD (8 * (i / 8) + 5) false) (list.getD (8 * (i / 8) + 6) false) (list.getD (8 * (i / 8) + 7) false)
  have one := congrArg (fun l => l[i % 8]?) all
  simp only [List.getElem?_map, List.getElem?_range small, Option.map_some] at one
  generalize hk : i % 8 = k at *
  rw [show list.getD i false = list.getD (8 * (i / 8) + k) false from by rw [← place]]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Option.some.inj one

/-- The bits of a string that a list makes are those of the list. -/
@[simp] theorem toList_ofList (list : List Bool) : (ofList list).toList = list := by
  apply List.ext_getElem (by simp)
  intro i h h'
  simp only [toList, List.getElem_map, List.getElem_range]
  rw [bitAt_ofList list h', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h', Option.getD_some]

/-- Whether there is no more unused than the last byte has, as of every string that a standard names. -/
def IsProper (bits : Bits) : Prop := bits.unused < 8 ∧ (bits.bytes.size = 0 → bits.unused = 0)

theorem isProper_ofList (list : List Bool) : (ofList list).IsProper := by
  simp only [IsProper, size_ofList]; simp only [ofList]; omega

set_option maxRecDepth 100000 in
/-- The bits of a byte without its last `u`, and then as many bits 0, are the byte without these. -/
theorem byteOf_bitOf : ∀ b < 256, ∀ u < 8, (let bit := fun k => if k < 8 - u then bitOf (Nat.toUInt8 b) k else false
    byteOf (bit 0) (bit 1) (bit 2) (bit 3) (bit 4) (bit 5) (bit 6) (bit 7)) = Nat.toUInt8 b >>> u.toUInt8 <<< u.toUInt8 := by decide +kernel

/-- The string of the bits of a string is the same one, with bits 0 where it has none. -/
theorem ofList_toList {bits : Bits} (h : bits.IsProper) : ofList bits.toList = bits.clear := by
  obtain ⟨small, none⟩ := h
  have unused : (ofList bits.toList).unused = bits.clear.unused := by
    simp only [ofList, length_toList, clear, length]; omega
  have size : (ofList bits.toList).bytes.size = bits.bytes.size := by simp only [size_ofList, length_toList, length]; omega
  suffices (ofList bits.toList).bytes = bits.clear.bytes from by
    cases hx : ofList bits.toList; cases hy : bits.clear; simp_all
  refine ext_getElem! (by rw [size, size_clear]) fun i hi => ?_
  rw [size] at hi
  have bit (k : Nat) (hk : k < 8) : bits.toList.getD (8 * i + k) false = if 8 * i + k < bits.length then bitOf bits.bytes[i]! k else false := by
    rw [List.getD_eq_getElem?_getD]
    split
    · next lt =>
      rw [List.getElem?_eq_getElem (by simpa using lt), Option.getD_some]
      simp only [toList, List.getElem_map, List.getElem_range, bitAt]
      rw [show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]
    · next ge => rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]
  have back : bits.bytes[i]!.toNat.toUInt8 = bits.bytes[i]! := by simp
  have place : i < (bits.toList.length + 7) / 8 := by rw [length_toList, length]; omega
  rw [getElem!_clear hi, ofList, getElem!_tabulate _ place]
  simp only [bit 0 (by decide), bit 1 (by decide), bit 2 (by decide), bit 3 (by decide), bit 4 (by decide), bit 5 (by decide), bit 6 (by decide), bit 7 (by decide)]
  by_cases last : i + 1 = bits.bytes.size
  · have all := byteOf_bitOf bits.bytes[i]!.toNat (UInt8.toNat_lt _) bits.unused small
    rw [back] at all
    rw [ite_eq_left last, ← all]
    have same (k : Nat) (hk : k < 8) : (8 * i + k < bits.length) = (k < 8 - bits.unused) := by
      rw [length]; exact propext (by omega)
    simp only [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide), same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]
  · have all := byteOf_bitOf bits.bytes[i]!.toNat (UInt8.toNat_lt _) 0 (by decide)
    rw [back] at all
    have inside (k : Nat) (hk : k < 8) : 8 * i + k < bits.length := by rw [length]; omega
    simp only [inside 0 (by decide), inside 1 (by decide), inside 2 (by decide), inside 3 (by decide), inside 4 (by decide), inside 5 (by decide), inside 6 (by decide),
      inside 7 (by decide), ite_true]
    rw [ite_eq_right last]
    simpa using all

end Bits

end Crypto
