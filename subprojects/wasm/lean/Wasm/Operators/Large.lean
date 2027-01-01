import Wasm.Integers
import Wasm.Tactic.Compute
import Wasm.Undefined

/-!
# What is too large for examples

Some functions only show what they do on values that no example can have: a page of a memory has 65,536 bytes, and a table can have
2^32 - 1 elements. So these are said for all arguments, with the numbers written out (spec 016 FR1).
-/

namespace Wasm.Test

open Integers

/-- The most elements that a table can have, and the most pages of a memory, by the type of its addresses. -/
def mostElements : AddrType → Nat
  | .I32 => 4294967295
  | .I64 => 18446744073709551615
def mostPages : AddrType → Nat
  | .I32 => 65536
  | .I64 => 281474976710656

/-- spec 016 FR1: `$growtable` adds `n` elements where the table has room for them, by its own limit and by its addresses. -/
theorem growing_a_table (table : TableInst) (n : Nat) (r : Ref) : Spec.growtable table n r =
    if (∀ j ∈ table.TYPE.limits.u64?, table.REFS.length + n ≤ j.toNat) ∧ table.REFS.length + n ≤ mostElements table.TYPE.addrtype then
      some { TYPE := .mk table.TYPE.addrtype (.mk (BitVec.ofNat 64 (table.REFS.length + n)) table.TYPE.limits.u64?) table.TYPE.reftype
             REFS := table.REFS ++ List.replicate n r }
    else none := by
  obtain ⟨⟨addresses, ⟨least, most⟩, type⟩, refs⟩ := table
  unfold Spec.growtable
  by_cases small : refs.length + n < 2 ^ 64
  · have index : uN.mk? 64 (refs.length + n) = some (BitVec.ofNat 64 (refs.length + n)) := ite_eq_left small
    have value : (BitVec.ofNat 64 (refs.length + n)).toNat = refs.length + n := by simp; omega
    have room : ((refs.length + n : Nat) : Int) ≤ ((2 ^ Spec.size addresses.toNumType : Nat) : Int) - 1 ↔
        refs.length + n ≤ mostElements addresses := by cases addresses <;> simp [AddrType.toNumType, Spec.size, mostElements] <;> omega
    simp only [index, Option.bind_eq_bind, Option.bind_some, value, room]
  · have index : uN.mk? 64 (refs.length + n) = none := ite_eq_right small
    have most : ¬refs.length + n ≤ mostElements addresses := by cases addresses <;> simp only [mostElements] <;> omega
    simp only [index, Option.bind_eq_bind, Option.bind_none, most, and_false, ite_false]

/-- spec 016 FR1: a new memory has 65,536 zeros for each page, and one that is shared has no bytes of its own: what it has is what its actions wrote (spec 016 FR7). -/
theorem allocating_a_memory (s : Store) (addresses : AddrType) (least : U64) (most : Option U64) :
    Spec.allocmem s (.PAGE addresses (.mk least most) none) =
      ({ s with MEMS := s.MEMS ++ [{ TYPE := .PAGE addresses (.mk least most) none, BYTES := List.replicate (least.toNat * 65536) 0 }] }, s.MEMS.length) ∧
    Spec.allocmem s (.PAGE addresses (.mk least most) (some .SHARED)) =
      ({ s with MEMS := s.MEMS ++ [{ TYPE := .PAGE addresses (.mk least most) (some .SHARED), BYTES := [] }] }, s.MEMS.length) := ⟨rfl, rfl⟩

/-- spec 016 FR7: the actions that a new shared memory begins with: its length in bytes, and 65,536 zeros for each page. -/
theorem beginning_a_shared_memory (a : MemAddr) (addresses : AddrType) (least : U64) (most : Option U64) :
    Spec.memacts a (.PAGE addresses (.mk least most) none) = [] ∧
    Spec.memacts a (.PAGE addresses (.mk least most) (some .SHARED)) =
      [.AWR .SEQCST ⟨.LEN a, 0⟩ (.LENGTH (least.toNat * 65536)) none, .AWR .INIT ⟨.DATA a, 0⟩ (.CONTENT (List.replicate (least.toNat * 65536) 0)) none] := ⟨rfl, rfl⟩

theorem toNat_natCast (n : Nat) : Rat.toNat? (n : Rat) = some n := by simp [Rat.toNat?, Rat.toInt?, Int.toNat?]

theorem eq_of_toNat {q : Rat} {n : Nat} (h : Rat.toNat? q = some n) : q = (n : Rat) := by
  obtain ⟨i, hi, hn⟩ := Option.bind_eq_some_iff.mp h
  unfold Rat.toInt? at hi
  split at hi
  · obtain rfl := Option.some.inj hi
    have : q.num = (n : Int) := Int.mem_toNat?.mp hn
    exact Rat.ext (by simpa using this) (by simpa)
  · cases hi

/-- `l / 65536 + n` is a natural number exactly when `l` is a multiple of 65,536. -/
theorem toNat_pages (l n : Nat) : Rat.toNat? ((l : Rat) / ((65536 : Nat) : Rat) + (n : Rat)) =
    if 65536 ∣ l then some (l / 65536 + n) else none := by
  have nonzero : ((65536 : Nat) : Rat) ≠ 0 := by decide +kernel
  have times (q : Rat) : q / ((65536 : Nat) : Rat) * ((65536 : Nat) : Rat) = q := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ nonzero, Rat.mul_one]
  by_cases h : 65536 ∣ l
  · obtain ⟨p, rfl⟩ := h
    have : ((65536 * p : Nat) : Rat) / ((65536 : Nat) : Rat) + (n : Rat) = ((p + n : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.mul_comm, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ nonzero, Rat.mul_one, Rat.natCast_add]
    rw [this, ite_eq_left ⟨p, rfl⟩, Nat.mul_div_cancel_left p (by decide), toNat_natCast]
  · rw [ite_eq_right h, Option.eq_none_iff_forall_ne_some]
    intro k hk
    have whole : (l : Rat) / ((65536 : Nat) : Rat) + (n : Rat) = (k : Rat) := eq_of_toNat hk
    have : ((l + n * 65536 : Nat) : Rat) = ((k * 65536 : Nat) : Rat) := by
      rw [Rat.natCast_mul k, ← whole, Rat.add_mul, times, Rat.natCast_add, Rat.natCast_mul]
    exact h (by have := Rat.natCast_inj.mp this; omega)

/-- spec 016 FR1: `$growmem` adds `n` pages of zeros where the memory has room for them, by its own limit and by its addresses. A
memory whose bytes are no whole number of pages, which no module can make, does not grow. Nor does one that is shared: that is an action, and no change of the store (spec 016 FR7). -/
theorem growing_a_memory (addresses : AddrType) (least : U64) (most : Option U64) (share? : Option Share) (bytes : List Byte) (n : Nat) :
    Spec.growmem { TYPE := .PAGE addresses (.mk least most) share?, BYTES := bytes } n =
      if share? = none ∧ 65536 ∣ bytes.length ∧ (∀ j ∈ most, bytes.length / 65536 + n ≤ j.toNat) ∧ bytes.length / 65536 + n ≤ mostPages addresses then
        some { TYPE := .PAGE addresses (.mk (BitVec.ofNat 64 (bytes.length / 65536 + n)) most) none
               BYTES := bytes ++ List.replicate (n * 65536) 0 }
      else none := by
  have size : 64 * Spec.Ki = 65536 := rfl
  unfold Spec.growmem
  simp only [size, toNat_pages]
  by_cases whole : 65536 ∣ bytes.length
  · simp only [whole, ite_true, true_and]
    generalize bytes.length / 65536 + n = pages
    by_cases small : pages < 2 ^ 64
    · have index : uN.mk? 64 pages = some (BitVec.ofNat 64 pages) := ite_eq_left small
      have value : (BitVec.ofNat 64 pages).toNat = pages := by simp; omega
      have room : (16 ≤ Spec.size addresses.toNumType ∧ pages ≤ 2 ^ (Spec.size addresses.toNumType - 16)) ↔
          pages ≤ mostPages addresses := by cases addresses <;> simp [AddrType.toNumType, Spec.size, mostPages]
      rcases share? with _ | ⟨⟨⟩⟩ <;> simp [index, value, room]
    · have index : uN.mk? 64 pages = none := ite_eq_right small
      have most : ¬pages ≤ mostPages addresses := by cases addresses <;> simp only [mostPages] <;> omega
      simp [index, most]
  · simp [whole]

/-! ## Swizzling -/

/-- spec 016 FR1: a lane of the relaxed swizzle: the one that the index names; 0 where the index is negative; and else 0 or the lane of
the index modulo their number, as the profile chooses. -/
theorem relaxed_swizzle_lane (P : Choices) {N : Nat} (cs : List (iN N)) (i : iN N) : Spec.irelaxed_swizzle_lane_ P N cs i =
    if i.toNat < cs.length then cs[i.toNat]?
    else if i.toInt < 0 then some 0
    else if cs = [] then none
    else (cs[i.toNat % cs.length]?).bind fun c => Spec.relaxed2 P P.R_swizzle 0 c := by
  have zero : uN.mk? N 0 = some 0 := ite_eq_left (Nat.two_pow_pos N)
  have negative : (∃ n ∈ Spec.signed_ N i.toNat, n < (0 : Int)) ↔ i.toInt < 0 := by
    by_cases h : 1 ≤ N
    · rw [signed_eq h]; simp
    · obtain rfl : N = 0 := by omega
      obtain rfl : i = 0#0 := BitVec.of_length_zero
      rw [signed_none h]; simp
  unfold Spec.irelaxed_swizzle_lane_
  rw [zero]
  simp only [negative, Option.bind_eq_bind, Option.bind_some, ne_eq, List.length_eq_zero_iff, ite_not]

/-- -1 times -1 does not fit, and is the largest number. -/
theorem largest_product : Spec.iq15mulr_sat_ 16 .S 0x8000 0x8000 = some 0x7FFF := by compute

end Wasm.Test
