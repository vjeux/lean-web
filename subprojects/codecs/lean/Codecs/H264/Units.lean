/-!
# The NAL units of a byte stream of H.264

A stream is a sequence of NAL units, and Annex B says how they stand one after the other in bytes: each behind three bytes 0, 0 and 1, with zeros before these and
behind the unit (spec 068 FR9). Other containers say how long each unit is, and have none of this.
-/

namespace Codecs.H264

/-- Where a NAL unit is: its first byte, and how many it has. -/
structure Place where
  first : Nat
  size : Nat
deriving Repr, DecidableEq, Inhabited

/-- The byte with this number; none behind the end. -/
@[inline] def byte (data : @& ByteArray) (i : Nat) : Option UInt8 := if h : i < data.size then some data[i] else none

/-- Whether the three bytes from here on are 0, 0 and one of these. -/
@[inline] def isMark (data : @& ByteArray) (i : Nat) (isLast : UInt8 → Bool) : Bool :=
  byte data i == some 0 && byte data (i + 1) == some 0 && (byte data (i + 2)).any isLast

/-- The first place from `i` on where a NAL unit ends that is open there: before three bytes that are 0, 0 and 0 or 1, or at the end of all (§B.2, step 3). -/
def endOf (data : @& ByteArray) (i : Nat) : Nat :=
  if h : i < data.size then if isMark data i (· ≤ 1) then i else endOf data (i + 1) else data.size
termination_by data.size - i

/-- The first byte from `i` on that stands behind 0, 0 and 1. -/
def startOf (data : @& ByteArray) (i : Nat) : Option Nat :=
  if h : i < data.size then if isMark data i (· = 1) then some (i + 3) else startOf data (i + 1) else none
termination_by data.size - i

theorem lt_startOf {data : ByteArray} {i first : Nat} (h : startOf data i = some first) : i < first ∧ i < data.size := by
  induction i using startOf.induct data with
  | case1 i hi mark => rw [startOf, dite_eq_left hi, ite_eq_left mark] at h; cases h; exact ⟨by omega, hi⟩
  | case2 i hi mark ih =>
    rw [startOf, dite_eq_left hi, ite_eq_right mark] at h
    exact ⟨by have := (ih h).1; omega, hi⟩
  | case3 i hi => rw [startOf, dite_eq_right hi] at h; cases h

theorem le_endOf (data : ByteArray) (i : Nat) (h : i ≤ data.size) : i ≤ endOf data i := by
  induction i using endOf.induct data with
  | case1 i hi mark => rw [endOf, dite_eq_left hi, ite_eq_left mark]; exact Nat.le_refl i
  | case2 i hi mark ih => rw [endOf, dite_eq_left hi, ite_eq_right mark]; have := ih (by omega); omega
  | case3 i hi => rw [endOf, dite_eq_right hi]; exact h

/-- Where a unit ends that has no zero as its last byte: zeros there are those that can stand behind a unit (§B.1.1). Only behind the last unit of a stream there are fewer than three of them
without a start code, which the steps of §B.2 would give to the unit (docs/spec-issues/h264-zeros-at-the-end.md). -/
def withoutZeros (data : @& ByteArray) (first : Nat) : (last : Nat) → Nat
  | 0 => 0
  | last + 1 => if first ≤ last && byte data last == some 0 then withoutZeros data first last else last + 1

/-- The NAL units from `i` on (§B.1.1, §B.2). What stands before the first one, and zeros between two, belong to none. -/
def places (data : @& ByteArray) (i : Nat := 0) : List Place :=
  match _h : startOf data i with
  | none => []
  | some first =>
    let last := endOf data first
    { first, size := withoutZeros data first last - first } :: places data (max first last)
termination_by data.size - i
decreasing_by
  have := lt_startOf _h
  omega

/-- The NAL units of a byte stream, each with its bytes. -/
def units (data : ByteArray) : List ByteArray := (places data).map fun p => data.extract p.first (p.first + p.size)

end Codecs.H264
