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

/-- `more_data_in_byte_stream( )`: whether more data follow in the byte stream at this place (§7.2, units 6 to 8). -/
abbrev HasMoreData (data : ByteArray) (i : Nat) : Prop := i < data.size

/-- Whether the three bytes from here on are 0, 0 and one of these. -/
@[inline] def isMark (data : @& ByteArray) (i : Nat) (isLast : UInt8 → Bool) : Bool :=
  byte data i == some 0 && byte data (i + 1) == some 0 && (byte data (i + 2)).any isLast

/-- The third step of §B.2: the first place from `i` on where a NAL unit ends that is open there. That is before three bytes that are 0, 0 and 0 (unit 12) or 0, 0 and 1 (unit 13), or at the end of
the stream (unit 14), and `NumBytesInNALunit` counts the bytes up to there (unit 11). -/
def endOf (data : @& ByteArray) (i : Nat) : Nat :=
  if h : HasMoreData data i then if isMark data i (· ≤ 1) then i else endOf data (i + 1) else data.size
termination_by data.size - i

/-- What §B.2 does before each unit: byte by byte it goes on until a start code is there, over `leading_zero_8bits` before the first one (unit 4), `trailing_zero_8bits` between two (unit 19) and a
`zero_byte` (unit 7), and then over the three bytes 0, 0 and 1 of the start code itself (unit 9; §B.1.2, unit 9). The first byte behind them; none when the stream ends before one. -/
def startOf (data : @& ByteArray) (i : Nat) : Option Nat :=
  if h : HasMoreData data i then if isMark data i (· = 1) then some (i + 3) else startOf data (i + 1) else none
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

/-- The steps of §B.2, again and again until the stream ends (unit 5): where each NAL unit is, from `i` on, which is the first byte of the stream at the beginning (unit 3). Behind a unit the process
goes on at its end, as many bytes further as the unit has (unit 16). What stands before the first one, and zeros between two, belong to none (§B.1.1). [H.264: B/7, 8] -/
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

/-- What goes into §B.2 and what comes out: a byte stream (unit 1), and its NAL units one behind the other (unit 2), each of which is the bytes of `nal_unit( NumBytesInNALunit )` and nothing else
(unit 17). `foldUnits` decodes them. -/
def units (data : ByteArray) : List ByteArray := (places data).map fun p => data.extract p.first (p.first + p.size)

/-! ## What stands around the units (§B.1.2)

Nobody needs it to find a unit, and a stream that is held to its text is asked. -/

/-- Whether `zero_byte` stands before the three bytes of a unit's start code (unit 5). -/
def hasZeroByte (data : @& ByteArray) (p : Place) : Bool := p.first ≥ 4 && byte data (p.first - 4) == some 0

/-- Whether the bytes from one place up to another are zeros. -/
def areZeros (data : @& ByteArray) (i to : Nat) : Bool := (List.range (to - i)).all fun k => byte data (i + k) == some 0

/-- The first sentence that a byte stream does not keep to, but for those that are not asked. What stands before the first start code, `leading_zero_8bits`, and behind each unit, `trailing_zero_8bits`,
is zero (units 3 and 11). And `zero_byte` is there before the start code of a parameter set (unit 7) and of the first unit of an access unit (unit 8): `isFirst` says which units these are, by their
numbers. [H.264: B.1.2/6] -/
def wrongAround (data : ByteArray) (isFirst : Nat → Bool) (isAsked : String → Bool) : Option String :=
  let all := places data
  let codes := all.map (·.first - 3) ++ [data.size]
  let wrong (place : String) (is : Bool) : Option String := if is && isAsked place then some place else none
  wrong "B.1.2/3" (!areZeros data 0 (codes.headD 0)) <|>
    (all.zip (codes.drop 1)).zipIdx.findSome? fun ((p, next), number) =>
      let type := (byte data p.first).elim 0 (·.toNat % 32)
      let hasNone := !hasZeroByte data p
      wrong "B.1.2/7" (hasNone && (type = 7 || type = 8)) <|> wrong "B.1.2/8" (hasNone && isFirst number) <|> wrong "B.1.2/11" (!areZeros data (p.first + p.size) next)

end Codecs.H264
