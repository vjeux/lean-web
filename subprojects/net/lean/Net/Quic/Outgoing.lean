import Net.Quic.Pieces
import Net.Quic.Ranges

/-!
# Bytes on their way out

What a stream sends is kept until the peer has acknowledged it, for a packet can be lost (see RFC 9000, 13.3). `Outgoing` has these bytes for the
streams of an application and for those of the handshake, and says what goes out next. Proved are: a piece that goes out has the bytes that
were written at its place, is no longer than asked, and is under the limit (`next_good`, `next_le`), so that whoever puts the pieces together
reads what was written (`Pieces.run_eq`); and what was lost goes out again, unless the peer has it (`has_lose`).
-/

namespace Net.Quic

/-- What a stream still has to send, or to keep until the peer has it. -/
structure Outgoing where
  /-- How many bytes from the first one on are acknowledged, without a gap. They are forgotten. -/
  start : Nat := 0
  /-- Those behind them. -/
  data : Bytes := .empty
  /-- How many were sent, which is the place of the first new one. -/
  sent : Nat := 0
  /-- Which are acknowledged behind a gap. -/
  acked : Ranges := {}
  /-- Which have to be sent again. -/
  lost : Ranges := {}
deriving DecidableEq, Repr

namespace Outgoing

/-- How many bytes were written. -/
def stop (own : Outgoing) : Nat :=
  own.start + own.data.size

/-- Somebody writes more. -/
def push (own : Outgoing) (bytes : Bytes) : Outgoing :=
  { own with data := own.data ++ bytes }

/-- The bytes at a place that were not acknowledged. -/
def part (own : Outgoing) (first last : Nat) : Bytes :=
  own.data.extract (first - own.start) (last - own.start)

/-- Where the next piece begins. -/
def place (own : Outgoing) : Nat :=
  (own.lost.parts.head?.map (·.1)).getD own.sent

/-- The next piece, of at most this many bytes, and new ones only below a limit: "Endpoints SHOULD prioritize retransmission of data over
sending new data" (RFC 9000, 13.3). What goes out again is under the limit already. -/
def next (own : Outgoing) (most limit : Nat) : Option ((Nat × Bytes) × Outgoing) :=
  match own.lost.parts with
  | (first, last) :: _ =>
    let last := min last (first + most)
    if first < last then some ((first, own.part first last), { own with lost := own.lost.without first last }) else none
  | [] =>
    let last := min (min own.stop limit) (own.sent + most)
    if own.sent < last then some ((own.sent, own.part own.sent last), { own with sent := last }) else none

/-- A piece was acknowledged, also one that counted as lost: "A sender SHOULD avoid retransmitting information from packets once they are
acknowledged. This includes packets that are acknowledged after being declared lost, which can happen in the presence of network reordering"
(RFC 9000, 13.3). -/
def ack (own : Outgoing) (first last : Nat) : Outgoing :=
  let acked := own.acked.add first last
  let start := acked.reach own.start
  { own with start, data := own.data.extract (start - own.start) own.data.size, acked := acked.without 0 start,
             lost := (own.lost.without first last).without 0 start }

/-- A piece was lost. What of it came in another packet is not sent again. -/
def lose (own : Outgoing) (first last : Nat) : Outgoing :=
  { own with lost := ((own.lost.add first last).without 0 own.start).minus own.acked }

/-- Whether the peer has all that was written. -/
def isDone (own : Outgoing) : Bool :=
  own.data.size = 0

/-! ## What goes out is what was written -/

/-- That these are the bytes that were written, each at its place, and that only those count as acknowledged or lost that were sent. -/
def Good (written : Bytes) (own : Outgoing) : Prop :=
  own.start ≤ own.sent ∧ own.sent ≤ written.size ∧ own.data = written.extract own.start written.size ∧
    (∀ i, own.acked.has i → i < own.sent) ∧ ∀ i, own.lost.has i → own.start ≤ i ∧ i < own.sent

theorem push_good {written : Bytes} {own : Outgoing} (good : Good written own) (bytes : Bytes) :
    Good (written ++ bytes) (own.push bytes) := by
  obtain ⟨le, room, same, acked, lost⟩ := good
  refine ⟨le, by simp only [push, ByteArray.size_append]; omega, ?_, acked, lost⟩
  have old : written.extract own.start (written.size + bytes.size) = written.extract own.start written.size :=
    Pieces.extract_end (by omega)
  have new : bytes.extract (own.start - written.size) (written.size + bytes.size - written.size) = bytes := by
    rw [show own.start - written.size = 0 by omega, Nat.add_sub_cancel_left, ByteArray.extract_zero_size]
  simp only [push]
  rw [same, ByteArray.size_append, ByteArray.extract_append, old, new]

theorem part_of {written : Bytes} {own : Outgoing} (good : Good written own) {first last : Nat} (from' : own.start ≤ first)
    (some : first < last) (room : last ≤ written.size) :
    Pieces.Of written (first, own.part first last) ∧ (own.part first last).size = last - first := by
  have same : own.part first last = written.extract first last := by
    rw [part, good.2.2.1, ByteArray.extract_extract, show own.start + (first - own.start) = first by omega,
      show min (own.start + (last - own.start)) written.size = last by omega]
  have count : (own.part first last).size = last - first := by rw [same, ByteArray.size_extract]; omega
  refine ⟨⟨by simp only [count]; omega, ?_⟩, count⟩
  simp only [count]
  rw [show first + (last - first) = last by omega, same]

theorem has_head {lost : Ranges} {first last : Nat} {rest : List (Nat × Nat)} (h : lost.parts = (first, last) :: rest) {i : Nat}
    (from' : first ≤ i) (to : i < last) : lost.has i = true := by
  simp [Ranges.has, h, from', to]

/-- spec 069 FR9: every piece that goes out has the bytes that were written at its place, and is no longer than it may be. -/
theorem next_good {written : Bytes} {own rest : Outgoing} {most limit : Nat} {piece : Nat × Bytes} (good : Good written own)
    (h : own.next most limit = some (piece, rest)) :
    Pieces.Of written piece ∧ 0 < piece.2.size ∧ piece.2.size ≤ most ∧ Good written rest := by
  unfold next at h
  split at h
  · rename_i first last others parts
    simp only at h
    split at h
    · rename_i less
      cases h
      have top := good.2.2.2.2 (min last (first + most) - 1) (has_head parts (by omega) (by omega))
      have low := good.2.2.2.2 first (has_head parts (Nat.le_refl _) (by omega))
      have room := good.2.1
      obtain ⟨of, count⟩ := part_of good low.1 less (by omega)
      refine ⟨of, by simp only [count]; omega, by simp only [count]; omega, good.1, good.2.1, good.2.2.1, good.2.2.2.1, ?_⟩
      intro i has
      rw [Ranges.has_without] at has
      exact good.2.2.2.2 i (Bool.and_eq_true_iff.mp has).1
    · cases h
  · simp only at h
    split at h
    · rename_i less
      cases h
      have room := good.2.1
      have whole : own.stop = written.size := by
        have := good.1
        rw [stop, good.2.2.1, ByteArray.size_extract]; omega
      obtain ⟨of, count⟩ := part_of good good.1 less (by omega)
      refine ⟨of, by simp only [count]; omega, by simp only [count]; omega, ?_, ?_, good.2.2.1, ?_, ?_⟩
      · have := good.1; simp only; omega
      · simp only; omega
      · intro i has; have := good.2.2.2.1 i has; simp only; omega
      · intro i has; have := good.2.2.2.2 i has; simp only; omega
    · cases h

/-- spec 069 FR9: and no byte goes out beyond the limit. -/
theorem next_le {written : Bytes} {own rest : Outgoing} {most limit : Nat} {piece : Nat × Bytes} (good : Good written own)
    (under : own.sent ≤ limit) (h : own.next most limit = some (piece, rest)) :
    piece.1 + piece.2.size ≤ limit ∧ rest.sent ≤ limit := by
  have room := good.2.1
  unfold next at h
  split at h
  · rename_i first last others parts
    simp only at h
    split at h
    · rename_i less
      cases h
      have top := good.2.2.2.2 (min last (first + most) - 1) (has_head parts (by omega) (by omega))
      have low := good.2.2.2.2 first (has_head parts (Nat.le_refl _) (by omega))
      have count := (part_of good low.1 less (by omega)).2
      simp only [count]; omega
    · cases h
  · simp only at h
    split at h
    · rename_i less
      cases h
      have whole : own.stop = written.size := by
        have := good.1
        rw [stop, good.2.2.1, ByteArray.size_extract]; omega
      have count := (part_of good good.1 less (by omega)).2
      simp only [count]; omega
    · cases h

theorem ack_good {written : Bytes} {own : Outgoing} (good : Good written own) {first last : Nat} (sent : last ≤ own.sent) :
    Good written (own.ack first last) := by
  obtain ⟨le, room, same, acked, lost⟩ := good
  have below : ∀ i, (own.acked.add first last).has i → i < own.sent := by
    intro i has
    rw [Ranges.has_add, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at has
    rcases has with has | has
    · exact acked i has
    · omega
  obtain ⟨more, all⟩ := (own.acked.add first last).reach_spec own.start
  have top : (own.acked.add first last).reach own.start ≤ own.sent := by
    apply Nat.le_of_not_lt
    intro less
    have := below _ (all own.sent le less)
    omega
  refine ⟨top, room, ?_, ?_, ?_⟩
  · simp only [ack]
    rw [same, ByteArray.extract_extract, ByteArray.size_extract]
    congr 1 <;> omega
  · intro i has
    simp only [ack, Ranges.has_without] at has
    exact below i (Bool.and_eq_true_iff.mp has).1
  · intro i has
    simp only [ack, Ranges.has_without, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at has ⊢
    have := lost i has.1.1
    omega

/-- spec 069 FR9: what was lost goes out again, but for what the peer has acknowledged, and nothing else does. -/
theorem has_lose (own : Outgoing) (first last i : Nat) : (own.lose first last).lost.has i =
    ((own.lost.has i || (first ≤ i && i < last)) && !(0 ≤ i && i < own.start) && !own.acked.has i) := by
  simp only [lose, Ranges.has_minus, Ranges.has_without, Ranges.has_add]

theorem lose_good {written : Bytes} {own : Outgoing} (good : Good written own) {first last : Nat} (sent : last ≤ own.sent) :
    Good written (own.lose first last) := by
  refine ⟨good.1, good.2.1, good.2.2.1, good.2.2.2.1, fun i has => ?_⟩
  rw [has_lose] at has
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at has
  have old := good.2.2.2.2 i
  simp only [lose]
  rcases has.1.1 with was | now
  · exact old was
  · omega

end Outgoing

end Net.Quic
