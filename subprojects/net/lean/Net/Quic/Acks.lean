import Net.Quic.FrameRules
import Net.Quic.Ecn
import Net.Quic.Ranges

/-!
# Acknowledgments

What an endpoint does with the numbers of the packets that came in one space (RFC 9000, 13.1, 13.2 and 19.3): which came already, what the next ACK frame says, and when it has to go out. And the same frame read by whoever sent the packets.
-/

namespace Net.Quic

/-! ## ACK frames -/

/-- The ranges of an ACK frame behind its first one, which went down to `smallest`: the numbers of each, or nothing when one would be below 0. "The value of the Gap field establishes the largest packet number value for the subsequent ACK Range using the following formula:
`largest = previous_smallest - gap - 2`", and "Thus, given a largest packet number for the range, the smallest value is determined by the following formula: `smallest = largest - ack_range`" (see RFC 9000, 19.3.1). "Each Gap indicates a range of packets that are not being
acknowledged. The number of packets in the gap is one higher than the encoded value of the Gap field" (RFC 9000, 19.3.1). [RFC 9000: 19.3.1/8, 9, 12 to 14, 16, 22] -/
def AckFrame.behind (smallest : Nat) : List AckRange → Option (List (Nat × Nat))
  | [] => some []
  | range :: rest =>
    if range.gap.value + 2 + range.ack_range_length.value ≤ smallest then
      let largest := smallest - range.gap.value - 2
      let smallest := largest - range.ack_range_length.value
      (AckFrame.behind smallest rest).map ((smallest, largest) :: ·)
    else none

/-- The numbers that an ACK frame acknowledges, each range by its smallest and its largest one, the largest range first: "the smallest packet acknowledged in the range is determined by subtracting the First ACK Range value from the Largest Acknowledged field" (see RFC 9000, 19.3).
"An ACK Range acknowledges all packets between the smallest packet number and the largest, inclusive" (RFC 9000, 19.3.1). "The largest value for an ACK Range is determined by cumulatively subtracting the size of all preceding ACK Range Lengths and Gaps" (RFC 9000, 19.3.1).
`none` for a wrong one: "If any computed packet number is negative, an endpoint MUST generate a connection error of type FRAME_ENCODING_ERROR" (RFC 9000, 19.3.1). [RFC 9000: 19.3/3] -/
def AckFrame.ranges? (frame : AckFrame) : Option (List (Nat × Nat)) :=
  let (largest, first) := (frame.largest_acknowledged.value, frame.first_ack_range.value)
  if first ≤ largest then (AckFrame.behind (largest - first) frame.ack_range).map ((largest - first, largest) :: ·) else none

/-- Whether it acknowledges a number. -/
def AckFrame.has (ranges : List (Nat × Nat)) (number : Nat) : Bool :=
  ranges.any fun (smallest, largest) => smallest ≤ number && number ≤ largest

/-- The marks that it reports: "ECN counts are only present when the ACK frame type is 0x03" (RFC 9000, 19.3.2). [RFC 9000: 19.3/5] -/
def AckFrame.counts (frame : AckFrame) : Option EcnCount :=
  frame.ecn_counts.map fun own => { ect0 := own.ect0_count.value, ect1 := own.ect1_count.value, ce := own.ecn_ce_count.value }

/-- How long the peer waited, in microseconds: "It is decoded by multiplying the value in the field by 2 to the power of the ack_delay_exponent transport parameter sent by the sender of the ACK frame; see Section 18.2" (RFC 9000, 19.3). -/
def AckFrame.delay (frame : AckFrame) (exponent : Nat) : Nat :=
  frame.ack_delay.value * 2 ^ exponent

/-- Ranges behind one that went down to `smallest`, as a frame has them. [RFC 9000: 19.3.1/8, 9, 16, 22] -/
def AckFrame.gaps (smallest : Nat) : List (Nat × Nat) → List AckRange
  | [] => []
  | (low, high) :: rest => { gap := .of (smallest - high - 2), ack_range_length := .of (high - low) } :: AckFrame.gaps low rest

/-- The frame that acknowledges these numbers, `none` for no number. "Gap and ACK Range Length values use a relative integer encoding for efficiency. Though each encoded value is positive, the values are subtracted, so that each ACK Range describes progressively lower-numbered
packets" (RFC 9000, 19.3.1). [RFC 9000: 12.3/4; 13.2.3/1] -/
def AckFrame.of (own : Ranges) (delay : Nat) (counts : Option EcnCount) : Option AckFrame :=
  match own.parts.reverse with
  | [] => none
  | (start, stop) :: rest => some {
      largest_acknowledged := .of (stop - 1), ack_delay := .of delay, first_ack_range := .of (stop - 1 - start)
      ack_range := AckFrame.gaps start (rest.map fun (start, stop) => (start, stop - 1))
      ecn_counts := counts.map fun own => { ect0_count := .of own.ect0, ect1_count := .of own.ect1, ecn_ce_count := .of own.ce } }

/-- spec 069 FR9: what is written in gaps is read as the same ranges. -/
theorem behind_gaps (smallest : Nat) (all : List (Nat × Nat)) (each : ∀ part ∈ all, part.1 ≤ part.2) (first : ∀ part ∈ all.head?, part.2 + 2 ≤ smallest)
    (apart : all.Pairwise fun a b => b.2 + 2 ≤ a.1) : AckFrame.behind smallest (AckFrame.gaps smallest all) = some all := by
  induction all generalizing smallest with
  | nil => rfl
  | cons part rest ih =>
    obtain ⟨low, high⟩ := part
    have le : low ≤ high := each (low, high) (List.mem_cons_self ..)
    have below : high + 2 ≤ smallest := first (low, high) rfl
    have next := ih low (fun part there => each part (List.mem_cons_of_mem _ there)) (fun part there => (List.pairwise_cons.mp apart).1 part (List.mem_of_mem_head? there)) (List.pairwise_cons.mp apart).2
    have places : smallest - (smallest - high - 2) - 2 = high ∧ high - (high - low) = low := by omega
    simp only [AckFrame.gaps, AckFrame.behind, VarInt.of, places.1, places.2, next, Option.map_some]
    rw [ite_eq_left (by omega)]

/-- spec 069 FR9: a frame that acknowledges some numbers is read as just these numbers. -/
theorem ranges_of {own : Ranges} (ordered : own.Ordered) {delay : Nat} {counts : Option EcnCount} {frame : AckFrame} (is : AckFrame.of own delay counts = some frame) :
    ∃ all, frame.ranges? = some all ∧ ∀ number, AckFrame.has all number = own.has number := by
  obtain ⟨pairs, each⟩ := Ranges.From.pairwise ordered
  have backwards : own.parts.reverse.Pairwise fun a b => b.2 < a.1 := List.pairwise_reverse.mpr pairs
  have each' : ∀ part ∈ own.parts.reverse, part.1 < part.2 := fun part there => (each part (List.mem_reverse.mp there)).2
  have member (number : Nat) : own.has number = own.parts.reverse.any fun (start, stop) => start ≤ number && number < stop := by
    rw [List.any_reverse]; rfl
  unfold AckFrame.of at is
  cases parts : own.parts.reverse with
  | nil => rw [parts] at is; cases is
  | cons part rest =>
    obtain ⟨start, stop⟩ := part
    rw [parts] at is member backwards each'
    cases is
    have some' : start < stop := each' (start, stop) (List.mem_cons_self ..)
    have first : stop - 1 - (stop - 1 - start) = start := by omega
    have behind := behind_gaps start (rest.map fun (start, stop) => (start, stop - 1))
      (fun part there => by
        obtain ⟨own, inside, rfl⟩ := List.mem_map.mp there
        have := each' own (List.mem_cons_of_mem _ inside)
        show own.1 ≤ own.2 - 1
        omega)
      (fun part there => by
        obtain ⟨own, inside, rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? there)
        have := (List.pairwise_cons.mp backwards).1 own inside
        have := each' own (List.mem_cons_of_mem _ inside)
        show own.2 - 1 + 2 ≤ start
        simp only at *
        omega)
      (by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.pairwise_cons.mp backwards).2
        intro a b ha hb less
        have := each' b (List.mem_cons_of_mem _ hb)
        show b.2 - 1 + 2 ≤ a.1
        omega)
    refine ⟨(start, stop - 1) :: rest.map fun (start, stop) => (start, stop - 1), ?_, fun number => ?_⟩
    · simp only [AckFrame.ranges?, VarInt.of, first, behind, Option.map_some]
      rw [ite_eq_left (by omega)]
    · rw [member, AckFrame.has, List.any_cons, List.any_cons, List.any_map]
      have same (start stop : Nat) (less : start < stop) : (decide (start ≤ number) && decide (number ≤ stop - 1)) = (decide (start ≤ number) && decide (number < stop)) := by
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      show ((decide (start ≤ number) && decide (number ≤ stop - 1)) || _) = ((decide (start ≤ number) && decide (number < stop)) || _)
      rw [same start stop some']
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨part, there, holds⟩
        exact ⟨part, there, by rw [← same part.1 part.2 (each' part (List.mem_cons_of_mem _ there))]; exact holds⟩
      · rintro ⟨part, there, holds⟩
        exact ⟨part, there, by show (decide (part.1 ≤ number) && decide (number ≤ part.2 - 1)) = true; rw [same part.1 part.2 (each' part (List.mem_cons_of_mem _ there))]; exact holds⟩

/-- A number with at least `more` bytes more than it has now, as far as 8 bytes are enough for that, and how many are still missing. -/
def wider (own : VarInt) (more : Nat) : VarInt × Nat :=
  let bytes := if more = 0 then own.bytes else ([2, 4].find? (own.bytes + more ≤ ·)).getD 8
  ({ own with bytes }, more - (bytes - own.bytes))

/-- The same frame in at least so many bytes more, as far as its four numbers can have them: "Values do not need to be encoded on the minimum number of bytes necessary, with the sole exception of the Frame Type field; see Section 12.4" (RFC 9000, 16). With all of them in 8 bytes it has 33. -/
def AckFrame.widen (own : AckFrame) (more : Nat) : AckFrame :=
  let (ack_delay, more) := wider own.ack_delay more
  let (first_ack_range, more) := wider own.first_ack_range more
  let (largest_acknowledged, more) := wider own.largest_acknowledged more
  let (ack_range_count, _) := wider own.ack_range_count more
  { own with ack_delay, first_ack_range, largest_acknowledged, ack_range_count }

/-- spec 069 FR9: a frame that was made longer acknowledges the same packets after the same time. -/
theorem ranges_widen (own : AckFrame) (more : Nat) : (own.widen more).ranges? = own.ranges? ∧ (own.widen more).ack_delay.value = own.ack_delay.value ∧ (own.widen more).counts = own.counts :=
  ⟨rfl, rfl, rfl⟩

/-! ## What came -/

/-- What an endpoint chooses about its acknowledgments. -/
structure AckChoices where
  /-- How many packets that have to be acknowledged wait at most: "A receiver SHOULD send an ACK frame after receiving at least two ack-eliciting packets" (RFC 9000, 13.2.2). -/
  every : Nat := 2
  /-- How many ranges are remembered and sent: "A receiver limits the number of ACK Ranges (Section 19.3.1) it remembers and sends in ACK frames, both to limit the size of ACK frames and to avoid resource exhaustion" (RFC 9000, 13.2.3), and "Receivers MAY also limit ACK frame size further
  to preserve space for other frames or to limit the capacity that acknowledgments consume" (RFC 9000, 13.2.3). -/
  mostRanges : Nat := 32
  /-- How late a timer may go off, in microseconds, for which an acknowledgment goes out that much earlier than we have promised: "This value SHOULD include the receiver's expected delays in alarms firing" (RFC 9000, 18.2), which is `max_ack_delay`. -/
  alarms : Nat := 1000
deriving DecidableEq, Repr

/-- The packets that came in one space. -/
structure Arrived where
  /-- All numbers that came, where those below the first gaps count as there: "The data required for detecting duplicates can be limited by maintaining a minimum packet number below which all packets are immediately dropped" (RFC 9000, 12.3). "A receiver MUST retain an ACK Range unless it can
  ensure that it will not subsequently accept packets with numbers in that range. Maintaining a minimum packet number that increases as ranges are discarded is one way to achieve this with minimal state" (RFC 9000, 13.2.3). -/
  seen : Ranges := {}
  /-- Those that still have to stand in an ACK frame. -/
  pending : Ranges := {}
  /-- The largest number, and when its packet came. "Receivers can discard all ACK Ranges, but they MUST retain the largest packet number that has been successfully processed, as that is used to recover packet numbers from subsequent packets; see Section 17.1" (RFC 9000, 13.2.3), and when it came. -/
  largest : Option (Nat × Nat) := none
  /-- The largest one that had to be acknowledged. -/
  largestEliciting : Option Nat := none
  /-- "ECN counts are only incremented when QUIC packets from the received IP packet are processed. As such, packets detected as duplicates are not processed and do not increase ECN counts" (see RFC 9000, 13.4.1). -/
  counts : EcnCount := {}
  /-- How many packets wait that have to be acknowledged, and when the ACK frame has to be out at the latest. -/
  waiting : Nat := 0
  deadline : Option Nat := none
deriving Repr

namespace Arrived

/-- Whether a number came already, or may have: "A receiver MUST discard a newly unprotected packet unless it is certain that it has not processed another packet with the same packet number from the same packet number space" (RFC 9000, 12.3). -/
def isDuplicate (own : Arrived) (number : Nat) : Bool :=
  own.seen.has number

/-- A packet came at `now` and was processed: "A packet MUST NOT be acknowledged until packet protection has been successfully removed and all frames contained in the packet have been processed. For STREAM frames, this means the data has been enqueued in preparation to be received by the
application protocol, but it does not require that data be delivered and consumed" (RFC 9000, 13.1). `delay` is how long an acknowledgment may wait, which is 0 in the first two spaces: "An endpoint MUST acknowledge all ack-eliciting Initial and Handshake packets immediately and all
ack-eliciting 0-RTT and 1-RTT packets within its advertised max_ack_delay, with the following exception" (RFC 9000, 13.2.1).

It waits for nothing when something looks lost: "In order to assist loss detection at the sender, an endpoint SHOULD generate and send an ACK frame without delay when it receives an ack-eliciting packet either:" (RFC 9000, 13.2.1)

* "* when the received packet has a packet number less than another ack-eliciting packet that has been received, or" (RFC 9000, 13.2.1)
* "* when the packet has a packet number larger than the highest-numbered ack-eliciting packet that has been received and there are missing packets between that packet and this packet" (RFC 9000, 13.2.1),

and "Similarly, packets marked with the ECN Congestion Experienced (CE) codepoint in the IP header SHOULD be acknowledged immediately, to reduce the peer's response time to congestion events" (RFC 9000, 13.2.1).

A packet that doesn't have to be acknowledged changes no time: "An endpoint MUST NOT send a non-ack-eliciting packet in response to a non-ack-eliciting packet, even if there are packet gaps that precede the received packet" (RFC 9000, 13.2.1). "Packets that are not ack-eliciting are only
acknowledged when an ACK frame is sent for other reasons" (RFC 9000, 13.2).

`cameAt` is when its datagram came, which is before `now` for a packet that has waited for its keys. The delay that the peer hears counts from then: "However, endpoints SHOULD include buffering delays caused by unavailability of decryption keys, since these delays can be large and are likely to be non-repeating" (RFC 9000, 13.2.5).
[RFC 9000: 1.2/12; 9.4/8; 13.2/1, 2; 13.2.1/1; 13.2.3/10; RFC 9221: 5.2/2] -/
def take (own : Arrived) (choices : AckChoices) (number : Nat) (isEliciting : Bool) (codepoint : Codepoint) (delay now : Nat) (cameAt : Nat := now) : Arrived :=
  let isLate := own.largestEliciting.any (number < ·)
  let isBehindGap := own.largestEliciting.any fun largest => largest + 1 < number && own.seen.reach (largest + 1) < number
  let waiting := own.waiting + 1
  let isNow := isLate || isBehindGap || codepoint == .ce || choices.every ≤ waiting
  let own := { own with
    seen := (own.seen.add number (number + 1)).fill (8 * choices.mostRanges), pending := (own.pending.add number (number + 1)).latest choices.mostRanges
    largest := if own.largest.any (number < ·.1) then own.largest else some (number, cameAt), counts := own.counts.add codepoint }
  if !isEliciting then own
  else { own with
    largestEliciting := some (max number (own.largestEliciting.getD 0)), waiting
    deadline := some (if isNow then now else min (now + delay) (own.deadline.getD (now + delay))) }

/-- The ACK frame for now, when there is something to acknowledge: "Once the packet has been fully processed, a receiver acknowledges receipt by sending one or more ACK frames containing the packet number of the received packet" (RFC 9000, 13.1). `exponent` is our `ack_delay_exponent`, and
`hasCounts` says that we can see the marks: "Even if an endpoint does not set an ECT field in packets it sends, the endpoint MUST provide feedback about ECN markings it receives, if these are accessible" (RFC 9000, 13.4.1).

* "An endpoint measures the delays intentionally introduced between the time the packet with the largest packet number is received and the time an acknowledgment is sent. The endpoint encodes this acknowledgment delay in the ACK Delay field of an ACK frame; see Section 19.3" (RFC 9000, 13.2.5),
  and "When the measured acknowledgment delay is larger than its max_ack_delay, an endpoint SHOULD report the measured delay" (RFC 9000, 13.2.5). In the first spaces nothing waits, and "An endpoint MUST NOT include delays that it does not control when populating the ACK Delay field in an
  ACK frame" (RFC 9000, 13.2.5).
* "A receiver SHOULD include an ACK Range containing the largest received packet number in every ACK frame. The Largest Acknowledged field is used in ECN validation at a sender, and including a lower value than what was included in a previous ACK frame could cause ECN to be unnecessarily
  disabled; see Section 13.4.2" (RFC 9000, 13.2.3). "ACK frames SHOULD always acknowledge the most recently received packets, and the more out of order the packets are, the more important it is to send an updated ACK frame quickly, to prevent the peer from declaring a packet as lost and
  spuriously retransmitting the frames it contains" (RFC 9000, 13.2.3).
* A frame has as much room as it may have: "An ACK frame is expected to fit within a single QUIC packet. If it does not, then older ranges (those with the smallest packet numbers) are omitted" (RFC 9000, 13.2.3). `ranges` says how many go into it.

[RFC 9000: 13.3/10; 13.4.1/6; 19.3/1] -/
def frame? (own : Arrived) (exponent : Nat) (hasCounts : Bool) (ranges now : Nat) : Option AckFrame := do
  let (largest, at') ← own.largest
  AckFrame.of ((own.pending.add largest (largest + 1)).latest (max ranges 1)) ((now - at') / 2 ^ exponent) (if hasCounts && own.counts ≠ {} then some own.counts else none)

/-- An ACK frame went out, and nothing waits any more: "Since packets containing only ACK frames are not congestion controlled, an endpoint MUST NOT send more than one such packet in response to receiving an ack-eliciting packet" (RFC 9000, 13.2.1). -/
def sent (own : Arrived) : Arrived :=
  { own with waiting := 0, deadline := none }

/-- Our ACK frame with this largest number came: "When a packet containing an ACK frame is sent, the Largest Acknowledged field in that frame can be saved. When a packet containing an ACK frame is acknowledged, the receiver can stop acknowledging packets less than or equal to the Largest
Acknowledged field in the sent ACK frame" (RFC 9000, 13.2.4), and "After receiving acknowledgments for an ACK frame, the receiver SHOULD stop tracking those acknowledged ACK Ranges" (RFC 9000, 13.2.3). -/
def forget (own : Arrived) (largest : Nat) : Arrived :=
  { own with pending := own.pending.without 0 (largest + 1) }

/-- Whether an ACK frame goes with other frames that go out now: "An endpoint SHOULD send an ACK frame with other frames when there are new ack-eliciting packets to acknowledge. When only non-ack-eliciting packets need to be acknowledged, an endpoint MAY choose not to send an ACK frame
with outgoing frames until an ack-eliciting packet has been received" (RFC 9000, 13.2.1). -/
def isOwed (own : Arrived) : Bool :=
  own.waiting ≠ 0

/-- spec 069 FR9: no number is taken twice: once a packet was taken, its number is a duplicate. -/
theorem taken_is_duplicate (own : Arrived) (choices : AckChoices) (number : Nat) (isEliciting : Bool) (codepoint : Codepoint) (delay now : Nat) :
    (own.take choices number isEliciting codepoint delay now).isDuplicate number = true := by
  have kept : ((own.seen.add number (number + 1)).fill (8 * choices.mostRanges)).has number = true := Ranges.has_fill _ _ _ (by rw [Ranges.has_add]; simp)
  unfold take isDuplicate
  simp only
  split <;> exact kept

end Arrived

end Net.Quic
