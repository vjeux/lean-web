

/-!
# Numbers of packets

Each packet has a number, and only its last bytes go over the network (RFC 9000, 17.1, A.2 and A.3).
-/

namespace Net.Quic

/-- The largest number of a packet: "Packet numbers are integers in the range 0 to 2^62-1 (Section 12.3)" (RFC 9000, 17.1). [RFC 9000: 12.3/1] -/
def mostPacketNumber : Nat := 2 ^ 62 - 1

/-- How many bytes of a number go out, 1 to 4, `EncodePacketNumber` (RFC 9000, A.2): "When present in long or short packet headers, they are encoded in 1 to 4 bytes. The number of bits
required to represent the packet number is reduced by including only the least significant bits of the packet number" (RFC 9000, 17.1).

* "After an acknowledgment is received for a packet number space, the sender MUST use a packet number size able to represent more than twice as large a range as the difference between the largest
  acknowledged packet number and the packet number being sent" (RFC 9000, 17.1): "As a result, the size of the packet number encoding is at least one bit more than the base-2 logarithm of the
  number of contiguous unacknowledged packet numbers, including the new packet" (RFC 9000, 17.1). The pseudocode takes one byte for 128 numbers, which is twice as large a range and not more;
  here it takes two.
* "Prior to receiving an acknowledgment for a packet number space, the full packet number MUST be included; it is not to be truncated, as described below" (RFC 9000, 17.1).

`none` when 4 bytes are too few, or when there is no number left: "If the packet number for sending reaches 2^62-1, the sender MUST close the connection without sending a CONNECTION_CLOSE frame or any further packets" (see RFC 9000, 12.3). Nothing can go out then.
[RFC 9000: 12.3/5; A.2/3 to 7, 11, 12] -/
def packetNumberSize (number : Nat) (largestAcked : Option Nat) : Option Nat :=
  if mostPacketNumber ≤ number then none else
  let unacked := match largestAcked with
    | none => number + 1
    | some acked => number - acked
  [1, 2, 3, 4].find? fun bytes => 2 * unacked < 2 ^ (8 * bytes)

/-- The whole number from so many last bytes of it, `DecodePacketNumber` (RFC 9000, A.3): "The full packet number is then reconstructed based on the number of significant bits present, the value of those
bits, and the largest packet number received in a successfully authenticated packet. Recovering the full packet number is necessary to successfully complete the removal of packet protection" (RFC 9000,
17.1). "Once header protection is removed, the packet number is decoded by finding the packet number value that is closest to the next expected packet. The next expected packet is the highest received packet
number plus one" (RFC 9000, 17.1); before any packet it is 0. [RFC 9000: A.3/3 to 5] -/
def decodePacketNumber (largest : Option Nat) (truncated bytes : Nat) : Nat :=
  let expected := (largest.map (· + 1)).getD 0
  let window := 2 ^ (8 * bytes)
  let half := window / 2
  let candidate := expected / window * window + truncated
  if candidate + half ≤ expected && candidate < 2 ^ 62 - window then candidate + window
  else if expected + half < candidate && window ≤ candidate then candidate - window
  else candidate

/-- spec 069 FR9: a number is found again from its last bytes when the receiver expects one that is less than half a window away: "The incoming packet number should be greater than // expected_pn - pn_hwin and less than or equal to //
expected_pn + pn_hwin" (see RFC 9000, A.3). -/
theorem decode_truncated (number bytes : Nat) (largest : Option Nat) (size : bytes ∈ [1, 2, 3, 4]) (most : number < 2 ^ 62)
    (low : (largest.map (· + 1)).getD 0 < number + 2 ^ (8 * bytes) / 2) (high : number ≤ (largest.map (· + 1)).getD 0 + 2 ^ (8 * bytes) / 2) :
    decodePacketNumber largest (number % 2 ^ (8 * bytes)) bytes = number := by
  unfold decodePacketNumber
  generalize (largest.map (· + 1)).getD 0 = expected at low high ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq] at size ⊢
  rcases size with rfl | rfl | rfl | rfl <;> split <;> (try split) <;> omega

/-- spec 069 FR9: what goes out is found again by whoever has every packet that it has acknowledged: "A peer receiving the packet will then correctly decode the packet number, unless the packet is delayed in transit such that it arrives after many
higher-numbered packets have been received. An endpoint SHOULD use a large enough packet number encoding to allow the packet number to be recovered even if the packet arrives after packets that are sent afterwards" (RFC 9000, 17.1). `late` says that
fewer than half a window of them came first. -/
theorem decode_sent {number bytes : Nat} {acked largest : Option Nat} (is : packetNumberSize number acked = some bytes)
    (seen : ∀ one, acked = some one → ∃ own, largest = some own ∧ one ≤ own) (late : ∀ own, largest = some own → own + 1 < number + 2 ^ (8 * bytes) / 2) :
    decodePacketNumber largest (number % 2 ^ (8 * bytes)) bytes = number := by
  have most : number < 2 ^ 62 := by
    unfold packetNumberSize mostPacketNumber at is
    split at is
    · simp at is
    · omega
  simp only [packetNumberSize, show ¬mostPacketNumber ≤ number from fun le => by simp [packetNumberSize, le] at is, ite_false] at is
  have size := List.mem_of_find?_eq_some is
  have room := List.find?_some is
  simp only [decide_eq_true_eq] at room
  refine decode_truncated number bytes largest size most ?_ ?_
  · cases largest with
    | none => simp only [List.mem_cons, List.not_mem_nil, or_false] at size; rcases size with rfl | rfl | rfl | rfl <;> simp <;> omega
    | some own => exact late own rfl
  · cases acked with
    | none =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at size
      rcases size with rfl | rfl | rfl | rfl <;> simp only at room ⊢ <;> omega
    | some one =>
      obtain ⟨own, rfl, le⟩ := seen one rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at size
      rcases size with rfl | rfl | rfl | rfl <;> simp only [Option.map_some, Option.getD_some] at room ⊢ <;> omega

end Net.Quic
