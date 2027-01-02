/-!
# The four types of streams

The ID of a stream says who opened it and in which directions it carries data (RFC 9000, 2.1).
-/

namespace Net.Quic

/-- "Streams can be unidirectional or bidirectional" (RFC 9000, 2.1): who opened one, and which of the two it is. [RFC 9000: 1.2/20] -/
structure StreamKind where
  /-- The server has opened it. -/
  isServers : Bool := false
  /-- "Unidirectional streams carry data in one direction: from the initiator of the stream to its peer. Bidirectional streams allow for
  data to be sent in both directions" (RFC 9000, 2.1). -/
  isOneWay : Bool := false
deriving DecidableEq, Repr

/-- The largest number that QUIC can write: "A stream ID is a 62-bit integer (0 to 2^62-1) that is unique for all streams on a connection"
(RFC 9000, 2.1), and so is the offset of a byte in a stream. -/
def mostNumber : Nat := 2 ^ 62 - 1

/-- The type of a stream: "The least significant bit (0x01) of the stream ID identifies the initiator of the stream. Client-initiated
streams have even-numbered stream IDs (with the bit set to 0), and server-initiated streams have odd-numbered stream IDs (with the bit set
to 1). The second least significant bit (0x02) of the stream ID distinguishes between bidirectional streams (with the bit set to 0) and
unidirectional streams (with the bit set to 1). The two least significant bits from a stream ID therefore identify a stream as one of four
types, as summarized in Table 1" (RFC 9000, 2.1), which is `streamTypes`. -/
def StreamKind.of (id : Nat) : StreamKind :=
  { isServers := id % 2 == 1, isOneWay := id / 2 % 2 == 1 }

/-- The ID of the first stream of a type: "The stream space for each type begins at the minimum value (0x00 through 0x03, respectively);
successive streams of each type are created with numerically increasing stream IDs" (RFC 9000, 2.1). -/
def StreamKind.first (own : StreamKind) : Nat :=
  own.isServers.toNat + 2 * own.isOneWay.toNat

/-- The ID of a stream by how many of its type were there before it: "Streams are identified within a connection by a numeric value, referred
to as the stream ID" (RFC 9000, 2.1). -/
def StreamKind.nth (own : StreamKind) (before : Nat) : Nat :=
  before * 4 + own.first

/-- spec 069 FR9: every stream of a type has an ID of that type. -/
theorem StreamKind.of_nth (own : StreamKind) (before : Nat) : of (own.nth before) = own := by
  obtain ⟨isServers, isOneWay⟩ := own
  have one (first : Nat) : (before * 4 + first) % 2 = first % 2 := by omega
  have two (first : Nat) (h : first < 4) : (before * 4 + first) / 2 % 2 = first / 2 := by omega
  have all (first : Nat) (h : first < 4) : of (before * 4 + first) = { isServers := first % 2 == 1, isOneWay := first / 2 == 1 } := by
    rw [of, one, two first h]
  cases isServers <;> cases isOneWay <;> exact all _ (by decide)

/-- spec 069 FR9: every number is the ID of one stream, whose place among its type is a quarter of it. -/
theorem StreamKind.nth_of (id : Nat) : (of id).nth (id / 4) = id := by
  have bit (number : Nat) : (number % 2 == 1).toNat = number % 2 := by
    rcases Nat.mod_two_eq_zero_or_one number with h | h <;> simp [h]
  simp only [of, nth, first, bit]
  omega

/-- The largest count of streams that a limit can have: a value "greater than 2^60" "would allow a maximum stream ID that cannot be expressed
as a variable-length integer" (RFC 9000, 4.6). -/
def mostStreams : Nat := 2 ^ 60

/-- spec 069 FR9: under such a limit every stream has an ID that can be written. -/
theorem StreamKind.nth_le (own : StreamKind) {before : Nat} (h : before < mostStreams) : own.nth before ≤ mostNumber := by
  obtain ⟨isServers, isOneWay⟩ := own
  cases isServers <;> cases isOneWay <;> simp [nth, first, mostNumber, mostStreams] at h ⊢ <;> omega

end Net.Quic
