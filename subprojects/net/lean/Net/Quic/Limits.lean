/-!
# Limits

A receiver says how much its peer may send on one stream and on all of them, and how many streams it may open. All of these are counts from the
beginning of the connection on, and only grow. "To enable a receiver to limit memory commitments for a connection, streams are flow controlled both
individually and across a connection as a whole. A QUIC receiver controls the maximum amount of data the sender can send on a stream as well as across all
streams at any time, as described in Sections 4.1 and 4.2. Similarly, to limit concurrency within a connection, a QUIC endpoint controls the maximum
cumulative number of streams that its peer can initiate, as described in Section 4.6" (RFC 9000, 4). "QUIC employs a limit-based flow control scheme where a receiver advertises the
limit of total bytes it is prepared to receive on a given stream or for the entire connection" (RFC 9000, 4.1). `Credit` is such a limit for who
gives it, and `Allowance` for who has to keep to it.
-/

namespace Net.Quic

/-- A limit that we give. -/
structure Credit where
  /-- What the peer knows or gets to know. -/
  limit : Nat := 0
  /-- How much more than was used up it may send: of bytes those that the application has read are, and of streams those that are closed. -/
  window : Nat := limit
  /-- How large the window may get. -/
  mostWindow : Nat := window
  /-- When the limit was raised last, in microseconds. -/
  raisedAt : Option Nat := none
  /-- Whether the limit has to go out, for the first time or again. -/
  isOwed : Bool := false
deriving DecidableEq, Repr

namespace Credit

/-- Whether the peer should get a larger limit: once it has used half of what it may still send. It gets that before it is blocked: "To avoid
blocking a sender, a receiver MAY send a MAX_STREAM_DATA or MAX_DATA frame multiple times within a round trip or send it early enough to allow
time for loss of the frame and subsequent recovery", and nobody waits for it to ask: "a receiver MUST NOT wait for a STREAM_DATA_BLOCKED or
DATA_BLOCKED frame before sending a MAX_STREAM_DATA or MAX_DATA frame" (RFC 9000, 4.2). -/
def isLow (own : Credit) (used : Nat) : Bool :=
  own.limit - used ≤ own.window / 2

/-- With a larger limit when it is low: "Implementations decide when and how much credit to advertise in MAX_STREAM_DATA and MAX_DATA frames, but this
section offers a few considerations" (RFC 9000, 4.2). A window that is used up within two round trips gets twice as large, up to `mostWindow`: "A receiver can use an autotuning mechanism to tune the
frequency and amount of advertised additional credit based on a round-trip time estimate and the rate at which the receiving application consumes
data, similar to common TCP implementations" (RFC 9000, 4.2).

It never gets smaller: "Once a receiver advertises a limit for the connection or a stream, it is not an error to advertise a smaller limit, but
the smaller limit has no effect" (RFC 9000, 4.1), and "Once a receiver advertises a stream limit using the MAX_STREAMS frame, advertising a smaller limit
has no effect" (RFC 9000, 4.6). -/
def raise (own : Credit) (used now rtt : Nat) : Credit :=
  let isFast := own.raisedAt.any fun last => now - last < 2 * rtt
  let window := if isFast then max own.window (min (2 * own.window) own.mostWindow) else own.window
  if own.isLow used && own.limit < used + window then { own with window, limit := used + window, raisedAt := some now, isOwed := true }
  else own

/-- A frame with this limit was lost: "An updated value is sent in a MAX_DATA frame if the packet containing the most recently sent MAX_DATA frame is
declared lost or when the endpoint decides to update the limit" (RFC 9000, 13.3), and for the counts of streams, "Like MAX_DATA, an updated value is sent when
a packet containing the most recent MAX_STREAMS for a stream type frame is declared lost or when the limit is updated, with care taken to prevent the frame
from being sent too often" (RFC 9000, 13.3). An older one says nothing that counts. -/
def lost (own : Credit) (limit : Nat) : Credit :=
  if own.limit = limit then { own with isOwed := true } else own

/-- spec 069 FR9: a limit that we gave never gets smaller. -/
theorem le_raise (own : Credit) (used now rtt : Nat) : own.limit ≤ (own.raise used now rtt).limit := by
  have all (window : Nat) : own.limit ≤ (if own.isLow used && own.limit < used + window then
      { own with window, limit := used + window, raisedAt := some now, isOwed := true } else own).limit := by
    split
    · rename_i h; exact Nat.le_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
    · exact Nat.le_refl _
  exact all _

end Credit

/-- A limit that the peer gives us. -/
structure Allowance where
  limit : Nat := 0
  /-- How much of it is used: of bytes those that were sent, and of streams those that were opened. "Note that these frames (and the corresponding
  transport parameters) do not describe the number of streams that can be opened concurrently. The limit includes streams that have been closed as well as
  those that are open" (RFC 9000, 19.11). -/
  used : Nat := 0
  /-- The limit for which a frame has gone out that says that it keeps us back. -/
  blockedAt : Option Nat := none
deriving DecidableEq, Repr

namespace Allowance

/-- How much is left. -/
def room (own : Allowance) : Nat :=
  own.limit - own.used

/-- The peer gives more: "A sender MUST ignore any MAX_STREAM_DATA or MAX_DATA frames that do not increase flow control limits" (RFC 9000, 4.1), and
"MAX_STREAMS frames that do not increase the stream limit MUST be ignored" (RFC 9000, 4.6). [RFC 9000: 13.3/43] -/
def grow (own : Allowance) (limit : Nat) : Allowance :=
  { own with limit := max own.limit limit }

/-- Use some of it: "Endpoints MUST NOT exceed the limit set by their peer" (RFC 9000, 4.6). -/
def use (own : Allowance) (count : Nat) : Allowance :=
  { own with used := own.used + count }

/-- Whether a frame has to say that the limit keeps us back, one for each limit: "A sender SHOULD send a STREAM_DATA_BLOCKED or DATA_BLOCKED frame to indicate
to the receiver that it has data to write but is blocked by flow control limits" (RFC 9000, 4.1). "These frames always include the limit that is causing blocking at
the time that they are transmitted" (RFC 9000, 13.3). `wants` says that there is something which the limit keeps back. -/
def owesBlocked (own : Allowance) (wants : Bool) : Bool :=
  wants && own.room = 0 && own.blockedAt != some own.limit

/-- That frame has gone out. -/
def told (own : Allowance) : Allowance :=
  { own with blockedAt := some own.limit }

/-- And was lost: "A new frame is sent if a packet containing the most recent frame for a scope is lost, but only while the endpoint is blocked on the
corresponding limit" (RFC 9000, 13.3), which `owesBlocked` looks at. -/
def blockedLost (own : Allowance) (limit : Nat) : Allowance :=
  if own.blockedAt = some limit then { own with blockedAt := none } else own

/-- spec 069 FR9: no more is used than the limit says, when it was so before and no more is taken than is left. -/
theorem use_le {own : Allowance} (h : own.used ≤ own.limit) {count : Nat} (fits : count ≤ own.room) : (own.use count).used ≤ (own.use count).limit := by
  simp only [use, room] at *; omega

end Allowance

end Net.Quic
