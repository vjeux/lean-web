/-!
# How much may be on its way

The congestion controller of RFC 9002, 7, which is like NewReno: slow start, recovery, congestion avoidance. "The congestion controller is per path, so packets sent on
other paths do not alter the current path's congestion controller, as described in Section 9.4 of [QUIC-TRANSPORT]. The algorithm in this document specifies and uses the
controller's congestion window in bytes" (RFC 9002, 7). Times are microseconds.

"A sender can unilaterally choose a different algorithm to use, such as CUBIC [RFC8312]" (RFC 9002, 7). Then this is the place to put it, for nothing else looks inside.
-/

namespace Net.Quic

/-- What a sender chooses about congestion. -/
structure CongestionChoices where
  /-- The initial window in datagrams, and how many bytes it has at most when a datagram isn't larger: "Endpoints SHOULD use an initial congestion window of ten times the
  maximum datagram size (max_datagram_size), while limiting the window to the larger of 14,720 bytes or twice the maximum datagram size" (RFC 9002, 7.2). -/
  initialDatagrams : Nat := 10
  initialBytes : Nat := 14720
  /-- The smallest window in datagrams: "The RECOMMENDED value is 2 * max_datagram_size" (RFC 9002, 7.2). -/
  leastDatagrams : Nat := 2
  /-- "kLossReductionFactor: Scaling factor applied to reduce the congestion window when a new loss event is detected. Section 7 recommends a value of 0.5" (RFC 9002,
  B.1): a fraction. -/
  reduction : Nat × Nat := (1, 2)
  /-- "Using a value for "N" that is small, but at least 1 (for example, 1.25) ensures that variations in RTT do not result in underutilization of the congestion window"
  (RFC 9002, 7.7): a fraction too, or `none` for who doesn't pace and limits bursts only. -/
  pace : Option (Nat × Nat) := some (5, 4)
  /-- How many bytes go out at once at most, if that isn't the initial window: "A sender with knowledge that the network path to the receiver can absorb larger bursts MAY use a higher limit" (RFC 9002,
  7.7). -/
  mostBurst : Option Nat := none
deriving DecidableEq, Repr

/-- The states of the first figure of RFC 9002, 7.3. -/
inductive CongestionState where
  /-- "A NewReno sender is in slow start any time the congestion window is below the slow start threshold" (RFC 9002, 7.3.1). -/
  | slowStart
  /-- "A NewReno sender enters a recovery period when it detects the loss of a packet or when the ECN-CE count reported by its peer increases" (RFC 9002, 7.3.2). -/
  | recovery
  /-- "A NewReno sender is in congestion avoidance any time the congestion window is at or above the slow start threshold and not in a recovery period" (RFC 9002,
  7.3.3). -/
  | avoidance
deriving DecidableEq, Repr

/-- The controller of one path (RFC 9002, B.2). -/
structure Congestion where
  choices : CongestionChoices := {}
  /-- "max_datagram_size: The sender's current maximum payload size. This does not include UDP or IP overhead. The max datagram size is used for congestion window
  computations. An endpoint sets the value of this variable based on its Path Maximum Transmission Unit (PMTU; see Section 14.2 of [QUIC-TRANSPORT]), with a minimum value of
  1200 bytes" (RFC 9002, B.2). -/
  max_datagram_size : Nat := 1200
  /-- "congestion_window: Maximum number of bytes allowed to be in flight" (RFC 9002, B.2). -/
  congestion_window : Nat := 12000
  /-- "bytes_in_flight: The sum of the size in bytes of all sent packets that contain at least one ack-eliciting or PADDING frame and have not been acknowledged or declared
  lost. The size does not include IP or UDP overhead, but does include the QUIC header and Authenticated Encryption with Associated Data (AEAD) overhead. Packets only containing
  ACK frames do not count toward bytes_in_flight to ensure congestion control does not impede congestion feedback" (RFC 9002, B.2). -/
  bytes_in_flight : Nat := 0
  /-- "congestion_recovery_start_time: The time the current recovery period started due to the detection of loss or ECN. When a packet sent after this time is acknowledged, QUIC
  exits congestion recovery" (RFC 9002, B.2). -/
  congestion_recovery_start_time : Option Nat := none
  /-- "ssthresh: Slow start threshold in bytes. When the congestion window is below ssthresh, the mode is slow start and the window grows by the number of bytes acknowledged"
  (RFC 9002, B.2), and `none` is infinite: "A sender begins in slow start because the slow start threshold is initialized to an infinite value" (RFC 9002, 7.3.1). -/
  ssthresh : Option Nat := none
  /-- Whether one packet may go out beyond the window: "If the congestion window is reduced immediately, a single packet can be sent prior to reduction" (RFC 9002,
  7.3.2). -/
  hasExtra : Bool := false
  /-- How many bytes may go out at once, and when that was computed: "One possible implementation strategy for pacing uses a leaky bucket algorithm, where the capacity of the
  "bucket" is limited to the maximum burst size and the rate the "bucket" fills is determined by the above function" (RFC 9002, 7.7). -/
  bucket : Nat := 12000
  filledAt : Nat := 0
deriving DecidableEq, Repr

namespace Congestion

/-- "kInitialWindow: Default limit on the initial bytes in flight as described in Section 7.2" (RFC 9002, B.1). -/
def initialWindow (choices : CongestionChoices) (size : Nat) : Nat :=
  min (choices.initialDatagrams * size) (max choices.initialBytes (2 * size))

/-- "kMinimumWindow: Minimum congestion window in bytes as described in Section 7.2" (RFC 9002, B.1): "The minimum congestion window is the smallest value the congestion window can
attain in response to loss, an increase in the peer-reported ECN-CE count, or persistent congestion" (RFC 9002, 7.2). -/
def leastWindow (own : Congestion) : Nat :=
  own.choices.leastDatagrams * own.max_datagram_size

/-- The controller of a new path: "QUIC begins every connection in slow start with the congestion window set to an initial value" (RFC 9002, 7.2). [RFC 9002: B.3/2] -/
def start (choices : CongestionChoices := {}) (size : Nat := 1200) (now : Nat := 0) : Congestion :=
  let window := initialWindow choices size
  { choices, max_datagram_size := size, congestion_window := window, bucket := window, filledAt := now }

/-- With another size of datagrams: "If the maximum datagram size changes during the connection, the initial congestion window SHOULD be recalculated with the new size. If the maximum
datagram size is decreased in order to complete the handshake, the congestion window SHOULD be set to the new initial congestion window" (RFC 9002, 7.2). `isBegun` says that the
handshake is complete, and then a window that has changed since stays. -/
def resize (own : Congestion) (size : Nat) (isBegun : Bool) : Congestion :=
  let (before, after) := (initialWindow own.choices own.max_datagram_size, initialWindow own.choices size)
  let isInitial := own.congestion_window = before || !isBegun && size < own.max_datagram_size
  let own := { own with max_datagram_size := size }
  { own with congestion_window := if isInitial then after else max own.congestion_window own.leastWindow }

/-- "InCongestionRecovery(sent_time): return sent_time <= congestion_recovery_start_time" (RFC 9002, B.5). -/
def isRecovering (own : Congestion) (sentAt : Nat) : Bool :=
  own.congestion_recovery_start_time.any (sentAt ≤ ·)

/-- The state for a packet that was sent at this time. -/
def state (own : Congestion) (sentAt : Nat) : CongestionState :=
  if own.isRecovering sentAt then .recovery
  else if own.ssthresh.all (own.congestion_window < ·) then .slowStart else .avoidance

/-! ## What happens -/

/-- A packet goes out: "Whenever a packet is sent and it contains non-ACK frames, the packet increases bytes_in_flight" (RFC 9002, B.4). "Similar to TCP, packets containing only ACK
frames do not count toward bytes in flight and are not congestion controlled" (RFC 9002, 7). A probe counts too: "A sender MUST however count these packets as being additionally in
flight, since these packets add network load without establishing packet loss" (RFC 9002, 7.5). -/
def sent (own : Congestion) (bytes : Nat) : Congestion :=
  { own with bytes_in_flight := own.bytes_in_flight + bytes, hasExtra := false, bucket := own.bucket - bytes }

/-- A packet that was in flight is acknowledged (RFC 9002, B.5), sent at `sentAt`. `isLimited` says that the window was not used up: "When bytes in flight is smaller than the congestion
window and sending is not pacing limited, the congestion window is underutilized. […] When this occurs, the congestion window SHOULD NOT be increased in either slow start or congestion
avoidance" (RFC 9002, 7.8).

* In a recovery period the window stays: "Therefore, during a recovery period, the congestion window does not change in response to new losses or increases in the ECN-CE count" (RFC 9002,
  7.3.2), and "A recovery period ends and the sender enters congestion avoidance when a packet sent during the recovery period is acknowledged" (RFC 9002, 7.3.2).
* "While a sender is in slow start, the congestion window increases by the number of bytes acknowledged when each acknowledgment is processed" (RFC 9002, 7.3.1).
* "A sender in congestion avoidance uses an Additive Increase Multiplicative Decrease (AIMD) approach that MUST limit the increase to the congestion window to at most one maximum datagram
  size for each congestion window that is acknowledged" (RFC 9002, 7.3.3). -/
def acked (own : Congestion) (bytes sentAt : Nat) (isLimited : Bool) : Congestion :=
  let next := { own with bytes_in_flight := own.bytes_in_flight - bytes }
  if isLimited then next
  else match own.state sentAt with
    | .recovery => next
    | .slowStart => { next with congestion_window := own.congestion_window + bytes }
    | .avoidance => { next with congestion_window := own.congestion_window + own.max_datagram_size * bytes / own.congestion_window }

/-- Packets are no longer on their way, for they were lost or their keys are gone: "When Initial or Handshake keys are discarded, packets sent in that space no longer count toward bytes in
flight" (RFC 9002, B.9). -/
def gone (own : Congestion) (bytes : Nat) : Congestion :=
  { own with bytes_in_flight := own.bytes_in_flight - bytes }

/-- The network says that there is too much: a packet that was sent at `sentAt` was lost, or the peer reports more marks, for "QUIC treats a Congestion Experienced (CE) codepoint in the IP
header as a signal of congestion" (see RFC 9002, 7.1). "If not already in recovery, this starts a recovery period and reduces the slow start threshold and congestion window immediately" (RFC
9002, B.6): "On entering a recovery period, a sender MUST set the slow start threshold to half the value of the congestion window when loss is detected. The congestion window MUST be set to the
reduced value of the slow start threshold before exiting the recovery period. Implementations MAY reduce the congestion window immediately upon entering a recovery period or use other mechanisms,
such as Proportional Rate Reduction [PRR], to reduce the congestion window more gradually" (RFC 9002, 7.3.2). "A sender that is already in a recovery period stays in it and does not reenter it"
(RFC 9002, 7.3.2).

"The sender MUST exit slow start and enter a recovery period when a packet is lost or when the ECN-CE count reported by its peer increases" (RFC 9002, 7.3.1), and "The sender exits congestion
avoidance and enters a recovery period when a packet is lost or when the ECN-CE count reported by its peer increases" (RFC 9002, 7.3.3). [RFC 9002: B.6/3, 4] -/
def congested (own : Congestion) (sentAt now : Nat) : Congestion :=
  if own.isRecovering sentAt then own
  else
    let (some', all) := own.choices.reduction
    let ssthresh := own.congestion_window * some' / all
    { own with congestion_recovery_start_time := some now, ssthresh := some ssthresh, congestion_window := max ssthresh own.leastWindow, hasExtra := true }

/-- All packets of a long time were lost: "When persistent congestion is declared, the sender's congestion window MUST be reduced to the minimum congestion window (kMinimumWindow), similar to a
TCP sender's response on an RTO [RFC5681]" (RFC 9002, 7.6.2). "A sender reenters slow start any time the congestion window is less than the slow start threshold, which only occurs after persistent
congestion is declared" (RFC 9002, 7.3.1). [RFC 9002: B.8/3] -/
def collapse (own : Congestion) : Congestion :=
  { own with congestion_window := own.leastWindow, congestion_recovery_start_time := none }

/-! ## What may go out -/

/-- How many bytes of the window are left: "An endpoint MUST NOT send a packet if it would cause bytes_in_flight (see Appendix B.2) to be larger than the congestion window, unless the packet is sent on
a PTO timer expiration (see Section 6.2) or when entering recovery (see Section 7.3.2)" (RFC 9002, 7). -/
def room (own : Congestion) : Nat :=
  own.congestion_window - own.bytes_in_flight

/-- Whether a packet of this size may go out. "Probe packets MUST NOT be blocked by the congestion controller" (RFC 9002, 7.5). -/
def canSend (own : Congestion) (bytes : Nat) (isProbe : Bool := false) : Bool :=
  isProbe || own.hasExtra || bytes ≤ own.room

/-- How many microseconds it takes until so many bytes may go out: `interval = ( smoothed_rtt * packet_size / congestion_window ) / N` (RFC 9002, 7.7). [RFC 9002: 7.7/16] -/
def interval (own : Congestion) (smoothed_rtt bytes : Nat) : Nat :=
  match own.choices.pace with
  | some (numerator, denominator) => smoothed_rtt * bytes * denominator / (max own.congestion_window 1 * max numerator 1)
  | none => 0

/-- Let the bucket fill up to now, at `rate = N * congestion_window / smoothed_rtt` and up to one initial window: "Senders MUST either use pacing or limit such bursts. Senders SHOULD limit bursts to the
initial congestion window; see Section 7.2" (RFC 9002, 7.7). [RFC 9002: 7.7/14] -/
def fill (own : Congestion) (smoothed_rtt now : Nat) : Congestion :=
  let most := own.choices.mostBurst.getD (initialWindow own.choices own.max_datagram_size)
  match own.choices.pace with
  | some (numerator, denominator) =>
    let more := (now - own.filledAt) * numerator * own.congestion_window / (max denominator 1 * max smoothed_rtt 1)
    -- As long as nothing comes of it, the time goes on counting.
    if more = 0 then own else { own with bucket := min most (own.bucket + more), filledAt := now }
  | none => { own with bucket := most, filledAt := now }

/-- When a packet of this size may go out, by the pace alone: "A sender SHOULD pace sending of all in-flight packets based on input from the congestion controller" (RFC 9002, 7.7). One that has only ACK
frames goes at once: "To avoid delaying their delivery to the peer, packets containing only ACK frames SHOULD therefore not be paced" (RFC 9002, 7.7). -/
def releaseAt (own : Congestion) (smoothed_rtt bytes now : Nat) : Nat :=
  let own := own.fill smoothed_rtt now
  if bytes ≤ own.bucket then now else now + own.interval smoothed_rtt (bytes - own.bucket) + 1

end Congestion

end Net.Quic
