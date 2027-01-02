/-!
# How long a round trip takes

What an endpoint finds out about the round trips of a path (RFC 9002, 5): "An endpoint computes the following three values for each path: the
minimum value over a period of time (min_rtt), an exponentially weighted moving average (smoothed_rtt), and the mean deviation (referred to as
"variation" in the rest of this document) in the observed RTT samples (rttvar)". All times are microseconds, whole ones.
-/

namespace Net.Quic

/-- The RTT used before an RTT sample is taken: "When no previous RTT is available, the initial RTT SHOULD be set to 333 milliseconds" (RFC 9002,
6.2.2). "kInitialRtt: The RTT used before an RTT sample is taken. The value recommended in Section 6.2.2 is 333 ms" (RFC 9002, A.2). -/
def kInitialRtt : Nat := 333000

/-- "kGranularity: Timer granularity. This is a system-dependent value, and Section 6.1.2 recommends a value of 1 ms" (RFC 9002, A.2): "The
RECOMMENDED value of the timer granularity (kGranularity) is 1 millisecond" (RFC 9002, 6.1.2). -/
def kGranularity : Nat := 1000

/-- What is known of the round trips of one path. [RFC 9002: 5.2/1] -/
structure RoundTrips where
  /-- "latest_rtt: The most recent RTT measurement made when receiving an acknowledgment for a previously unacknowledged packet" (RFC 9002, A.3). -/
  latest_rtt : Nat := 0
  /-- "smoothed_rtt: The smoothed RTT of the connection, computed as described in Section 5.3" (RFC 9002, A.3). -/
  smoothed_rtt : Nat := kInitialRtt
  /-- "rttvar: The RTT variation, computed as described in Section 5.3" (RFC 9002, A.3). -/
  rttvar : Nat := kInitialRtt / 2
  /-- "min_rtt: The minimum RTT seen over a period of time, ignoring acknowledgment delay, as described in Section 5.2" (RFC 9002, A.3). -/
  min_rtt : Nat := 0
  /-- "first_rtt_sample: The time that the first RTT sample was obtained" (RFC 9002, A.3), if there was one. -/
  first_rtt_sample : Option Nat := none
deriving DecidableEq, Repr

namespace RoundTrips

/-- Before the first sample: "An endpoint initializes the RTT estimator during connection establishment and when the estimator is reset during connection
migration; see Section 9.4 of [QUIC-TRANSPORT]. Before any RTT samples are available for a new path or when the estimator is reset, the estimator is
initialized using the initial RTT; see Section 6.2.2" (RFC 9002, 5.3), which is another one when somebody knows better: "Resumed connections over the same
network MAY use the previous connection's final smoothed RTT value as the resumed connection's initial RTT", and "A connection MAY use the delay between
sending a PATH_CHALLENGE and receiving a PATH_RESPONSE to set the initial RTT (see kInitialRtt in Appendix A.2) for a new path, but the delay SHOULD NOT be
considered an RTT sample" (RFC 9002, 6.2.2). [RFC 9002: 5.3/26; A.4/2] -/
def start (initial : Nat := kInitialRtt) : RoundTrips :=
  { smoothed_rtt := initial, rttvar := initial / 2 }

/-- A sample: `latest` is the time "elapsed since the largest acknowledged packet was sent" (see RFC 9002, 5.1), `ack_delay` what the peer says that it waited,
and `max_ack_delay` what it promised.

The first one starts anew: "On the first RTT sample after initialization, the estimator is reset using that sample" (RFC 9002, 5.3). For every other one,

* "min_rtt MUST be set to the latest_rtt on the first RTT sample. min_rtt MUST be set to the lesser of min_rtt and latest_rtt (Section 5.1) on all other
  samples. An endpoint uses only locally observed times in computing the min_rtt and does not adjust for acknowledgment delays reported by the peer" (RFC 9002,
  5.2);
* the delay counts only as far as it was promised, once the handshake is confirmed: an endpoint "* SHOULD ignore the peer's max_ack_delay until the handshake is
  confirmed;" and "* MUST use the lesser of the acknowledgment delay and the peer's max_ack_delay after the handshake is confirmed; and" (RFC 9002, 5.3). "To
  account for this, the endpoint SHOULD ignore max_ack_delay until the handshake is confirmed, as defined in Section 4.1.2 of [QUIC-TLS]" (RFC 9002, 5.3), and
  "The endpoint can therefore use them without limiting them to the max_ack_delay, avoiding unnecessary inflation of the RTT estimate" (RFC 9002, 5.3);
* it is taken off only where that leaves something plausible: "* MUST NOT subtract the acknowledgment delay from the RTT sample if the resulting value is smaller
  than the min_rtt" (RFC 9002, 5.3).

"The calculation of smoothed_rtt uses RTT samples after adjusting them for acknowledgment delays" (RFC 9002, 5.3). The variation is computed before the smoothed
value changes: the corrected text (erratum 7539) and the pseudocode (RFC 9002, A.7) have this order, and the formulas as they were printed in 5.3 the other one. [RFC 9002: 5.2/1; 5.3/1, 27, 32, 34; A.7/10 to 13] -/
def sample (own : RoundTrips) (now latest ack_delay max_ack_delay : Nat) (isConfirmed : Bool) : RoundTrips :=
  if own.first_rtt_sample.isNone then
    { latest_rtt := latest, min_rtt := latest, smoothed_rtt := latest, rttvar := latest / 2, first_rtt_sample := some now }
  else
    let min_rtt := min own.min_rtt latest
    let ack_delay := if isConfirmed then min ack_delay max_ack_delay else ack_delay
    let adjusted_rtt := if min_rtt + ack_delay ≤ latest then latest - ack_delay else latest
    let rttvar_sample := max own.smoothed_rtt adjusted_rtt - min own.smoothed_rtt adjusted_rtt
    { own with
      latest_rtt := latest, min_rtt, rttvar := (3 * own.rttvar + rttvar_sample) / 4, smoothed_rtt := (7 * own.smoothed_rtt + adjusted_rtt) / 8 }

/-- "Endpoints SHOULD set the min_rtt to the newest RTT sample after persistent congestion is established" (RFC 9002, 5.2). [RFC 9002: 5.2/13] -/
def forget (own : RoundTrips) : RoundTrips :=
  { own with min_rtt := own.latest_rtt }

/-- Whether a sample is smaller than any before once the delay of the peer is taken off, so that one of the two is wrong: "Note that a large acknowledgment delay can result in a substantially
inflated smoothed_rtt if there is an error either in the peer's reporting of the acknowledgment delay or in the endpoint's min_rtt estimate. Therefore, prior to handshake confirmation, an endpoint
MAY ignore RTT samples if adjusting the RTT sample for acknowledgment delay causes the sample to be less than the min_rtt" (RFC 9002, 5.3). -/
def isImplausible (own : RoundTrips) (latest ack_delay : Nat) : Bool :=
  own.first_rtt_sample.isSome && latest < own.min_rtt + ack_delay

/-- How long to wait for an acknowledgment, without the backoff and without the delay of the peer: `smoothed_rtt + max(4*rttvar, kGranularity)`. "The PTO period MUST be at least
kGranularity to avoid the timer expiring immediately" (RFC 9002, 6.2.1). -/
def probe (own : RoundTrips) : Nat :=
  own.smoothed_rtt + max (4 * own.rttvar) kGranularity

/-- How long an older packet may stay out once a later one was acknowledged: `max(kTimeThreshold * max(smoothed_rtt, latest_rtt), kGranularity)` with a `kTimeThreshold`
of 9/8 (RFC 9002, 6.1.2): "To avoid declaring packets as lost too early, this time threshold MUST be set to at least the local timer granularity, as indicated by the
kGranularity constant. […] The RECOMMENDED time threshold (kTimeThreshold), expressed as an RTT multiplier, is 9/8." [RFC 9002: 6.1.2/4; A.10/5] -/
def lossDelay (own : RoundTrips) (numerator denominator : Nat) : Nat :=
  max (numerator * max own.smoothed_rtt own.latest_rtt / denominator) kGranularity

/-- spec 069 FR9: the smallest sample is never larger than one that was taken. -/
theorem min_rtt_le (own : RoundTrips) (now latest ack_delay max_ack_delay : Nat) (isConfirmed : Bool) :
    (own.sample now latest ack_delay max_ack_delay isConfirmed).min_rtt ≤ latest := by
  unfold sample
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_right _ _

/-- spec 069 FR9: a probe never comes at once. -/
theorem granularity_le_probe (own : RoundTrips) : kGranularity ≤ own.probe :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)

end RoundTrips

end Net.Quic
