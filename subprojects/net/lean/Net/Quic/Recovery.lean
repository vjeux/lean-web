import Net.Quic.Congestion
import Net.Quic.Ecn
import Net.Quic.Ranges
import Net.Quic.RoundTrips

/-!
# Which packets were lost

What a sender does with the packets that it has sent until they are acknowledged or given up (RFC 9002, 6 and A): "QUIC senders use acknowledgments to detect lost packets and a PTO to ensure
acknowledgments are received; see Section 6.2" (RFC 9002, 6). `Recovery` has the packets of all three spaces with what each of them carried, the round trips and the congestion controller of the
path, and the one timer. It is told what was sent, which packets a frame acknowledges, and that its timer has gone off, and says what was acknowledged and lost, and when it wants to be woken.

`α` is what a packet carried; nothing here looks at it.
-/

namespace Net.Quic

/-- A packet that went out (RFC 9002, A.1.1): "To correctly implement congestion control, a QUIC sender tracks every ack-eliciting packet until the packet is acknowledged or lost" (RFC 9002, A.1). -/
structure SentPacket (α : Type) where
  /-- "packet_number: The packet number of the sent packet" (RFC 9002, A.1.1). -/
  packet_number : Nat
  /-- "ack_eliciting: A Boolean that indicates whether a packet is ack-eliciting" (RFC 9002, A.1.1): "Ack-eliciting packets: Packets that contain ack-eliciting frames elicit an ACK from the receiver within the
  maximum acknowledgment delay and are called ack-eliciting packets" (RFC 9002, 2). -/
  ack_eliciting : Bool
  /-- "in_flight: A Boolean that indicates whether the packet counts toward bytes in flight" (RFC 9002, A.1.1): "In-flight packets: Packets are considered in flight when they are ack-eliciting or contain
  a PADDING frame, and they have been sent but are not acknowledged, declared lost, or discarded along with old keys" (RFC 9002, 2). -/
  in_flight : Bool
  /-- "sent_bytes: The number of bytes sent in the packet, not including UDP or IP overhead, but including QUIC framing overhead" (RFC 9002, A.1.1). -/
  sent_bytes : Nat
  /-- "time_sent: The time the packet was sent" (RFC 9002, A.1.1). -/
  time_sent : Nat
  /-- The mark that its datagram had. -/
  codepoint : Codepoint := .notEct
  /-- On which path it went, by its number: "Packets sent on other paths do not contribute RTT samples to the current path, as described in Section 9.4 of [QUIC-TRANSPORT]" (RFC 9002, 5.3). -/
  path : Nat := 0
  /-- Whether it only asks how large a datagram may be: "Loss of a QUIC packet that is carried in a PMTU probe is therefore not a reliable indication of congestion and SHOULD NOT trigger a congestion control reaction; see Item 7 in Section 3 of [DPLPMTUD]" (RFC 9000, 14.4). -/
  asksForSize : Bool := false
  carried : α
deriving Repr

/-- What is kept of one space (RFC 9002, A.3): "Sent packets are tracked for each packet number space, and ACK processing only applies to a single space" (RFC 9002, A.1), and "Loss detection is separate per
packet number space, unlike RTT measurement and congestion control, because RTT and congestion control are properties of the path, whereas loss detection also relies upon key availability" (RFC 9002, 6).
[RFC 9002: A.3/15] -/
structure SentSpace (α : Type) where
  /-- "sent_packets[kPacketNumberSpace]: An association of packet numbers in a packet number space to information about them" (RFC 9002, A.3), the newest first. "It is expected that implementations will be able to access this information by packet number and crypto context and store the per-packet fields (Appendix A.1.1) for loss recovery and
  congestion control" (RFC 9002, A.1). -/
  sent_packets : List (SentPacket α) := []
  /-- "largest_acked_packet[kPacketNumberSpace]: The largest packet number acknowledged in the packet number space so far" (RFC 9002, A.3). -/
  largest_acked_packet : Option Nat := none
  /-- "time_of_last_ack_eliciting_packet[kPacketNumberSpace]: The time the most recent ack-eliciting packet was sent" (RFC 9002, A.3). -/
  time_of_last_ack_eliciting_packet : Nat := 0
  /-- The packets that were given up a short time ago, each with that time: "After a packet is declared lost, the endpoint can still maintain state for it for an amount of time to allow for packet
  reordering; see Section 13.3 of [QUIC-TRANSPORT]" (RFC 9002, A.1). "A sender can discard this information after a period of time elapses that adequately allows for reordering, such as a PTO (Section 6.2 of
  [QUIC-RECOVERY]), or based on other events, such as reaching a memory limit" (RFC 9000, 13.3), and here it is a PTO. -/
  givenUp : List (Nat × SentPacket α) := []
  /-- "loss_time[kPacketNumberSpace]: The time at which the next packet in that packet number space can be considered lost based on exceeding the reordering window in time" (RFC 9002, A.3). -/
  loss_time : Option Nat := none

/-- What a sender chooses about losses. -/
structure RecoveryChoices where
  /-- "kPacketThreshold: Maximum reordering in packets before packet threshold loss detection considers a packet lost. The value recommended in Section 6.1.1 is 3" (RFC 9002, A.2): "The RECOMMENDED initial value
  for the packet reordering threshold (kPacketThreshold) is 3, based on best practices for TCP loss detection [RFC5681] [RFC6675]. In order to remain similar to TCP, implementations SHOULD NOT use a packet threshold
  less than 3; see [RFC5681]" (RFC 9002, 6.1.1). -/
  packetThreshold : Nat := 3
  /-- "kTimeThreshold: Maximum reordering in time before time threshold loss detection considers a packet lost. Specified as an RTT multiplier. The value recommended in Section 6.1.2 is 9/8" (RFC 9002, A.2), a
  fraction. "Implementations MAY experiment with absolute thresholds, thresholds from previous connections, adaptive thresholds, or the including of RTT variation" (RFC 9002, 6.1.2), and "Implementations with adaptive
  time thresholds MAY choose to start with smaller initial reordering thresholds to minimize recovery latency" (RFC 9002, 6.1). Here they stay as they are. -/
  timeThreshold : Nat × Nat := (9, 8)
  /-- "kPersistentCongestionThreshold: Period of time for persistent congestion to be established, specified as a PTO multiplier. Section 7.6 recommends a value of 3" (RFC 9002, B.1): "The RECOMMENDED value for
  kPersistentCongestionThreshold is 3, which results in behavior that is approximately equivalent to a TCP sender declaring an RTO after two TLPs" (RFC 9002, 7.6.1). -/
  persistentCongestionThreshold : Nat := 3
  initialRtt : Nat := kInitialRtt
  /-- Losses of packets that the peer may have had no keys for count for nothing until one of their space is acknowledged: "Endpoints MAY ignore the loss of Handshake, 0-RTT, and 1-RTT packets that might have arrived
  before the peer had packet protection keys to process those packets. Endpoints MUST NOT ignore the loss of packets that were sent after the earliest acknowledged packet in a given packet number space" (RFC 9002,
  7.4). -/
  ignoresEarlyLosses : Bool := true
  /-- A sample that is less than any before once the delay of the peer is taken off counts for nothing until the handshake is confirmed (`RoundTrips.isImplausible`). -/
  ignoresImplausible : Bool := false
  /-- Whether the round trips and the window of a path count again when the peer turns out never to have left it (`changePath`): "In particular, if an endpoint returns to a previously validated path after detecting some form of spurious migration, skipping address validation and
  restoring loss detection and congestion state can reduce the performance impact of the attack" (RFC 9000, 9.3). -/
  remembersPaths : Bool := true
  congestion : CongestionChoices := {}
  ecn : EcnChoices := {}
deriving DecidableEq, Repr

/-- All that a sender keeps for recovery. -/
structure Recovery (α : Type) where
  choices : RecoveryChoices := {}
  spaces : PerSpace (SentSpace α) := .same {}
  rtt : RoundTrips := .start choices.initialRtt
  congestion : Congestion := .start choices.congestion
  ecn : Ecn := { choices := choices.ecn }
  /-- "max_ack_delay: The maximum amount of time by which the receiver intends to delay acknowledgments for packets in the Application Data packet number space, as defined by the eponymous transport parameter (Section
  18.2 of [QUIC-TRANSPORT])" (RFC 9002, A.3). -/
  max_ack_delay : Nat := 25000
  /-- "pto_count: The number of times a PTO has been sent without receiving an acknowledgment" (RFC 9002, A.3). -/
  pto_count : Nat := 0
  /-- What the connection says of itself: whether the handshake is confirmed, whether it has the keys of Handshake packets, and whether one of those packets was acknowledged. -/
  isConfirmed : Bool := false
  hasHandshakeKeys : Bool := false
  isHandshakeAcked : Bool := false
  isServer : Bool := false
  /-- The smallest number that was acknowledged in each space. -/
  earliestAcked : PerSpace (Option Nat) := .same none
  /-- The number of the path that is used. -/
  path : Nat := 0
  /-- The application had nothing more to send while there was room in the window. -/
  isUnderused : Bool := false
  /-- What was known of the last path that the peer had answered on, by its number, for who has to go back to it. -/
  left : Option (Nat × RoundTrips × Congestion) := none
  /-- When the packets were sent whose end is known and that can still be part of a long time without an acknowledgment, each with whether it was acknowledged. -/
  ends : List (Nat × Bool) := []
  /-- "loss_detection_timer: Multi-modal timer used for loss detection" (RFC 9002, A.3): "QUIC loss detection uses a single timer for all timeout loss detection" (RFC 9002, A.8). It is the time at which somebody has to call
  `expire`. -/
  loss_detection_timer : Option Nat := none

namespace Recovery

variable {α : Type}

/-- A new connection: `loss_detection_timer.reset()`, `pto_count = 0`, and no packets (RFC 9002, A.4). [RFC 9002: A.4/2] -/
def start (choices : RecoveryChoices := {}) (isServer : Bool := false) (size now : Nat := 0) : Recovery α :=
  { choices, rtt := .start choices.initialRtt, congestion := .start choices.congestion (max size 1200) now, ecn := { choices := choices.ecn }, isServer }

/-- "PeerCompletedAddressValidation(): // Assume clients validate the server's address implicitly." A client knows it once a Handshake packet of its was acknowledged, or the handshake is confirmed (RFC 9002, A.8):
"Servers complete address validation when a // protected packet is received." [RFC 9002: A.8/11] -/
def knowsValidated (own : Recovery α) : Bool :=
  own.isServer || own.isHandshakeAcked || own.isConfirmed

/-- Whether packets of a space are on their way that the peer has to acknowledge. -/
def isWaiting (own : Recovery α) (space : NumberSpace) : Bool :=
  (own.spaces.get space).sent_packets.any fun packet => packet.ack_eliciting && packet.in_flight

/-! ## Sending -/

/-- A packet went out: "After a packet is sent, information about the packet is stored" (RFC 9002, A.5), `OnPacketSent`. "A sender SHOULD restart its PTO timer every time an ack-eliciting packet is sent or
acknowledged, or when Initial or Handshake keys are discarded (Section 4.9 of [QUIC-TLS])" (RFC 9002, 6.2.1), which the time of the last one does.

One on another path only asks whether the peer is there, and the controller doesn't count it: "A sender can make exceptions for probe packets so that their loss detection is independent and does not unduly cause the congestion controller to reduce its sending rate" (RFC 9000, 9.4).
[RFC 9002: A.5/4] -/
def sent (own : Recovery α) (space : NumberSpace) (packet : SentPacket α) : Recovery α :=
  let next (one : SentSpace α) : SentSpace α :=
    { one with
      sent_packets := packet :: one.sent_packets
      time_of_last_ack_eliciting_packet := if packet.in_flight && packet.ack_eliciting then packet.time_sent else one.time_of_last_ack_eliciting_packet }
  { own with
    spaces := own.spaces.modify space next, ecn := own.ecn.send space packet.codepoint
    congestion := if packet.in_flight && packet.path = own.path then own.congestion.sent packet.sent_bytes else own.congestion }

/-! ## Losses -/

/-- Which packets of a space are lost now, those that stay, and when to look again (RFC 9002, A.10): "DetectAndRemoveLostPackets is called every time an ACK is received or the time threshold loss detection timer
expires. This function operates on the sent_packets for that packet number space and returns a list of packets newly detected as lost." A packet is lost when

* "* The packet is unacknowledged, in flight, and was sent prior to an acknowledged packet" (RFC 9002, 6.1), and
* "* The packet was sent kPacketThreshold packets before an acknowledged packet (Section 6.1.1), or it was sent long enough in the past (Section 6.1.2)" (RFC 9002, 6.1): "Once a later packet within the same packet
  number space has been acknowledged, an endpoint SHOULD declare an earlier packet lost if it was sent a threshold amount of time in the past" (RFC 9002, 6.1.2).

"If packets sent prior to the largest acknowledged packet cannot yet be declared lost, then a timer SHOULD be set for the remaining time" (RFC 9002, 6.1.2). A packet that isn't in flight has only ACK frames, and is
forgotten in the same way. [RFC 9002: A.10/4, 6 to 8] -/
def detect (own : Recovery α) (space : NumberSpace) (now : Nat) : List (SentPacket α) × SentSpace α :=
  let one := own.spaces.get space
  match one.largest_acked_packet with
  | none => ([], one)
  | some largest =>
    let (some', all) := own.choices.timeThreshold
    let delay := own.rtt.lossDelay some' all
    let isLost (packet : SentPacket α) : Bool :=
      packet.packet_number ≤ largest && (packet.time_sent + delay ≤ now || packet.packet_number + own.choices.packetThreshold ≤ largest)
    let (lost, rest) := one.sent_packets.partition isLost
    let times := (rest.filter (·.packet_number ≤ largest)).map (·.time_sent + delay)
    let givenUp := lost.map (now, ·) ++ one.givenUp.filter fun (time, _) => now < time + own.rtt.probe
    (lost, { one with sent_packets := rest, loss_time := times.min?, givenUp })

/-- How long losses have to go on for it to be persistent congestion: `(smoothed_rtt + max(4*rttvar, kGranularity) + max_ack_delay) * kPersistentCongestionThreshold` (RFC 9002, 7.6.1). "Unlike the PTO computation in
Section 6.2, this duration includes the max_ack_delay irrespective of the packet number spaces in which losses are established" (RFC 9002, 7.6.1). [RFC 9002: 7.6.1/2] -/
def persistentDuration (own : Recovery α) : Nat :=
  (own.rtt.probe + own.max_ack_delay) * own.choices.persistentCongestionThreshold

/-- Whether the packets whose end is known, `ends`, say that there is persistent congestion: "When a sender establishes loss of all packets sent over a long enough duration, the network is considered to be experiencing persistent congestion" (RFC
9002, 7.6). For that, two packets that were lost are so far apart, and

* "* across all packet number spaces, none of the packets sent between the send times of these two packets are acknowledged;" (RFC 9002, 7.6.2), so that each of them begins the time anew. "Since network congestion is not affected by packet number spaces, persistent congestion SHOULD consider packets sent across packet number spaces. A sender that does not have state for all packet number
  spaces or an implementation that cannot compare send times across packet number spaces MAY use state for just the packet number space that was acknowledged" (RFC 9002, 7.6.2);
* "* the duration between the send times of these two packets exceeds the persistent congestion duration (Section 7.6.1); and" (RFC 9002, 7.6.2)
* "* a prior RTT sample existed when these two packets were sent" (RFC 9002, 7.6.2): "The persistent congestion period SHOULD NOT start until there is at least one RTT sample" (RFC 9002, 7.6.2).

"These two packets MUST be ack-eliciting, since a receiver is required to acknowledge only ack-eliciting packets within its maximum acknowledgment delay; see Section 13.2 of [QUIC-TRANSPORT]" (RFC 9002, 7.6.2).
[RFC 9002: B.8/3] -/
def isPersistent (own : Recovery α) : Bool :=
  match own.rtt.first_rtt_sample with
  | none => false
  | some first =>
    let all := (own.ends.filter (first < ·.1)).mergeSort fun a b => a.1 ≤ b.1
    (all.foldl (init := (none, false)) fun (start, found) (time, isAcked) =>
      if isAcked then (none, found) else (start.or (some time), found || start.any (own.persistentDuration < time - ·))).2

/-- Forget what can no longer matter for that: of packets older than all that are on their way, only the first one that was lost since the last acknowledged one. -/
def forgetEnds (own : Recovery α) : Recovery α :=
  let waiting := (own.spaces.toList.flatMap fun (_, one) => one.sent_packets.map (·.time_sent)).min?
  let (old, rest) := own.ends.partition fun (time, _) => waiting.all (time < ·)
  let last := ((old.filter (·.2)).map (·.1)).max?
  let first := ((old.filter fun (time, isAcked) => !isAcked && last.all (· < time)).map (·.1)).min?
  { own with ends := first.toList.map (·, false) ++ rest }

/-- Packets of a space were lost: "This is invoked when DetectAndRemoveLostPackets deems packets lost" (RFC 9002, B.8), `OnPacketsLost`. "If a packet is lost, the QUIC transport needs to recover from that loss, such as by
retransmitting the data, sending an updated frame, or discarding the frame" (RFC 9002, 6), which is for whoever knows what they carried. [RFC 9000: 13.3/48; RFC 9002: B.6/1; B.8/2, 3] -/
def onLost (own : Recovery α) (space : NumberSpace) (lost : List (SentPacket α)) (now : Nat) : Recovery α :=
  let here := lost.filter fun packet => packet.in_flight && packet.path = own.path
  let counts := here.filter fun packet =>
    !packet.asksForSize && !(own.choices.ignoresEarlyLosses && space != .initial && (own.earliestAcked.get space).any (packet.packet_number < ·))
  let congestion := own.congestion.gone ((here.map (·.sent_bytes)).sum)
  let own := { own with
    congestion := ((counts.map (·.time_sent)).max?).elim congestion (congestion.congested · now)
    ecn := here.foldl (init := own.ecn) fun ecn packet => ecn.lose packet.codepoint
    ends := own.ends ++ (counts.filter (·.ack_eliciting)).map fun packet => (packet.time_sent, false) }
  if !lost.isEmpty && own.isPersistent then { own with congestion := own.congestion.collapse, rtt := own.rtt.forget, ends := [] } else own

/-- Look for lost packets in a space, and do what their loss asks for. [RFC 9002: A.7/8] -/
def giveUp (own : Recovery α) (space : NumberSpace) (now : Nat) : List (SentPacket α) × Recovery α :=
  let (lost, one) := own.detect space now
  (lost, { own with spaces := own.spaces.set space one }.onLost space lost now)

/-! ## The timer -/

/-- `GetLossTimeAndSpace` (RFC 9002, A.8): the first time at which a packet can be given up, and its space. [RFC 9002: A.8/7] -/
def lossTime (own : Recovery α) : Option (Nat × NumberSpace) :=
  own.spaces.toList.foldl (init := none) fun best (space, one) =>
    match one.loss_time with
    | some time => if best.any (·.1 ≤ time) then best else some (time, space)
    | none => best

/-- `GetPtoTimeAndSpace` (RFC 9002, A.8): when the next probe goes out, and in which space. `PTO = smoothed_rtt + max(4*rttvar, kGranularity) + max_ack_delay` (RFC 9002, 6.2.1), twice as long for each one before.

* "As with loss detection, the PTO is per packet number space. That is, a PTO value is computed per packet number space" (RFC 9002, 6.2): "When ack-eliciting packets in multiple packet number spaces are in flight, the timer
  MUST be set to the earlier value of the Initial and Handshake packet number spaces" (RFC 9002, 6.2.1).
* "When the PTO is armed for Initial or Handshake packet number spaces, the max_ack_delay in the PTO period computation is set to 0, since the peer is expected to not delay these packets intentionally; see Section 13.2.1 of
  [QUIC-TRANSPORT]" (RFC 9002, 6.2.1).
* "An endpoint MUST NOT set its PTO timer for the Application Data packet number space until the handshake is confirmed" (RFC 9002, 6.2.1).
* "Even when there are ack-eliciting packets in flight in multiple packet number spaces, the exponential increase in PTO occurs across all spaces to prevent excess load on the network" (see RFC 9002, 6.2.1).
* Nothing may be on its way: "the client MUST set the PTO timer if the client has not received an acknowledgment for any of its Handshake packets and the handshake is not confirmed (see Section 4.1.2 of [QUIC-TLS]), even if
  there are no packets in flight" (see RFC 9002, 6.2.2.1), for "Since the server could be blocked until more datagrams are received from the client, it is the client's responsibility to send packets to unblock the server until
  it is certain that the server has finished its address validation (see Section 8 of [QUIC-TRANSPORT])" (RFC 9002, 6.2.2.1).

[RFC 9000: 6.1/5; 8.1/17, 18; 13.2.1/3; RFC 9002: 3/11; A.8/8 to 10, 14; A.9/4] -/
def probeTime (own : Recovery α) (now : Nat) : Option (Nat × NumberSpace) :=
  let duration := own.rtt.probe * 2 ^ own.pto_count
  if !NumberSpace.all.any own.isWaiting then
    if own.knowsValidated then none else some (now + duration, if own.hasHandshakeKeys then .handshake else .initial)
  else
    own.spaces.toList.foldl (init := none) fun best (space, one) =>
      if !own.isWaiting space || space = .application && !own.isConfirmed then best
      else
        let time := one.time_of_last_ack_eliciting_packet + duration + if space = .application then own.max_ack_delay * 2 ^ own.pto_count else 0
        if best.any (·.1 ≤ time) then best else some (time, space)

/-- `SetLossDetectionTimer` (RFC 9002, A.8): "The PTO timer MUST NOT be set if a timer is set for time threshold loss detection; see Section 6.1.2" (RFC 9002, 6.2.1). "The duration of the timer is based on the timer's mode, which is
set in the packet and timer events further below" (RFC 9002, A.8). "This algorithm may result in the timer being set in the past, particularly if timers wake up late. Timers set in the past fire immediately" (RFC 9002, A.8).
[RFC 9002: A.8/12, 15] -/
def arm (own : Recovery α) (now : Nat) : Recovery α :=
  { own with loss_detection_timer := (own.lossTime <|> own.probeTime now).map (·.1) }

/-! ## What happens -/

/-- What a step finds out: which packets were acknowledged and which were lost, and which came after all that had been given up: "A sender SHOULD avoid retransmitting information from packets once they are
acknowledged. This includes packets that are acknowledged after being declared lost, which can happen in the presence of network reordering. Doing so requires senders to retain information about packets after they are
declared lost" (RFC 9000, 13.3). -/
structure Found (α : Type) where
  acked : List (SentPacket α) := []
  lost : List (SentPacket α) := []
  late : List (SentPacket α) := []

/-- Take the packets out that a frame acknowledges: "DetectAndRemoveAckedPackets finds packets that are newly // acknowledged and removes them from sent_packets" (RFC 9002, A.7).
[RFC 9000: 19.3/6, 7; RFC 9002: A.7/4, 5] -/
def takeAcked (own : Recovery α) (space : NumberSpace) (largest : Nat) (has : Nat → Bool) : List (SentPacket α) × Recovery α :=
  let one := own.spaces.get space
  let (acked, rest) := one.sent_packets.partition fun packet => has packet.packet_number
  (acked, { own with spaces := own.spaces.set space { one with sent_packets := rest, largest_acked_packet := some (max largest (one.largest_acked_packet.getD 0)) } })

/-- The same for those that had been given up. They say nothing of the path any more. -/
def takeLate (own : Recovery α) (space : NumberSpace) (has : Nat → Bool) : List (SentPacket α) × Recovery α :=
  let one := own.spaces.get space
  let (late, rest) := one.givenUp.partition fun (_, packet) => has packet.packet_number
  (late.map (·.2), { own with spaces := own.spaces.set space { one with givenUp := rest } })

/-- What these packets say of the path: a sample of its round trips, its marks, and when packets were sent that came. [RFC 9002: 5.3/14; 7.1/1; A.7/3, 6, 7; B.6/1] -/
def learn (own : Recovery α) (space : NumberSpace) (acked : List (SentPacket α)) (largest : Nat) (isNewest : Bool) (ack_delay : Nat) (counts : Option EcnCount) (receivedAt now : Nat) :
    Recovery α :=
  let here := acked.filter (·.path = own.path)
  let rtt := match here.find? (·.packet_number = largest) with
    | some packet =>
      let (latest, delay) := (receivedAt - packet.time_sent, if space = .initial then 0 else ack_delay)
      let isIgnored := own.choices.ignoresImplausible && !own.isConfirmed && own.rtt.isImplausible latest delay
      if acked.any (·.ack_eliciting) && !isIgnored then own.rtt.sample now latest delay own.max_ack_delay own.isConfirmed else own.rtt
    | none => own.rtt
  let (ecn, isCongested) := own.ecn.hear space (here.map (·.codepoint)) counts isNewest
  let last := ((acked.map (·.time_sent)).max?).getD 0
  let earliest := ((acked.map (·.packet_number)).min?).map fun number => min number ((own.earliestAcked.get space).getD number)
  { own with
    rtt, ecn, earliestAcked := own.earliestAcked.set space earliest, isHandshakeAcked := own.isHandshakeAcked || space = .handshake
    congestion := if isCongested then own.congestion.congested last now else own.congestion
    ends := own.ends ++ here.map fun packet => (packet.time_sent, true) }

/-- Packets came, so that as many bytes are no longer on their way and the window may grow (RFC 9002, B.5), `OnPacketsAcked`. [RFC 9002: A.7/9; B.5/4] -/
def credit (own : Recovery α) (acked : List (SentPacket α)) : Recovery α :=
  let here := (acked.filter (·.path = own.path)).filter (·.in_flight)
  { own with
    pto_count := if own.knowsValidated then 0 else own.pto_count
    congestion := here.foldl (init := own.congestion) fun congestion packet => congestion.acked packet.sent_bytes packet.time_sent own.isUnderused }

/-- An ACK frame came in a packet of this space: `has` says which numbers it acknowledges, `largest` the largest of them, `ack_delay` how long the peer waited, and `counts` its marks. `receivedAt` is when its datagram came, which can be
before `now` when nobody had the keys for it: "In such cases, an endpoint SHOULD subtract such local delays from its RTT sample until the handshake is confirmed" (RFC 9002, 5.3). This is `OnAckReceived` (RFC 9002, A.7).

* "* the largest acknowledged packet number is newly acknowledged, and" "* at least one of the newly acknowledged packets was ack-eliciting" (RFC 9002, 5.1): then there is a sample, `latest_rtt = ack_time - send_time_of_largest_acked`.
  "An RTT sample is generated using only the largest acknowledged packet in the received ACK frame" (RFC 9002, 5.1); "To avoid generating multiple RTT samples for a single packet, an ACK frame SHOULD NOT be used to update RTT estimates if it
  does not newly acknowledge the largest acknowledged packet. An RTT sample MUST NOT be generated on receiving an ACK frame that does not newly acknowledge at least one ack-eliciting packet" (RFC 9002, 5.1). "While the reported
  acknowledgment delay is not used by the RTT sample measurement, it is used to adjust the RTT sample in subsequent computations of smoothed_rtt and rttvar (Section 5.3)" (RFC 9002, 5.1).
* An endpoint "* MAY ignore the acknowledgment delay for Initial packets, since these acknowledgments are not delayed by the peer (Section 13.2.1 of [QUIC-TRANSPORT]);" (RFC 9002, 5.3), and so it is here.
* "This is invoked when an ACK frame with an ECN section is received from the peer" (RFC 9002, B.7): more marks than before are a sign of congestion.
* "The PTO backoff factor is reset when an acknowledgment is received, except in the following case" (RFC 9002, 6.2.1): "To protect such a server from repeated client probes, the PTO backoff is not reset at a client that is not yet certain
  that the server has finished validating the client's address. That is, a client does not reset the PTO backoff factor on receiving acknowledgments in Initial packets" (RFC 9002, 6.2.1).
* "When an acknowledgment is received that newly acknowledges packets, loss detection proceeds as dictated by the packet and time threshold mechanisms; see Section 6.1" (RFC 9002, 6.2).

[RFC 9000: 19.3/9, 10; RFC 9002: A.7/5, 8, 9] -/
def acknowledge (own : Recovery α) (space : NumberSpace) (largest : Nat) (has : Nat → Bool) (ack_delay : Nat) (counts : Option EcnCount) (receivedAt now : Nat) : Found α × Recovery α :=
  let isNewest := ((own.spaces.get space).largest_acked_packet).all (· < largest)
  let (late, own) := own.takeLate space has
  let (acked, own) := own.takeAcked space largest has
  if acked.isEmpty then ({ late }, own)
  else
    let (lost, own) := (own.learn space acked largest isNewest ack_delay counts receivedAt now).giveUp space now
    ({ acked, lost, late }, (own.credit acked).forgetEnds.arm now)

/-- What has to be done when the timer goes off. -/
inductive Expired (α : Type) where
  /-- It was too early. -/
  | nothing
  /-- These packets of a space are lost. -/
  | lost (space : NumberSpace) (packets : List (SentPacket α))
  /-- A probe has to go out in this space: "When a PTO timer expires, a sender MUST send at least one ack-eliciting packet in the packet number space as a probe" (RFC 9002, 6.2.4). "When the PTO fires, the client MUST send a Handshake
  packet if it has Handshake keys, otherwise it MUST send an Initial packet in a UDP datagram with a payload of at least 1200 bytes" (RFC 9002, 6.2.2.1). -/
  | probe (space : NumberSpace)

/-- The timer went off: "When the loss detection timer expires, the timer's mode determines the action to be performed" (RFC 9002, A.9), `OnLossDetectionTimeout`. "When a PTO timer expires, the PTO backoff MUST be increased, resulting in the PTO
period being set to twice its current value" (RFC 9002, 6.2.1). "A PTO timer expiration event does not indicate packet loss and MUST NOT cause prior unacknowledged packets to be marked as lost" (RFC 9002, 6.2).
[RFC 9002: A.9/3, 5] -/
def expire (own : Recovery α) (now : Nat) : Expired α × Recovery α :=
  if own.loss_detection_timer.all (now < ·) then (.nothing, own)
  else match own.lossTime with
    | some (_, space) =>
      let (lost, own) := own.giveUp space now
      (.lost space lost, (own.forgetEnds).arm now)
    | none =>
      match own.probeTime now with
      | some (_, space) => (.probe space, { own with pto_count := own.pto_count + 1 }.arm now)
      | none => (.nothing, { own with loss_detection_timer := none })

/-- Take packets out of a space that nobody will ever acknowledge. -/
def drop (own : Recovery α) (space : NumberSpace) (isGone : SentPacket α → Bool) : List (SentPacket α) × Recovery α :=
  let one := own.spaces.get space
  let (gone, rest) := one.sent_packets.partition isGone
  let bytes := ((gone.filter fun packet => packet.in_flight && packet.path = own.path).map (·.sent_bytes)).sum
  (gone, { own with spaces := own.spaces.set space { one with sent_packets := rest }, congestion := own.congestion.gone bytes })

/-- The keys of a space are gone (RFC 9002, A.11): "When Initial or Handshake keys are discarded, packets from the space are discarded and loss detection state is updated", for "The sender MUST discard all recovery state associated with those
packets and MUST remove them from the count of bytes in flight" (RFC 9002, 6.4). "When the Initial keys and Handshake keys are discarded (see Section 6.4), any Initial packets and Handshake packets can no longer be acknowledged, so they are
removed from bytes in flight. When Initial or Handshake keys are discarded, the PTO and loss detection timers MUST be reset, because discarding keys indicates forward progress and the loss detection timer might have been set for a
now-discarded packet number space" (see RFC 9002, 6.2.2). "Endpoints stop sending and receiving Initial packets once they start exchanging Handshake packets; see Section 17.2.2.1 of [QUIC-TRANSPORT]. At this point, recovery state for all
in-flight Initial packets is discarded" (RFC 9002, 6.4). -/
def discard (own : Recovery α) (space : NumberSpace) (now : Nat) : Recovery α :=
  let own := (own.drop space fun _ => true).2
  { own with spaces := own.spaces.set space {}, pto_count := 0 }.arm now

/-- A Retry packet came: "A Retry packet causes a client to send another Initial packet, effectively restarting the connection process" (RFC 9002, 6.3), and "Clients that receive a Retry packet reset congestion control and loss recovery state,
including resetting any pending timers" (RFC 9002, 6.3). "A Retry packet cannot be treated as an acknowledgment because it does not indicate that a packet was processed or specify the packet number" (RFC 9002, 6.3). But "The client MAY compute an
RTT estimate to the server as the time period from when the first Initial packet was sent to when a Retry or a Version Negotiation packet is received. The client MAY use this value in place of its default for the initial RTT estimate" (RFC 9002,
6.3): `initialRtt`. [RFC 9002: 6.3/5] -/
def restart (own : Recovery α) (now : Nat) (initialRtt : Option Nat := none) : Recovery α :=
  { start own.choices own.isServer own.congestion.max_datagram_size now with
    rtt := .start (initialRtt.getD own.choices.initialRtt), max_ack_delay := own.max_ack_delay }

/-- How many bytes these packets have that are in flight on a path. -/
def bytesOf (path : Nat) (packets : List (SentPacket α)) : Nat :=
  ((packets.filter fun packet => packet.in_flight && packet.path = path).map (·.sent_bytes)).sum

/-- And all that were sent and that nobody has acknowledged or given up. -/
def onTheWay (own : Recovery α) : Nat :=
  bytesOf own.path own.spaces.initial.sent_packets + bytesOf own.path own.spaces.handshake.sent_packets + bytesOf own.path own.spaces.application.sent_packets

/-- From now on packets go on another path, of which nothing is known: "On confirming a peer's ownership of its new address, an endpoint MUST immediately reset the congestion controller and round-trip time estimator for the new path to initial values" (see RFC 9000, 9.4).
`initialRtt` is the time between a PATH_CHALLENGE and its answer. `isSpurious` says that nobody has ever answered on the path that is left, so that the peer has not moved: then the one before has its round trips and its window again (`RecoveryChoices.remembersPaths`). In both
cases the controller counts the packets that are still on their way there. [RFC 9000: 9.2/8, 10; 13.4.2/8] -/
def changePath (own : Recovery α) (path size now : Nat) (initialRtt : Option Nat := none) (isSpurious : Bool := false) : Recovery α :=
  let known := if isSpurious && own.choices.remembersPaths then own.left.filter (·.1 = path) else none
  let (rtt, congestion) := (known.map (·.2)).getD (.start (initialRtt.getD own.choices.initialRtt), .start own.choices.congestion size now)
  let left := if isSpurious then own.left else some (own.path, own.rtt, own.congestion)
  let next := { own with path, rtt, left, ecn := own.ecn.test, pto_count := 0, ends := [] }
  { next with congestion := { congestion.resize size true with bytes_in_flight := next.onTheWay } }.arm now

/-- Datagrams have another size from now on (`Congestion.resize`). -/
def resize (own : Recovery α) (size : Nat) : Recovery α :=
  { own with congestion := own.congestion.resize size (own.isConfirmed || own.isHandshakeAcked) }

/-- Whether a packet of this size may go out, and when by its pace. -/
def canSend (own : Recovery α) (bytes now : Nat) (isProbe : Bool := false) : Bool :=
  own.congestion.canSend bytes isProbe && (isProbe || own.congestion.releaseAt own.rtt.smoothed_rtt bytes now ≤ now)

/-- Before something goes out: the pace fills up to now. -/
def fill (own : Recovery α) (now : Nat) : Recovery α :=
  { own with congestion := own.congestion.fill own.rtt.smoothed_rtt now }

/-- The peer has refused our early data: "When 0-RTT is rejected, recovery state for all in-flight 0-RTT packets is discarded" (RFC 9002, 6.4). `isEarly` tells by what it carried which packet is one. -/
def refuseEarly (own : Recovery α) (isEarly : α → Bool) (now : Nat) : List (SentPacket α) × Recovery α :=
  let (gone, own) := own.drop .application fun packet => isEarly packet.carried
  (gone, own.arm now)

/-- Everything that could go out has: "A sender SHOULD NOT consider itself application limited if it would have fully utilized the congestion window without pacing delay" (RFC 9002, 7.8), so `isHeld` says that there is more, which the window or the
pace holds back. -/
def rest (own : Recovery α) (isHeld : Bool) : Recovery α :=
  { own with isUnderused := !isHeld && own.congestion.max_datagram_size ≤ own.congestion.room }

/-! ## The bytes in flight are those of the packets on their way -/

theorem bytesOf_partition (path : Nat) (packets : List (SentPacket α)) (is : SentPacket α → Bool) :
    bytesOf path (packets.partition is).1 + bytesOf path (packets.partition is).2 = bytesOf path packets := by
  rw [List.partition_eq_filter_filter]
  induction packets with
  | nil => rfl
  | cons packet rest ih =>
    simp only [bytesOf] at ih ⊢
    by_cases here : is packet <;> by_cases counts : (packet.in_flight && decide (packet.path = path)) = true <;>
      simp [here, counts] at ih ⊢ <;> omega

theorem onTheWay_set (own : Recovery α) (space : NumberSpace) (one : SentSpace α) :
    { own with spaces := own.spaces.set space one }.onTheWay + bytesOf own.path (own.spaces.get space).sent_packets =
      own.onTheWay + bytesOf own.path one.sent_packets := by
  cases space <;> simp only [onTheWay, PerSpace.set, PerSpace.get] <;> omega

/-- What `Good` asks of a state: the controller counts just these. -/
def Good (own : Recovery α) : Prop :=
  own.congestion.bytes_in_flight = own.onTheWay

theorem good_arm {own : Recovery α} (h : own.Good) (now : Nat) : (own.arm now).Good := h

theorem good_forgetEnds {own : Recovery α} (h : own.Good) : own.forgetEnds.Good := h

/-- spec 069 FR9: also behind a change of the path, to a new one or back to one that was used before. -/
theorem good_changePath (own : Recovery α) (path size now : Nat) (initialRtt : Option Nat) (isSpurious : Bool) : (own.changePath path size now initialRtt isSpurious).Good :=
  rfl

/-- spec 069 FR9: a packet that goes out is counted when it is in flight on the path that is used (RFC 9002, B.4). -/
theorem good_sent {own : Recovery α} (h : own.Good) (space : NumberSpace) (packet : SentPacket α) : (own.sent space packet).Good := by
  have cons (packets : List (SentPacket α)) : bytesOf own.path (packet :: packets) = (if packet.in_flight && packet.path = own.path then packet.sent_bytes else 0) + bytesOf own.path packets := by
    simp only [bytesOf, List.filter_cons]
    split <;> simp
  unfold Good at h ⊢
  cases space <;> cases flies : (packet.in_flight && decide (packet.path = own.path)) <;>
    simp [sent, onTheWay, PerSpace.modify, PerSpace.set, PerSpace.get, cons, flies, Congestion.sent] at h ⊢ <;> omega

theorem congested_bytes (own : Congestion) (sentAt now : Nat) : (own.congested sentAt now).bytes_in_flight = own.bytes_in_flight := by
  unfold Congestion.congested; split <;> rfl

theorem acked_bytes (own : Congestion) (bytes sentAt : Nat) (isLimited : Bool) : (own.acked bytes sentAt isLimited).bytes_in_flight = own.bytes_in_flight - bytes := by
  unfold Congestion.acked
  simp only
  split
  · rfl
  · split <;> rfl

theorem onLost_bytes (own : Recovery α) (space : NumberSpace) (lost : List (SentPacket α)) (now : Nat) :
    (own.onLost space lost now).congestion.bytes_in_flight = own.congestion.bytes_in_flight - bytesOf own.path lost ∧
      (own.onLost space lost now).spaces = own.spaces ∧ (own.onLost space lost now).path = own.path := by
  have gone (last : Option Nat) (bytes : Nat) :
      (last.elim (own.congestion.gone bytes) ((own.congestion.gone bytes).congested · now)).bytes_in_flight = own.congestion.bytes_in_flight - bytes := by
    cases last with
    | none => rfl
    | some last => exact congested_bytes _ _ _
  unfold onLost
  simp only
  split
  · exact ⟨gone _ _, rfl, rfl⟩
  · exact ⟨gone _ _, rfl, rfl⟩

theorem detect_bytes (own : Recovery α) (space : NumberSpace) (now path : Nat) :
    bytesOf path (own.detect space now).1 + bytesOf path (own.detect space now).2.sent_packets = bytesOf path (own.spaces.get space).sent_packets := by
  unfold detect
  cases is : (own.spaces.get space).largest_acked_packet with
  | none => simp [bytesOf, is]
  | some largest => simp only [is]; exact bytesOf_partition _ _ _

/-- The controller counts the packets on their way, and `more` bytes that are acknowledged and not yet taken off. -/
theorem giveUp_bytes (own : Recovery α) (space : NumberSpace) (now more : Nat) (h : own.congestion.bytes_in_flight = own.onTheWay + more) :
    (own.giveUp space now).2.congestion.bytes_in_flight = (own.giveUp space now).2.onTheWay + more ∧ (own.giveUp space now).2.path = own.path := by
  have parts := own.detect_bytes space now own.path
  have changed := own.onTheWay_set space (own.detect space now).2
  obtain ⟨bytes, spaces, path⟩ := onLost_bytes { own with spaces := own.spaces.set space (own.detect space now).2 } space (own.detect space now).1 now
  refine ⟨?_, path⟩
  simp only [giveUp]
  rw [bytes]
  have same : ({ own with spaces := own.spaces.set space (own.detect space now).2 }.onLost space (own.detect space now).1 now).onTheWay =
      { own with spaces := own.spaces.set space (own.detect space now).2 }.onTheWay := by
    simp only [onTheWay, spaces, path]
  rw [same]
  simp only at changed ⊢
  omega

theorem acked_all (packets : List (SentPacket α)) (congestion : Congestion) (isLimited : Bool) :
    (packets.foldl (fun congestion packet => congestion.acked packet.sent_bytes packet.time_sent isLimited) congestion).bytes_in_flight =
      congestion.bytes_in_flight - (packets.map (·.sent_bytes)).sum := by
  induction packets generalizing congestion with
  | nil => simp
  | cons packet rest ih => rw [List.foldl_cons, ih, acked_bytes, List.map_cons, List.sum_cons]; omega

/-- Packets that are in flight on the path, as `acknowledge` takes them off: the same ones in the other order. -/
theorem bytesOf_here (path : Nat) (packets : List (SentPacket α)) :
    (((packets.filter (·.path = path)).filter (·.in_flight)).map (·.sent_bytes)).sum = bytesOf path packets := by
  rw [List.filter_filter]
  rfl

theorem learn_bytes (own : Recovery α) (space : NumberSpace) (acked : List (SentPacket α)) (largest : Nat) (isNewest : Bool) (ack_delay : Nat) (counts : Option EcnCount) (receivedAt now : Nat) :
    let next := own.learn space acked largest isNewest ack_delay counts receivedAt now
    next.congestion.bytes_in_flight = own.congestion.bytes_in_flight ∧ next.spaces = own.spaces ∧ next.path = own.path := by
  refine ⟨?_, rfl, rfl⟩
  simp only [learn]
  split
  · exact congested_bytes _ _ _
  · rfl

/-- spec 069 FR9: whatever is acknowledged, the controller counts just the bytes of the packets that are still on their way (RFC 9002, B.2). -/
theorem good_acknowledge {own : Recovery α} (h : own.Good) (space : NumberSpace) (largest : Nat) (has : Nat → Bool) (ack_delay : Nat) (counts : Option EcnCount) (receivedAt now : Nat) :
    (own.acknowledge space largest has ack_delay counts receivedAt now).2.Good := by
  -- What was given up is not on its way any more, so nobody counts it.
  have h : (own.takeLate space has).2.Good := by
    have changed := own.onTheWay_set space { own.spaces.get space with givenUp := ((own.spaces.get space).givenUp.partition fun (_, packet) => has packet.packet_number).2 }
    unfold Good at h ⊢
    simp only [takeLate] at changed ⊢
    omega
  unfold acknowledge
  simp only
  generalize ((own.spaces.get space).largest_acked_packet).all (· < largest) = isNewest
  generalize (own.takeLate space has).2 = own at h ⊢
  -- What was taken out was on its way, and is counted until `credit`.
  have taken : own.congestion.bytes_in_flight = (own.takeAcked space largest has).2.onTheWay + bytesOf own.path (own.takeAcked space largest has).1 := by
    have parts := bytesOf_partition own.path (own.spaces.get space).sent_packets fun packet => has packet.packet_number
    have changed := own.onTheWay_set space
      { own.spaces.get space with
        sent_packets := ((own.spaces.get space).sent_packets.partition fun packet => has packet.packet_number).2
        largest_acked_packet := some (max largest ((own.spaces.get space).largest_acked_packet.getD 0)) }
    unfold Good at h
    simp only [takeAcked] at changed ⊢
    omega
  have same : (own.takeAcked space largest has).2.congestion = own.congestion ∧ (own.takeAcked space largest has).2.path = own.path := ⟨rfl, rfl⟩
  generalize own.takeAcked space largest has = both at taken same ⊢
  obtain ⟨acked, next⟩ := both
  obtain ⟨congestion, path⟩ := same
  simp only at taken congestion path ⊢
  split
  · rename_i none
    have : acked = [] := List.isEmpty_iff.mp none
    subst this
    unfold Good
    rw [congestion, taken]
    simp [bytesOf]
  · apply good_arm
    apply good_forgetEnds
    have learned := next.learn_bytes space acked largest isNewest ack_delay counts receivedAt now
    generalize next.learn space acked largest isNewest ack_delay counts receivedAt now = own' at learned ⊢
    obtain ⟨bytes, spaces, path'⟩ := learned
    have still : own'.congestion.bytes_in_flight = own'.onTheWay + bytesOf own.path acked := by
      rw [bytes, congestion, taken]
      simp only [onTheWay, spaces, path', path]
    obtain ⟨after, path''⟩ := own'.giveUp_bytes space now _ still
    generalize (own'.giveUp space now).2 = last at after path'' ⊢
    have credited : (last.credit acked).onTheWay = last.onTheWay := rfl
    unfold Good
    rw [credited]
    simp only [credit]
    rw [acked_all, bytesOf_here, after, path'', path', path]
    omega

/-- spec 069 FR9: and the same when the timer goes off. -/
theorem good_expire {own : Recovery α} (h : own.Good) (now : Nat) : (own.expire now).2.Good := by
  unfold expire
  split
  · exact h
  · split
    · rename_i space _
      exact good_arm (good_forgetEnds (own.giveUp_bytes space now 0 h).1) now
    · split <;> exact h

/-- spec 069 FR9: packets that nobody will acknowledge are no longer counted, and those that stay are (RFC 9002, 6.4). -/
theorem good_drop {own : Recovery α} (h : own.Good) (space : NumberSpace) (isGone : SentPacket α → Bool) : (own.drop space isGone).2.Good := by
  have parts := bytesOf_partition own.path (own.spaces.get space).sent_packets isGone
  have changed := own.onTheWay_set space { own.spaces.get space with sent_packets := ((own.spaces.get space).sent_packets.partition isGone).2 }
  unfold Good at h ⊢
  show own.congestion.bytes_in_flight - bytesOf own.path ((own.spaces.get space).sent_packets.partition isGone).1 =
    { own with spaces := own.spaces.set space { own.spaces.get space with sent_packets := ((own.spaces.get space).sent_packets.partition isGone).2 } }.onTheWay
  simp only at changed ⊢
  omega

/-- spec 069 FR9: a probe never marks a packet as lost: what is on its way stays so, and the window too (RFC 9002, 6.2). -/
theorem probe_loses_nothing {own : Recovery α} {now : Nat} {space : NumberSpace} (is : (own.expire now).1 = .probe space) :
    (own.expire now).2.spaces = own.spaces ∧ (own.expire now).2.congestion = own.congestion := by
  unfold expire at is ⊢
  by_cases early : own.loss_detection_timer.all (now < ·)
  · simp [early] at is
  · cases lost : own.lossTime with
    | some one => simp [early, lost] at is
    | none =>
      cases next : own.probeTime now with
      | none => simp [early, lost, next] at is
      | some one => simp [early, arm]

end Recovery

end Net.Quic
