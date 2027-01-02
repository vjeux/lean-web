import Net.Quic.FrameRules
import Net.Quic.PacketNumber
import Net.Quic.Recovery

/-!
# Tests of QUIC's recovery

What RFC 9002 prints, step by step, and each of its rules about round trips, losses, the timer and congestion. Times are microseconds.
-/

namespace Net.Test.QuicRecovery

open Net.Quic

/-- A packet whose frames have to be acknowledged, of 1,200 bytes. -/
def packet (number time : Nat) (bytes : Nat := 1200) : SentPacket Unit :=
  { packet_number := number, ack_eliciting := true, in_flight := true, sent_bytes := bytes, time_sent := time, carried := () }

def sentAt (own : Recovery Unit) (number time : Nat) (space : NumberSpace := .application) : Recovery Unit :=
  (own.sent space (packet number time)).arm time

/-- An acknowledgment of some numbers. -/
def ackAt (own : Recovery Unit) (numbers : List Nat) (time : Nat) (space : NumberSpace := .application) (delay : Nat := 0) : List Nat × Recovery Unit :=
  let (found, own) := own.acknowledge space (numbers.max?.getD 0) numbers.contains delay none time time
  ((found.lost.map (·.packet_number)).reverse, own)

/-- A connection whose handshake is confirmed, and one that knows a round trip of 20 ms as well. -/
def confirmed : Recovery Unit := { Recovery.start with isConfirmed := true, hasHandshakeKeys := true, isHandshakeAcked := true }
def known : RoundTrips := { latest_rtt := 20000, smoothed_rtt := 20000, rttvar := 0, min_rtt := 20000, first_rtt_sample := some 0 }

/-! ## Round trips -/

/-- spec 069 FR9: the first sample starts anew, and each later one counts for an eighth, the variation for a quarter and before the average changes (RFC 9002, 5.3 and its erratum 7539). A delay of the peer is taken off when it leaves something
plausible, and once the handshake is confirmed no more of it than was promised. -/
theorem samples_of_round_trips :
    let first := RoundTrips.start.sample 7 100000 50000 25000 true
    let next (latest delay : Nat) (isConfirmed : Bool) :=
      let own := first.sample 8 latest delay 25000 isConfirmed
      (own.min_rtt, own.rttvar, own.smoothed_rtt, own.latest_rtt)
    RoundTrips.start = { smoothed_rtt := 333000, rttvar := 166500 } ∧
    first = { latest_rtt := 100000, smoothed_rtt := 100000, rttvar := 50000, min_rtt := 100000, first_rtt_sample := some 7 } ∧
    next 140000 20000 true = (100000, 42500, 102500, 140000) ∧
    next 110000 20000 true = (100000, 40000, 101250, 110000) ∧
    next 200000 60000 true = (100000, 56250, 109375, 200000) ∧ next 200000 60000 false = (100000, 47500, 105000, 200000) ∧
    next 60000 0 true = (60000, 47500, 95000, 60000) ∧ (first.sample 8 60000 0 0 true).forget.min_rtt = 60000 := by
  decide +kernel

/-- spec 069 FR9: when there is a sample: only when the largest number is new and one of the new ones had to be acknowledged, and of an Initial packet the delay counts for nothing (RFC 9002, 5.1; RFC 9002, 5.3). -/
def acknowledgments_with_a_sample : Bool :=
  let own := sentAt (sentAt (sentAt Recovery.start 0 0) 1 1000) 2 2000
  let quiet (number : Nat) : SentPacket Unit := { packet number 3000 with ack_eliciting := false, in_flight := false }
  let latest (own : Recovery Unit) := own.rtt.latest_rtt
  let behind := (ackAt own [2] 50000).2
  latest behind == 48000 && latest (ackAt behind [0, 1, 2] 90000).2 == 48000 && latest (ackAt (own.sent .application (quiet 3)) [3] 50000).2 == 0 &&
  latest (ackAt (own.sent .application (quiet 3)) [2, 3] 50000).2 == 47000 && (ackAt own [2] 50000 .application 9000).2.rtt.smoothed_rtt == 48000 &&
  ((ackAt (sentAt { confirmed with rtt := known } 0 0 .initial) [0] 30000 .initial 9000).2.rtt.smoothed_rtt, (ackAt (sentAt { confirmed with rtt := known } 0 0) [0] 30000 .application 9000).2.rtt.smoothed_rtt)
    == (21250, 20125)

#guard acknowledgments_with_a_sample

/-! ## Losses -/

/-- spec 069 FR9: a packet is lost three numbers before an acknowledged one, or 9/8 of a round trip after it was sent when a later one came, and the timer waits for that (RFC 9002, 6.1). One behind the largest acknowledged number is none of
them, however old it is. -/
def packets_that_are_lost : Bool :=
  let own := (List.range 6).foldl (fun own number => sentAt own number (1000 * number)) { confirmed with rtt := known }
  let (lost, own) := ackAt own [4] 24000
  -- 20,000 stays the round trip, so that it is 22,500 behind the sending of 2 and 3.
  let early := own.expire 24499
  let (first, own) := own.expire 24500
  let (second, own) := own.expire 25500
  let names : Recovery.Expired Unit → Option (List Nat)
    | .lost _ all => some (all.map (·.packet_number))
    | _ => none
  lost == [0, 1] && own.congestion.bytes_in_flight == 1200 && (early.1 matches .nothing) && names first == some [2] && names second == some [3] &&
  ((own.spaces.application).sent_packets.map (·.packet_number)) == [5] && (ackAt own [4, 5] 900000).1 == []

#guard packets_that_are_lost

/-- spec 069 FR9: the example of RFC 9002, 7.6.3: "Packets 2 through 8 are declared lost when the acknowledgment for packet 9 is received at "t = 12.2"", and "the network is considered to have experienced persistent congestion". A unit of time is
100,000 microseconds here, and the round trips are those that it assumes, with a sample before all of this. With a promise of more delay the same losses are not over so long a time, and neither are they when one packet between came. The window is the smallest one then, and a
packet more, for the acknowledged one counts behind the lost ones (RFC 9002, A.7). -/
def persistent_congestion_of_rfc9002 : Bool :=
  let at' (tenths : Nat) := 1000000 + 10000 * tenths
  let run (promised : Nat) (also : List Nat) :=
    let (_, own) := ackAt (sentAt (sentAt { confirmed with rtt := known, max_ack_delay := promised } 1 (at' 0)) 2 (at' 10)) [1] (at' 12)
    let own := [(3, 20), (4, 30), (5, 40), (6, 50), (7, 60), (8, 80), (9, 120)].foldl (fun own (number, time) => sentAt own number (at' time)) { own with rtt := known }
    let before := own.persistentDuration
    let (lost, own) := ackAt own (9 :: also) (at' 122)
    (before, lost, own.congestion.congestion_window, own.rtt.min_rtt)
  run 179000 [] == (600000, [2, 3, 4, 5, 6, 7, 8], 3600, 20000) && run 213000 [] == (702000, [2, 3, 4, 5, 6, 7, 8], 6600, 20000) &&
  run 179000 [5] == (600000, [2, 3, 4, 6, 7, 8], 6600, 20000)

#guard persistent_congestion_of_rfc9002

/-- spec 069 FR9: losses of packets that the peer may have had no keys for count for nothing until one of their space was acknowledged, and all that were sent behind that one do (RFC 9002, 7.4). Without that choice each loss counts. -/
def losses_before_there_were_keys : Bool :=
  let window (ignores : Bool) (numbers : List Nat) :=
    let choices : RecoveryChoices := { ignoresEarlyLosses := ignores }
    let own := (List.range 10).foldl (fun own number => sentAt own number (1000 * number)) ({ Recovery.start choices with rtt := known } : Recovery Unit)
    (numbers.foldl (fun own number => (ackAt own [number] 10000).2) own).congestion.ssthresh
  -- Behind 8 packets up to 5 are lost, and behind 9 also 6, which went out after the first one that came.
  window true [5] == none && (window false [5]).isSome && window true [5, 8] == none && (window true [5, 9]).isSome

#guard losses_before_there_were_keys

/-! ## The timer -/

/-- spec 069 FR9: when the next probe goes out, in the first space that waits for something, twice as long each time; the delay of the peer counts only in the last space, which has no probe before the handshake is confirmed; and a client
that doesn't know whether the server may send has one also when nothing is on its way (RFC 9002, 6.2.1; RFC 9002, 6.2.2.1). -/
def times_of_probes : Bool :=
  let begun : Recovery Unit := { Recovery.start with rtt := known }
  let probe (own : Recovery Unit) := ((own.arm 5000).loss_detection_timer, (own.probeTime 5000).map (·.2))
  let (i, h, a) := (NumberSpace.initial, NumberSpace.handshake, NumberSpace.application)
  -- 20,000 and the least variation, 1,000: 21,000 behind the last packet that has to be acknowledged.
  probe (sentAt begun 0 1000 i) == (some 22000, some i) && probe (sentAt (sentAt begun 0 1000 i) 0 400 h) == (some 21400, some h) &&
  probe (sentAt (sentAt begun 0 1000 i) 0 400 a) == (some 22000, some i) && probe (sentAt begun 0 1000 a) == (none, none) &&
  probe (sentAt { begun with isConfirmed := true } 0 1000 a) == (some 47000, some a) &&
  probe begun == (some 26000, some i) && probe { begun with hasHandshakeKeys := true } == (some 26000, some h) && probe { begun with isHandshakeAcked := true } == (none, none) &&
  probe { begun with isServer := true } == (none, none) &&
  (let (first, own) := (sentAt begun 0 1000 i).expire 22000
   let (second, own) := own.expire 43000
   (first matches .probe .initial) && (second matches .probe .initial) && own.pto_count == 2 && own.loss_detection_timer == some 85000 && own.congestion.bytes_in_flight == 1200 &&
   -- An acknowledgment of an Initial packet says nothing of the server's view of the client, and one of a Handshake packet does.
   (ackAt own [0] 50000 i).2.pto_count == 2 && (ackAt (sentAt own 0 44000 h) [0] 50000 h).2.pto_count == 0 &&
   (own.discard i 50000).pto_count == 0 && (own.discard i 50000).congestion.bytes_in_flight == 0)

#guard times_of_probes

/-- spec 069 FR9: a Retry packet begins all anew, with a round trip that it may have shown, and another path has round trips and a window of its own, while the packets of the old one stay (RFC 9002, 6.3; RFC 9002, 5.3; RFC 9002, 7). -/
def beginnings_of_recovery : Bool :=
  let own := sentAt (ackAt (sentAt { confirmed with rtt := known } 0 0) [0] 20000).2 1 30000
  let again := own.restart 40000 (some 70000)
  let moved := own.changePath 1 1300 40000
  let late := (ackAt (moved.sent .application { packet 2 41000 with path := 1 }) [1] 60000).2
  again.rtt == .start 70000 && again.congestion.bytes_in_flight == 0 && (again.spaces.application).sent_packets.isEmpty && again.pto_count == 0 &&
  moved.rtt == .start && moved.congestion.congestion_window == 13000 && moved.congestion.bytes_in_flight == 0 && (moved.spaces.application).sent_packets.length == 1 &&
  late.rtt == .start && late.congestion.bytes_in_flight == 1200 && late.congestion.congestion_window == 13000

#guard beginnings_of_recovery

/-- spec 069 FR9: back from a place where nobody has answered, the round trips and the window of the path before count again, less what came of it meanwhile, also from a second such place; where the peer had really moved, or where a stack doesn't want that, all begins anew (RFC 9000, 9.3 and 9.4). -/
def paths_that_are_known : Bool :=
  let own := sentAt (sentAt (ackAt (sentAt { confirmed with rtt := known } 0 0) [0] 20000).2 1 30000) 2 30000
  let moved := (own.changePath 1 1200 40000).sent .application { packet 3 41000 with path := 1 }
  let heard := (ackAt moved [1] 60000).2
  let back (isSpurious : Bool) (own : Recovery Unit := heard) := own.changePath 0 1200 70000 none isSpurious
  let again := back true
  own.congestion.congestion_window == 13200 && own.congestion.bytes_in_flight == 2400 &&
  again.rtt == own.rtt && again.congestion.congestion_window == 13200 && again.congestion.bytes_in_flight == 1200 && again.pto_count == 0 &&
    again.left.map (·.1) == some 0 && (back true (heard.changePath 2 1200 65000 none true)).rtt == own.rtt && (heard.changePath 2 1200 65000 none true).rtt == .start && (back false).left.map (·.1) == some 1 &&
  [back false, back true { heard with choices := { heard.choices with remembersPaths := false } }].all fun own =>
    own.rtt == .start && own.congestion.congestion_window == 12000 && own.congestion.bytes_in_flight == 1200

#guard paths_that_are_known

/-! ## Congestion -/

/-- spec 069 FR9: the window of a new connection, for datagrams of 1,200, 1,472, 1,500 and 9,000 bytes: "ten times the maximum datagram size (max_datagram_size), while limiting the window to the larger of 14,720 bytes or twice the maximum datagram
size" (see RFC 9002, 7.2). -/
theorem windows_of_new_connections :
    [1200, 1472, 1500, 9000].map (Congestion.initialWindow {}) = [12000, 14720, 14720, 18000] ∧
    (Congestion.start {} 1400).resize 1200 false = { Congestion.start {} 1200 with bucket := 14000 } ∧
    ((Congestion.start {} 1400).resize 1500 true).congestion_window = 14720 ∧
    ({ Congestion.start {} 1400 with congestion_window := 50000 }.resize 1300 true).congestion_window = 50000 := by
  decide +kernel

/-- spec 069 FR9: slow start, a loss, recovery, and congestion avoidance, as the first figure of RFC 9002, 7.3 has them, and slow start again behind persistent congestion; with the numbers of NewReno (RFC 9002, B.5; RFC 9002, B.6). -/
theorem states_of_congestion :
    let own := (Congestion.start {} 1000).sent 4000
    let grown := own.acked 1000 5 false
    let lost := (grown.gone 1000).congested 6 10
    let again := (lost.congested 7 11).congested 10 12
    let still := lost.acked 500 10 false
    let avoiding := (lost.acked 500 11 false)
    own.state 5 = .slowStart ∧ grown.congestion_window = 11000 ∧ grown.bytes_in_flight = 3000 ∧ (own.acked 1000 5 true).congestion_window = 10000 ∧
    lost.state 10 = .recovery ∧ lost.state 11 = .avoidance ∧ lost.congestion_window = 5500 ∧ lost.ssthresh = some 5500 ∧ lost.bytes_in_flight = 2000 ∧
    again = lost ∧ still.congestion_window = 5500 ∧ avoiding.congestion_window = 5500 + 1000 * 500 / 5500 ∧
    (lost.congested 11 12).congestion_window = 2750 ∧ ((lost.congested 11 12).congested 13 14).congestion_window = 2000 ∧
    (lost.collapse.congestion_window, lost.collapse.state 1) = (2000, .slowStart) := by
  decide +kernel

/-- spec 069 FR9: what may go out: as much as the window has room for, one packet more when the window got smaller, and a probe always (RFC 9002, 7; RFC 9002, 7.3.2; RFC 9002, 7.5), at 5/4 of a window in each round trip and no more than a first window at
once (RFC 9002, 7.7). -/
theorem packets_that_may_go_out :
    let full := (Congestion.start {} 1000).sent 9500
    let lost := full.congested 0 1
    (full.canSend 500, full.canSend 501, full.canSend 501 true) = (true, false, true) ∧ (lost.canSend 1000, (lost.sent 1000).canSend 1) = (true, false) ∧
    full.releaseAt 100000 500 0 = 0 ∧ full.releaseAt 100000 1500 0 = 8001 ∧ (full.fill 100000 8000).bucket = 1500 ∧ (full.fill 100000 1000000).bucket = 10000 ∧
    (full.fill 100000 1).filledAt = 0 ∧ ({ full with choices := { pace := none } }.releaseAt 100000 9000 0) = 0 := by
  decide +kernel

/-! ## Marks -/

/-- spec 069 FR9: a path is tried with ten marked packets, and then knows marks, or not: when the counts are missing, are too small, or say more than was sent; when all marked packets were lost, or all came back marked (RFC 9000, A.4; RFC 9000, 13.4.2.1). A frame that
isn't newer says nothing. -/
theorem marks_of_a_path :
    let sent (count : Nat) (own : Ecn) := (List.range count).foldl (fun own _ => own.send .application own.next) own
    let tried := sent 10 {}
    let hear (acked : Nat) (ect0 ect1 ce : Nat) (isNewest : Bool := true) := (tried.hear .application (List.replicate acked .ect0) (some { ect0, ect1, ce }) isNewest)
    (sent 9 {}).next = .ect0 ∧ tried.state = .unknown ∧ tried.next = .notEct ∧ tried.marked = 10 ∧ (sent 3 tried).marked = 10 ∧
    (hear 4 4 0 0).1.state = .capable ∧ (hear 4 4 0 0).1.next = .ect0 ∧ (hear 4 3 0 1).1.state = .capable ∧ (hear 4 3 0 1).2 ∧ !(hear 4 4 0 0).2 ∧
    (hear 4 3 0 0).1.state = .failed ∧ (hear 4 4 1 0).1.state = .failed ∧ (hear 4 11 0 0).1.state = .failed ∧ (tried.hear .application [.ect0] none true).1.state = .failed ∧
    (tried.hear .application [.notEct] none true).1.state = .unknown ∧ (hear 4 3 0 0 false).1 = tried ∧ (hear 10 0 0 10).1.state = .failed ∧
    ((List.range 9).foldl (fun own _ => own.lose .ect0) tried).state = .unknown ∧ ((List.range 10).foldl (fun own _ => own.lose .ect0) tried).state = .failed ∧
    (hear 4 3 0 0).1.test.state = .testing ∧ ({ choices := { isUsed := false } } : Ecn).next = .notEct := by
  decide +kernel

/-- spec 069 FR9: one more mark of a router is a sign of congestion like a loss, and only the first time that it is reported (RFC 9002, B.7). -/
def marks_and_congestion : Bool :=
  let own := (List.range 12).foldl (fun own number => (own.sent .application { packet number (1000 * number) with codepoint := own.ecn.next }).arm (1000 * number)) { confirmed with rtt := known }
  let hear (own : Recovery Unit) (number : Nat) (ce : Nat) := (own.acknowledge .application number (· ≤ number) 0 (some { ect0 := number + 1 - ce, ce }) (21000 + 1000 * number) (21000 + 1000 * number)).2
  let first := hear own 3 0
  let second := hear first 5 1
  first.congestion.ssthresh == none && first.ecn.state == .capable && second.congestion.congestion_window == 8400 && (hear second 7 1).congestion.ssthresh == some 8400 &&
  (hear second 7 1).ecn.counts.application == { ect0 := 7, ce := 1 }

#guard marks_and_congestion

/-! ## Numbers -/

/-- spec 069 FR9: "if an endpoint has received an acknowledgment for packet 0xabe8b3 and is sending a packet with a number of 0xac5c02, there are 29,519 (0x734f) outstanding packet numbers", which needs 16 bits, and "sending a packet with a number of 0xace8fe uses
the 24-bit encoding" (see RFC 9000, A.2). "[I]f the highest successfully authenticated packet had a packet number of 0xa82f30ea, then a packet containing a 16-bit value of 0x9b32 will be decoded as 0xa82f9b32" (see RFC 9000, A.3). And the first numbers of a space, one
that takes twice as large a range and not more, and one for which 4 bytes are too few. -/
theorem numbers_of_packets :
    packetNumberSize 0xac5c02 (some 0xabe8b3) = some 2 ∧ packetNumberSize 0xace8fe (some 0xabe8b3) = some 3 ∧ decodePacketNumber (some 0xa82f30ea) 0x9b32 2 = 0xa82f9b32 ∧
    [0, 126, 127, 2 ^ 31 - 2, 2 ^ 31 - 1].map (packetNumberSize · none) = [some 1, some 1, some 2, some 4, none] ∧ packetNumberSize 228 (some 100) = some 2 ∧
    decodePacketNumber none 200 1 = 200 ∧ decodePacketNumber (some 300) 10 1 = 266 ∧ decodePacketNumber (some 510) 1 1 = 513 ∧ decodePacketNumber (some (2 ^ 62 - 2)) 0 1 = 2 ^ 62 - 256 := by
  decide +kernel

end Net.Test.QuicRecovery
