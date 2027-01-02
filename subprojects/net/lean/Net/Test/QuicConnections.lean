import Net.Test.QuicConnection

/-!
# What a connection of QUIC does when it isn't left alone

Other versions, a Retry packet, a network that loses, doubles and changes datagrams, tickets with early data, other paths, new keys, and the ends of a connection.
-/

namespace Net.Test.QuicConnections

open Net.Quic Net.Test.QuicConnection

open Compression (hex)

/-- A question of this size that is answered with the same bytes, `after` a time, and both ends at `until'`. -/
def asks (ways : Ways) (size : Nat := 20000) (after : Nat := 200000) (until' : Nat := 20000000) (own : World) : World :=
  ((own.run ways after).ask (data size)).run ways until'

/-- Whether both have all of that, and nothing else happened than what belongs to a connection. -/
def isWell (size : Nat) (own : World) : Bool :=
  own.shown == (["complete", "confirmed"], ["complete", "confirmed"]) && own.got true 0 == some (data size) && own.got false 0 == some (data size) && own.client.streams.all.isEmpty && own.server.any (·.streams.all.isEmpty)

/-! ## Suites -/

/-- spec 069 FR9: whole connections with each suite of QUIC, which both ends have for themselves, and none with the one whose tag is short: no client offers it there, and a server passes over it in a ClientHello and takes another one (RFC 9001, 5.3). -/
def suites_of_connections : Bool :=
  let of (suites : List Tls.CipherSuite) : Option Bool := do
    let ways : Ways := { service := { suites } }
    let own ← begin ways {} .one { offer with suites }
    return isWell 20000 (asks ways (own := own))
  let names (suites : List Tls.CipherSuite) : Option (List String × Option Nat) := do
    let ways : Ways := { service := { suites := [.TLS_AES_256_GCM_SHA384] } }
    let own := (← begin ways {} .one { offer with suites }).run ways 1000000
    return (own.shown.1, own.client.handshake.application.map (·.write.suite.mostPackets))
  [Tls.CipherSuite.TLS_AES_128_GCM_SHA256, .TLS_AES_256_GCM_SHA384, .TLS_CHACHA20_POLY1305_SHA256, .TLS_AES_128_CCM_SHA256].all (fun suite => of [suite] == some true) &&
    of [.TLS_AES_128_CCM_8_SHA256] == none && of [.TLS_AES_128_CCM_SHA256, .TLS_AES_128_CCM_8_SHA256] == none && names [.TLS_AES_128_CCM_SHA256, .TLS_AES_256_GCM_SHA384] == some (["complete", "confirmed"], some (2 ^ 23))

#guard suites_of_connections

/-! ## Versions -/

/-- spec 069 FR9: a client that begins with version 1 and speaks version 2 too: a server that speaks both goes on with the one that it likes best, and both have that; a server with version 1 alone stays there; and the other way round (RFC 9368, 2.3; RFC 9369, 4.1). -/
def versions_of_connections : Bool :=
  let of (ours theirs : List Version) (first : Version) : Option (Nat × Option Nat × Bool) := do
    let ways : Ways := { choices := { versions := ours } }
    let own ← begin ways {} first
    let own := asks { ways with choices := { versions := theirs } } 100 200000 1000000 own
    return (own.client.handshake.version.number, own.server.map (·.handshake.version.number), isWell 100 own)
  let (v1, v2) := (Version.one.number, Version.two.number)
  of [.one, .two] [.two, .one] .one == some (v2, some v2, true) && of [.two, .one] [.one, .two] .one == some (v1, some v1, true) && of [.two, .one] [.one] .one == some (v1, some v1, true) &&
    of [.one] [.two, .one] .one == some (v1, some v1, true) && of [.two, .one] [.one, .two] .two == some (v1, some v1, true) && of [.two] [.two] .two == some (v2, some v2, true)

#guard versions_of_connections

/-- spec 069 FR9: a server that does not speak the client's version says which ones it speaks: the connection ends with the one to begin again with, or with none; and when a packet of the server has come, nobody listens to that any more (RFC 9000, 6.2; RFC 9368, 2.1). -/
def connections_end_for_a_version : Bool :=
  let says (versions : List Nat) : Bytes := ((VersionNegotiationPacket.codec.write { unused := 0, destination_connection_id := toClient, source_connection_id := toServer, supported_version := versions }).toOption).getD .empty
  let after (ways : Ways) (versions : List Nat) := (begin ways).map fun own => ((own.client.receive (says versions) 0 .notEct 5).2.filterMap short)
  let both : Ways := { choices := { versions := [.one, .two] } }
  after both [0x6b3343cf] == some ["ended version 1798521807"] && after {} [0x6b3343cf] == some ["ended no version"] && after both [1, 0x6b3343cf] == some [] && after both [0x0a0a0a0a] == some ["ended no version"] &&
    ((begin both).map fun own => ((own.run both 20000).client.receive (says [0x6b3343cf]) 0 .notEct 20001).2.filterMap short) == some []

#guard connections_end_for_a_version

/-! ## Retry -/

/-- The server asks for a token first. -/
def withRetry (own : World) (ways : Ways) (source token : Bytes) (isWrong : Bool := false) : World :=
  let own := own.flush ways false 5
  let packet := (retryBytes .one (if isWrong then source else toServer) toClient source token).getD .empty
  let (client, events) := own.client.receive packet 0 .notEct 20000
  { own with client, ours := own.ours ++ events, now := 20000, flying := [] }

/-- spec 069 FR9: after a Retry packet the client sends the same ClientHello again, with the token, to the ID that the packet came from, and a number that goes on; the server says both IDs in its parameters; and the first round trip is the one of the Retry packet (RFC 9000, 7.3, 8.1.2 and 17.2.5). -/
def connection_with_retry : Bool :=
  let ways : Ways := { original := some toServer }
  (begin.map fun own =>
    let own := withRetry own ways "retrying".toUTF8 "token".toUTF8
    let sent := own.flush ways false 5
    let packets := sent.flying.flatMap fun one => Outer.split one.bytes 8
    let done := asks ways 3000 400000 2000000 own
    own.client.token == "token".toUTF8 && own.client.recovery.rtt.smoothed_rtt == 20000 && packets.length == 1 &&
      packets.all (fun | .sealed packet => packet.token == "token".toUTF8 && packet.destination == "retrying".toUTF8 && packet.source == toClient && packet.bytes.size == 1200 | _ => false) &&
      own.client.numbers.initial == 1 && isWell 3000 done && done.client.theirParameters.any (fun own => own.retry_source_connection_id == some "retrying".toUTF8 && own.original_destination_connection_id == some toServer)).getD false

#guard connection_with_retry

/-- spec 069 FR9: what is passed over of Retry packets: one without a token, one from the ID that the client has chosen, one with a wrong tag, and each but the first (RFC 9000, 17.2.5.1 and 17.2.5.2). -/
def retries_that_are_passed_over : Bool :=
  let after (source token : Bytes) (isWrong : Bool := false) := begin.map fun own => (withRetry own {} source token isWrong).client.retrySource
  after "retrying".toUTF8 .empty == some none && after toServer "token".toUTF8 == some none && after "retrying".toUTF8 "token".toUTF8 true == some none && after "retrying".toUTF8 "token".toUTF8 == some (some "retrying".toUTF8) &&
    (begin.map fun own => (withRetry (withRetry own {} "retrying".toUTF8 "token".toUTF8) {} "again".toUTF8 "other".toUTF8).client.token) == some "token".toUTF8 &&
    -- Not once the server has answered.
    (begin.map fun own => (withRetry (own.run {} 20000) {} "retrying".toUTF8 "token".toUTF8).client.retrySource) == some none

#guard retries_that_are_passed_over

/-! ## Networks -/

/-- spec 069 FR9: whatever one datagram is lost, of each end, both have all data in the end (RFC 9000, 13.3; RFC 9002, 6). -/
def one_datagram_lost : Bool :=
  (List.range 12).all fun lost => [true, false].all fun isToServer =>
    let ways : Ways := { network := fun number toServer bytes => if number = lost && toServer == isToServer then [] else [(0, bytes)] }
    (begin.map fun own => isWell 3000 (asks ways 3000 5000000 20000000 own)).getD false

#guard one_datagram_lost

/-- A network that loses one datagram in `lost`, sends one in 7 twice, holds one in 5 back, and changes a bit in one of 9. -/
def rough (seed lost : Nat) (number : Nat) (toServer : Bool) (bytes : Bytes) : List (Nat × Bytes) :=
  let random := step (step (seed * 1000 + 2 * number + (if toServer then 1 else 0)))
  let pick (from' count : Nat) : Nat := random / 2 ^ from' % count
  let changed := if pick 20 9 = 0 && bytes.size ≠ 0 then bytes.set! (pick 30 bytes.size) (bytes[pick 30 bytes.size]! ^^^ 0x10) else bytes
  if pick 10 lost = 0 then [] else (if pick 40 5 = 0 then pick 5 40000 else 0, changed) :: if pick 50 7 = 0 then [(pick 6 90000, bytes)] else []

/-- spec 069 FR9: over a network that loses, doubles, swaps and changes datagrams both ends read in the end what the other one wrote, and no datagram that somebody has changed ends a connection (RFC 9000, 11 and 12.3; RFC 9001, 9.4). -/
def rough_networks : Bool :=
  (List.range 12).all fun seed =>
    let ways : Ways := { network := rough seed 6 }
    (begin.map fun own => isWell 9000 (asks ways 9000 8000000 25000000 own)).getD false

#guard rough_networks

/-- spec 069 FR9: a first packet that somebody has changed on its way, in the server's ID, in the client's, or in its frames, begins no connection, and the client's next one does (RFC 9000, 5.2.2). -/
def first_packets_that_were_changed : Bool :=
  [6, 13, 15, 300].all fun place =>
    let ways : Ways := { network := fun number toServer bytes => [(0, if toServer && number = 0 then Version.changeAt bytes place (· ^^^ 1) else bytes)] }
    (begin ways |>.map fun own => (own.run ways 20000).server.isNone && (own.run ways 10000000).shown == (["complete", "confirmed"], ["complete", "confirmed"])).getD false

#guard first_packets_that_were_changed

/-! ## Tickets and early data -/

/-- A connection that has a ticket of its server and a token for the next one. -/
def withTicket (isEarly : Bool := true) : Option (Tls13.PreShared × Parameters × World) := do
  let own := (← begin).run {} 200000
  let server ← own.server
  let (server, _) := (server.giveToken "next time".toUTF8).giveTicket "the ticket".toUTF8 77 3600 isEarly own.now
  let own := { own with server := some server }.run {} 400000
  let ticket ← own.ours.findSome? fun | .handshake (.ticket ticket) => some ticket | _ => none
  let parameters ← own.ours.findSome? fun | .parameters parameters => some parameters | _ => none
  guard (own.ours.any (· == .token "next time".toUTF8))
  return (ticket, parameters, own)

/-- spec 069 FR9: a server of QUIC tells TLS in milliseconds when keys begin: when it answers the client, whose first packet takes 10 ms here, or a round trip later with the client's signature (RFC 9846, 4.7.1). -/
def times_of_keys : Bool :=
  let signedAt (ways : Ways) : Option Nat := do
    let own := (← begin ways).run ways 300000
    match (← own.server).handshake.engine with | .server tls => if own.server.any (·.isConfirmed) then some tls.signedAt else none | _ => none
  signedAt {} == some 10 && signedAt { stock := fun _ => { TlsServer.stock with protocols := ["h3".toUTF8], wish := some {} }, own := some TlsServer.candidate } == some 30

#guard times_of_keys

/-- The server knows that ticket, and takes early data or not. -/
def knows (ticket : Tls13.PreShared) (isFresh : Bool) (protocol : String := "h3") : Ways :=
  { stock := fun _ => { TlsServer.stock with protocols := [protocol.toUTF8], known := [(0, ticket)], isFresh } }

/-- spec 069 FR9: with a ticket the question goes out in the client's first datagram, in a 0-RTT packet, and its answer is there after one round trip; a server that takes no early data gets it again in a 1-RTT packet from an application that asks again, with all streams as they were at the beginning (RFC 9001, 4.6; RFC 9000, 7.4.1). -/
def early_data : Bool :=
  (withTicket.bind fun (ticket, parameters, _) => do
    let before : Connection.Before := { psks := [(ticket, 1)], hasEarly := true, parameters := some parameters, token := "next time".toUTF8 }
    let own := (← begin {} before).ask (data 500)
    let first := own.flush {} false 5
    let kinds := first.flying.map fun one => (one.bytes.size, (Outer.split one.bytes 6).map fun | .sealed packet => some packet.kind | _ => none)
    let taken := own.run (knows ticket true) 1000000
    let refused := own.run (knows ticket false) 1000000
    let again := (refused.ask (data 500 9)).run (knows ticket false) 2000000
    return kinds == [(1200, [some .initial, some .zeroRtt])] && taken.shown == (["early true", "complete", "confirmed"], ["early true", "complete", "confirmed"]) && (own.run (knows ticket true) 20000).got false 0 == some (data 500) &&
      taken.got true 0 == some (data 500) && refused.shown == (["early false", "complete", "confirmed"], ["early false", "complete", "confirmed"]) && refused.got true 0 == none && again.got false 0 == some (data 500 9) &&
      again.client.recovery.congestion.bytes_in_flight == 0).getD false

#guard early_data

/-- spec 069 FR9: early data need a ticket that says 0xffffffff (RFC 9001, 4.6.1); and without the server's parameters of before no stream can be opened early, which the client says with a STREAMS_BLOCKED frame. -/
def early_data_that_may_not_be : Bool :=
  (withTicket false).any (fun (ticket, parameters, _) => ticket.mostEarly == 0 && (begin {} { psks := [(ticket, 1)], hasEarly := true, parameters := some parameters }).isNone && (begin {} { psks := [(ticket, 1)] }).any fun own =>
    (own.run (knows ticket true) 400000).shown == (["complete", "confirmed"], ["complete", "confirmed"])) &&
  (withTicket.bind fun (ticket, _, _) => do
    let own := (← begin {} { psks := [(ticket, 1)], hasEarly := true }).ask (data 500)
    let done := own.run (knows ticket true) 400000
    return own.client.streams.wantsBidi && own.client.streams.all.isEmpty && done.got true 0 == none && done.shown == (["early true", "complete", "confirmed"], ["early true", "complete", "confirmed"])).getD false

#guard early_data_that_may_not_be

/-! ## The handshake -/

/-- spec 069 FR9: both ends need a protocol of the application that both speak: a server without one says so, and a client ends the connection with the same error when the server has chosen none, or one that the client has not named (RFC 9001, 8.1). -/
def protocols_of_connections : Bool :=
  let after (protocols : List String) (names : List String := ["h3"]) : Option (List String × List String) :=
    let ways : Ways := { stock := fun _ => { TlsServer.stock with protocols := protocols.map (·.toUTF8) } }
    (begin ways {} .one { offer with protocols := names.map (·.toUTF8) }).map fun own => (own.run ways 1000000).shown
  let other (protocol : String) : Option Nat := do
    let own ← begin
    -- A server that says another protocol than the client has named.
    let own := { own with client := { own.client with handshake := { own.client.handshake with engine := match own.client.handshake.engine with | .client tls => .client { tls with offer := { tls.offer with protocols := [protocol.toUTF8] } } | engine => engine } } }
    (own.run {} 1000000).client.phase |> fun _ => (own.run {} 1000000).ours.findSome? fun | .ended (.ours code _ _) => some code | _ => none
  after ["h3"] == some (["complete", "confirmed"], ["complete", "confirmed"]) && after ["h2"] == some (["ended theirs 376 false"], ["ended ours 376 false"]) && after [] == some (["ended ours 376 false"], ["ended theirs 376 false"]) &&
    other "h3" == none && other "other" == some 0x178 && (begin {} {} .one { offer with protocols := [] }).isNone

#guard protocols_of_connections

/-- spec 069 FR9: how many bytes of the handshake wait for those before them: until it is complete as many as were said for that time, and behind it as many as else (RFC 9000, 7.5). -/
def bytes_of_handshakes_that_wait : Bool :=
  let ways : Ways := { choices := { handshake := { mostBuffered := 5000, mostInHandshake := 9000 } } }
  (begin ways |>.map fun own =>
    let hears (own : Handshake) (space : NumberSpace) (size : Nat) : Option Nat := match own.receive space ((own.streams.get space).pieces.start + 1) (data size) 1 with
      | .ok _ => none
      | .error why => some why
    let begun := own.client.handshake
    let done := (own.run ways 1000000).client.handshake
    done.isComplete && !begun.isComplete && [5001, 9000].all (fun size => (hears begun .initial size).isNone) && hears begun .initial 9001 == some ErrorCode.CRYPTO_BUFFER_EXCEEDED &&
      (hears done .application 5000).isNone && hears done .application 5001 == some ErrorCode.CRYPTO_BUFFER_EXCEEDED).getD false

#guard bytes_of_handshakes_that_wait

/-- spec 069 FR9: packets of the server that came before the client had their keys: what it says of their delay counts from when they came (RFC 9000, 13.2.5). -/
def packets_that_waited_for_keys : Bool :=
  -- The server's first datagram takes 30 ms longer than what it writes next, so that this overtakes its handshake.
  let ways : Ways := { network := fun number toServer bytes => [(if !toServer && number = 0 then 30000 else 0, bytes)] }
  (begin ways |>.map fun own =>
    let begun := (own.run ways 10000).flush ways true 60
    let wrote := { begun with server := begun.server.map fun (own : Connection) => let (id, own) := own.openStream true; own.write (id.getD 99) (data 50) true }
    let early := wrote.run ways 20000
    let done := early.run ways 50000
    !early.client.handshake.isComplete && early.client.stored.map (fun (one : Stored) => one.receivedAt) == [20000] && done.client.handshake.isComplete && done.client.stored.isEmpty &&
      done.got false 3 == some (data 50) && done.client.arrived.application.largest.map (·.2) == some 20000).getD false

#guard packets_that_waited_for_keys

/-! ## Paths -/

/-- spec 069 FR9: a client comes from another place without knowing it: the server sends there, asks both places, and both ends go on; and until the answer it sends at most three times what came, so that its first question there is a small datagram, and a second one of 1,200 bytes follows (RFC 9000, 8.2.1 and 9.3). -/
def client_that_was_moved : Bool :=
  (begin.map fun own =>
    let own := (own.run {} 300000).ask (data 100)
    let ways : Ways := { rebinds := some 1 }
    let done := own.run ways 3000000
    let more := (done.ask (data 30000)).run ways 9000000
    done.shown == (["complete", "confirmed"], ["complete", "confirmed", "moved 1", "path 0 true", "path 1 true", "path 1 true"]) && done.got false 0 == some (data 100) &&
      done.server.any (fun own => own.paths.active == 1 && own.paths.now.room.isNone && own.paths.before == some 0) && more.shown == done.shown &&
      more.got false 4 == some (data 30000)).getD false

#guard client_that_was_moved

/-- All that happens until the server is as is asked for, or up to a time. -/
def World.turns (own : World) (isThere : Connection → Bool) (ways : Ways) (until' : Nat) : (fuel : Nat := 2000) → World
  | 0 => own
  | fuel + 1 => if own.server.any isThere then own else match own.turn ways until' with
    | some next => World.turns next isThere ways until' fuel
    | none => own

/-- spec 069 FR9: somebody sends a datagram of the client once more, from another place, before the client's own one comes. The server goes there, and nobody answers; so it goes back, and has the round trips and the window again that it knew there. A server that doesn't keep them begins anew (RFC 9000, 9.3 and 9.3.3). -/
def client_that_was_not_moved : Bool :=
  [true, false].all fun remembers =>
    let ways : Ways := { choices := { recovery := { remembersPaths := remembers } } }
    (begin ways |>.map fun own =>
      -- The server has sent something, and so its window is larger than at the beginning.
      let before := ((own.run ways 300000).ask (data 30000)).run ways 2000000
      let asked := (before.ask (data 100)).flush ways false 60
      let copied := { asked with flying := (asked.flying.map fun (one : Flying) => { one with path := 1, at' := one.at' - 1 }) ++ asked.flying }
      -- All that goes to the other place is lost.
      let there := copied.run ways (copied.now + 15000)
      let back := there.run ways 9000000
      let rtt (own : World) : Nat := (own.server.map (·.recovery.rtt.smoothed_rtt)).getD 0
      let window (own : World) : Nat := (own.server.map (·.recovery.congestion.congestion_window)).getD 0
      let size (own : World) : Nat := ((own.server.bind (·.paths.path? 0)).map (·.sizes.size)).getD 0
      -- How large a datagram may be is known there, too: who goes back has no need to look for it again.
      let atOnce := World.turns there (fun (own : Connection) => own.paths.active == 0) ways 9000000
      there.server.any (·.paths.active == 1) && rtt there == kInitialRtt && window there < window before && back.server.any (·.paths.active == 0) && back.got false 4 == some (data 100) &&
        back.shown.2.drop 2 == ["moved 1", "path 0 true", "moved 0", "path 1 false"] && rtt back == 20000 &&
        1400 < size before && size atOnce == (if remembers then size before else 1200) &&
        (if remembers then window before ≤ window back else window back < window before)).getD false

#guard client_that_was_not_moved

/-- spec 069 FR9: the same where an answer takes 3.2 seconds, which is longer than three times the first time of a probe: the server waits for it and never goes back, also when the first large datagrams on the new path are lost (RFC 9000, 8.2.4). -/
def client_that_was_moved_far_away : Bool :=
  let ways : Ways := { delay := 1600000 }
  (begin ways |>.map fun own =>
    let before := own.run ways 12000000
    let count := before.sent.2
    let lossy (number : Nat) (toServer : Bool) (bytes : Bytes) : List (Nat × Bytes) := if !toServer && bytes.size ≥ 1200 && number ≥ count && number < count + 4 then [] else [(0, bytes)]
    [ways.network, lossy].all fun network =>
      let done := (before.ask (data 100)).run { ways with rebinds := some 1, network } 40000000
      done.got false 0 == some (data 100) && !done.shown.2.any (fun said => said.endsWith "false" || said == "moved 0") &&
        done.server.any (fun own => own.phase == .running && own.paths.active == 1 && own.paths.now.isWide)).getD false

#guard client_that_was_moved_far_away

/-- spec 069 FR9: in a whole connection too a server asks a new place again only after the time of a probe on the path before, whether a round trip takes 1.5 seconds there or 20 ms (RFC 9000, 9.4); and once the place has answered, the time of that answer is the first guess of the round trip, by which the timer of what is on its way goes as well (RFC 9002, 6.2.2). -/
def questions_to_a_new_place : Bool :=
  [750000, 10000].all fun delay =>
    let ways : Ways := { delay }
    (begin ways |>.map fun own =>
      let before := own.run ways (1000000 + 20 * delay)
      let probe := (before.server.map (·.probeTime)).getD 0
      let asked := before.ask (data 100)
      -- Nothing that the server sends comes any more.
      let silent : Ways := { ways with rebinds := some 1, network := fun _ toServer bytes => if toServer then [(0, bytes)] else [] }
      let server := ((asked.run silent (before.now + delay + 1000)).flush silent true 60).server
      let first := server.bind (·.paths.path? 1)
      let gap := (first.bind fun path => do return (← path.challengeAt) - (← path.challenges.getLast?).sentAt).getD 0
      -- The answer, when nothing else happens: a probe is due after three round trips, and 25 ms that the peer may wait.
      let heard := do
        let own ← server
        let one ← (← first).challenges.getLast?
        let (own, _) ← (own.onResponse one.data (one.sentAt + 2 * delay)).toOption
        return (own.recovery.rtt.smoothed_rtt, (← own.recovery.loss_detection_timer) - one.sentAt)
      2 * delay ≤ probe && first.any (·.challenged = 1) && gap = max probe 999000 && heard == some (2 * delay, 6 * delay + 25000)).getD false

#guard questions_to_a_new_place

/-- spec 069 FR9: a client without a connection ID of its own goes on with the server's next one and comes from another place: the server writes to it there with no ID, as everywhere (RFC 9000, 5.1.1). -/
def nameless_client_that_was_moved : Bool := (do
  let (client, events) ← Connection.client {} offer usual toServer .empty .one TlsRules.chance 1
  let own := ({ client, ours := events } : World).run {} 300000
  let done := ({ own with client := own.client.changeId }.ask (data 3000)).run { rebinds := some 1 } 3000000
  return own.client.ours.isEmpty && own.client.missingIds = 0 && done.got false 0 == some (data 3000) && done.server.any (fun (own : Connection) => own.paths.active == 1 && own.theirs.isEmpty && own.ours.all.any (·.sequence = 2))).getD false

#guard nameless_client_that_was_moved

/-- The client tries another path. -/
def World.tries (own : World) (isPreferred isGoal : Bool) : Option World :=
  (own.client.tryPath 1 isPreferred isGoal 3 own.now).map fun client => { own with client }

/-- spec 069 FR9: a client asks for the server on another path, and goes there when it has answered; each path has connection IDs of its own, and the old ones are retired; and when nobody answers it stays where it was (RFC 9000, 9.1, 9.2, 9.5 and 9.6). -/
def client_that_moves : Bool :=
  (begin.map fun own =>
    let own := own.run {} 300000
    let moved := (World.tries own false true).map (·.run {} 2000000)
    let asked := moved.map fun own => (own.ask (data 5000)).run {} 5000000
    let only := (World.tries own false false).map (·.run {} 2000000)
    -- A place of the server's choice that is not there.
    let nowhere : Ways := { network := fun _ _ bytes => if bytes.size ≥ 1200 then [] else [(0, bytes)] }
    let stays := (World.tries own true true).map (·.run nowhere 9000000)
    moved.any (fun own => own.shown == (["complete", "confirmed", "path 1 true", "moved 1"], ["complete", "confirmed", "moved 1", "path 0 true", "path 1 true"]) && own.client.paths.active == 1 && own.client.recovery.rtt.smoothed_rtt < 100000 && own.client.theirs.on 0 != (some "server--".toUTF8) && own.client.theirs.on 1 != (some "server--".toUTF8) && own.client.theirs.on 0 != own.client.theirs.on 1) &&
      asked.any (fun own => own.got false 0 == some (data 5000) && own.server.any (·.paths.active == 1)) && only.any (fun own => own.client.paths.active == 0 && own.shown.1 == ["complete", "confirmed", "path 1 true"]) &&
      stays.any (fun own => own.client.paths.active == 0 && own.shown.1 == ["complete", "confirmed", "path 1 false"])).getD false

#guard client_that_moves

/-- spec 069 FR9: when a client may not move: before the handshake is confirmed, when the server does not want it, and when it has no other connection ID (RFC 9000, 9 and 9.5). -/
def client_that_may_not_move : Bool :=
  (begin.map fun own =>
    let begun := own.run {} 20000
    let done := own.run {} 300000
    let isStill := { done.client with theirParameters := some { disable_active_migration := true } }
    let hasNone := { done.client with theirs := { done.client.theirs with all := done.client.theirs.all.filter (·.path.isSome) } }
    (begun.client.tryPath 1 false true 3 1).isNone && (done.client.tryPath 1 false true 3 1).isSome && (isStill.tryPath 1 false true 3 1).isNone && (isStill.tryPath 1 true true 3 1).isSome && (hasNone.tryPath 1 false true 3 1).isNone &&
      (done.client.issueId "other length".toUTF8 (data 16)).isNone && (done.client.issueId "length".toUTF8 (data 16)).isSome && (done.client.tryPath 0 false true 3 1).isNone && done.server.any fun own => (own.tryPath 1 false true 3 1).isNone).getD false

#guard client_that_may_not_move

/-! ## An end that only reads -/

/-- spec 069 FR9: packets that only acknowledge have 22 bytes more than the smallest connection ID of whoever sends them, and are not on their way for the congestion controller, so that an end that has only read can write whenever it wants (RFC 9000, 10.3 and 13.2.7; RFC 9002, 2). The client here has no ID of its own, so that by themselves they would be shorter; none that is comes, and each packet is acknowledged by one of its own. -/
def acknowledgments_alone : Bool := (do
    let ways : Ways := { choices := { acks := { every := 1 } }, network := fun _ toServer bytes => if !toServer && bytes.size < 30 then [] else [(0, bytes)] }
    let (client, events) ← Connection.client ways.choices offer usual toServer .empty .one TlsRules.chance 1
    let quiet := ({ client, ours := events } : World).run ways 300000
    let asked := quiet.ask (data 100000) true
    let first := asked.run ways 315000
    let own := asked.run ways 2000000
    let after := (own.ask (data 1000)).run ways 3000000
    let alone := (first.flying.filter fun (one : Flying) => !one.toServer).map (fun (one : Flying) => one.bytes.size)
    return alone.length > 5 && alone.all (· = 33) && first.server.any (fun (own : Connection) => own.recovery.congestion.bytes_in_flight = 0) && own.got true 2 == some (data 100000) && own.sent.2 > 60 && own.server.any (fun (own : Connection) => own.recovery.congestion.bytes_in_flight = 0 && own.recovery.congestion.congestion_window ≥ 12000 && own.quiet ≠ 0) && after.got false 0 == some (data 1000)).getD false

#guard acknowledgments_alone

/-! ## Keys, datagrams, and the ends -/

/-- spec 069 FR9: one end changes its keys and the other one follows, and so once more; nothing is lost by that (RFC 9001, 6). -/
def keys_that_change : Bool :=
  (begin.map fun own =>
    let own := own.run {} 1000000
    let own := ({ own with client := own.client.renewKeys }.ask (data 20000)).run {} 3000000
    let phases (own : Option Connection) := (own.bind (·.handshake.application)).map fun own => (own.writePhase, own.readPhase)
    let again := ({ own with client := own.client.renewKeys }.ask (data 20000 5)).run {} 6000000
    own.got false 0 == some (data 20000) && phases (some own.client) == some (1, 1) && phases own.server == some (1, 1) &&
      again.got false 4 == some (data 20000 5) && phases (some again.client) == some (2, 2) && phases again.server == some (2, 2)).getD false

#guard keys_that_change

/-- spec 069 FR9: datagrams of the application come once, each end hears what became of its own, and one that is larger than a packet is refused (RFC 9221, 3 and 5). -/
def datagrams_of_the_application : Bool :=
  (begin.map fun own =>
    let own := own.run {} 300000
    let sent := do
      let (first, client) ← own.client.sendDatagram "one".toUTF8
      let (second, client) ← client.sendDatagram "two".toUTF8
      return (first, second, { own with client }.run {} 900000)
    own.client.datagramRoom == some 1420 && (own.client.sendDatagram (data 1421)).isNone && (own.client.sendDatagram (data 1420)).isSome &&
      sent.any fun (first, second, own) => first == 0 && second == 1 && own.shown == (["complete", "confirmed", "datagram 0 true", "datagram 1 true"], ["complete", "confirmed", "datagram one", "datagram two"])).getD false

#guard datagrams_of_the_application

/-- spec 069 FR9: an application ends the connection with a code: the other end hears it, and both forget the connection after three times the time of a probe; before the handshake is confirmed the code of the application stays at home (RFC 9000, 10.2). -/
def connections_that_close : Bool :=
  (begin.map fun own =>
    let close (own : World) (isApplications : Bool) := own.put false (own.client.close 7 isApplications "why".toUTF8 own.now)
    let done := close (own.run {} 300000) true
    let heard := done.run {} 320000
    let early := (close (own.run {} 20000) true).run {} 400000
    let first := (close own false).run {} 400000
    heard.shown == (["complete", "confirmed", "ended ours 7 true"], ["complete", "confirmed", "ended theirs 7 true"]) && heard.client.deadline.isSome && (heard.run {} 2000000).client.deadline.isNone && (heard.run {} 2000000).server.any (·.deadline.isNone) &&
      early.shown == (["complete", "ended ours 7 true"], ["ended theirs 12 false"]) && first.shown == (["ended ours 7 false"], ["ended theirs 7 false"])).getD false

#guard connections_that_close

/-- spec 069 FR9: the answer of somebody who knows nothing of a connection, with the token that the server has given, ends it at once, whatever stands before the token; another one does nothing (RFC 9000, 10.3). -/
def stateless_resets : Bool :=
  (begin.map fun own =>
    let own := own.run {} 300000
    let token := (own.client.theirs.all.find? (·.path.isSome)).bind (·.token)
    let given := (hex "000102030405060708090a0b0c0d0e0f")
    let client := { own.client with theirs := own.client.theirs.withToken (some given) }
    let noise := (hex "41 a1a2 a3a4 a5a6 a7a8 a9aa abac adae afb0 b1b2 b3b4")
    token == none && ((client.receive (noise ++ given) 0 .notEct own.now).2.filterMap short) == ["ended reset"] && ((client.receive (noise ++ given.extract 0 15 ++ ⟨#[0]⟩) 0 .notEct own.now).2.filterMap short) == [] &&
      ((client.receive (hex "41 a1a2 a3" ++ given) 0 .notEct own.now).2.filterMap short) == []).getD false

#guard stateless_resets

end Net.Test.QuicConnections
