import Net.Quic.State

/-!
# What a frame does to a connection

One frame after the other, as they stand in a packet that has opened (RFC 9000, 19), and what follows for a connection when a packet of ours was acknowledged or lost. A step gives the connection behind it and what the application gets to know, or the code of an error that ends the connection.
-/

namespace Net.Quic

/-- What a step of a connection gives, or the code of an error. -/
abbrev ConnectionStep := Except Nat (Connection × List ConnectionEvent)

namespace Connection

/-! ## What became of our packets -/

/-- Something of a packet that was acknowledged. [RFC 9000: 8.2.3/6] -/
def ackedOne (own : Connection) (space : NumberSpace) : Carried → Connection × List ConnectionEvent
  | .crypto first last => ({ own with handshake := own.handshake.acked space first last }, [])
  | .ack largest => ({ own with arrived := own.arrived.modify space (·.forget largest) }, [])
  | .stream carried => let (streams, events) := own.streams.acked carried; ({ own with streams }, events.map .stream)
  | .retired sequence => ({ own with theirs := own.theirs.acked sequence }, [])
  | .datagram id => (own, [.datagramEnded id true])
  | .size path bytes =>
    let paths := own.paths.update path fun path => { path with sizes := path.sizes.acked bytes }
    ({ own with paths, recovery := if path = paths.active then own.recovery.resize paths.now.sizes.size else own.recovery }, [])
  | .newId _ | .handshakeDone | .token _ | .early => (own, [])

/-- Something of a packet that was lost (RFC 9000, 13.3): "New frames and packets are used to carry information that is determined to have been lost" (RFC 9000, 13.3), and each part of the connection knows what of it still counts.

* "* PING and PADDING frames contain no information, so lost PING or PADDING frames do not require repair" (RFC 9000, 13.3), and ACK frames are made anew.
* "* NEW_TOKEN frames are retransmitted if the packet containing them is lost" (RFC 9000, 13.3).
* "* The HANDSHAKE_DONE frame MUST be retransmitted until it is acknowledged" (RFC 9000, 13.3).
* "Although DATAGRAM frames are not retransmitted upon loss detection, they are ack-eliciting ([RFC9002])" (RFC 9221, 5.2).
* "* A liveness or path validation check using PATH_CHALLENGE frames is sent periodically until a matching PATH_RESPONSE frame is received or until there is no remaining need for liveness or path validation checking" (RFC 9000, 13.3), which `Path.challengeAt` does by its own time.

[RFC 9002: 3/8] -/
def lostOne (own : Connection) (space : NumberSpace) : Carried → Connection × List ConnectionEvent
  | .crypto first last => ({ own with handshake := own.handshake.lost space first last }, [])
  | .stream carried => ({ own with streams := own.streams.lost carried }, [])
  | .newId sequence => ({ own with ours := own.ours.lost sequence }, [])
  | .retired sequence => ({ own with theirs := own.theirs.lost sequence }, [])
  | .handshakeDone => ({ own with owesDone := true }, [])
  | .token token => ({ own with tokens := own.tokens ++ [token] }, [])
  | .datagram id => (own, [.datagramEnded id false])
  | .size path bytes => ({ own with paths := own.paths.update path fun path => { path with sizes := path.sizes.gone bytes own.choices.paths.mostProbes } }, [])
  | .ack _ | .early => (own, [])

/-- The same for all that some packets carried. -/
def each (own : Connection) (packets : List (SentPacket (List Carried))) (next : Connection → Carried → Connection × List ConnectionEvent) : Connection × List ConnectionEvent :=
  (packets.flatMap (·.carried)).foldl (fun (own, events) carried => let (own, more) := next own carried; (own, events ++ more)) (own, [])

def lostAll (own : Connection) (space : NumberSpace) (packets : List (SentPacket (List Carried))) : Connection × List ConnectionEvent :=
  own.each packets (·.lostOne space ·)

/-- A probe has to go out in a space: "An endpoint MAY send up to two full-sized datagrams containing ack-eliciting packets to avoid an expensive consecutive PTO expiration due to a single lost datagram or to transmit data from multiple packet number spaces" (RFC 9002, 6.2.4), and here it is two in the last one. What was sent and not acknowledged is sent again with them: "An endpoint SHOULD include new data in packets that are sent on PTO expiration. Previously sent data MAY be sent if no new data can be sent" (RFC 9002, 6.2.4). "In addition to sending data in the packet number space for which the timer expired, the sender SHOULD send ack-eliciting packets from other packet number spaces with in-flight data, coalescing packets if
possible" (RFC 9002, 6.2.4).

The packets stay as they are, for nobody has found them lost: "When the PTO timer expires multiple times and new data cannot be sent, implementations must choose between sending the same payload every time or sending different payloads" (RFC 9002, 6.2.4), and here it is the oldest one.
[RFC 9002: 6.2/1; A.9/4; RFC 9221: 5.2/4] -/
def onProbe (own : Connection) (space : NumberSpace) : Connection :=
  let again (own : Connection) (space : NumberSpace) : Connection :=
    let oldest := (((own.recovery.spaces.get space).sent_packets.filter (·.ack_eliciting)).getLast?).toList
    let again (carried : Carried) : Bool := match carried with | .datagram _ | .size _ _ | .ack _ => false | _ => true
    ((oldest.flatMap (·.carried)).filter again).foldl (fun own carried => (own.lostOne space carried).1) own
  let others := [NumberSpace.initial, .handshake].filter fun other => other ≠ space && own.recovery.isWaiting other && space ≠ .application
  let own := others.foldl (fun own other => { again own other with probes := own.probes.set other 1 }) own
  { again own space with probes := own.probes.set space (if space = .application then 2 else 1) }

/-- A packet of the handshake seems to be missing, and ours go out again without waiting for the time of a probe, once in a connection: "When a server receives an Initial packet containing duplicate CRYPTO data, it can assume the client did not receive all of the server's CRYPTO data sent in Initial packets, or the client's estimated RTT is too small. When a client receives Handshake or 1-RTT packets prior to obtaining Handshake keys, it may assume some or all of the server's Initial packets were lost. To speed up handshake completion under these conditions, an endpoint MAY, for a limited number of times per connection, send a packet containing unacknowledged CRYPTO data earlier than the PTO expiry, subject to the address validation limits in Section 8.1 of [QUIC-TRANSPORT]. Doing so at most once for each connection is adequate to quickly recover from a single packet loss" (RFC 9002, 6.2.3). -/
def hurry (own : Connection) : Connection :=
  if own.choices.hurries && !own.hasHurried && own.handshake.initialWrite.isSome then { own.onProbe .initial with hasHurried := true } else own

/-! ## The handshake -/

/-- The keys of a level are gone, when there were some, and with them all that had to be said or asked there: "An endpoint cannot discard keys for a given encryption level unless it has received all the cryptographic handshake messages from its peer at that encryption level and its peer has done the same" (see RFC 9001, 4.9). Nothing is acknowledged there any more.
[RFC 9000: 17.2.2.1/4; RFC 9001: 4.9/1, 3, 6; 4.9.1/5, 6] -/
def withoutKeys (own : Connection) (space : NumberSpace) (now : Nat) : Connection :=
  let has := match space with | .initial => own.handshake.initialWrite.isSome | .handshake => own.handshake.handshake.isSome | .application => false
  if !has then own
  else { own with
    handshake := own.handshake.discard space, recovery := own.recovery.discard space now, probes := own.probes.set space 0
    arrived := own.arrived.modify space fun one => { one with waiting := 0, deadline := none } }

/-- The handshake is confirmed, by a HANDSHAKE_DONE frame or an acknowledgment, and at a server when it is complete: "In this document, the TLS handshake is considered confirmed at the server when the handshake completes" (RFC 9001, 4.1.2). "An endpoint MUST discard its Handshake keys when the TLS handshake is confirmed (Section 4.1.2)" (RFC 9001, 4.9.2), and from here on the path is asked for larger datagrams.
[RFC 9001: 4.1.5/8] -/
def confirm (own : Connection) (now : Nat) : Connection × List ConnectionEvent :=
  if own.isConfirmed then (own, [])
  else
    let theirs := own.theirParameters.getD {}
    let own := ({ own with isConfirmed := true, recovery := { own.recovery with isConfirmed := true } }.withoutKeys .initial now).withoutKeys .handshake now
    ({ own with
      paths := own.paths.update own.paths.active fun path => { path with sizes := .start own.choices.paths theirs.max_udp_payload_size } }, [.confirmed])

/-- The peer has said its transport parameters, and from now on these count: "Once the handshake completes, the client uses the transport parameters established in the handshake" (RFC 9000, 7.4.1). "Remembered transport parameters apply to the new connection until the handshake completes and the client starts sending 1-RTT packets" (RFC 9000, 7.4.1).

* A client compares the connection IDs (`Parameters.idFailure?`) and the versions (`Version.failure?`): "Both endpoints MUST parse their peer's Version Information during the handshake. If that leads to a parsing failure (for example, if it is too short or if its length is not divisible by four), then the endpoint MUST close the connection; if the connection was using QUIC version 1, that connection closure MUST use a transport error of type TRANSPORT_PARAMETER_ERROR. If an
  endpoint receives a Chosen Version equal to zero, or any Available Version equal to zero, it MUST treat it as a parsing failure" (RFC 9368, 4).
* "If a client stores the value of the max_datagram_frame_size transport parameter with their 0-RTT state, they MUST validate that the new value of the max_datagram_frame_size transport parameter sent by the server in the handshake is greater than or equal to the stored value; if not, the client MUST terminate the connection with error PROTOCOL_VIOLATION" (RFC 9221, 3).
* The ID and the token of a preferred address are there for any path from now on, and the token of the first ID.
* "Endpoints can set the QUIC Bit to 0 on all packets that are sent after receiving and processing transport parameters" (RFC 9287, 3.1), when the peer allows it: "An endpoint MUST NOT set the QUIC Bit to 0 without knowing whether the peer supports the extension" (RFC 9287, 3.1). -/
def learn (own : Connection) (bytes : Bytes) : ConnectionStep := do
  let theirs ← Parameters.read (!own.isServer) bytes
  if theirs.version_information.any fun own => own.chosen_version = 0 || own.available_versions.contains 0 then throw ErrorCode.TRANSPORT_PARAMETER_ERROR
  if !own.isServer then
    if let some code := theirs.idFailure? { original := own.original, server := own.peerSource.getD .empty, retry := own.retrySource } then throw code
    let sent := own.sentVersions.getD (Version.information own.handshake.original own.choices.versions)
    if let some code := Version.failure? own.choices.versions sent own.handshake.version own.hasReacted theirs.version_information then throw code
    let before := own.streams.theirs.max_datagram_frame_size
    if !own.isEarlyRefused && theirs.max_datagram_frame_size < before then throw ErrorCode.PROTOCOL_VIOLATION
  else if theirs.initial_source_connection_id != own.peerSource then throw ErrorCode.TRANSPORT_PARAMETER_ERROR
  let (streams, events) := own.streams.hear theirs
  let ids := own.theirs.withToken theirs.stateless_reset_token
  return ({ own with
      streams, theirParameters := some theirs, said := none
      recovery := { own.recovery with max_ack_delay := 1000 * theirs.max_ack_delay }
      ours := { own.ours with limit := theirs.active_connection_id_limit }
      theirs := theirs.preferred_address.elim ids ids.prefer
      canGreaseBit := own.choices.greasesBit && theirs.grease_quic_bit },
    events.map .stream ++ [.parameters theirs])

/-- The version that a server goes on with, when the client's first packets can be read in a better one: "In order to perform compatible version negotiation, the server MUST select one of these versions that it (1) supports and (2) knows the client's Chosen Version is compatible with. This selected version is now the Negotiated Version" (RFC 9368, 2.3). Versions 1 and 2 have the same messages, so nothing has to be converted, and "The server MUST send all CRYPTO frames using
the negotiated version" (RFC 9369, 4.1): none has gone out before. "The server MUST NOT discard its original version Initial receive keys until it successfully processes a Handshake packet with the negotiated version" (RFC 9369, 4.1).
[RFC 9368: 2.3/13, 14; RFC 9369: 4/9] -/
def upgrade (own : Connection) : Connection :=
  let wanted := (own.theirParameters.bind (·.version_information)).bind fun theirs =>
    own.choices.versions.find? fun version => theirs.available_versions.contains version.number && own.handshake.original.isCompatible version
  match wanted with
  | some version => if version = own.handshake.version then own else
      let parameters := { own.parameters with version_information := own.parameters.version_information.map fun one => { one with chosen_version := version.number } }
      ((own.handshake.adopt (own.retrySource.getD own.original) version).map fun handshake => { own with parameters, handshake := { handshake with initialReads := handshake.initialReads ++ own.handshake.initialReads } }).getD own
  | none => own

/-- What a handshake finds out changes the connection.

* The server's parameters count once the handshake is complete, and a server reads those of its client before it answers.
* "When 0-RTT is rejected, all connection characteristics that the client assumed might be incorrect. This includes the choice of application protocol, transport parameters, and any application configuration. The client therefore MUST reset the state of all streams, including application state bound to those streams" (RFC 9001, 4.6.2). All streams begin anew, and the application hears of it.
* "The server MUST send a HANDSHAKE_DONE frame as soon as the handshake is complete" (see RFC 9001, 4.1.2).

[RFC 9000: 7.4/7; 7.4.1/34; RFC 9001: 4.1.3/37; 4.1.5/8] -/
def absorb (own : Connection) (events : List HandshakeEvent) (now : Nat) : ConnectionStep :=
  events.foldlM (init := ({ own with recovery := { own.recovery with hasHandshakeKeys := own.handshake.handshake.isSome } }, [])) fun (own, all) event => do
    let (own, more) ← match event with
      | .accepted protocol said => pure ({ own with said := own.said <|> said }, [ConnectionEvent.handshake (.accepted protocol said)])
      | .greeted greeting => do
        let some bytes := Tls13.extension? .quic_transport_parameters greeting.extensions | throw (codeOfAlert .missing_extension)
        let (own, events) ← own.learn bytes
        pure (own.upgrade, events ++ [.handshake (.greeted greeting)])
      | .early false => pure (if own.isServer then (own, [.handshake (.early false)]) else
          let (_, recovery) := own.recovery.refuseEarly (·.contains .early) now
          ({ own with recovery, isEarlyRefused := true, streams := .start false own.parameters {} own.choices.streams }, [.handshake (.early false)]))
      | .complete => do
        if own.isServer then
          let (own, events) := own.confirm now
          pure ({ own with owesDone := true }, .handshake .complete :: events)
        else
          let some bytes := own.said | throw (codeOfAlert .missing_extension)
          let (own, events) ← own.learn bytes
          pure (own, .handshake .complete :: events)
      | other => pure (own, [.handshake other])
    return (own, all ++ more)

/-! ## Acknowledgments -/

/-- An ACK frame came in a packet of this space, whose 1-RTT keys were of `phase`.

* "An endpoint SHOULD treat receipt of an acknowledgment for a packet it did not send as a connection error of type PROTOCOL_VIOLATION, if it is able to detect the condition" (RFC 9000, 13.1). These are numbers that come later, and those that were left out: "An endpoint can then immediately close the connection with a connection error of type PROTOCOL_VIOLATION; see Section 10.2" (RFC 9000, 21.4).
* "When 0-RTT was rejected, a client SHOULD treat receipt of an acknowledgment for a 0-RTT packet as a connection error of type PROTOCOL_VIOLATION, if it is able to detect the condition" (RFC 9001, 4.6.2).
* A client whose 1-RTT packet was acknowledged can take the handshake for confirmed: "This can be implemented by recording the lowest packet number sent with 1-RTT keys and comparing it to the Largest Acknowledged field in any received 1-RTT ACK frame: once the latter is greater than or equal to the former, the handshake is confirmed" (RFC 9001, 4.1.2). -/
def onAck (own : Connection) (space : NumberSpace) (frame : AckFrame) (phase receivedAt now : Nat) : ConnectionStep := do
  let some ranges := frame.ranges? | throw ErrorCode.FRAME_ENCODING_ERROR
  let (has, largest) := (AckFrame.has ranges, frame.largest_acknowledged.value)
  if own.numbers.get space ≤ largest || (own.skipped.get space).any has then throw ErrorCode.PROTOCOL_VIOLATION
  if own.isEarlyRefused && space = .application && own.earlyNumbers.any has then throw ErrorCode.PROTOCOL_VIOLATION
  let application ← if space = .application then own.handshake.application.mapM (·.hear phase largest now) else pure own.handshake.application
  let own := { own with handshake := { own.handshake with application } }
  let (found, recovery) := own.recovery.acknowledge space largest has (frame.delay own.theirExponent) frame.counts receivedAt now
  let own := { own with recovery }
  let (own, acked) := own.each (found.acked ++ found.late) (·.ackedOne space ·)
  let (own, lost) := own.lostAll space found.lost
  let confirms := own.choices.confirmsByAck && !own.isServer && own.handshake.isComplete && space = .application && own.firstOneRtt.any (· ≤ largest)
  let (own, events) := if confirms then own.confirm now else (own, [])
  return ({ own with useless := if found.acked.isEmpty then own.useless else 0 }, acked ++ lost ++ events)

/-! ## All frames -/

/-- Packets go over another path from now on: with an ID that was not used on another one, and with nothing known of a new one: "Packets sent on the old path MUST NOT contribute to congestion control or RTT estimation for the new path" (RFC 9000, 9.4). The one that was left for a place where nobody has answered is known, with its size of datagrams (`Recovery.changePath`).
[RFC 9000: 9.2/1] -/
def enter (own : Connection) (path now : Nat) (rtt : Option Nat := none) : Connection × List ConnectionEvent :=
  let theirs := own.theirParameters.getD {}
  let isSpurious := !(own.paths.path? own.recovery.path).any (·.isFree)
  let isBack := isSpurious && own.choices.recovery.remembersPaths && own.recovery.left.any (·.1 = path)
  let paths := own.paths.update path fun path => if isBack then path else { path with sizes := .start own.choices.paths theirs.max_udp_payload_size }
  let paths := { paths with active := path }
  ({ own with paths, recovery := own.recovery.changePath path paths.now.sizes.size now rtt isSpurious }, [.moved path])

/-- Go to another path, once it is known which one that is (`Paths.goal?`). The IDs of the one before and of those that were asked for with it are retired. -/
def goOn (own : Connection) (now : Nat) (took : Option Nat := none) : Connection × List ConnectionEvent :=
  match own.paths.goal? with
  | none => (own, [])
  | some id =>
    let left := own.paths.all.filter fun path => path.id ≠ id && (path.isGoal || path.id = own.paths.active)
    let (own, events) := { own with paths := own.paths.reach id }.enter id now took
    ({ own with theirs := left.foldl (fun theirs path => theirs.leave path.id) own.theirs }, events)

/-- The peer has answered on a path, or for one, and the time that it took is a first guess of the round trip there: "A connection MAY use the delay between sending a PATH_CHALLENGE and receiving a PATH_RESPONSE to set the initial RTT (see kInitialRtt in Appendix A.2) for a new path, but the delay SHOULD NOT be considered an RTT sample" (RFC 9002, 6.2.2). A client that waited for that goes there. -/
def onResponse (own : Connection) (data : Bytes) (now : Nat) : ConnectionStep := do
  let (found, paths) ← own.paths.respond data own.probeTime now
  let own := { own with paths }
  match found with
  | none => return (own, [])
  | some (id, took) =>
    let isFirst := id = own.paths.active && own.recovery.rtt.first_rtt_sample.isNone
    -- The timer of what is on its way goes by that too.
    let own := if isFirst then { own with recovery := { own.recovery with rtt := .start took }.arm now } else own
    let (own, events) := own.goOn now took
    return (own, .path id true :: events)

/-- The peer has another ID for us, and each path whose own one is gone has that now. -/
def onNewId (own : Connection) (frame : NewConnectionIdFrame) : ConnectionStep := do
  let theirs ← own.theirs.hear frame
  let renamed := own.paths.all.filter fun path => own.theirs.on path.id != theirs.on path.id
  return ({ own with theirs, paths := renamed.foldl (fun paths path => paths.update path.id (·.rename)) own.paths }, [])

/-- A frame of a packet of this kind, which came on a path for the connection ID `to` at `receivedAt`; the keys of a 1-RTT packet were of `phase`.

* "An endpoint MUST treat receipt of a frame in a packet type that is not permitted as a connection error of type PROTOCOL_VIOLATION" (see RFC 9000, 12.4): "Endpoints MUST treat receipt of Handshake packets with other frames as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 17.2.4).
* NEW_TOKEN: "A client MUST treat receipt of a NEW_TOKEN frame with an empty Token field as a connection error of type FRAME_ENCODING_ERROR" (RFC 9000, 19.7), and "Clients MUST NOT send NEW_TOKEN frames. A server MUST treat receipt of a NEW_TOKEN frame as a connection error of type PROTOCOL_VIOLATION" (see RFC 9000, 19.7).
* PATH_CHALLENGE: "The recipient of this frame MUST generate a PATH_RESPONSE frame (Section 19.18) containing the same Data value" (RFC 9000, 19.17). "An endpoint that receives a PATH_CHALLENGE on an active path SHOULD send a non-probing packet in response" (RFC 9000, 9.3.3), which a PING makes of it.
* HANDSHAKE_DONE: "A HANDSHAKE_DONE frame can only be sent by the server. Servers MUST NOT send a HANDSHAKE_DONE frame before completing the handshake. A server MUST treat receipt of a HANDSHAKE_DONE frame as a connection error of type PROTOCOL_VIOLATION" (see RFC 9000, 19.20).
* DATAGRAM: "An endpoint that receives a DATAGRAM frame when it has not indicated support via the transport parameter MUST terminate the connection with an error of type PROTOCOL_VIOLATION. Similarly, an endpoint that receives a DATAGRAM frame that is larger than the value it sent in its max_datagram_frame_size transport parameter MUST terminate the connection with an error of type PROTOCOL_VIOLATION" (RFC 9221, 3). "However, since DATAGRAM frames are inherently unreliable, they MAY be dropped by the receiver if the receiver cannot process them" (RFC 9221, 5.3), and none is here: each goes to the application at once.

CONNECTION_CLOSE is for whoever takes the whole packet, for nothing behind it counts. [RFC 9000: 19.20/1; RFC 9001: 4/7; RFC 9221: 5.1/1; 5.3/4] -/
def onFrame (own : Connection) (kind : PacketKind) (to : Bytes) (path phase receivedAt now : Nat) (frame : Frame) : ConnectionStep := do
  if !frame.isAllowed kind then throw ErrorCode.PROTOCOL_VIOLATION
  let onlyClient : Except Nat Unit := if own.isServer then throw ErrorCode.PROTOCOL_VIOLATION else pure ()
  match frame with
  | .padding _ | .ping _ | .connection_close _ => return (own, [])
  | .ack frame => own.onAck kind.space frame phase receivedAt now
  | .crypto frame =>
    let isAgain := own.isServer && kind = .initial && frame.offset.value + frame.crypto_data.size ≤ own.handshake.streams.initial.pieces.start
    let own := if isAgain then own.hurry else own
    let (handshake, events) ← own.handshake.receive kind.space frame.offset.value frame.crypto_data now
    { own with handshake, useless := 0 }.absorb events now
  | .new_token frame =>
    onlyClient
    if frame.token.isEmpty then throw ErrorCode.FRAME_ENCODING_ERROR
    return (own, [.token frame.token])
  | .new_connection_id frame => own.onNewId frame
  | .retire_connection_id frame => return ({ own with ours := ← own.ours.retire frame.sequence_number.value to }, [])
  | .path_challenge frame => return ({ own with paths := own.paths.update path (·.ask frame.data), owesPing := own.owesPing || path = own.paths.active }, [])
  | .path_response frame => own.onResponse frame.data now
  | .handshake_done _ =>
    onlyClient
    return own.confirm now
  | .datagram one =>
    if !((Frame.codec.write (.datagram one)).toOption.any (·.size ≤ own.parameters.max_datagram_frame_size)) then throw ErrorCode.PROTOCOL_VIOLATION
    return ({ own with useless := 0 }, [.datagram one.datagram_data])
  | frame => match own.streams.receive frame with
    | some step => let (streams, events) ← step; return ({ own with streams, useless := if frame.isControlled then 0 else own.useless }, events.map .stream)
    | none => throw ErrorCode.FRAME_ENCODING_ERROR

end Connection

end Net.Quic
