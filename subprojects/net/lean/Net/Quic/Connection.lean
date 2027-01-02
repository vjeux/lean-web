import Net.Quic.Assembly

/-!
# What a connection does

The machine that whoever has the socket drives: `Connection.client` and `Connection.server` begin one, `receive` takes a datagram, `next` gives the next one that has to go out, `deadline` says when `expire` has to be called, and the rest is what an application asks for.
-/

namespace Net.Quic

namespace Connection

/-! ## Beginning -/

/-- What of our transport parameters a connection knows itself. "Each endpoint includes the value of the Source Connection ID field from the first Initial packet it sent in the initial_source_connection_id transport parameter; see Section 18.2. A server includes the Destination Connection ID field from the first Initial packet it received from the client in the original_destination_connection_id transport parameter; if the
server sent a Retry packet, this refers to the first Initial packet received before sending the Retry packet. If it sends a Retry packet, a server also includes the Source Connection ID field from the Retry packet in the retry_source_connection_id transport parameter" (RFC 9000, 7.3).
[RFC 9000: 7.3/24] -/
def withIds (own : Parameters) (source : Bytes) (original retry : Option Bytes) (versions : Option VersionInformation) : Parameters :=
  { own with initial_source_connection_id := some source, original_destination_connection_id := original, retry_source_connection_id := retry, version_information := versions }

/-- Whether an endpoint says which versions it speaks. One of version 1 alone need not: "Any QUIC endpoint that supports QUIC version 2 MUST send, process, and validate the version_information transport parameter specified in [QUIC-VN] to prevent version downgrade attacks" (RFC 9369, 4). -/
def saysVersions (choices : ConnectionChoices) : Bool :=
  choices.versions ≠ [.one]

/-- What a client has of an earlier connection to this server: "Endpoints also store any information required by the application protocol or cryptographic handshake; see Section 4.6 of [QUIC-TLS]" (see RFC 9000, 7.4.1).
[RFC 9000: 5.3/6; 8.1/21; RFC 9001: 4.5/8, 11; 4.6/3, 4, 6; 4.6.1/11; 5.6/5; RFC 9368: 6/9] -/
structure Before where
  /-- Tickets with their ages in milliseconds (`KnownTicket.age`), and whether early data are sent with the first one. -/
  psks : List (Tls13.PreShared × Nat) := []
  hasEarly : Bool := false
  /-- "The values of stored transport parameters are used when attempting 0-RTT using the session tickets" (RFC 9000, 7.4.1). -/
  parameters : Option Parameters := none
  /-- "When connecting to a server for which the client retains an applicable and unused token, it SHOULD include that token in the Token field of its Initial packet" (RFC 9000, 8.1.3). -/
  token : Bytes := .empty
  /-- The round trip there: "Resumed connections over the same network MAY use the previous connection's final smoothed RTT value as the resumed connection's initial RTT" (RFC 9002, 6.2.2). -/
  rtt : Option Nat := none
  /-- Whether the connection follows a Version Negotiation packet. -/
  hasReacted : Bool := false
  /-- Whether the token allows that the QUIC Bit is 0 from the first packet on (`Memory`). -/
  canGrease : Bool := false

/-- A client begins a connection to a server, at `now`.

* `destination` is unpredictable: "This Destination Connection ID MUST be at least 8 bytes in length. Until a packet is received from the server, the client MUST use the same Destination Connection ID value on all packets in this connection" (RFC 9000, 7.2). `source` is the ID by which the server calls us: "The client populates the Source Connection ID field with a value of its choosing and sets the Source Connection ID Length field to
  indicate the length" (RFC 9000, 7.2), which may be 0.
* `version` is the one of its first packets (RFC 9368, 2): a client that speaks several says so in its handshake, and beside them `reserved`, which are numbers that never are a version.
* `random` is a byte for the spin bit, and `offer`, `chance` and `parameters` are what TLS and the transport say.

`none` for an offer that nobody may make, for parameters that are not valid, and for an ID of the wrong length.
[RFC 9000: 5.3/5, 13, 14; 7.2/6; 7.4.1/33, 35; 8.1.2/15; 8.1.3/4; RFC 9001: 4.6/5, 7; 5.2/11; 9.7/1; RFC 9368: 2/3] -/
def client (choices : ConnectionChoices) (offer : Tls13.Offer) (parameters : Parameters) (destination source : Bytes) (version : Version) (chance : Tls13.Chance) (random : UInt8) (before : Before := {}) (reserved : List Nat := []) (now : Nat := 0) : Option (Connection × List ConnectionEvent) := do
  guard (8 ≤ destination.size && destination.size ≤ 20 && source.size ≤ 20 && choices.versions.contains version && parameters.areClients && reserved.all Version.isReserved)
  let sent := Version.information version choices.versions reserved
  let parameters := withIds parameters source none none (if saysVersions choices || before.hasReacted then some sent else none)
  let (handshake, events) ← Handshake.client offer (← parameters.write) destination version chance choices.handshake before.psks before.hasEarly now
  let recovery := { choices.recovery with initialRtt := before.rtt.getD choices.recovery.initialRtt }
  let own : Connection := {
    choices, handshake, parameters, streams := .start false parameters (if before.hasEarly then (before.parameters.getD {}).remembered else {}) choices.streams
    recovery := .start recovery false leastDatagram now, ours := .start source choices.ids, theirs := .start destination parameters.active_connection_id_limit none choices.ids
    paths := .start choices.paths false random, original := destination, token := before.token, sentVersions := some sent, hasReacted := before.hasReacted, canGreaseBit := choices.greasesBit && before.canGrease && !before.token.isEmpty, activeAt := now }
  return (own, events.map .handshake)

/-- A server takes a connection, whose first Initial packet is `packet`, once it has found that no connection has its ID. `original` is the ID of the first packet of the client when this is the one behind a Retry packet, and `isValidated` says that its token was right.

`none` for a packet that doesn't open with the keys of its own ID: "If the packet is an Initial packet fully conforming with the specification, the server proceeds with the handshake (Section 7)" (RFC 9000, 5.2.2), and "Servers MUST drop incoming packets under all other circumstances" (RFC 9000, 5.2.2). A connection for an ID that was changed on its way would never hear of its client again. -/
def server (choices : ConnectionChoices) (service : Tls13.Service) (parameters : Parameters) (packet : Sealed) (source : Bytes) (random : UInt8) (original : Option Bytes := none) (isValidated : Bool := false) (now : Nat := 0) : Option Connection := do
  let version ← packet.version
  guard (8 ≤ packet.destination.size && source.size ≤ 20 && choices.versions.contains version)
  let handshake ← Handshake.server service packet.destination version choices.handshake now
  let (first, retry) := match original with | some original => (original, some packet.destination) | none => (packet.destination, none)
  let information : VersionInformation := { chosen_version := version.number, available_versions := choices.versions.map (·.number) }
  let parameters := withIds parameters source (some first) retry (if saysVersions choices then some information else none)
  let paths := Paths.start choices.paths true random
  let ids := OwnIds.start source choices.ids
  let own : Connection := {
    choices, handshake, parameters, streams := .start true parameters {} choices.streams, recovery := .start choices.recovery true leastDatagram now
    ours := parameters.preferred_address.elim ids ids.prefer, theirs := .start packet.source parameters.active_connection_id_limit none choices.ids
    paths := if isValidated then paths.update 0 (·.free now) else paths, original := first, retrySource := retry, activeAt := now }
  guard (own.unsealed packet now matches .frames ..)
  return own

/-! ## The end -/

/-- The CONNECTION_CLOSE frame of one packet: "A CONNECTION_CLOSE of type 0x1d MUST be replaced by a CONNECTION_CLOSE of type 0x1c when sending the frame in Initial or Handshake packets. Otherwise, information about the application state might be revealed. Endpoints MUST clear the value of the Reason Phrase field and SHOULD use the APPLICATION_ERROR code when converting to a CONNECTION_CLOSE of type 0x1c" (RFC 9000, 10.2.3). "The
application-specific variant of CONNECTION_CLOSE (type 0x1d) can only be sent using 0-RTT or 1-RTT packets; see Section 12.5" (RFC 9000, 19.19). "A value of 0 (equivalent to the mention of the PADDING frame) is used when the frame type is unknown" (RFC 9000, 19.19).
[RFC 9000: 11.1/2, 3; 19.19/10, 11, 21] -/
def closeFrame (kind : PacketKind) (code : Nat) (isApplications : Bool) (reason : Bytes) : Frame :=
  if !isApplications then .connection_close { error_code := .of code, frame_type := some (.of 0), reason_phrase := reason }
  else if kind = .oneRtt || kind = .zeroRtt then .connection_close { error_code := .of code, reason_phrase := reason }
  else .connection_close { error_code := .of ErrorCode.APPLICATION_ERROR, frame_type := some (.of 0), reason_phrase := .empty }

/-- What is said of the reason, in at most 256 bytes: "This SHOULD be a UTF-8 encoded string [RFC3629], though the frame does not carry information, such as language tags, that would aid comprehension by any entity other than the one that created the text" (RFC 9000, 19.19). One that is no UTF-8 isn't said, and no character is cut. -/
def reasonFor (reason : Bytes) : Bytes :=
  let most := min 256 reason.size
  let cut := (List.range 4).findSome? fun less => let part := reason.extract 0 (most - less); if (String.fromUTF8? part).isSome then some part else none
  if (String.fromUTF8? reason).isSome then cut.getD .empty else .empty

/-- End the connection: "An endpoint sends a CONNECTION_CLOSE frame (Section 19.19) to terminate the connection immediately" (RFC 9000, 10.2), and "After sending a CONNECTION_CLOSE frame, an endpoint immediately enters the closing state; see Section 10.2.1" (RFC 9000, 10.2). Its datagram is made now and is the same each time that it goes out. "An endpoint that detects an error SHOULD signal the existence of that error to its peer" (RFC 9000, 11), and "The most appropriate error code (Section 20) SHOULD be included in the frame that signals the error" (RFC 9000, 11).

* "After the handshake is confirmed (see Section 4.1.2 of [QUIC-TLS]), an endpoint MUST send any CONNECTION_CLOSE frames in a 1-RTT packet" (RFC 9000, 10.2.3).
* Before that it goes into a packet of each level: "a server SHOULD send a CONNECTION_CLOSE frame in both Handshake and Initial packets to ensure that at least one of them is processable by the client" (see RFC 9000, 10.2.3), "so an endpoint SHOULD send a CONNECTION_CLOSE frame in both Handshake and 1-RTT packets. A server SHOULD also send a CONNECTION_CLOSE frame in an Initial packet" (see RFC 9000, 10.2.3). "Sending a CONNECTION_CLOSE
  frame in an Initial packet makes it more likely that the server can receive the close signal, even if the application error code might not be received" (RFC 9000, 10.2.3).
* "CONNECTION_CLOSE frames sent in multiple packet types can be coalesced into a single UDP datagram; see Section 12.2" (RFC 9000, 10.2.3).

[RFC 9000: 5.3/17; 10.1/3; 10.2/9; 10.2.3/2, 4, 17; 10.3/5; 13.3/15; 19.19/1; 20.1/2] -/
def close (own : Connection) (code : Nat) (isApplications : Bool) (reason : Bytes) (now : Nat) : Connection × List ConnectionEvent :=
  if own.phase ≠ .running then (own, [])
  else
    let path := own.paths.active
    let most := if own.paths.now.hasRoom leastDatagram then leastDatagram else (own.paths.now.room.getD 0)
    let reason := reasonFor reason
    let kinds := if own.isConfirmed then own.writable.filter (·.1 = .oneRtt) else own.writable.filter (·.1 ≠ .zeroRtt)
    let drafts := kinds.filterMap fun (kind, keys) => do
      let (_, draft) ← own.blank kind keys own.paths.now (← own.theirs.on path) false true
      return draft.add (closeFrame kind code isApplications reason)
    let least := if drafts.any (·.outside.kind = .initial) then most else 0
    let datagram := (own.emitAll drafts path least now).map (·.1.bytes)
    let phase := match datagram with
      | some bytes => .closing (own.lastTime now) bytes 0 1 (some path)
      | none => .over
    ({ own with phase, stored := [], datagrams := [], streams := own.streams.close }, [.ended (.ours code isApplications reason)])

/-- What a step gives, with an error as the end of the connection: "Errors that result in the connection being unusable, such as an obvious violation of protocol semantics or corruption of state that affects an entire connection, MUST be signaled using a CONNECTION_CLOSE frame (Section 19.19)" (RFC 9000, 11.1).
[RFC 9000: 10.2/5] -/
def orClose (own : Connection) (step : ConnectionStep) (now : Nat) : Connection × List ConnectionEvent :=
  match step with
  | .ok next => next
  | .error code => own.close code false .empty now

/-! ## A datagram comes -/

/-- Whether a packet opens and has a CONNECTION_CLOSE. -/
def saysClose (own : Connection) (packet : Sealed) (now : Nat) : Bool :=
  match own.unsealed packet now with
  | .frames _ payload _ _ _ => ((PacketPayload.codec.parse payload).toOption.map (·.frame)).any (·.any fun | .connection_close _ => true | _ => false)
  | _ => false

/-- A datagram came from a path, with this mark in its IP header.

* "A server MUST discard an Initial packet that is carried in a UDP datagram with a payload that is smaller than the smallest allowed maximum datagram size of 1200 bytes" (RFC 9000, 14.1).
* "For the purposes of avoiding amplification prior to address validation, servers MUST count all of the payload bytes received in datagrams that are uniquely attributed to a single connection. This includes datagrams that contain packets that are successfully processed and datagrams that contain packets that are all discarded" (RFC 9000, 8.1).
* "An endpoint in the closing state sends a packet containing a CONNECTION_CLOSE frame in response to any incoming packet that it attributes to the connection" (RFC 9000, 10.2.1), here to the first, the second, the fourth and so on; and "An endpoint MAY retain packet protection keys for incoming packets to allow it to read and process a CONNECTION_CLOSE frame" (RFC 9000, 10.2.1).
* "While otherwise identical to the closing state, an endpoint in the draining state MUST NOT send any packets" (RFC 9000, 10.2.2).
* "Endpoints MUST discard packets that are too small to be valid QUIC packets" (RFC 9000, 10.3): these have no sample.
* One from a place that is no path of the connection is thrown away: "If a client receives packets from an unknown server address, the client MUST discard these packets" (RFC 9000, 9), and a server takes a number for it first (`addPath`).

[RFC 9000: 8.2.1/12; 9.6/5; 10.2.1/6, 7, 16, 18; 11.1/5, 6; 13.2.2/11; 14/21] -/
def receive (own : Connection) (datagram : Bytes) (path : Nat) (codepoint : Codepoint) (now : Nat) : Connection × List ConnectionEvent :=
  let packets := Outer.split datagram (own.ours.all.head?.elim 0 (·.id.size))
  let own := { own.withoutEarly now with paths := own.paths.update path (·.came datagram.size) }
  if (own.paths.path? path).isNone then (own, [])
  else match own.phase with
  | .over | .draining _ => (own, [])
  | .closing until' bytes came next _ =>
    let isClose := packets.any fun | .sealed packet => own.saysClose packet now | _ => false
    if isClose || own.isReset datagram path false then own.drain .reset now
    else
      let came := came + 1
      ({ own with phase := if next ≤ came then .closing until' bytes came (2 * next) (some path) else .closing until' bytes came next none }, [])
  | .running =>
    let isTooSmall := own.isServer && datagram.size < leastDatagram
    let packets := packets.filter fun | .sealed packet => !(isTooSmall && packet.kind = .initial) | _ => true
    let (next, events) := packets.foldl (init := (own, [])) fun (own, events) packet => own.orClose (own.onOuter events packet path codepoint now) now
    if own.isReset datagram path (next.opened ≠ own.opened) then own.drain .reset now else (next, events)

/-! ## A datagram goes out -/

/-- A datagram that only probes a path: PATH_CHALLENGE and PATH_RESPONSE, with PADDING up to 1,200 bytes where the path has room. `data` are 8 random bytes. It has nothing else, so that a place whose owner nobody knows gets nothing that an application wrote. Each path needs a connection ID of its own (see RFC 9000, 9.5), and new ones for the peer go along when they have not gone out yet: "Sending NEW_CONNECTION_ID and PATH_CHALLENGE frames in the same packet, if the peer's active_connection_id_limit permits, ensures that an unused connection ID will be available to the peer when sending a response" (RFC 9000, 8.2). "However, an endpoint SHOULD NOT send multiple PATH_CHALLENGE frames in a single packet" (RFC 9000, 8.2.1).
[RFC 9000: 8.2/13 to 15, 17; 8.2.2/6; 9.5/24; 19.17/1; 19.18/1] -/
def probePath (own : Connection) (data : Bytes) (now : Nat) : Option (Datagram × Connection) := do
  let wants (path : Path) : Bool := (!path.responses.isEmpty || path.challengeAt.any (· ≤ now)) && path.hasRoom leastProbe
  let path ← own.paths.all.find? wants
  let (_, keys) ← own.writable.find? (·.1 = .oneRtt)
  let theirs ← own.theirs.pick path.id
  let destination ← theirs.on path.id
  let own := { own with theirs }
  let (own, draft) ← own.blank .oneRtt keys path destination false true
  let (path, draft) := match path.takeResponse with
    | some (data, path) => (path, draft.add (.path_response { data }))
    | none => (path, draft)
  let least := path.expandsTo
  let (path, draft) := if path.challengeAt.any (· ≤ now) then (path.challenge data (max least leastProbe) now, draft.add (.path_challenge { data })) else (path, draft)
  let nextId (own : Connection) : Option (Frame × List Carried × Connection) := own.ours.takeNew.map fun (frame, ours) => (.new_connection_id frame, [.newId frame.sequence_number.value], { own with ours })
  let (own, draft) := if least = 0 then (own, draft) else addAll 400 nextId 8 (own, draft)
  ({ own with paths := own.paths.update path.id fun _ => path }).emitAll [draft] path.id least now

/-- A datagram that asks whether the path takes more bytes: "Endpoints could limit the content of PMTU probes to PING and PADDING frames, since packets that are larger than the current maximum datagram size are more likely to be dropped by the network" (RFC 9000, 14.4). "PMTU probes for DPLPMTUD that use the PADDING frame implement "Probing using padding data", as defined in Section 4.1 of [DPLPMTUD]" (RFC 9000, 14.3), and "PMTU probes are
ack-eliciting packets" (RFC 9000, 14.4). -/
def probeSize (own : Connection) (now : Nat) : Option (Datagram × Connection) := do
  guard own.isConfirmed
  let path := own.paths.now
  let size ← path.sizes.wanted
  guard (own.recovery.canSend size now && path.hasRoom size)
  let (_, keys) ← own.writable.find? (·.1 = .oneRtt)
  let (own, draft) ← own.blank .oneRtt keys path (← own.theirs.on path.id) false true
  let own := { own with paths := own.paths.update path.id fun path => { path with sizes := path.sizes.sent size } }
  own.emitAll [{ draft.add (.ping {}) [.size path.id size] with asksForSize := true }] path.id size now

/-- Whether nothing but the end can go out: the last packet that these keys may protect comes next, and no new ones can be had (RFC 9001, 6.6), or the numbers end: "If the packet number for sending reaches 2^62-1, the sender MUST close the connection without sending a CONNECTION_CLOSE frame or any further packets" (see RFC 9000, 12.3). -/
def isNearlySpent (own : Connection) : Bool :=
  own.handshake.application.any (·.isNearlySpent) || mostPacketNumber ≤ own.numbers.application

/-- Whether something can go out on the path in use: the peer has an ID there, and there is room. -/
def canWrite (own : Connection) : Bool :=
  own.paths.now.hasRoom leastProbe && (own.theirs.on own.paths.active).isSome

/-- Packets of all levels that have something to say, for one datagram on the path in use. "Endpoints MUST NOT coalesce QUIC packets with different connection IDs into a single UDP datagram" (see RFC 9000, 12.2): all have the one of this path. `isSkipped` and `isBitSet` are for the packet with a short header.
[RFC 9000: 12.2/4, 12; RFC 9002: 6.2.3/6] -/
def gather (own : Connection) (most : Nat) (mayFly : Bool) (isSkipped isBitSet : Bool) (destination : Bytes) (now : Nat) : Connection × List Draft :=
  own.writable.foldl (init := (own, [])) fun (own, drafts) (kind, keys) =>
    let isLate := kind = .initial && own.handshake.initialWrite.isNone
    let used := (drafts.map (·.whole)).sum
    let isProbe := own.probes.get kind.space ≠ 0
    match own.blank kind keys own.paths.now destination (kind = .oneRtt && (isSkipped || isProbe)) isBitSet with
    | none => (own, drafts)
    | some (next, draft) =>
      let front := draft.outside.overhead draft.size
      if isLate || most < used + front + 40 then (own, drafts)
      else match fill (most - used - front) now (mayFly || isProbe) (next, draft) with
        | none => (own, drafts)
        | some (next, draft) => (next, drafts ++ [draft])

/-- How many bytes the next datagram must have: "A client MUST expand the payload of all UDP datagrams carrying Initial packets to at least the smallest allowed maximum datagram size of 1200 bytes by adding PADDING frames to the Initial packet or by coalescing the Initial packet; see Section 12.2" (RFC 9000, 14.1). "Similarly, a server MUST expand the payload of all UDP datagrams carrying ack-eliciting Initial packets to at least the smallest
allowed maximum datagram size of 1200 bytes" (RFC 9000, 14.1). [RFC 9000: 6/4; 8.1/18; 17.2.5.3/4; RFC 9001: 9.3/3] -/
def leastFor (own : Connection) (drafts : List Draft) : Nat :=
  if drafts.any fun draft => draft.outside.kind = .initial && (!own.isServer || draft.isEliciting) then leastDatagram else 0

/-- A datagram with what there is to say on the path in use. -/
def ordinary (own : Connection) (random : Bytes) (now : Nat) : Option (Datagram × Connection) := do
  let path := own.paths.now
  let size := path.sizes.size
  let most := min size (path.room.getD size)
  guard !own.isNearlySpent
  let destination ← own.theirs.on path.id
  let isSkipped := own.choices.skipsOneIn ≠ 0 && (random[8]!.toNat * 256 + random[9]!.toNat) % own.choices.skipsOneIn = 0 && own.isConfirmed
  let (next, drafts) := own.gather most (own.recovery.canSend size now) isSkipped (random[10]! % 2 = 0) destination now
  guard (!drafts.isEmpty)
  let least := own.leastFor drafts
  guard (least ≤ most)
  next.emitAll drafts path.id least now

/-- The next datagram that has to go out now, if there is one, and the connection behind it; whoever has the socket asks until there is none. `random` are 11 random bytes, other ones each time: 8 for a PATH_CHALLENGE, and one each for numbers that are left out, for the QUIC Bit and for nothing yet.

* A connection that is closing sends its CONNECTION_CLOSE again, on the path that it came from, as far as that has room: "An endpoint in the closing state MUST either discard packets received from an unvalidated address or limit the cumulative size of packets it sends to an unvalidated address to three times the size of packets it receives from that address" (RFC 9000, 10.2.1).
* Paths are proved first, then the packets of all levels go out, then a path is asked for more bytes.
* "An endpoint MUST NOT send a packet if it would cause bytes_in_flight (see Appendix B.2) to be larger than the congestion window, unless the packet is sent on a PTO timer expiration (see Section 6.2) or when entering recovery (see Section 7.3.2)" (RFC 9002, 7), and nobody sends faster than `releaseAt`. ACK frames alone go out at once.
* "Prior to validating the client address, servers MUST NOT send more than three times as many bytes as the number of bytes they have received" (RFC 9000, 8.1), which `Path.room` says.
* New keys come when they are due (RFC 9001, 6), and nothing goes out any more once neither keys nor numbers are left (`isNearlySpent`).
* "An implementation MAY use knowledge about application sending behavior or heuristics to determine whether and for how long to wait" (RFC 9000, 13), and this one never waits for more to put into a packet.

[RFC 9000: 10.2.1/11; 10.2.2/5; 13/4] -/
def next (own : Connection) (random : Bytes) (now : Nat) : Option (Datagram × Connection) :=
  match own.phase with
  | .closing until' bytes came next (some path) =>
    let own := { own with phase := .closing until' bytes came next none, paths := own.paths.update path (·.went bytes.size) }
    if (own.paths.path? path).any fun one => one.sent ≤ 3 * one.received || one.isFree then some ({ path, bytes }, own) else none
  | .running =>
    let application := own.handshake.application.map (·.renew own.isConfirmed own.wantsKeys own.probeTime now)
    let hasNew := application.map (·.writePhase) ≠ own.handshake.application.map (·.writePhase)
    let own := { own with handshake := { own.handshake with application }, wantsKeys := own.wantsKeys && !hasNew, recovery := own.recovery.fill now, streams := own.streams.raise now own.recovery.rtt.smoothed_rtt }
    own.probePath (random.extract 0 8) now <|> own.ordinary random now <|> own.probeSize now
  | _ => none

/-- Whether something waits for room in the window or for the pace: "A sender SHOULD NOT consider itself application limited if it would have fully utilized the congestion window without pacing delay" (RFC 9002, 7.8). Whoever has sent all that it could says so with this. -/
def rest (own : Connection) : Connection :=
  let isHeld := own.streams.hasFrames || !own.datagrams.isEmpty || NumberSpace.all.any own.handshake.hasCrypto
  { own with recovery := own.recovery.rest isHeld }

/-! ## Time -/

/-- When something has to happen next, for `expire` or for `next`: the timer of recovery, an acknowledgment that is due, a path's proof, the pace, a PING that keeps the connection, and the end.

A server that may send nothing more waits for its client: "If no additional data can be sent, the server's PTO timer MUST NOT be armed until datagrams have been received from the client because packets sent on PTO count against the anti-amplification limit" (RFC 9002, 6.2.2.1). "When the server receives a datagram from the client, the amplification limit is increased and the server resets the PTO timer. If the PTO timer is then set to a time in the past, it is executed immediately" (RFC 9002, 6.2.2.1): the time is the one
that it was. -/
def deadline (own : Connection) : Option Nat :=
  match own.phase with
  | .over => none
  | .draining until' | .closing until' .. => some until'
  | .running =>
    let idle := own.idleTime.map (own.activeAt + · + 1)
    let alive := own.choices.keepsAlive.filter (fun _ => own.isConfirmed && !own.hasAsked) |>.map (own.activeAt + ·)
    let filled := own.recovery.congestion.filledAt
    let hasMore := own.handshake.application.isSome && own.streams.hasFrames || NumberSpace.all.any own.handshake.hasCrypto
    let paced := if hasMore && own.recovery.congestion.canSend own.paths.now.sizes.size then (some (own.recovery.congestion.releaseAt own.recovery.rtt.smoothed_rtt own.paths.now.sizes.size filled)).filter (filled < ·) else none
    let toWrite := if own.canWrite then [own.recovery.loss_detection_timer, paced] ++ own.arrived.toList.map (·.2.deadline) else []
    if own.isNearlySpent then some 0 else ((toWrite ++ [own.paths.deadline, idle, alive, own.earlyUntil] ++ own.datagrams.map (·.until')).filterMap id).min?



/-- The path may have become narrower (`SizeSearch.doubt`). -/
def doubtSize (own : Connection) : Connection :=
  let most := (SizeSearch.start own.choices.paths (own.theirParameters.getD {}).max_udp_payload_size).most
  let paths := own.paths.update own.paths.active fun path => { path with sizes := path.sizes.doubt most }
  { own with paths, recovery := if paths.now.sizes.size ≠ own.paths.now.sizes.size then own.recovery.resize paths.now.sizes.size else own.recovery }

/-- What the time has done. Whoever has a clock calls it at `deadline`.

* "the connection is silently closed and its state is discarded when it remains idle for longer than the minimum of the max_idle_timeout value advertised by both endpoints" (see RFC 9000, 10.1).
* "Once its closing or draining state ends, an endpoint SHOULD discard all connection state" (RFC 9000, 10.2).
* A connection whose keys or whose numbers are at their end closes, the last one without a word (`isNearlySpent`).
* Packets are lost, or a probe goes out (`Recovery.expire`).
* "An endpoint that sends packets close to the effective timeout risks having them be discarded at the peer" (see RFC 9000, 10.1.1), so the PING that keeps a connection goes out long before.

[RFC 9000: 10/5; 12.3/20; RFC 9002: A.9/4] -/
def expire (own : Connection) (now : Nat) : Connection × List ConnectionEvent :=
  match own.phase with
  | .over => (own, [])
  | .draining until' | .closing until' .. => if until' ≤ now then ({ own with phase := .over }, []) else (own, [])
  | .running =>
    if own.idleTime.any fun time => own.activeAt + time < now then own.finish .idle
    else if mostPacketNumber ≤ own.numbers.application then own.finish .spent
    else if own.isNearlySpent then own.close ErrorCode.AEAD_LIMIT_REACHED false .empty now
    else
      let (found, recovery) := own.recovery.expire now
      let own := { own.withoutEarly now with recovery }
      let (own, events) := match found with
        | .nothing => (own, [])
        | .lost space packets => own.lostAll space packets
        | .probe space =>
          let own := if own.choices.paths.mostProbes ≤ own.recovery.pto_count then own.doubtSize else own
          ({ own.onProbe space with streams := own.streams.remind }, [])
      let (late, datagrams) := own.datagrams.partition fun one => one.until'.any (· ≤ now)
      let (own, events) := ({ own with datagrams }, events ++ late.map fun one => .datagramEnded one.id false)
      let isQuiet := own.isConfirmed && !own.hasAsked && own.choices.keepsAlive.any fun time => own.activeAt + time ≤ now
      let own := { own with owesPing := own.owesPing || isQuiet }
      let before := own.paths.active
      let failed := own.paths.all.filter fun path => match path.validation with | .waiting until' => until' ≤ now | _ => false
      let (hasPath, paths) := own.paths.expire now
      let own := { own with paths }
      let gone := failed.map fun path => ConnectionEvent.path path.id false
      if !hasPath then let (own, more) := own.finish .noPath; (own, events ++ gone ++ more)
      else
        let (own, more) := if paths.active ≠ before then own.enter paths.active now else own.goOn now
        (own, events ++ gone ++ more)

/-! ## What an application asks for -/

/-- Open a stream, for one direction or for both, when the peer allows another one. -/
def openStream (own : Connection) (isOneWay : Bool) (urgency : Nat := 3) : Option Nat × Connection :=
  let (id, streams) := own.streams.openNew isOneWay urgency
  (id, { own with streams })

/-- Write to a stream, and end it with `isLast`. -/
def write (own : Connection) (id : Nat) (bytes : Bytes) (isLast : Bool := false) : Connection :=
  { own with streams := own.streams.onSending id fun sending => if isLast then (sending.write bytes).finish else sending.write bytes }

/-- Read at most so many bytes of a stream, and whether they are the last ones. -/
def read (own : Connection) (id most : Nat) : (Bytes × Bool) × Connection :=
  let (found, streams) := own.streams.read id most
  (found, { own with streams })

/-- Give up writing to a stream, or reading from it, each with a code of the application. [RFC 9000: 11.2/1, 3, 5, 6] -/
def resetStream (own : Connection) (id code : Nat) : Connection :=
  { own with streams := own.streams.onSending id (·.abort code) }

/-- [RFC 9000: 11.2/5] -/
def stopStream (own : Connection) (id code : Nat) : Connection :=
  { own with streams := own.streams.stopReading id code }

/-- How many bytes a datagram of the application may have now, or `none` when the peer takes none: "An endpoint MUST NOT send DATAGRAM frames until it has received the max_datagram_frame_size transport parameter with a non-zero value during the handshake (or during a previous handshake if 0-RTT is used). An endpoint MUST NOT send DATAGRAM frames that are larger than the max_datagram_frame_size value it has received from its peer" (RFC 9221, 3).
"Note that while the max_datagram_frame_size transport parameter places a limit on the maximum size of DATAGRAM frames, that limit can be further reduced by the max_udp_payload_size transport parameter and the Maximum Transmission Unit (MTU) of the path between endpoints" (RFC 9221, 5).
[RFC 9000: 19.21/4; RFC 9221: 3/4] -/
def datagramRoom (own : Connection) : Option Nat :=
  let most := own.streams.theirs.max_datagram_frame_size
  let path := own.paths.now
  -- A short header with a number of 4 bytes and its tag, the type of the frame and its length.
  let front := 1 + ((own.theirs.on path.id).getD .empty).size + 4 + 16
  if most = 0 then none else some (min (most - 3) (path.sizes.size - front - 3))

/-- Send a datagram of the application, which goes out once or never, until a time if there is one, and its number for `datagramEnded`; `none` when it is too large or too many wait. "DATAGRAM frames cannot be fragmented; therefore, application protocols need to handle cases where the maximum datagram size is limited by other factors" (RFC 9221, 5). -/
def sendDatagram (own : Connection) (data : Bytes) (urgency : Nat := 3) (until' : Option Nat := none) : Option (Nat × Connection) := do
  guard ((← own.datagramRoom) ≥ data.size && own.datagrams.length < own.choices.mostDatagrams && own.phase = .running)
  return (own.nextDatagram, { own with datagrams := own.datagrams ++ [{ id := own.nextDatagram, data, urgency, until' }], nextDatagram := own.nextDatagram + 1 })

/-- Ask whether the peer is still there: "The PING frame can be used to keep a connection alive when an application or application protocol wishes to prevent the connection from timing out" (RFC 9000, 19.2).
[RFC 9000: 5.3/16; 10.1.1/2; 19.2/1] -/
def ping (own : Connection) : Connection :=
  { own with owesPing := true }

/-- New keys as soon as they may come (RFC 9001, 6.1): the next packet then has them. -/
def renewKeys (own : Connection) : Connection :=
  { own with wantsKeys := true }

/-- How many connection IDs the peer should still get, and another one of them with its token: "An endpoint that selects a zero-length connection ID during the handshake cannot issue a new connection ID" (see RFC 9000, 5.1.1). They go out once the handshake is complete. All of ours have the length of the first one, for a short header doesn't say it: "The length of the Destination Connection ID field is expected to be known to endpoints" (RFC 9000, 5.1).
[RFC 9000: 9.5/23] -/
def missingIds (own : Connection) : Nat :=
  if own.handshake.isComplete then own.ours.missing else 0

def issueId (own : Connection) (id token : Bytes) : Option Connection := do
  guard (own.ours.all.all (·.id.size = id.size))
  return { own with ours := ← own.ours.issue id token }

/-- What a server gives a client for its next connection: a token, and a ticket. "A server MAY provide clients with an address validation token during one connection that can be used on a subsequent connection" (RFC 9000, 8.1.3).
[RFC 9000: 19.7/1] -/
def giveToken (own : Connection) (token : Bytes) : Connection :=
  if own.isServer && !token.isEmpty then { own with tokens := own.tokens ++ [token] } else own

/-- A step of the handshake that somebody has said something for, and the packets that waited for its keys. -/
def withHandshake (own : Connection) (next : Handshake → HandshakeStep) (now : Nat) : Connection × List ConnectionEvent :=
  own.orClose (do
    let (handshake, events) ← next own.handshake
    let (own, events) ← { own with handshake }.absorb events now
    openStored now own.stored.length own events) now

/-- [RFC 9000: 7/8] -/
def certified (own : Connection) (said : Except Tls13.Problem Tls13.Subject) (now : Nat) : Connection × List ConnectionEvent :=
  own.withHandshake (·.certified said now) now

/-- [RFC 9000: 7/9] -/
def identified (own : Connection) (identity : Tls13.Identity) (now : Nat) : Connection × List ConnectionEvent :=
  own.withHandshake (·.identified identity) now

def giveTicket (own : Connection) (identity : Bytes) (ageAdd lifetime : Nat) (isEarly : Bool) (now : Nat) : Connection × List ConnectionEvent :=
  own.withHandshake (·.giveTicket identity ageAdd lifetime isEarly) now

/-- A server's answer to a client, whose parameters have to name the version (RFC 9368, 2.3). Its own go with it. [RFC 9000: 8.1.2/18] -/
def answer (own : Connection) (stock : Tls13.Stock) (chance : Tls13.Chance.OfServer) (now : Nat) : Connection × List ConnectionEvent :=
  match own.parameters.write with
  | none => own.close ErrorCode.INTERNAL_ERROR false .empty now
  | some bytes => own.withHandshake (·.answer { stock with others := ⟨.quic_transport_parameters, bytes⟩ :: stock.others.filter (·.extension_type != .quic_transport_parameters) } chance now) now

/-! ## Paths -/

/-- Whether the client may use another path now.

* "An endpoint MUST NOT initiate connection migration before the handshake is confirmed, as defined in Section 4.1.2 of [QUIC-TLS]" (RFC 9000, 9).
* "If the peer sent the disable_active_migration transport parameter, an endpoint also MUST NOT send packets (including probing packets; see Section 9.1) from a different local address to the address the peer used during the handshake, unless the endpoint has acted on a preferred_address transport parameter from the peer" (RFC 9000, 9), which `isPreferred` says.
* "An endpoint SHOULD NOT initiate migration with a peer that has requested a zero-length connection ID, because traffic over the new path might be trivially linkable to traffic over the old one" (RFC 9000, 9.5), and "An endpoint that exhausts available connection IDs cannot probe new paths or initiate migration, nor can it respond to probes or attempts by its peer to migrate" (RFC 9000, 9.5).
* "Clients are responsible for initiating all migrations" (RFC 9000, 9).

[RFC 9000: 8.2/20; 18.2/46, 47] -/
def mayMove (own : Connection) (isPreferred : Bool) : Bool :=
  !own.isServer && own.isConfirmed && own.phase = .running && (isPreferred || !(own.theirParameters.getD {}).disable_active_migration) && !own.theirs.isEmpty && own.theirs.all.any (·.path.isNone)

/-- Another path, `id`: the client asks whether the server can be reached there, and goes there with `isGoal` once it was: "An endpoint MAY probe for peer reachability from a new local address using path validation (Section 8.2) prior to migrating the connection to the new local address" (RFC 9000, 9.1). "Each endpoint validates its peer's address during connection establishment. Therefore, a migrating endpoint can send to its peer knowing that the peer is
willing to receive at the peer's current address" (RFC 9000, 9.2), so nothing limits what goes there. Only probes do before the answer, and for an address of the server's choice that has to be so: "A client that migrates to a preferred address MUST validate the address it chooses before migrating; see Section 21.5.3" (RFC 9000, 9.6.2), and "A client MUST NOT send non-probing frames to a preferred address prior to validating that address; see Section 8" (RFC 9000, 21.5.3).

`none` when it may not. "A client MUST NOT use these for other connections, including connections that are resumed from the current connection" (see RFC 9000, 9.6.2): nothing here keeps a preferred address. And nothing moves by itself: "Changing address can cause a peer to reset its congestion control state (see Section 9.4), so addresses SHOULD only be changed infrequently" (RFC 9000, 9.5).
[RFC 9000: 8.2/1, 16, 19; 9.2/4, 5; 9.6.1/4; 9.6.3/1] -/
def tryPath (own : Connection) (id : Nat) (isPreferred isGoal : Bool) (random : UInt8) (now : Nat) : Option Connection := do
  guard (own.mayMove isPreferred && (own.paths.path? id).isNone)
  let theirs ← own.theirs.pick id
  let paths := (own.paths.add id true random).update id fun path => { path with isGoal, isPreferred }.prove own.probeTime now
  return { own with theirs, paths }

/-- The address that the server prefers, of the family that our own one has: "Once the handshake is confirmed, the client SHOULD select one of the two addresses provided by the server and initiate path validation (see Section 8.2)" (RFC 9000, 9.6.1), and "A client that migrates to a new address SHOULD use a preferred address from the same address family for the server" (RFC 9000, 9.6.3). One of zeros alone is none (see RFC 9000, 18.2).

A server that isn't on this machine can't send us to this machine: "Endpoints SHOULD NOT allow connections or migration to a loopback address if the same service was previously available at a different interface or if the address was provided by a service at a non-loopback address" (RFC 9000, 21.5.6). All others are taken: "Endpoints SHOULD NOT refuse to use an address unless they have specific knowledge about the network indicating that sending datagrams to unvalidated addresses in a given range is not safe" (RFC 9000, 21.5.6). -/
def preferredAddress (own : Connection) (isIPv6 isLocal : Bool) : Option (Bytes × Nat) := do
  guard own.isConfirmed
  let preferred ← (own.theirParameters.getD {}).preferred_address
  let (address, port) := if isIPv6 then (preferred.ipv6_address, preferred.ipv6_port) else (preferred.ipv4_address, preferred.ipv4_port)
  let isLoopback := if isIPv6 then address == Crypto.ofNatBE 16 1 else address[0]? = some 127
  guard (port ≠ 0 && address.data.any (· ≠ 0) && (isLocal || !isLoopback))
  return (address, port)

/-- Another connection ID on the path in use, when the peer has given one: "A client might wish to reduce linkability by switching to a new connection ID, source UDP port, or IP address (see [RFC8981]) when sending traffic after a period of inactivity" (RFC 9000, 9.5). -/
def changeId (own : Connection) : Connection :=
  match own.theirs.change own.paths.active with
  | some theirs => { own with theirs, paths := own.paths.update own.paths.active (·.rename) }
  | none => own

/-- The socket says that a path doesn't carry 1,200 bytes: "If a QUIC endpoint determines that the PMTU between any pair of local and remote IP addresses cannot support the smallest allowed maximum datagram size of 1200 bytes, it MUST immediately cease sending QUIC packets, except for those in PMTU probes or those containing CONNECTION_CLOSE frames, on the affected path. An endpoint MAY terminate the connection if an alternative path cannot be found" (RFC 9000, 14.2): it goes back to the path before, and without one "An endpoint that has no valid network path to its peer MAY signal this using the
NO_VIABLE_PATH connection error, noting that this is only possible if the network path exists but does not support the required MTU (Section 14)" (RFC 9000, 8.2.4). [RFC 9000: 8.2.4/9] -/
def tooNarrow (own : Connection) (id now : Nat) : Connection × List ConnectionEvent :=
  let paths := own.paths.update id fun path => { path with validation := .failed, challengeAt := none, challenges := [], isGoal := false }
  let failed := ConnectionEvent.path id false
  if id ≠ own.paths.active then ({ own with paths }, [failed])
  else match paths.before with
    | some before => let (own, events) := { own with paths := { paths with before := none } }.enter before now; (own, failed :: events)
    | none => let (own, events) := own.close ErrorCode.NO_VIABLE_PATH false .empty now; (own, failed :: events)

/-- The peer sends from a place that we have not seen: a path of it, for which whoever has the socket takes this number. A packet from there is looked at like all others, and "Servers SHOULD initiate path validation to the client's new address upon receiving a probe packet from a different address; see Section 8" (RFC 9000, 9.6.3). -/
def addPath (own : Connection) (id : Nat) (random : UInt8) : Connection :=
  { own with paths := own.paths.add id false random }

/-- An ICMP message says that a datagram was too large (`SizeSearch.tooLarge`). `quoted` is what it has of the datagram, whose connection ID has to be one that is used on that path.
[RFC 9000: 14.3.3/2] -/
def tooLarge (own : Connection) (id size : Nat) (quoted : Bytes) : Connection :=
  let isQuoted := match own.theirs.on id with
    | some destination => (quoted.extract 1 (1 + destination.size) == destination || quoted.extract 6 (6 + destination.size) == destination) && quoted.size ≥ 1 + destination.size
    | none => false
  let paths := own.paths.update id fun path => { path with sizes := path.sizes.tooLarge size isQuoted }
  { own with paths, recovery := if id = paths.active && paths.now.sizes.size ≠ own.paths.now.sizes.size then own.recovery.resize paths.now.sizes.size else own.recovery }

end Connection

end Net.Quic
