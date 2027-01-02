import Net.Quic.Frames

/-!
# Datagrams that come

How a connection takes a datagram apart, opens its packets, and does what their frames say. "Packets that are matched to an existing connection are discarded if the packets are inconsistent with the state of that connection" (RFC 9000, 5.2), and here that is no error: whoever can send a datagram to us must not be able to end a connection with it.
-/

namespace Net.Quic

namespace Connection

/-! ## The end -/

/-- How long a closing or draining connection stays: "These states SHOULD persist for at least three times the current PTO interval as defined in [QUIC-RECOVERY]" (RFC 9000, 10.2). -/
def lastTime (own : Connection) (now : Nat) : Nat :=
  now + 3 * own.probeTime

/-- The peer has ended the connection, with a CONNECTION_CLOSE frame or a stateless reset: "After receiving a CONNECTION_CLOSE frame, endpoints enter the draining state; see Section 10.2.2" (RFC 9000, 10.2), and "If the last 16 bytes of the datagram are identical in value to a stateless reset token, the endpoint MUST enter the draining period and not send any further packets on this connection" (RFC 9000, 10.3.1).

"An endpoint MAY enter the draining state from the closing state if it receives a CONNECTION_CLOSE frame, which indicates that the peer is also closing or draining. In this case, the draining state ends when the closing state would have ended" (RFC 9000, 10.2.2).
[RFC 9000: 10.2.2/9] -/
def drain (own : Connection) (why : Ending) (now : Nat) : Connection × List ConnectionEvent :=
  match own.phase with
  | .running => ({ own with phase := .draining (own.lastTime now), stored := [], datagrams := [], streams := own.streams.close }, [.ended why])
  | .closing until' .. => ({ own with phase := .draining until' }, [])
  | .draining _ | .over => (own, [])

/-- What the frame says of the reason: "The CONNECTION_CLOSE frame with a type of 0x1c is used to signal errors at only the QUIC layer, or the absence of errors (with the NO_ERROR code). The CONNECTION_CLOSE frame with a type of 0x1d is used to signal an error with the application that uses QUIC" (RFC 9000, 19.19). -/
def endingOf (frame : ConnectionCloseFrame) : Ending :=
  .theirs frame.error_code.value frame.frame_type.isNone frame.reason_phrase

/-! ## Retry and Version Negotiation -/

/-- A Retry packet came: "The client responds to a Retry packet with an Initial packet that includes the provided Retry token to continue connection establishment" (RFC 9000, 17.2.5.2).

* "A client MUST accept and process at most one Retry packet for each connection attempt. After the client has received and processed an Initial or Retry packet from the server, it MUST discard any subsequent Retry packets that it receives" (RFC 9000, 17.2.5.2).
* "Clients MUST discard Retry packets that have a Retry Integrity Tag that cannot be validated; see Section 5.8 of [QUIC-TLS]" (RFC 9000, 17.2.5.2), and "A client MUST discard a Retry packet with a zero-length Retry Token field" (RFC 9000, 17.2.5.2).
* "A client MUST discard a Retry packet that contains a Source Connection ID field that is identical to the Destination Connection ID field of its Initial packet. The client MUST use the value from the Source Connection ID field of the Retry packet in the Destination Connection ID field of subsequent packets that it sends" (RFC 9000, 17.2.5.1). "Changing the Destination Connection ID field also results in a change to the keys used to protect the
  Initial packet" (RFC 9000, 17.2.5.2), and "The client MUST NOT change the Source Connection ID because the server could include the connection ID as part of its token validation logic; see Section 8.1.4" (RFC 9000, 17.2.5.2).
* "The client ignores Retry packets using other versions" (RFC 9369, 4.1).
* "A client SHOULD attempt to resend data in 0-RTT packets after it sends a new Initial packet" (RFC 9000, 17.2.3): "A client MAY attempt 0-RTT after receiving a Retry packet by sending 0-RTT packets to the connection ID provided by the server" (RFC 9000, 17.2.5.3). So all that was sent counts as lost, and "A client MUST NOT reset the packet number for any packet number space after processing a Retry packet" (RFC 9000, 17.2.5.3): the numbers go on.
* The time until now is a first guess of the round trip (RFC 9002, 6.3).

[RFC 9000: 7.2/13, 16; 7.3/22; 8.1/21; 8.1.2/2, 16, 17; 8.1.3/5, 23; 17.2.5/7; 17.2.5.2/7, 9; 17.2.5.3/1, 2, 11; RFC 9001: 4.6.2/10, 11; 5.2/11; RFC 9369: 4.1/5] -/
def onRetry (own : Connection) (version : Version) (packet : RetryPacket) (now : Nat) : Connection × List ConnectionEvent :=
  let isWrong := own.isServer || own.retrySource.isSome || own.peerSource.isSome || version ≠ own.handshake.original || packet.retry_token.isEmpty ||
    packet.source_connection_id == own.original || !isRetryOf own.original packet version
  if isWrong then (own, [])
  else match own.handshake.withInitialKeys packet.source_connection_id version with
    | none => (own, [])
    | some handshake =>
      let sent := own.recovery.spaces.application.sent_packets
      let rtt := if own.recovery.pto_count = 0 then some (now - own.handshake.begun) else none
      let (own, _) := own.lostAll .application sent
      let recovery := own.recovery.restart now rtt
      ({ own with
        handshake := handshake.again, recovery, token := packet.retry_token, canGreaseBit := false, retrySource := some packet.source_connection_id
        theirs := .start packet.source_connection_id own.theirs.limit none own.choices.ids }, [])

/-- A Version Negotiation packet came (`Version.answer`): "Upon receiving the Version Negotiation packet, the client SHALL search for a version it supports in the list provided by the server" (RFC 9368, 2.1). Whoever began the connection begins another one: "the connection attempt prior to receiving the Version Negotiation packet is distinct from the connection with the incompatible version that follows" (see RFC 9368, 2.4).
[RFC 9000: 12.1/3; 17.2.1/20; RFC 9368: 2.1/12] -/
def onNegotiation (own : Connection) (packet : VersionNegotiationPacket) : Connection × List ConnectionEvent :=
  let isFirst := !own.isServer && own.peerSource.isNone && own.retrySource.isNone && !own.hasReacted
  let source := (own.ours.all.head?.map (·.id)).getD .empty
  match Version.answer own.choices.versions own.handshake.original isFirst own.original source packet with
  | .ignore => (own, [])
  | .again version => own.finish (.otherVersion version)
  | .abandon => own.finish .noVersion

/-! ## Opening a packet -/

/-- What became of a packet before its frames are looked at. -/
inductive Unsealed where
  /-- Its number, its frames and the phase of its keys, and the connection with the keys behind it. -/
  | frames (number : Nat) (payload : Bytes) (first : UInt8) (phase : Nat) (own : Connection)
  /-- Its keys are not there yet. -/
  | early
  /-- It is thrown away. -/
  | nothing
  /-- It did not open, which counts when there was a key. -/
  | forged
  /-- The peer did what it may not. -/
  | wrong (code : Nat)

/-- The keys for reading a packet of a level, when there are some: "Because packets could be reordered on the wire, QUIC uses the packet type to indicate which keys were used to protect a given packet, as shown in Table 1" (RFC 9001, 4).

* An Initial packet of a server that has changed the version is read with the keys of that one (RFC 9369, 4.1): "Both endpoints MUST send Handshake and 1-RTT packets using the negotiated version. An endpoint MUST drop packets using any other version" (RFC 9369, 4.1).
* "A client MUST NOT attempt to decrypt 0-RTT packets it receives and instead MUST discard them" (RFC 9001, 5.6).

[RFC 9000: 5.2.1/6; RFC 9001: 4.1.4/22; RFC 9368: 4/43] -/
def keysFor (own : Connection) (packet : Sealed) : Option PacketKeys :=
  match packet.kind with
  | .initial => (own.handshake.initialReads.find? fun (version, _) => packet.version = some version).map (·.2)
  | .zeroRtt => if own.isServer && packet.version = some own.handshake.original then own.handshake.early else none
  | .handshake => if packet.version = some own.handshake.version then own.handshake.handshake.map (·.2) else none
  | .oneRtt => none

/-- Whether the keys of a packet can still come, so that it is worth keeping: "While waiting for TLS processing to complete, an endpoint SHOULD buffer received packets if they might be processed using keys that are not yet available" (RFC 9001, 4.1.4). "Received packets protected with 1-RTT keys MAY be stored and later decrypted and used once the handshake is complete" (RFC 9001, 5.7). -/
def isEarly (own : Connection) (packet : Sealed) : Bool :=
  match packet.kind with
  | .initial => false
  | .zeroRtt => own.isServer && own.handshake.early.isNone && !own.handshake.isComplete
  | .handshake => own.handshake.handshake.isNone && !own.isConfirmed
  | .oneRtt => !own.handshake.isComplete

/-- Open a packet: "When processing packets, an endpoint first removes the header protection" (RFC 9001, 5.3), then it finds the whole number, and then the frames, whatever its reserved bits say: "Discarding such a packet after only removing header protection can expose the endpoint to attacks" (see RFC 9000, 17.2). "Even if it has 1-RTT secrets, a client MUST NOT process incoming 1-RTT protected packets before the TLS handshake is complete" (RFC 9001, 5.7).

"Duplicate suppression MUST happen after removing packet protection for the reasons described in Section 9.5 of [QUIC-TLS]" (RFC 9000, 12.3). [RFC 9000: 17.1/11; RFC 9001: 5.7/13] -/
def unsealed (own : Connection) (packet : Sealed) (now : Nat) : Unsealed :=
  let arrived := own.arrived.get packet.kind.space
  let number (header : Header) : Nat := decodePacketNumber (arrived.largest.map (·.1)) (Crypto.toNatBE header.number) header.number.size
  match packet.kind, if own.handshake.isComplete then own.handshake.application else none with
  | .oneRtt, none => if own.isEarly packet then .early else .nothing
  | .oneRtt, some phases =>
    let phases := phases.prune now
    match phases.read.unmask packet.bytes packet.offset with
    | none => .nothing
    | some header =>
      let number := number header
      match phases.take header (header.first &&& 4 ≠ 0) number packet.bytes own.probeTime now with
      | .forged => .forged
      | .wrong => .wrong ErrorCode.KEY_UPDATE_ERROR
      | .frames payload phase phases =>
        if arrived.isDuplicate number then .nothing else .frames number payload header.first phase { own with handshake := { own.handshake with application := some phases } }
  | _, _ =>
    match own.keysFor packet with
    | none => if own.isEarly packet then .early else .nothing
    | some keys => match keys.unmask packet.bytes packet.offset with
      | none => .nothing
      | some header =>
        let number := number header
        match keys.unseal header number packet.bytes with
        | none => .forged
        | some payload => if arrived.isDuplicate number then .nothing else .frames number payload header.first 0 own

/-! ## One packet -/

/-- The bits of a first byte that have to be 0: "An endpoint MUST treat receipt of a packet that has a non-zero value for these bits, after removing both packet and header protection, as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 17.3.1), and so for long headers: "An endpoint MUST treat receipt of a packet that has a non-zero value for these bits after removing both packet and header protection as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 17.2). -/
def hasReserved (kind : PacketKind) (first : UInt8) : Bool :=
  first &&& (if kind = .oneRtt then 0x18 else 0x0c) ≠ 0

/-- Whether a packet may be from this peer, before it is opened.

* "Packets containing a zero value for this bit are not valid packets in this version and MUST be discarded" (RFC 9000, 17.3.1), unless we have said that we take them: "An endpoint that advertises the grease_quic_bit transport parameter MUST accept packets with the QUIC Bit set to a value of 0" (RFC 9287, 3).
* "Valid packets sent to clients always include a Destination Connection ID that matches a value the client selects" (RFC 9000, 5.2.1). A client goes on sending to the ID of its own choice until the server has given one, so a server takes that too.
* A packet with a long header comes from the ID that the first one came from: "Any further changes to the Destination Connection ID are only permitted if the values are taken from NEW_CONNECTION_ID frames; if subsequent Initial packets include a different Source Connection ID, they MUST be discarded" (RFC 9000, 7.2).
* "clients that receive an Initial packet with a non-zero Token Length field MUST either discard the packet or generate a connection error of type PROTOCOL_VIOLATION" (see RFC 9000, 17.2.2). -/
def isMeant (own : Connection) (packet : Sealed) : Bool :=
  let isToUs := if packet.kind = .oneRtt then own.ours.has packet.destination else own.takes packet.destination
  (packet.fixedBit || own.parameters.grease_quic_bit) && isToUs && (packet.kind = .oneRtt || own.peerSource.all (· == packet.source)) && (own.isServer || packet.token.isEmpty)

/-- The peer has changed its address when a packet does more than probe and is the newest one: "An endpoint only changes the address to which it sends packets in response to the highest-numbered non-probing packet" (RFC 9000, 9.3). A server follows its client, and nobody follows a server: "If a client receives packets from an unknown server address, the client MUST discard these packets" (RFC 9000, 9), which whoever has the sockets does.

With IDs in use the new path needs one of its own: "If the recipient has no unused connection IDs from the peer, it will not be able to send anything on the new path until the peer provides one; see Section 9.5" (RFC 9000, 9.3). When the peer still uses the same one, we may too: "in which case it MAY continue to use the current connection ID with the new remote address while still sending from the same local address" (see RFC 9000, 9.5).
[RFC 9000: 9/6; 9.3/6; 9.3.2/5; 9.3.3/8; 9.5/8, 10] -/
def follow (own : Connection) (path now : Nat) (isNewId : Bool) : Connection × List ConnectionEvent :=
  if !own.isServer || path = own.paths.active || !own.handshake.isComplete then (own, [])
  else
    let before := own.paths.active
    let theirs := if isNewId then (own.theirs.pick path).getD own.theirs else { own.theirs with all := own.theirs.all.map fun one => if one.path = some before then { one with path := some path } else one }
    let paths := own.paths.follow path own.probeTime now
    let (own, events) := { own with theirs, paths }.enter path now
    (own, events)

/-- Do what the frames of a packet say, one after the other, up to a CONNECTION_CLOSE. -/
def runFrames (own : Connection) (stored : Stored) (phase now : Nat) (frames : List Frame) : Except Nat (Connection × List ConnectionEvent × Option Ending) :=
  let { packet, path, receivedAt, .. } := stored
  let step (state : Connection × List ConnectionEvent × Option Ending) (frame : Frame) : Except Nat (Connection × List ConnectionEvent × Option Ending) := do
    let (own, events, why) := state
    if why.isSome then return state
    let (own, more) ← own.onFrame packet.kind packet.destination path phase receivedAt now frame
    return (own, events ++ more, match frame with | .connection_close frame => some (endingOf frame) | _ => none)
  frames.foldlM step (own, [], none)

/-- A packet was opened (RFC 9000, 13.1): "An endpoint MUST treat receipt of a packet containing no frames as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 12.4), and "An endpoint MUST treat the receipt of a frame of unknown type as a connection error of type FRAME_ENCODING_ERROR" (RFC 9000, 12.4).

* "After processing the first Initial packet, each endpoint sets the Destination Connection ID field in subsequent packets it sends to the value of the Source Connection ID field that it received" (RFC 9000, 7.2), before its frames are looked at, for the server's parameters have to name it.
* A server whose client sends a Handshake packet knows its address: "Once an endpoint has successfully processed a Handshake packet from the peer, it can consider the peer address to have been validated" (RFC 9000, 8.1), and so does a client that gets one.
* A server needs no Initial keys any more then: "a server MUST discard Initial keys when it first successfully processes a Handshake packet" (see RFC 9001, 4.9.1).
* "An endpoint restarts its idle timer when a packet from its peer is received and processed successfully" (RFC 9000, 10.1).

[RFC 9000: 5.1/9; 7.2/2, 3, 13, 16; 7.3/18, 22; 13.4.1/8; 17.2.5.3/2; 21.9/4, 5; RFC 9002: 3/11] -/
def onOpened (own : Connection) (stored : Stored) (number : Nat) (payload : Bytes) (first : UInt8) (phase now : Nat) : ConnectionStep := do
  let { packet, path, codepoint, receivedAt } := stored
  if hasReserved packet.kind first then throw ErrorCode.PROTOCOL_VIOLATION
  if payload.isEmpty then throw ErrorCode.PROTOCOL_VIOLATION
  let some frames := (PacketPayload.codec.parse payload).toOption.map (·.frame) | throw ErrorCode.FRAME_ENCODING_ERROR
  let isFirst := own.peerSource.isNone && packet.kind ≠ .oneRtt
  let own := if isFirst then { own with peerSource := some packet.source, theirs := { own.theirs with all := own.theirs.all.map fun one => if one.sequence = 0 then { one with id := packet.source } else one } } else own
  let largest := (own.arrived.application.largest.map (·.1))
  let isNewId := own.ours.all.any fun one => one.id == packet.destination && !one.isUsed
  let space := packet.kind.space
  let delay := if space = .application then 1000 * own.parameters.max_ack_delay - own.choices.acks.alarms else 0
  -- Before the frames, for one of them can end the keys of this level, and then nobody acknowledges it.
  let own := { own with
    arrived := own.arrived.modify space (·.take own.choices.acks number (frames.any (·.isEliciting)) codepoint delay now receivedAt), activeAt := now, hasAsked := false, opened := own.opened + 1
    ours := own.ours.use packet.destination, useless := own.useless + 1 }
  let (own, events, why) ← own.runFrames stored phase now frames
  if own.choices.mostUseless < own.useless then throw ErrorCode.PROTOCOL_VIOLATION
  let own := if packet.kind = .handshake then { own with paths := own.paths.update path (·.free now) } else own
  let own := if packet.kind = .handshake && own.isServer then own.withoutKeys .initial now else own
  let own := if packet.kind = .oneRtt then { own with
      paths := own.paths.update path (·.turn own.isServer number (first &&& 0x20 ≠ 0)), earlyUntil := if own.handshake.early.isSome then own.earlyUntil <|> some (own.lastTime now) else none } else own
  match why with
  | some why => let (own, more) := own.drain why now; return (own, events ++ more)
  | none =>
    let isMove := packet.kind = .oneRtt && largest.all (· < number) && frames.any (!·.isProbing)
    let (own, more) := if isMove then own.follow path now isNewId else (own, [])
    return (own, events ++ more)

/-- A packet for this connection, which goes on waiting when its keys aren't there. Too many that don't open end the connection: "If the total number of received packets that fail authentication within the connection, across all keys, exceeds the integrity limit for the selected AEAD, the endpoint MUST immediately close the connection with a connection error of type AEAD_LIMIT_REACHED and not process any more packets" (RFC 9001, 6.6).

Initial packets have no strong protection, so an error in one of them ends nothing: "As the AEAD for Initial packets does not provide strong authentication, an endpoint MAY discard an invalid Initial packet. Discarding an Initial packet is permitted even where this specification otherwise mandates a connection error. An endpoint can only discard a packet if it does not process the frames in the packet or reverts the effects of any processing" (RFC 9000, 11.1).
That is so for what the packet itself has wrong; what TLS refuses in it is an error, for nobody would get further.
[RFC 9000: 5.2/12, 13; 10.2.3/21, 22; 12.2/16; 17.2.2/21; RFC 9001: 4.1.4/8; 6.6/19; 7/6] -/
def onSealed (own : Connection) (stored : Stored) (now : Nat) : ConnectionStep :=
  if !own.isMeant stored.packet then .ok (own, [])
  else match own.unsealed stored.packet now with
    | .nothing => .ok (own, [])
    | .early =>
      let own := if !own.isServer && own.handshake.handshake.isNone then own.hurry else own
      .ok ({ own with stored := if own.stored.length < own.choices.mostStored then own.stored ++ [stored] else own.stored }, [])
    | .forged =>
      let most := (own.handshake.application.map (·.write.suite.mostForgeries)).getD (2 ^ 36)
      if most ≤ own.forgeries then .error ErrorCode.AEAD_LIMIT_REACHED else .ok ({ own with forgeries := own.forgeries + 1 }, [])
    | .wrong code => .error code
    | .frames number payload first phase next => match next.onOpened stored number payload first phase now with
      | .error code => if stored.packet.kind = .initial && code < ErrorCode.CRYPTO_ERROR.1 && !own.isServer then .ok (own, []) else .error code
      | step => step

/-! ## A whole datagram -/

/-- The server answers in another version than that of our first packet: "The client learns the negotiated version by observing the first long header Version field that differs from the original version. If the client receives a CRYPTO frame from the server in the original version, it indicates that the negotiated version is equal to the original version" (RFC 9369, 4.1). It is one that we have offered, and the packet opens with the keys that Initial packets have in it, so that no
bit which changes on the way is taken for a version. [RFC 9369: 4/9] -/
def adopt (own : Connection) (packet : Sealed) (now : Nat) : Connection :=
  match packet.version with
  | some version =>
    let isOffered := (own.sentVersions.any (·.available_versions.contains version.number)) && own.choices.versions.contains version
    let isBegun := own.handshake.streams.initial.pieces.start ≠ 0
    if own.isServer || packet.kind ≠ .initial || version = own.handshake.version || own.handshake.version ≠ own.handshake.original || !isOffered || isBegun then own
    else match own.handshake.adopt (own.retrySource.getD own.original) version with
      | none => own
      | some handshake =>
        let next := { own with handshake := { handshake with initialReads := handshake.initialReads ++ own.handshake.initialReads } }
        if next.unsealed packet now matches .frames .. then next else own
  | none => own

/-- Packets that waited for keys which are there now: "These packets can be processed once keys are provided by TLS" (RFC 9001, 4.1.4). Each round opens one, so their count is enough.
[RFC 9000: 13.2.1/6] -/
def openStored (now : Nat) : (fuel : Nat) → Connection → List ConnectionEvent → ConnectionStep
  | 0, own, events => .ok (own, events)
  | fuel + 1, own, events => match own.stored.find? fun one => !own.isEarly one.packet with
    | none => .ok (own, events)
    | some one => do
      let (own, more) ← { own with stored := own.stored.erase one }.onSealed one now
      if own.phase ≠ .running then return (own, events ++ more)
      openStored now fuel own (events ++ more)

/-- One packet of a datagram, whose step begins with the events that there are. [RFC 9000: 12.2/15, 16; RFC 9001: 5.4.2/18] -/
def onOuter (own : Connection) (events : List ConnectionEvent) (packet : Outer) (path : Nat) (codepoint : Codepoint) (now : Nat) : ConnectionStep := do
  if own.phase ≠ .running then return (own, events)
  let (own, more) ← match packet with
    | .negotiation packet => pure (own.onNegotiation packet)
    | .retry version packet => pure (own.onRetry version packet now)
    | .unknown _ => pure (own, [])
    | .sealed packet =>
      let (own, more) ← (own.adopt packet now).onSealed { packet, path, codepoint, receivedAt := now } now
      openStored now own.stored.length own more
  return (own, events ++ more)

/-- Whether a datagram says that the peer knows nothing of this connection: "An endpoint detects a potential Stateless Reset using the trailing 16 bytes of the UDP datagram" (RFC 9000, 10.3.1). "However, the comparison MUST be performed when the first packet in an incoming datagram either cannot be associated with a connection or cannot be decrypted" (RFC 9000, 10.3.1), and "Endpoints MAY skip this check if any packet from a datagram is successfully processed" (RFC 9000, 10.3.1), so
`hasOpened` ends it. "However, endpoints MUST treat any packet ending in a valid stateless reset token as a Stateless Reset, as other QUIC versions might allow the use of a long header" (RFC 9000, 10.3). One has at least 21 bytes: "To give an example, with the set of AEAD functions defined in [QUIC-TLS], short header packets that are smaller than 21 bytes are never valid" (see RFC 9000, 10.3).
[RFC 9000: 10.3/7] -/
def isReset (own : Connection) (datagram : Bytes) (path : Nat) (hasOpened : Bool) : Bool :=
  !hasOpened && 21 ≤ datagram.size && own.theirs.isReset (datagram.extract (datagram.size - 16) datagram.size) path

end Connection

end Net.Quic
