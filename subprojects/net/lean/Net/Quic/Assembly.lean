import Net.Quic.Incoming

/-!
# Datagrams that go out

How a connection puts frames into packets and packets into datagrams. "A sender can minimize per-packet bandwidth and computational costs by including as many frames as possible in each QUIC packet" (RFC 9000, 13), and "When packets of different types need to be sent, endpoints SHOULD use coalesced packets to send them in the same UDP datagram" (RFC 9001, 4). Nobody waits for more frames here: whoever writes a lot asks for
the next datagram only afterwards.
-/

namespace Net.Quic

/-- What goes out: a datagram, the path that it takes, and the mark that its IP header gets. "UDP datagrams MUST NOT be fragmented at the IP layer. In IPv4 [IPv4], the Don't Fragment (DF) bit MUST be set if possible, to prevent fragmentation on the path" (RFC 9000, 14), for which whoever has the socket sets `isWhole`. -/
structure Datagram where
  path : Nat
  bytes : Bytes
  codepoint : Codepoint := .notEct
  isWhole : Bool := true
deriving DecidableEq, Repr

/-- A packet that is being filled. -/
structure Draft where
  outside : Outside
  keys : PacketKeys
  number : Nat
  /-- How many bytes its number takes. -/
  size : Nat
  payload : Bytes := .empty
  carried : List Carried := []
  isEliciting : Bool := false
  isInFlight : Bool := false
  /-- Its ACK frame, which is always the first one. -/
  ack : Option AckFrame := none
  asksForSize : Bool := false

namespace Draft

/-- With another frame, and what has to be known of it later. -/
def add (own : Draft) (frame : Frame) (carried : List Carried := []) : Draft :=
  { own with
    payload := own.payload ++ (Frame.codec.write frame).toOption.getD .empty, carried := own.carried ++ carried
    isEliciting := own.isEliciting || frame.isEliciting, isInFlight := own.isInFlight || frame.isInFlight }

/-- How many bytes the packet has when it goes out. -/
def whole (own : Draft) : Nat :=
  own.outside.overhead own.size + max own.payload.size (4 - own.size)

/-- With at least so many bytes: "PADDING frames can be used to increase the size of a packet" (RFC 9000, 19.1). Each of them is a byte 0. [RFC 9000: 19.1/3; RFC 9001: 4.9/12] -/
def expand (own : Draft) (bytes : Nat) : Draft :=
  if bytes ≤ own.whole then own else { own with payload := own.payload ++ Crypto.zeros (bytes - own.outside.overhead own.size - own.payload.size), isInFlight := true }

/-- The same for a packet with an ACK frame alone, which is then no packet in flight: its numbers take more bytes than they need (`AckFrame.widen`), and nothing is added. With PADDING it would count as in flight, and nobody acknowledges it for itself: "Packets containing only PADDING frames therefore consume congestion window but do not generate acknowledgments that will open the congestion window. To avoid a deadlock, a sender SHOULD ensure that other frames are sent periodically in addition to PADDING frames to elicit acknowledgments from the receiver" (RFC 9000, 13.2.7). An endpoint that only reads for a long time would have no room left in the end for what it wants to write. -/
def stretch (own : Draft) (frame : AckFrame) (bytes : Nat) : Draft :=
  { own with payload := (Frame.codec.write (.ack (frame.widen (bytes - own.whole)))).toOption.getD own.payload }

end Draft

namespace Connection

/-! ## Frames of one packet -/

/-- A connection and a packet that it fills, which has room for so many bytes of frames in all. -/
abbrev Filling := Connection × Draft

/-- An ACK frame, as many ranges of it as have room. "When sending a packet for any reason, an endpoint SHOULD attempt to include an ACK frame if one has not been sent recently. Doing so helps with timely loss detection at the peer" (see RFC 9000, 13.2). In the first two spaces nothing was delayed: "ACK frames MUST only be carried in a packet that has the same packet number space as the packet being acknowledged; see Section 12.1" (RFC 9000, 13.2.6).
[RFC 9000: 12.3/13, 14; 13.2.6/2; 17.2.3/15, 16; 19.3/11; RFC 9001: 4.9/5; RFC 9002: 3/10] -/
def addAck (most now : Nat) (filling : Filling) : Filling :=
  let (own, draft) := filling
  let space := draft.outside.kind.space
  let arrived := own.arrived.get space
  if draft.outside.kind = .zeroRtt || !arrived.isOwed then filling
  else
    let at' := if space = .application then now else (arrived.largest.map (·.2)).getD now
    let frames := [own.choices.acks.mostRanges, 8, 1].filterMap fun ranges => arrived.frame? own.parameters.ack_delay_exponent true ranges at'
    match frames.find? fun frame => (Frame.codec.write (.ack frame)).toOption.any (draft.payload.size + ·.size ≤ most) with
    | none => filling
    | some frame => ({ own with arrived := own.arrived.modify space (·.sent) }, { draft.add (.ack frame) [.ack frame.largest_acknowledged.value] with ack := some frame })

/-- The handshake bytes of the level: "QUIC assembles CRYPTO frames into QUIC packets, which are protected using QUIC packet protection" (RFC 9001, 4.1.3). -/
def addCrypto (most : Nat) : (fuel : Nat) → Filling → Filling
  | 0, filling => filling
  | fuel + 1, (own, draft) =>
    if draft.outside.kind = .zeroRtt then (own, draft)
    else match own.handshake.next draft.outside.kind.space (most - draft.payload.size) with
      | none => (own, draft)
      | some (frame, (first, last), handshake) => addCrypto most fuel ({ own with handshake }, draft.add (.crypto frame) [.crypto first last])

/-- A frame, if there is one, it may be in this packet, and it has room. -/
def addOne (most : Nat) (next : Connection → Option (Frame × List Carried × Connection)) (filling : Filling) : Filling :=
  let (own, draft) := filling
  match next own with
  | none => filling
  | some (frame, carried, after) =>
    let fits := (Frame.codec.write frame).toOption.any (draft.payload.size + ·.size ≤ most)
    if fits && frame.isAllowed draft.outside.kind then (after, draft.add frame carried) else filling

/-- As long as there is one. -/
def addAll (most : Nat) (next : Connection → Option (Frame × List Carried × Connection)) : (fuel : Nat) → Filling → Filling
  | 0, filling => filling
  | fuel + 1, filling =>
    let before := filling.2.payload.size
    let filling := addOne most next filling
    if filling.2.payload.size = before then filling else addAll most next fuel filling

/-- The next frame about the connection itself: that the handshake is done, tokens, our connection IDs, and those that we have retired. [RFC 9000: 7/20] -/
def nextOwn (own : Connection) : Option (Frame × List Carried × Connection) :=
  if own.owesDone then some (.handshake_done {}, [.handshakeDone], { own with owesDone := false })
  else if let some (sequence, theirs) := own.theirs.takeRetired then some (.retire_connection_id { sequence_number := .of sequence }, [.retired sequence], { own with theirs })
  else if let some (frame, ours) := own.ours.takeNew then some (.new_connection_id frame, [.newId frame.sequence_number.value], { own with ours })
  else match own.tokens with
    | token :: tokens => some (.new_token { token }, [.token token], { own with tokens })
    | [] => none

/-- The next datagram of the application: "When an application sends a datagram over a QUIC connection, QUIC will generate a new DATAGRAM frame and send it in the first available packet" (RFC 9221, 5). The most urgent one goes first, and before the data of streams that are not more urgent, for "QUIC implementations SHOULD present an API to applications to assign relative priorities to DATAGRAM frames with respect to each other and to QUIC streams" (RFC 9221, 5.1).
[RFC 9221: 5/2] -/
def nextDatagram? (own : Connection) : Option (Frame × List Carried × Connection) := do
  let one ← own.datagrams.foldl (init := none) fun (best : Option Waiting) one => if best.any (·.urgency ≤ one.urgency) then best else some one
  guard (own.streams.nextStream.all (one.urgency ≤ ·.urgency))
  return (.datagram { datagram_data := one.data, length := some (.of one.data.size) }, [.datagram one.id], { own with datagrams := own.datagrams.filter (·.id ≠ one.id) })

/-- All frames of streams that have room. [RFC 9000: 13/7] -/
def addStreams (most : Nat) : (fuel : Nat) → Filling → Filling
  | 0, filling => filling
  | fuel + 1, (own, draft) => match own.streams.take (most - draft.payload.size) with
    | some (frame, carried, streams) => addStreams most fuel (addAll most nextDatagram? 64 ({ own with streams }, draft.add frame [.stream carried]))
    | none => (own, draft)

/-! ## One packet -/

/-- The next number of a space, and the connection behind it. Some are left out: "It is permitted for some packet numbers to never be used, leaving intentional gaps" (RFC 9002, 3), for `isSkipped`: to find a peer that acknowledges what it hasn't got (RFC 9000, 21.4), and "If the sender wants to elicit a faster acknowledgment on PTO, it can skip a packet number to eliminate the acknowledgment delay" (RFC 9002, 6.2.4). -/
def reserve (own : Connection) (space : NumberSpace) (isSkipped : Bool) : Nat × Connection :=
  let number := own.numbers.get space
  if isSkipped then (number + 1, { own with skipped := own.skipped.set space (some number), numbers := own.numbers.set space (number + 1) }) else (number, own)

/-- What can be written now, in the order in which it goes into a datagram: "Coalescing packets in order of increasing encryption levels (Initial, 0-RTT, Handshake, 1-RTT; see Section 4.1.4 of [QUIC-TLS]) makes it more likely that the receiver will be able to process all the packets in a single pass" (RFC 9000, 12.2). "Once a client has installed 1-RTT keys, it MUST NOT send any more 0-RTT packets" (RFC 9001, 5.6).
[RFC 9000: 5/4; 7/17, 18, 20, 21; 7.4.1/33; 12/4; 17.2/3, 4; 17.2.3/13; RFC 9001: 4.1.4/18 to 20; 4.6/1; 4.6.1/3; 4.9.3/1; 5.6/11, 12] -/
def writable (own : Connection) : List (PacketKind × PacketKeys) :=
  let early := if own.isServer || own.handshake.application.isSome then none else own.handshake.early
  (own.handshake.initialWrite.map (.initial, ·)).toList ++ (early.map (.zeroRtt, ·)).toList ++ (own.handshake.handshake.map fun (write, _) => (.handshake, write)).toList ++ (own.handshake.application.map (.oneRtt, ·.write)).toList

/-- An empty packet of a kind for a path, to this connection ID. "The Destination Connection ID field in a Handshake packet contains a connection ID that is chosen by the recipient of the packet; the Source Connection ID includes the connection ID that the sender of the packet wishes to use; see Section 7.2" (RFC 9000, 17.2.4). `none` when no number is left.
[RFC 9000: 7.2/4, 12; 7.3/18, 22; 8.1/20; 8.1.2/2; 8.1.3/5; 17.2.5.3/1, 3; RFC 9287: 3.1/1, 4; RFC 9369: 4.1/20] -/
def blank (own : Connection) (kind : PacketKind) (keys : PacketKeys) (path : Path) (destination : Bytes) (isSkipped isBitSet : Bool) : Option Filling := do
  let (number, own) := own.reserve kind.space isSkipped
  let size ← packetNumberSize number (own.recovery.spaces.get kind.space).largest_acked_packet
  let outside : Outside := {
    kind, version := if kind = .zeroRtt then own.handshake.original else own.handshake.version, destination
    source := if kind = .oneRtt then .empty else (own.ours.all.head?.map (·.id)).getD .empty, token := if kind = .initial && !own.isServer then own.token else .empty
    fixedBit := isBitSet || !own.canGreaseBit, keyPhase := own.handshake.application.any (·.bit), spin := path.spinBit }
  return (own, { outside, keys, number, size })

/-- How many bytes a packet has at least. One with a short header is never so small that a stateless reset could be told from it: "To achieve that end, the endpoint SHOULD ensure that all packets it sends are at least 22 bytes longer than the minimum connection ID length that it requests the peer to include in its packets, adding PADDING frames as necessary" (RFC 9000, 10.3). -/
def shortest (own : Connection) (kind : PacketKind) : Nat :=
  if kind = .oneRtt then 22 + ((own.ours.all.map (·.id.size)).min?.getD 0) else 0

/-- Fill a packet of the path that is used. With `mayFly` the congestion controller has room; without it only an ACK frame goes out that can't wait: "Packets containing frames besides ACK or CONNECTION_CLOSE frames count toward congestion control limits" (see RFC 9002, 3).

* "Though an endpoint might retain older keys, new data MUST be sent at the highest currently available encryption level. Only ACK frames and retransmissions of data in CRYPTO frames are sent at a previous encryption level" (RFC 9001, 4.9).
* A probe has something that has to be acknowledged: "All probe packets sent on a PTO MUST be ack-eliciting" (RFC 9002, 6.2.4), and "When there is no data to send, the sender SHOULD send a PING or other ack-eliciting frame in a single packet, rearming the PTO timer" (RFC 9002, 6.2.4).
* "In such a case, a receiver could send a PING or other small ack-eliciting frame occasionally, such as once per round trip, to elicit an ACK from the peer" (RFC 9000, 13.2.4): here with every tenth packet that had none.

`none` for a packet with nothing that has to go out now. [RFC 9000: 12.2/10; 13/1; 13.2.1/14, 15; RFC 9221: 5/2; 5.4/1, 2] -/
def fill (most now : Nat) (mayFly : Bool) (filling : Filling) : Option Filling :=
  let (own, draft) := filling
  let space := draft.outside.kind.space
  let isProbe := own.probes.get space ≠ 0
  let (own, draft) := addAck most now (own, draft)
  let isDue := (filling.1.arrived.get space).deadline.any (· ≤ now)
  let (own, draft) :=
    if !mayFly then (own, draft)
    else
      let (own, draft) := addCrypto most 8 (own, draft)
      let (own, draft) := if space = .application then addStreams most 64 (addAll most nextDatagram? 64 (addAll most nextOwn 16 (own, draft))) else (own, draft)
      let asks := isProbe || space = .application && own.owesPing || draft.ack.isSome && own.quiet ≥ 10
      if asks && !draft.isEliciting then ({ own with owesPing := false }, draft.add (.ping {})) else (own, draft)
  if draft.isInFlight then some (own, draft)
  else if isDue then draft.ack.map fun frame => (own, draft.stretch frame (own.shortest draft.outside.kind))
  else none

/-! ## Sending -/

/-- A packet goes out: it is sealed, and everything that counts packets counts it.

* "An endpoint also restarts its idle timer when sending an ack-eliciting packet if no other ack-eliciting packets have been sent since last receiving and processing a packet" (RFC 9000, 10.1).
* "Thus, a client MUST discard Initial keys when it first sends a Handshake packet" (see RFC 9001, 4.9.1): "A client stops both sending and processing Initial packets when it sends its first Handshake packet" (RFC 9000, 17.2.2.1).

[RFC 9000: 10.1.2/5; 12.1/14; 12.3/19; 17.2.3/11; 17.2.4/6, 8; RFC 9002: 3/3, 4] -/
def emit (own : Connection) (draft : Draft) (path : Nat) (codepoint : Codepoint) (now : Nat) : Option (Bytes × Connection) := do
  let kind := draft.outside.kind
  let space := kind.space
  let bytes ← draft.outside.protect draft.keys draft.number draft.size draft.payload
  let packet : SentPacket (List Carried) := {
    packet_number := draft.number, ack_eliciting := draft.isEliciting, in_flight := draft.isInFlight, sent_bytes := bytes.size, time_sent := now, codepoint, path, asksForSize := draft.asksForSize
    carried := if kind = .zeroRtt then .early :: draft.carried else draft.carried }
  let acked := draft.carried.findSome? fun | .ack largest => some largest | _ => none
  let own := { own with
    numbers := own.numbers.set space (draft.number + 1), recovery := (own.recovery.sent space packet).arm now
    handshake := if kind = .oneRtt then { own.handshake with application := own.handshake.application.map (·.wrote draft.number acked) } else own.handshake
    firstOneRtt := if kind = .oneRtt then own.firstOneRtt <|> some draft.number else own.firstOneRtt
    earlyNumbers := if kind = .zeroRtt then draft.number :: own.earlyNumbers else own.earlyNumbers
    probes := if draft.isEliciting then own.probes.modify space (· - 1) else own.probes
    activeAt := if draft.isEliciting && !own.hasAsked then now else own.activeAt, hasAsked := own.hasAsked || draft.isEliciting
    quiet := if draft.isEliciting then 0 else own.quiet + 1 }
  let own := if kind = .handshake && !own.isServer then own.withoutKeys .initial now else own
  return (bytes, own)

/-- Some packets become one datagram of at least `least` bytes, by PADDING in the last one: "Clients MUST ensure that UDP datagrams containing Initial packets have UDP payloads of at least 1200 bytes, adding PADDING frames as necessary" (RFC 9000, 8.1). "QUIC implementations use PADDING frames or packet coalescing to ensure that datagrams are large enough" (RFC 9001, 4.3). No packet has fewer than `shortest`. -/
def emitAll (own : Connection) (drafts : List Draft) (path least now : Nat) : Option (Datagram × Connection) := do
  let last ← drafts.getLast?
  let others := (drafts.dropLast.map (·.whole)).sum
  let drafts := drafts.dropLast ++ [last.expand (max (least - others) (own.shortest last.outside.kind))]
  let codepoint := own.recovery.ecn.next
  let (bytes, own) ← drafts.foldlM (init := (ByteArray.empty, own)) fun (all, own) draft => do
    let (bytes, own) ← own.emit draft path codepoint now
    return (all ++ bytes, own)
  return ({ path, bytes, codepoint }, { own with paths := own.paths.update path (·.went bytes.size) })

end Connection

end Net.Quic
