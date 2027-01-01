import Net.Quic.Acks
import Net.Quic.ConnectionIds
import Net.Quic.KeyPhases
import Net.Run.QuicRecovery

/-!
# Packets of QUIC, asked line by line

`ask` is `quic-packets`, and `do` is one of these. Bytes are hexadecimal digits, and times are numbers.

- `seal` protects a packet, and `unseal` opens one. The keys are those of a `secret` and a `suite` by its name, or those of Initial packets for the connection ID `id`, of the server when it says `isServers`. `seal` has the `header` with its packet
  number, which takes `size` bytes, the whole `number` and the `payload`. `unseal` has the `packet`, the place `offset` of its number, and the `largest` number that came before.
- `retry` says whether a Retry `packet` answers an Initial packet to the connection ID `id`.
- `phases` begins with the 1-RTT keys of an endpoint, a `suite` and the secrets `write` and `read`. `write` makes a packet with a short header without connection ID from a `number` and a `payload`, `acked` being the largest number that it acknowledges. `read` opens one; `hear` has the largest number `acked`
  by a packet whose keys were of this `phase`. `renew` changes the keys when they are due, or when it `isWanted` and may be, with `isConfirmed`, and a `probe` and `now` for the times.
- `arrived` has a packet that came: its `number`, whether it is `quiet`, its mark, `codepoint`, and how long an acknowledgment may wait, `delay`. `acknowledge` gives the next ACK frame with at most so many `ranges`, and `forget` says that one with the largest number `acked` came. `ranges` reads an ACK frame.
- `ours` begins with a connection ID of ours, `id`, of which the peer takes `limit`; `issue` gives another one with its `token`; `replace` asks the peer to retire all of them; `new` gives the next frame, `lost` has the number of a lost one, and `retired` that of one which the peer has retired in a packet `to` an ID.
- `theirs` begins with the peer's `id`, and how many we take, `limit`; `address` has a preferred address; `known` has a NEW_CONNECTION_ID `frame`; `pick` and `leave` are about a `path`; `retire` gives the next number that has to be said to be retired, and `isReset` asks whether a `token` is the one of a `path`, 0 if nothing is said.
-/

namespace Net.Run

open Protocol (Json)
open Net.Quic

/-- What lasts from one question to the next. -/
structure QuicPackets where
  phases : Option KeyPhases := none
  arrived : Arrived := {}
  ours : OwnIds := .start .empty
  theirs : TheirIds := .start .empty 2

/-- A suite by its name. -/
def packetSuite (r : Json) : Except String PacketSuite := do
  let name ← r.get "suite" Json.str?
  let all : List (String × Tls.CipherSuite) :=
    [("TLS_AES_128_GCM_SHA256", .TLS_AES_128_GCM_SHA256), ("TLS_AES_256_GCM_SHA384", .TLS_AES_256_GCM_SHA384), ("TLS_CHACHA20_POLY1305_SHA256", .TLS_CHACHA20_POLY1305_SHA256)]
  let some suite := (all.lookup name).bind PacketSuite.of | throw s!"no suite `{name}`"
  return suite

def packetKeys (r : Json) : Except String PacketKeys := do
  let keys ← match ← digits? r "id" with
    | some id => pure ((initialKeys id).map fun (client, server) => (client, server))
    | none => pure ((PacketKeys.of (← packetSuite r) (← digits r "secret")).map fun own => (own, own))
  let some (client, server) := keys | throw "no keys"
  return if ← flag r "isServers" then server else client

/-- A header whose number takes the last `size` bytes. -/
def headerOf (bytes : Bytes) (size : Nat) : Header :=
  { first := bytes[0]?.getD 0, middle := bytes.extract 1 (bytes.size - size), number := bytes.extract (bytes.size - size) bytes.size }

/-- A packet with its header and its whole number. -/
def opened (keys : PacketKeys) (packet : Bytes) (offset : Nat) (largest : Option Nat) : Option (Header × Nat) := do
  let header ← keys.unmask packet offset
  return (header, decodePacketNumber largest (Crypto.toNatBE header.number) header.number.size)

def phasesOf (own : KeyPhases) : List (String × Json) :=
  [("writes", ofNat own.writePhase), ("reads", ofNat own.readPhase), ("written", ofNat own.written), ("isSpent", .bool own.isSpent), ("isNearlySpent", .bool own.isNearlySpent)]

/-- What the packets that came ask for. -/
def arrivedOf (own : Arrived) : Json := .obj [("deadline", ofOption ofNat own.deadline), ("isOwed", .bool own.isOwed)]

def oursOf (own : OwnIds) : Json :=
  .obj [("ids", .arr (own.all.map fun one => .arr [ofNat one.sequence, .ofHex one.id])), ("missing", ofNat own.missing)]

def theirsOf (own : TheirIds) : Json :=
  .obj [("ids", .arr (own.all.map fun one => .arr [ofNat one.sequence, .ofHex one.id, ofOption ofNat one.path])), ("retiring", .arr (own.retiring.map fun (number, isOwed) => .arr [ofNat number, .bool isOwed]))]

/-- The answer to a question about packets, and what lasts behind it. -/
def askQuicPackets (own : QuicPackets) (r : Json) : Except String (Json × QuicPackets) := do
  let ofFrame (frame : Frame) : Json := ofOption .ofHex (Frame.codec.write frame).toOption
  let now := (← nat? r "now").getD 0
  let probe := (← nat? r "probe").getD 0
  let code (code : Nat) : Json × QuicPackets := (.obj [("error", ofNat code)], own)
  let phases : Except String KeyPhases := own.phases.elim (.error "no keys yet") .ok
  let ours (next : OwnIds) : Json × QuicPackets := (oursOf next, { own with ours := next })
  let theirs (next : TheirIds) : Json × QuicPackets := (theirsOf next, { own with theirs := next })
  match ← r.get "do" Json.str? with
  | "seal" => return (ofOption .ofHex ((← packetKeys r).seal (headerOf (← digits r "header") (← nat r "size")) (← nat r "number") (← digits r "payload")), own)
  | "unseal" =>
    let (keys, packet) := (← packetKeys r, ← digits r "packet")
    let some (header, number) := opened keys packet (← nat r "offset") (← nat? r "largest") | return (.null, own)
    return (.obj [("header", .ofHex header.bytes), ("number", ofNat number), ("payload", ofOption .ofHex (keys.unseal header number packet))], own)
  | "retry" =>
    let some packet := (RetryPacket.codec.parse (← digits r "packet")).toOption | return (.null, own)
    return (.bool (isRetryOf (← digits r "id") packet), own)
  | "phases" =>
    let some phases := KeyPhases.start {} (← packetSuite r) (← digits r "write") (← digits r "read") | throw "no keys"
    return (.obj (phasesOf phases), { own with phases := some phases })
  | "write" =>
    let (phases, number, acked) := (← phases, ← nat r "number", ← nat? r "acked")
    let some size := packetNumberSize number acked | return (.null, own)
    let first : UInt8 := 0x40 ||| (if phases.bit then 4 else 0) ||| (size - 1).toUInt8
    let packet := phases.write.seal { first, middle := .empty, number := Crypto.ofNatBE size (number % 2 ^ (8 * size)) } number (← digits r "payload")
    return (ofOption .ofHex packet, { own with phases := some (phases.wrote number acked) })
  | "read" =>
    let (phases, packet) := ((← phases).prune now, ← digits r "packet")
    let some (header, number) := opened phases.read packet 1 (phases.highestRead) | return (.null, own)
    match phases.take header (header.first &&& 4 ≠ 0) number packet probe now with
    | .frames payload phase next => return (.obj ([("number", ofNat number), ("payload", .ofHex payload), ("phase", ofNat phase)] ++ phasesOf next), { own with phases := some next })
    | .forged => return (.null, own)
    | .wrong => return code ErrorCode.KEY_UPDATE_ERROR
  | "hear" =>
    match (← phases).hear (← nat r "phase") (← nat r "acked") now with
    | .ok next => return (.obj (phasesOf next), { own with phases := some next })
    | .error wrong => return code wrong
  | "renew" =>
    let next := (← phases).renew (← flag r "isConfirmed") (← flag r "isWanted") probe now
    return (.obj (phasesOf next), { own with phases := some next })
  | "arrived" =>
    let number ← nat r "number"
    if own.arrived.isDuplicate number then return (.null, own)
    let codepoint ← if (← r.getD "codepoint" some .null) == .null then pure .notEct else oneOf codepoints r "codepoint"
    let next := own.arrived.take {} number (!(← flag r "quiet")) codepoint ((← nat? r "delay").getD 0) now
    return (arrivedOf next, { own with arrived := next })
  | "acknowledge" =>
    let frame := own.arrived.frame? 3 true ((← nat? r "ranges").getD 32) now
    return (ofOption (fun frame => ofFrame (.ack frame)) frame, { own with arrived := own.arrived.sent })
  | "forget" => return (arrivedOf (own.arrived.forget (← nat r "acked")), { own with arrived := own.arrived.forget (← nat r "acked") })
  | "ranges" =>
    let some frame := (AckFrame.codec.parse (← digits r "frame")).toOption | return code ErrorCode.FRAME_ENCODING_ERROR
    let some ranges := frame.ranges? | return code ErrorCode.FRAME_ENCODING_ERROR
    return (.obj [("ranges", .arr (ranges.map fun (low, high) => .arr [ofNat low, ofNat high])), ("delay", ofNat (frame.delay 3)),
      ("counts", ofOption (fun counts => .arr [ofNat counts.ect0, ofNat counts.ect1, ofNat counts.ce]) frame.counts)], own)
  | "ours" => return ours { OwnIds.start (← digits r "id") with limit := (← nat? r "limit").getD 2 }
  | "issue" =>
    let some next := own.ours.issue (← digits r "id") (← digits r "token") | return (.null, own)
    return ours next
  | "replace" => return ours own.ours.replace
  | "new" =>
    let some (frame, next) := own.ours.takeNew | return (.null, own)
    return (ofFrame (.new_connection_id frame), { own with ours := next })
  | "lost" => return ours (own.ours.lost (← nat r "number"))
  | "retired" =>
    match own.ours.retire (← nat r "number") (← digits r "to") with
    | .ok next => return ours next
    | .error wrong => return code wrong
  | "theirs" => return theirs (.start (← digits r "id") ((← nat? r "limit").getD 2))
  | "address" =>
    let some address := (PreferredAddress.codec.parse (← digits r "address")).toOption | return (.null, own)
    return theirs (own.theirs.prefer address)
  | "known" =>
    let some frame := (NewConnectionIdFrame.codec.parse (← digits r "frame")).toOption | return code ErrorCode.FRAME_ENCODING_ERROR
    match own.theirs.hear frame with
    | .ok next => return theirs next
    | .error wrong => return code wrong
  | "pick" =>
    let some next := own.theirs.pick (← nat r "path") | return (.null, own)
    return theirs next
  | "leave" => return theirs (own.theirs.leave (← nat r "path"))
  | "retire" =>
    let some (number, next) := own.theirs.takeRetired | return (.null, own)
    return (ofNat number, { own with theirs := next })
  | "isReset" => return (.bool (own.theirs.isReset (← digits r "token") ((← nat? r "path").getD 0)), own)
  | other => throw s!"nothing to do for `{other}`"

end Net.Run
