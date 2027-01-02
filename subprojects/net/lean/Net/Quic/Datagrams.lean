import Net.Gen.Packets.QuicInvariants
import Net.Quic.FrameRules
import Net.Quic.Protection

/-!
# Packets in datagrams

"QUIC endpoints communicate by exchanging packets. Packets have confidentiality and integrity protection; see Section 12.1. Packets are carried in UDP datagrams; see Section 12.2" (RFC 9000, 12). `Outer.split` takes a datagram apart as far as that needs no keys, and `Outside.protect` makes a packet.

"QUIC defines two types of packet headers: long and short. Packets with a long header are identified by the most significant bit of the first byte being set; packets with a short header have that bit cleared" (RFC 8999, 5). "Packets with the long header are Initial (Section 17.2.2), 0-RTT (Section 17.2.3), Handshake (Section 17.2.4), and Retry
(Section 17.2.5). Version negotiation uses a version-independent packet with a long header; see Section 17.2.1" (RFC 9000, 12). "Packets with the short header are designed for minimal overhead and are used after a connection is established and 1-RTT keys are available; see Section 17.3" (RFC 9000, 12).
-/

namespace Net.Quic

/-! ## Reading -/

/-- A packet under protection: what everybody sees of it. -/
structure Sealed where
  kind : PacketKind
  /-- `none` for a short header, which says no version: it is that of the connection. -/
  version : Option Version
  destination : Bytes
  /-- Empty for a short header. -/
  source : Bytes := .empty
  /-- Of an Initial packet: "Token: The value of the token that was previously provided in a Retry packet or NEW_TOKEN frame; see Section 8.1" (RFC 9000, 17.2.2). -/
  token : Bytes := .empty
  /-- The QUIC Bit: "The QUIC Bit is defined as the second-most significant bit of the first byte of QUIC packets (that is, the value 0x40)" (RFC 9287, 3). -/
  fixedBit : Bool := true
  /-- The packet as it came, and where its number begins. -/
  bytes : Bytes
  offset : Nat
deriving DecidableEq, Repr

/-- What a datagram has. -/
inductive Outer where
  /-- "Upon receipt by a client, it will be identified as a Version Negotiation packet based on the Version field having a value of 0" (RFC 9000, 17.2.1): "A Version Negotiation packet is identifiable as such by the Version field, which is set to 0x00000000" (RFC 8999, 6). -/
  | negotiation (packet : VersionNegotiationPacket)
  | retry (version : Version) (packet : RetryPacket)
  | sealed (packet : Sealed)
  /-- A long header of a version that is not spoken here: all that can be read of it is what every version has (see RFC 8999, 5.1). -/
  | unknown (packet : Invariants.LongHeaderPacket)
deriving DecidableEq, Repr

namespace Outer

/-- The packet that a datagram begins with, and what is behind it.

* A short header: "A packet with a short header does not include a length, so it can only be the last packet included in a UDP datagram" (RFC 9000, 12.2). Its connection ID has `idSize` bytes: "The length of the Destination Connection ID is not encoded in packets with a short header and is not constrained by this specification" (RFC 8999, 5.2), and "The length of the
  Destination Connection ID field is expected to be known to endpoints" (RFC 9000, 5.1).
* A long header: "The next four bytes include a 32-bit Version field" (RFC 8999, 5.1), and "All other values are potentially valid" (see RFC 8999, 5.4) says that only 0 is none. "This field indicates the version of QUIC that is in use and determines how the rest of the protocol fields are interpreted" (RFC 9000, 17.2). "In QUIC version 1, this value MUST NOT exceed 20
  bytes. Endpoints that receive a version 1 long header with a value larger than 20 MUST drop the packet" (RFC 9000, 17.2), which `LongHeaderPacket.codec` has for both connection IDs.
* "Initial (Section 17.2.2), 0-RTT (Section 17.2.3), and Handshake (Section 17.2.4) packets contain a Length field that determines the end of the packet. The length includes both the Packet Number and Payload fields, both of which are confidentiality protected and initially of unknown length" (RFC 9000, 12.2). So the place of the number is that many bytes before the end.
* "Retry packets (Section 17.2.5), Version Negotiation packets (Section 17.2.1), and packets with a short header (Section 17.3) do not contain a Length field and so cannot be followed by other packets in the same UDP datagram" (RFC 9000, 12.2).

[RFC 8999: 5.2/4 to 6; 5.4/3; RFC 9000: 12.2/18; 17.2.1/23; RFC 9001: 5.4.2/13, 15] -/
def next (datagram : Bytes) (idSize : Nat) : Option (Outer × Bytes) := do
  let first ← datagram[0]?
  let fixedBit := first &&& 0x40 ≠ 0
  if first &&& 0x80 = 0 then
    let offset := 1 + idSize
    guard (offset < datagram.size)
    return (.sealed { kind := .oneRtt, version := none, destination := datagram.extract 1 offset, fixedBit, bytes := datagram, offset }, .empty)
  let whole ← (Invariants.LongHeaderPacket.codec.parse datagram).toOption
  if whole.version = 0 then
    return (.negotiation (← (VersionNegotiationPacket.codec.parse datagram).toOption), .empty)
  let some version := Version.of? whole.version | return (.unknown whole, .empty)
  -- From here on as version 1 has it.
  let plain := Version.changeAt datagram 0 version.plain
  let long ← (LongHeaderPacket.codec.parse plain).toOption
  let sealed (kind : PacketKind) (token : Bytes) (length stop : Nat) : Outer × Bytes :=
    (.sealed { kind, version, destination := long.destination_connection_id, source := long.source_connection_id, token, fixedBit, bytes := datagram.extract 0 stop, offset := stop - length }, datagram.extract stop datagram.size)
  match long.long_packet_type with
  | 0 => let (packet, stop) ← (InitialPacket.codec.read plain 0).toOption; return sealed .initial packet.token packet.length.value stop
  | 1 => let (packet, stop) ← (ZeroRttPacket.codec.read plain 0).toOption; return sealed .zeroRtt .empty packet.length.value stop
  | 2 => let (packet, stop) ← (HandshakePacket.codec.read plain 0).toOption; return sealed .handshake .empty packet.length.value stop
  | _ => return (.retry version (← (RetryPacket.codec.parse plain).toOption), .empty)

/-- The connection ID that a packet is for. -/
def destination : Outer → Bytes
  | .negotiation packet => packet.destination_connection_id
  | .retry _ packet => packet.destination_connection_id
  | .sealed packet => packet.destination
  | .unknown packet => packet.destination_connection_id

/-- All packets of a datagram: "Receivers MUST be able to process coalesced packets" (RFC 9000, 12.2), and "Every QUIC packet that is coalesced into a single UDP datagram is separate and complete" (RFC 9000, 12.2). What can't be read ends it. "Receivers SHOULD ignore any subsequent packets with a different Destination Connection ID than the first packet in the datagram"
(RFC 9000, 12.2), for "Receivers MAY route based on the information in the first packet contained in a UDP datagram" (RFC 9000, 12.2). [RFC 8999: 5/1; RFC 9001: 5.4.2/17] -/
def split (datagram : Bytes) (idSize : Nat) : List Outer :=
  let all := go datagram.size datagram
  all.filter fun packet => (all.head?.map (·.destination)) = some packet.destination
where
  go : Nat → Bytes → List Outer
    | 0, _ => []
    | fuel + 1, rest => match next rest idSize with
      | some (packet, rest) => packet :: go fuel rest
      | none => []

end Outer

/-! ## Writing -/

/-- All of a packet but its number and its frames. -/
structure Outside where
  kind : PacketKind
  version : Version := .one
  destination : Bytes
  source : Bytes := .empty
  token : Bytes := .empty
  /-- The QUIC Bit, and those of a short header: the one for its keys, and that of `Path.spin`. -/
  fixedBit : Bool := true
  keyPhase : Bool := false
  spin : Bool := false
deriving DecidableEq, Repr

namespace Outside

/-- How a packet is written that has this number and these bytes behind it, before it is protected, its header with the number of `size` bytes and the rest. The type is that of its version, "Reserved Bits" are 0: "The value included prior to protection MUST be set to 0" (see RFC 9000, 17.2), and the length takes 2 bytes, or 4 where these are too few.

"An Initial packet uses long headers with a type value of 0x00" (RFC 9000, 17.2.2), "A 0-RTT packet uses long headers with a type value of 0x01, followed by the Length and Packet Number fields; see Section 17.2" (RFC 9000, 17.2.3), "A Handshake packet uses long headers with a type value of 0x02, followed by the Length and Packet Number fields; see Section 17.2" (RFC 9000, 17.2.4),
and "A 1-RTT packet uses a short packet header" (RFC 9000, 17.3.1). [RFC 9000: 17.4/4; A.2/8] -/
def header (own : Outside) (number size behind : Nat) : Option Header := do
  let bytes := Crypto.ofNatBE size (number % 2 ^ (8 * size))
  let payload := Crypto.zeros behind
  let value := size + behind
  let length : VarInt := { value, bytes := if value < 2 ^ 14 then 2 else 4 }
  let common := (own.version.number, own.destination, own.source)
  let written ← match own.kind, common with
    | .initial, (version, destination_connection_id, source_connection_id) => (InitialPacket.codec.write { fixed_bit := own.fixedBit, version, destination_connection_id, source_connection_id, token := own.token, packet_number := bytes, packet_payload := payload, length }).toOption
    | .zeroRtt, (version, destination_connection_id, source_connection_id) => (ZeroRttPacket.codec.write { fixed_bit := own.fixedBit, version, destination_connection_id, source_connection_id, packet_number := bytes, packet_payload := payload, length }).toOption
    | .handshake, (version, destination_connection_id, source_connection_id) => (HandshakePacket.codec.write { fixed_bit := own.fixedBit, version, destination_connection_id, source_connection_id, packet_number := bytes, packet_payload := payload, length }).toOption
    | .oneRtt, (_, destination_connection_id, _) =>
      ((OneRttPacket.codec own.destination.size).write { fixed_bit := own.fixedBit, spin_bit := own.spin, key_phase := own.keyPhase, destination_connection_id, packet_number := bytes, packet_payload := payload }).toOption
  let first ← written[0]?
  let stop := written.size - behind
  return { first := if own.kind = .oneRtt then first else own.version.coded first, middle := written.extract 1 (stop - size), number := bytes }

/-- How many bytes a packet has besides its frames, when these and the rest make at most 2^14 bytes: its header, its number, and the 16 bytes of the tag. -/
def overhead (own : Outside) (size : Nat) : Nat :=
  let long := 7 + own.destination.size + own.source.size
  let front := match own.kind with
    | .initial => long + (VarInt.of own.token.size).bytes + own.token.size + 2
    | .zeroRtt | .handshake => long + 2
    | .oneRtt => 1 + own.destination.size
  front + size + 16

/-- A packet with these frames under its keys. "All QUIC packets" have room for a sample: "To ensure that sufficient data is available for sampling, packets are padded so that the combined lengths of the encoded packet number and protected payload is at least 4 bytes longer than the sample required for header protection" (RFC 9001, 5.4.2), so PADDING frames go behind frames that are
too few. "The payload of a packet that contains frames MUST contain at least one frame, and MAY contain multiple frames and multiple frame types" (RFC 9000, 12.4), and `none` is the answer for none. -/
def protect (own : Outside) (keys : PacketKeys) (number size : Nat) (payload : Bytes) : Option Bytes := do
  guard (0 < payload.size && 1 ≤ size && size ≤ 4)
  let payload := payload ++ Crypto.zeros (4 - size - payload.size)
  let header ← own.header number size (payload.size + 16)
  keys.seal header number payload

end Outside

/-- A Retry packet of a server, for a client whose Initial packet went to `original` from `destination`: "The server populates the Destination Connection ID with the connection ID that the client included in the Source Connection ID of the Initial packet. The server includes a connection ID of its choice in the Source Connection ID field" (RFC 9000, 17.2.5.1). "As shown in Figure 18, a Retry packet
uses a long packet header with a type value of 0x03" (RFC 9000, 17.2.5). -/
def retryBytes (version : Version) (original destination source token : Bytes) (unused : Nat := 0) : Option Bytes := do
  let packet : RetryPacket := { unused, version := version.number, destination_connection_id := destination, source_connection_id := source, retry_token := token, retry_integrity_tag := Crypto.zeros 16 }
  let tag ← retryTag original packet version
  let bytes ← (RetryPacket.codec.write { packet with retry_integrity_tag := tag }).toOption
  return Version.changeAt bytes 0 version.coded

end Net.Quic
