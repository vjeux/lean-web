import Net.Gen.Examples.Rfc9001
import Net.Gen.Packets.Quic
import Net.Gen.Packets.QuicInvariants
import Net.Gen.Packets.QuicProtected
import Net.Gen.Registries.Quic
import Net.Gen.Tls.Tls13
import Net.Test.Tls

/-!
# Tests of the packets and frames of QUIC

What the texts print, read and written again, and what is said of bytes that are none.
-/

namespace Net.Test.Quic

open Net.Quic Net.Examples.Rfc9001

open Compression (hex)

/-- spec 069 FR2: "the eight-byte sequence 0xc2197c5eff14e88c decodes to the decimal value 151,288,809,941,952,652; the four-byte
sequence 0x9d7f3e7d decodes to 494,878,333; the two-byte sequence 0x7bbd decodes to 15,293; and the single byte 0x25 decodes to
37 (as does the two-byte sequence 0x4025)" (see RFC 9000, A.1). -/
theorem numbers_of_rfc9000 :
    read? VarInt.codec (hex "c219 7c5e ff14 e88c") = some 151288809941952652 ∧
    read? VarInt.codec (hex "9d7f 3e7d") = some 494878333 ∧
    read? VarInt.codec (hex "7bbd") = some 15293 ∧
    read? VarInt.codec (hex "25") = some 37 ∧
    read? VarInt.codec (hex "4025") = some { value := 37, bytes := 2 } := by
  decide +kernel

/-- spec 069 FR2: the largest number of each length in table 4 (see RFC 9000, 16), and none that is larger. -/
theorem largest_numbers :
    let written (value : Nat) := (VarInt.codec.write value).toOption
    written 63 = some (hex "3f") ∧ written 64 = some (hex "4040") ∧
    written 16383 = some (hex "7fff") ∧ written 16384 = some (hex "8000 4000") ∧
    written 1073741823 = some (hex "bfff ffff") ∧ written 1073741824 = some (hex "c000 0000 4000 0000") ∧
    written 4611686018427387903 = some (hex "ffff ffff ffff ffff") ∧ written 4611686018427387904 = none := by
  decide +kernel

/-- What all of some bytes are. -/
def all? {α : Type} (w : Whole α) (bytes : Bytes) : Option α := (w.parse bytes).toOption

/-- The frames of a payload. -/
def frames (payload : Bytes) : Option (List Frame) := (all? PacketPayload.codec payload).map (·.frame)

/-- spec 069 FR2: the client's first packet: "The unprotected header indicates a length of 1182 bytes: the 4-byte packet number, 1162
bytes of frames, and the 16-byte authentication tag. The header includes the connection ID and a packet number of 2", and in it "the
following CRYPTO frame, plus enough PADDING frames to make a 1162-byte payload" (see RFC 9001, A.2). The tag is zeros here. -/
def client_packet_of_rfc9001 : Bool :=
  let payload := client_initial_payload ++ Crypto.zeros (1162 - client_initial_payload.size)
  let packet : InitialPacket := {
    version := 1, destination_connection_id := hex "8394 c8f0 3e51 5708", source_connection_id := .empty, token := .empty
    packet_number := hex "0000 0002", packet_payload := payload ++ Crypto.zeros 16 }
  let bytes := client_initial_header ++ payload ++ Crypto.zeros 16
  packet.length.value == 1182 && InitialPacket.codec.parse bytes = .ok packet && InitialPacket.codec.write packet = .ok bytes &&
  frames payload = some (.crypto { offset := 0, crypto_data := from' client_initial_payload 4 } ::
    List.replicate 917 (.padding {}))

#guard client_packet_of_rfc9001

/-- spec 069 FR2: the parameters that the ClientHello in that frame ends with, which are the last 50 bytes of it: each with its number,
its length and its value (RFC 9000, 18). -/
theorem transport_parameters_of_rfc9001 :
    (all? TransportParameters.codec (from' client_initial_payload 195)).map (fun all =>
      all.transport_parameter.map fun one => (one.transport_parameter_id, one.transport_parameter_value)) = some [
        (4, hex "ffff ffff ffff ffff"), (5, hex "8000 ffff"), (7, hex "8000 ffff"), (8, hex "10"), (1, hex "8000 7530"),
        (9, hex "10"), (15, hex "8394 c8f0 3e51 5708"), (6, hex "8000 ffff")] := by
  decide +kernel

/-- spec 069 FR2: the address that a server prefers has a connection ID of 1 to 20 bytes, as a NEW_CONNECTION_ID frame has (RFC 9000,
18.2 and 19.15). -/
theorem addresses_have_connection_ids :
    let address (count : UInt8) := hex "c0000201 01bb 20010db8000000000000000000000001 01bb" ++ ⟨#[count]⟩ ++
      ⟨Array.replicate (count.toNat + 16) 7⟩
    let ids := [0, 1, 20, 21].map fun count =>
      ((PreferredAddress.codec.parse (address count)).map (·.connection_id.size)).toOption
    let frame (count : UInt8) := hex "18 01 00" ++ ⟨#[count]⟩ ++ ⟨Array.replicate (count.toNat + 16) 7⟩
    ids = [none, some 1, some 20, none] ∧
    [0, 1, 20, 21].map (fun count => (frames (frame count)).isSome) = [false, true, true, false] := by
  decide +kernel

/-- spec 069 FR2: "The server sends the following payload in response, including an ACK frame, a CRYPTO frame, and no PADDING frames"
(see RFC 9001, A.3). -/
theorem server_payload_of_rfc9001 :
    frames server_initial_payload = some [
      .ack { largest_acknowledged := 0, ack_delay := 0, first_ack_range := 0, ack_range := [] },
      .crypto { offset := 0, crypto_data := from' server_initial_payload 9 }] := by
  decide +kernel

/-- spec 069 FR2: a Retry packet (see RFC 9001, A.4), whose token goes up to the 16 bytes of its tag, as every version of QUIC sees it
(RFC 8999, 5.1), and with it what the tag is computed from (see RFC 9001, 5.8). -/
theorem retry_packet_of_rfc9001 :
    let id := hex "f067 a550 2a42 62b5"
    all? RetryPacket.codec retry_packet = some {
      unused := 15, version := 1, destination_connection_id := .empty, source_connection_id := id
      retry_token := "token".toUTF8, retry_integrity_tag := hex "04a2 65ba 2eff 4d82 9058 fb3f 0f24 96ba" } ∧
    all? Invariants.LongHeaderPacket.codec retry_packet = some {
      version_specific_bits := 0x7f, version := 1, destination_connection_id := .empty, source_connection_id := id
      version_specific_data := from' retry_packet 15 } ∧
    (Protected.RetryPseudoPacket.codec.write {
      original_destination_connection_id := hex "8394 c8f0 3e51 5708", unused := 15, version := 1
      destination_connection_id := .empty, source_connection_id := id, retry_token := "token".toUTF8 }).toOption =
        some (hex "08 8394 c8f0 3e51 5708" ++ retry_packet.extract 0 20) := by
  decide +kernel

/-- spec 069 FR2: where the sample for the protection of a header is: 4 bytes after the beginning of the packet number, however long
that is (RFC 9001, 5.4.2). These are the samples that the text prints for its three protected packets (see RFC 9001, A.2, A.3 and
A.5). -/
def samples_of_rfc9001 : Bool :=
  let sampled (packet : Bytes) := (Protected.InitialPacket.codec.parse packet).toOption.map (·.sampled_part)
  sampled client_initial_packet = some client_sample && sampled server_initial_packet = some server_sample &&
  (all? (Protected.OneRttPacket.codec 0) short_packet).map (·.sampled_part) = some short_sample

#guard samples_of_rfc9001

/-- spec 069 FR2: a packet with a short header, "using a packet number of length 3 (that is, 49140 is encoded)" (see RFC 9001, A.5).
Who reads it knows the length of its connection ID, which is 0 here. -/
theorem short_packet_of_rfc9001 :
    (all? (OneRttPacket.codec 0) (short_header ++ short_ciphertext)).map
      (fun packet => (packet.spin_bit, packet.key_phase, Crypto.toNatBE packet.packet_number, packet.packet_payload)) =
        some (false, false, 49140, short_ciphertext) := by
  decide +kernel

/-- spec 069 FR2: a STREAM frame without a length goes to the end of the packet, so nothing can stand behind it, and one with a length
does not (RFC 9000, 19.8). -/
theorem last_frames_can_be_open :
    frames (hex "0a04 0161 01") = some [.stream { stream_id := 4, stream_data := hex "61" }, .ping {}] ∧
    frames (hex "0804 6101") = some [.stream { stream_id := 4, stream_data := hex "6101", length := none }] ∧
    frames (hex "0f04 4100 0161") =
      some [.stream { fin := true, stream_id := 4, offset := some 256, stream_data := hex "61" }] ∧
    let ends : Frame := .stream { stream_id := 4, stream_data := hex "61", length := none }
    let written (frame : List Frame) := PacketPayload.codec.write { frame }
    (written [.ping {}, ends]).toOption = some (hex "0108 0461") ∧
    fault? (written [ends, .ping {}]) = some ⟨.excess, ["Frame"], none⟩ := by
  decide +kernel

/-- spec 069 FR9: the table of frames has the numbers that the drawings of the frames have (RFC 9000, 12.4 and 19), and that of packets
those with which each packet is written (RFC 9000, 17.2). -/
theorem types_of_frames_and_packets :
    (List.range 0x30).all (fun type =>
      (frameTypes.find? fun row => row.1 ≤ type && type ≤ row.2.1).map (·.1) == Frame.firstType type) = true ∧
    let number := hex "00"
    let initial : InitialPacket := {
      version := 1, destination_connection_id := .empty, source_connection_id := .empty, token := .empty
      packet_number := number, packet_payload := number }
    let early : ZeroRttPacket := {
      version := 1, destination_connection_id := .empty, source_connection_id := .empty
      packet_number := number, packet_payload := number }
    let handshake : HandshakePacket := {
      version := 1, destination_connection_id := .empty, source_connection_id := .empty
      packet_number := number, packet_payload := number }
    let retry : RetryPacket := {
      unused := 0, version := 1, destination_connection_id := .empty, source_connection_id := .empty
      retry_token := number, retry_integrity_tag := Crypto.zeros 16 }
    let written := [InitialPacket.codec.write initial, ZeroRttPacket.codec.write early, HandshakePacket.codec.write handshake,
      RetryPacket.codec.write retry]
    written.map (fun packet => (packet.toOption.bind (all? LongHeaderPacket.codec)).map (·.long_packet_type)) =
      packetTypes.map fun row => some row.1 := by
  decide +kernel

/-- spec 069 FR1: what is wrong in frames has a name, and says in which frame and field, and where. "[A] frame type MUST use the shortest possible encoding"
(see RFC 9000, 12.4), a type that no text has says nothing of what is behind it, and a frame does not go over the end of its packet. -/
theorem faults_in_frames :
    let fault (bytes : Bytes) := fault? (PacketPayload.codec.parse bytes)
    fault (hex "01 4001") = some ⟨.value, ["Frame"], some 1⟩ ∧
    fault (hex "01 21") = some ⟨.variant, ["Frame"], some 1⟩ ∧
    fault (hex "01 0600 0261") = some ⟨.short, ["Frame", "CRYPTO Frame", "Crypto Data"], some 4⟩ ∧
    -- A connection ID has 1 to 20 bytes in NEW_CONNECTION_ID.
    fault (hex "18 01 00 00") = some ⟨.length, ["Frame", "NEW_CONNECTION_ID Frame", "Connection ID"], some 4⟩ := by
  decide +kernel

end Net.Test.Quic
