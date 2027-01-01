import Net.Quic.Connection
import Net.Run.Read

/-!
# What is in a datagram of QUIC, in words

Nobody outside of a connection can read its packets, so an end that is asked for it (`shows`) says of each datagram which packets it has: where each goes, its kind and number, and its frames with their numbers as they stand in the text. This is for whoever looks for the reason of something, and decides nothing.
-/

namespace Net.Run

open Protocol (Json)
open Net.Quic

/-- A frame by its name and its numbers; bytes are only counted. -/
def frameText : Frame → String
  | .padding _ => "PADDING"
  | .ping _ => "PING"
  | .ack own =>
    let ranges := (own.ranges?.getD []).map fun (low, high) => if low = high then s!"{low}" else s!"{low}-{high}"
    s!"ACK {" ".intercalate ranges} after {own.ack_delay.value}"
  | .reset_stream own => s!"RESET_STREAM {own.stream_id.value} code {own.application_protocol_error_code.value} size {own.final_size.value}"
  | .stop_sending own => s!"STOP_SENDING {own.stream_id.value} code {own.application_protocol_error_code.value}"
  | .crypto own => s!"CRYPTO {own.offset.value}+{own.crypto_data.size}"
  | .new_token own => s!"NEW_TOKEN {own.token.size}"
  | .stream own => s!"STREAM {own.stream_id.value} {(own.offset.map (·.value)).getD 0}+{own.stream_data.size}{if own.fin then " FIN" else ""}"
  | .max_data own => s!"MAX_DATA {own.maximum_data.value}"
  | .max_stream_data own => s!"MAX_STREAM_DATA {own.stream_id.value} {own.maximum_stream_data.value}"
  | .max_streams own => s!"MAX_STREAMS {own.maximum_streams.value}{if own.type = 0x13 then " of one direction" else ""}"
  | .data_blocked own => s!"DATA_BLOCKED {own.maximum_data.value}"
  | .stream_data_blocked own => s!"STREAM_DATA_BLOCKED {own.stream_id.value} {own.maximum_stream_data.value}"
  | .streams_blocked own => s!"STREAMS_BLOCKED {own.maximum_streams.value}{if own.type = 0x17 then " of one direction" else ""}"
  | .new_connection_id own => s!"NEW_CONNECTION_ID {own.sequence_number.value} retire {own.retire_prior_to.value}"
  | .retire_connection_id own => s!"RETIRE_CONNECTION_ID {own.sequence_number.value}"
  | .path_challenge _ => "PATH_CHALLENGE"
  | .path_response _ => "PATH_RESPONSE"
  | .connection_close own => s!"CONNECTION_CLOSE {own.error_code.value}{if own.frame_type.isNone then " of the application" else ""}"
  | .handshake_done _ => "HANDSHAKE_DONE"
  | .datagram own => s!"DATAGRAM {own.datagram_data.size}"

/-- One after the other, with how many bytes of PADDING there are in all. -/
def frameTexts (frames : List Frame) : List String :=
  let isPadding : Frame → Bool | .padding _ => true | _ => false
  let padding := frames.countP isPadding
  (frames.filter (!isPadding ·)).map frameText ++ if padding = 0 then [] else [s!"PADDING {padding}"]

def kindText : PacketKind → String
  | .initial => "Initial" | .zeroRtt => "0-RTT" | .handshake => "Handshake" | .oneRtt => "1-RTT"

/-- The packets of a datagram, which one of these keys opens; `largest` is the number that came or went out last in each space. -/
def packetsIn (keys : PacketKind → List PacketKeys) (largest : NumberSpace → Option Nat) (idSize : Nat) (datagram : Bytes) : List String :=
  (Outer.split datagram idSize).map fun
    | .negotiation _ => "Version Negotiation"
    | .retry .. => "Retry"
    | .unknown _ => "another version"
    | .sealed packet =>
      let opened := (keys packet.kind).findSome? fun own => do
        let header ← own.unmask packet.bytes packet.offset
        let number := decodePacketNumber (largest packet.kind.space) (Crypto.toNatBE header.number) header.number.size
        let payload ← own.unseal header number packet.bytes
        return (number, decide (header.first &&& 4 ≠ 0), payload)
      match opened with
      | none => s!"{kindText packet.kind} of {packet.bytes.size} bytes"
      | some (number, phase, payload) =>
        let frames := ((PacketPayload.codec.parse payload).toOption.map (·.frame)).elim ["what is no frame"] frameTexts
        s!"{kindText packet.kind} {number}{if packet.kind = .oneRtt && phase then "'" else ""}: {", ".intercalate frames}"

/-- A datagram that came, with the connection before or behind it. -/
def cameIn (own : Quic.Connection) (datagram : Bytes) : List String :=
  let keys : PacketKind → List PacketKeys
    | .initial => own.handshake.initialReads.map (·.2)
    | .zeroRtt => own.handshake.early.toList
    | .handshake => (own.handshake.handshake.map (·.2)).toList
    | .oneRtt => own.handshake.application.toList.flatMap fun phases => [phases.read, phases.next] ++ (phases.previous.map (·.1)).toList
  packetsIn keys (fun space => (own.arrived.get space).largest.map (·.1)) (own.ours.all.head?.elim 0 (·.id.size)) datagram

/-- A datagram that goes out, with the connection before and behind it, for the keys of one level can end with it and new ones begin. -/
def wentOut (before after : Quic.Connection) (datagram : Datagram) : List String :=
  let keys (kind : PacketKind) : List PacketKeys := (after.writable ++ before.writable).filterMap fun (one, keys) => if one = kind then some keys else none
  packetsIn keys (fun space => some (after.numbers.get space)) ((before.theirs.on datagram.path).getD .empty).size datagram.bytes

end Net.Run
