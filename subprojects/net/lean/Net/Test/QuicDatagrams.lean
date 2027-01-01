import Net.Gen.Examples.Rfc9001
import Net.Gen.Examples.Rfc9369
import Net.Quic.Datagrams
import Net.Test.Tls

/-!
# Tests of QUIC's datagrams and versions

The packets that RFC 9001, A and RFC 9369, A print, made and taken apart by what a connection uses for that, and the negotiation of a version.
-/

namespace Net.Test.QuicDatagrams

open Net.Quic

open Compression (hex)

open Net.Examples in
/-- What one of the two texts prints: the payloads and the packets of the client and of the server, the Retry packet, and the packet with a short header. -/
structure Printed where
  version : Version
  clientPayload : Bytes
  client : Bytes
  serverPayload : Bytes
  server : Bytes
  retry : Bytes
  secret : Bytes
  shortPayload : Bytes
  short : Bytes

open Net.Examples in
/-- The two of them. -/
def printed : List Printed := [
  { version := .one, clientPayload := Rfc9001.client_initial_payload, client := Rfc9001.client_initial_packet, serverPayload := Rfc9001.server_initial_payload, server := Rfc9001.server_initial_packet
    retry := Rfc9001.retry_packet, secret := Rfc9001.short_secret, shortPayload := Rfc9001.short_payload, short := Rfc9001.short_packet },
  { version := .two, clientPayload := Rfc9369.client_initial_payload, client := Rfc9369.client_initial_packet, serverPayload := Rfc9369.server_initial_payload, server := Rfc9369.server_initial_packet
    retry := Rfc9369.retry_packet, secret := Rfc9369.short_secret, shortPayload := Rfc9369.short_payload, short := Rfc9369.short_packet }]

/-- The connection IDs there. -/
def clientChosen : Bytes := hex "8394 c8f0 3e51 5708"
def serverChosen : Bytes := hex "f067 a550 2a42 62b5"

/-- A packet opened with these keys, its number and its frames. -/
def opened (packet : Sealed) (keys : PacketKeys) (largest : Option Nat) : Option (Nat × Bytes) := do
  let header ← keys.unmask packet.bytes packet.offset
  let number := decodePacketNumber largest (Crypto.toNatBE header.number) header.number.size
  return (number, ← keys.unseal header number packet.bytes)

/-- spec 069 FR9: the four packets of each text are made byte for byte, and read again (RFC 9001, A; RFC 9369, A). The one with the short header has the number 654360564 and no connection ID. -/
def packets_of_both_versions : Bool :=
  printed.all fun own =>
    let payload := own.clientPayload ++ Crypto.zeros (1162 - own.clientPayload.size)
    (((initialKeys clientChosen own.version).bind fun (client, server) => do
      let first ← Outside.protect { kind := .initial, version := own.version, destination := clientChosen } client 2 4 payload
      let second ← Outside.protect { kind := .initial, version := own.version, destination := .empty, source := serverChosen } server 1 2 own.serverPayload
      let keys ← PacketKeys.of (← PacketSuite.of .TLS_CHACHA20_POLY1305_SHA256 own.version) own.secret
      let third ← Outside.protect { kind := .oneRtt, destination := .empty } keys 654360564 3 own.shortPayload
      let retry ← retryBytes own.version clientChosen .empty serverChosen "token".toUTF8 15
      let read (datagram : Bytes) (keys : PacketKeys) (largest : Option Nat) := match Outer.split datagram 0 with
        | [.sealed packet] => opened packet keys largest
        | _ => none
      return first == own.client && second == own.server && third == own.short && retry == own.retry && read first client none == some (2, payload) && read second server none == some (1, own.serverPayload) &&
        read third keys (some 654360563) == some (654360564, own.shortPayload) &&
        (Outer.split retry 0).all fun | .retry version packet => version = own.version && packet.retry_token == "token".toUTF8 && isRetryOf clientChosen packet version && !isRetryOf serverChosen packet version | _ => false)).getD false

#guard packets_of_both_versions

/-- spec 069 FR9: what a packet has besides its frames is counted right for every kind, with tokens and IDs of several sizes. -/
def packets_have_their_overhead : Bool :=
  (initialKeys clientChosen).any fun (keys, _) =>
    [PacketKind.initial, .zeroRtt, .handshake, .oneRtt].all fun kind => [0, 8, 20].all fun ids => [0, 63, 64, 300].all fun token => [1, 2, 4].all fun size => [3, 100].all fun payload =>
      let own : Outside := { kind, destination := Crypto.zeros ids, source := Crypto.zeros (20 - ids), token := Crypto.zeros token }
      (own.protect keys 77 size (Crypto.zeros payload)).map (·.size) == some (own.overhead size + payload)

#guard packets_have_their_overhead

/-- spec 069 FR9: packets one behind the other in one datagram: each is found with its keys, one for another connection ID is passed over, what is cut ends it, and a packet with a short header has all the rest (RFC 9000, 12.2). -/
def packets_in_one_datagram : Bool :=
  ((initialKeys clientChosen).bind fun (keys, _) => do
    let of (kind : PacketKind) (destination : Bytes) (number : Nat) := Outside.protect { kind, destination, source := "me".toUTF8 } keys number 1 (hex "01 0000 00")
    let (one, two, three, four, five) := (← of .initial serverChosen 0, ← of .zeroRtt serverChosen 1, ← of .handshake serverChosen 2, ← of .oneRtt serverChosen 3, ← of .handshake clientChosen 4)
    let found (datagram : Bytes) := (Outer.split datagram 8).map fun | .sealed packet => (packet.kind, (opened packet keys none).map (·.1)) | _ => (.initial, none)
    return found (one ++ two ++ three ++ four) == [(.initial, some 0), (.zeroRtt, some 1), (.handshake, some 2), (.oneRtt, some 3)] && found (one ++ five ++ three) == [(.initial, some 0), (.handshake, some 2)] &&
      found (one ++ three.extract 0 (three.size - 1)) == [(.initial, some 0)] && found (four ++ one) == [(.oneRtt, none)] && found .empty == [] && found (hex "40 0102") == []).getD false

#guard packets_in_one_datagram

/-- spec 069 FR9: a header of an unknown version is read as far as every version has it, with connection IDs of any length (RFC 8999, 5.1), where version 1 refuses one of 21 bytes (RFC 9000, 17.2); a Version Negotiation packet by its version 0, and not when one of its versions is cut (RFC 8999, 6). -/
def headers_of_other_versions : Bool :=
  let long (version : Nat) (size : UInt8) (rest : Bytes) := ⟨#[0xc0]⟩ ++ Crypto.ofNatBE 4 version ++ ⟨#[size]⟩ ++ Crypto.zeros size.toNat ++ ⟨#[0]⟩ ++ rest
  (match Outer.split (long 0x1a2a3a4a 21 "more".toUTF8) 0 with | [.unknown packet] => packet.version = 0x1a2a3a4a && packet.destination_connection_id.size = 21 && packet.version_specific_data == "more".toUTF8 | _ => false) &&
  (Outer.split (long 1 21 (hex "00 05 0000 0000 00")) 0).isEmpty && !(Outer.split (long 1 20 (hex "00 05 0000 0000 00")) 0).isEmpty &&
  (match Outer.split (long 0 21 (hex "0000 0001 6b33 43cf")) 0 with | [.negotiation packet] => packet.supported_version = [1, 0x6b3343cf] && packet.destination_connection_id.size = 21 | _ => false) &&
  (Outer.split (long 0 8 (hex "0000 0001 6b33 43")) 0).isEmpty

#guard headers_of_other_versions

/-! ## Versions -/

/-- A Version Negotiation packet for a client whose packets go to `to` from `from'`. -/
def negotiation (versions : List Nat) (to from' : Bytes := .empty) : VersionNegotiationPacket :=
  { unused := 0x40, destination_connection_id := from', source_connection_id := to, supported_version := versions }

/-- spec 069 FR9: what a client does about a Version Negotiation packet: nothing when it is not the first packet, or has the version of the client, other connection IDs or no version; else it begins again with the best one that both have, or gives up (RFC 9000, 6.2; RFC 9368, 2.1 and 4). -/
theorem answers_to_negotiation :
    let ask (versions : List Version) (original : Version) (packet : VersionNegotiationPacket) (isFirst : Bool := true) := Version.answer versions original isFirst "to".toUTF8 "me".toUTF8 packet
    let of (versions : List Nat) := negotiation versions "to".toUTF8 "me".toUTF8
    ask [.two, .one] .one (of [0x6b3343cf]) = .again .two ∧ ask [.two, .one] .one (of [0x6b3343cf, 1]) = .ignore ∧ ask [.one] .one (of [0x6b3343cf]) = .abandon ∧ ask [.two, .one] .one (of []) = .ignore ∧
    ask [.two, .one] .one (of [0x6b3343cf]) false = .ignore ∧ ask [.two, .one] .one (negotiation [0x6b3343cf] "me".toUTF8 "to".toUTF8) = .ignore ∧ ask [.two, .one] .two (of [0x0a1a2a3a, 1]) = .again .one := by
  decide +kernel

/-- spec 069 FR9: what the server says of versions in its handshake (RFC 9368, 4): a version that the client has not offered, or another one than that in the packets, is an error, and so is a better one behind a Version Negotiation packet, as in the second scenario of that section; a server that says nothing is one of version 1 (RFC 9368, 8). -/
theorem versions_of_the_handshake :
    let (v1, v2) := (1, 0x6b3343cf)
    let sent := Version.information .one [.two, .one]
    let says (chosen : Nat) (available : List Nat) : Option VersionInformation := some { chosen_version := chosen, available_versions := available }
    let fails (version : Version) (hasReacted : Bool) (theirs : Option VersionInformation) (sent : VersionInformation := sent) := Version.failure? [.two, .one] sent version hasReacted theirs
    sent = { chosen_version := v1, available_versions := [v2, v1] } ∧ Version.information .one [.one] = { chosen_version := v1, available_versions := [v1] } ∧
    (Version.information .one [.two] [0x1a2a3a4a]).available_versions = [0x1a2a3a4a, v2, v1] ∧
    fails .one false none = none ∧ fails .one false (says v1 [v1]) = none ∧ fails .two false (says v2 [v1, v2]) = none ∧ fails .one false (says v2 [v1, v2]) = some 0x11 ∧ fails .one false (says 7 [7]) = some 0x11 ∧
    fails .two false (says v2 [v2]) (Version.information .one [.one]) = some 0x11 ∧
    fails .one true none = none ∧ fails .two true none (Version.information .two [.two]) = some 0x11 ∧ fails .one true (says v1 [v1]) = none ∧ fails .one true (says v1 []) = some 0x11 ∧ fails .one true (says v1 [v1, v2]) = some 0x11 := by
  decide +kernel

/-- spec 069 FR9: numbers that never are a version (RFC 9000, 15), and that the two here are none of them. -/
theorem reserved_versions :
    [0x0a0a0a0a, 0x1a2a3a4a, 0xfafafafa].all Version.isReserved ∧ Version.all.all (fun own => !Version.isReserved own.number) ∧ Version.reserved 0x12345678 = 0x1a3a5a7a ∧
    (List.range 256).all (fun n => Version.isReserved (Version.reserved (n * 0x01030507))) := by
  decide +kernel

end Net.Test.QuicDatagrams
