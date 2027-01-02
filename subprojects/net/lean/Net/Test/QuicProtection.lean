import Net.Gen.Examples.Rfc9001
import Net.Quic.KeyPhases
import Net.Test.Tls

/-!
# Tests of the protection of QUIC's packets

The packets that RFC 9001, A prints, made and opened with the keys that it prints, and the limits of each algorithm.
-/

namespace Net.Test.QuicProtection

open Net.Quic Net.Examples.Rfc9001

open Compression (hex)

/-- The connection ID that all keys there come from. -/
def connectionId : Bytes := hex "8394 c8f0 3e51 5708"

/-- spec 069 FR9: the labels as they are written, and the secrets and keys of Initial packets (RFC 9001, A.1): "These packets use an 8-byte client-chosen Destination Connection ID of 0x8394c8f03e515708" (see RFC 9001, A). -/
def keys_of_initial_packets : Bool :=
  let label (length : Nat) (name : String) := (Tls13.HkdfLabel.codec.write { length, label := ("tls13 " ++ name).toUTF8, context := .empty }).toOption
  [(32, "client in"), (32, "server in"), (16, "quic key"), (12, "quic iv"), (16, "quic hp")].map (fun (length, name) => label length name) == [client_in, server_in, quic_key, quic_iv, quic_hp].map some &&
  Crypto.Hkdf.extract .sha256 Version.one.initialSalt connectionId == initial_secret && initialSecrets connectionId == some (client_initial_secret, server_initial_secret) &&
  ((initialKeys connectionId).map fun (client, server) => [client, server].map fun own => (own.key, own.iv, own.headerKey)) ==
    some [(client_initial_key, client_initial_iv, client_initial_hp), (server_initial_key, server_initial_iv, server_initial_hp)]

#guard keys_of_initial_packets

/-- The keys of the example with ChaCha20. -/
def short? : Option PacketKeys := do PacketKeys.of (← PacketSuite.of .TLS_CHACHA20_POLY1305_SHA256) short_secret

/-- spec 069 FR9: the keys of the example with ChaCha20, and the secret behind a key update, whose header key stays (RFC 9001, A.5; RFC 9001, 6.1). -/
def keys_after_an_update : Bool :=
  (short?.map fun own => (own.key, own.iv, own.headerKey)) == some (short_key, short_iv, short_hp) &&
  (short?.bind (·.next)).any fun next => next.secret == short_next_secret && next.headerKey == short_hp && next.key != short_key && next.iv != short_iv

#guard keys_after_an_update

/-- A header by its bytes, whose number has this many. -/
def headerOf (bytes : Bytes) (number : Nat) : Header :=
  { first := bytes[0]!, middle := bytes.extract 1 (bytes.size - number), number := bytes.extract (bytes.size - number) bytes.size }

/-- Whether a packet is made from its parts with this mask and this header on the wire, and comes apart again into the same ones. -/
def isMade (keys : PacketKeys) (header : Bytes) (size number : Nat) (payload sample mask seen packet : Bytes) : Bool :=
  let own := headerOf header size
  sampleAt packet (header.size - size) == some sample && (keys.suite.mask keys.headerKey sample).map (·.extract 0 5) == some mask && (own.masked mask).bytes == seen &&
    keys.seal own number payload == some packet && keys.unmask packet (header.size - size) == some own && keys.unseal own number packet == some payload

/-- spec 069 FR9: the client's first packet, the server's answer, and a packet with a short header and ChaCha20, each byte for byte with its sample and its mask (RFC 9001, A.2, A.3 and A.5). -/
def packets_of_rfc9001 : Bool :=
  ((initialKeys connectionId).any fun (client, server) =>
    isMade client client_initial_header 4 2 (client_initial_payload ++ Crypto.zeros (1162 - client_initial_payload.size)) client_sample client_mask client_protected_header client_initial_packet &&
    isMade server server_initial_header 2 1 server_initial_payload server_sample server_mask server_protected_header server_initial_packet) &&
  client_protected_header == client_protected_first ++ client_initial_header.extract 1 18 ++ client_protected_number && short_packet == short_protected_header ++ short_ciphertext &&
  short?.any fun short =>
    isMade short short_header 3 short_packet_number short_payload short_sample short_mask short_protected_header short_packet && short.nonce short_packet_number == short_nonce

#guard packets_of_rfc9001

/-- spec 069 FR9: "the entire packet header is part of the authenticated additional data" (see RFC 9001, 9.4): with one bit changed anywhere, the server's packet does not open, and neither does it with another number or a byte less. -/
def packets_that_were_changed : Bool :=
  (initialKeys connectionId).any fun (_, server) =>
    let opens (packet : Bytes) (number : Nat) := ((server.unmask packet 18).bind (server.unseal · number packet)).isSome
    opens server_initial_packet 1 && !opens server_initial_packet 2 && !opens (server_initial_packet.extract 0 (server_initial_packet.size - 1)) 1 &&
    (server.unmask (server_initial_packet.extract 0 37) 18).isNone && (server.unmask (server_initial_packet.extract 0 38) 18).isSome &&
    (List.range (8 * server_initial_packet.size)).all fun bit =>
      !opens (server_initial_packet.set! (bit / 8) (server_initial_packet[bit / 8]! ^^^ (1 <<< (bit % 8).toUInt8))) 1

#guard packets_that_were_changed

/-- spec 069 FR9: the Retry packet of the text has the tag that it prints, and none for another connection ID or with another token (RFC 9001, 5.8 and A.4). -/
def retry_packet_has_its_tag : Bool :=
  match RetryPacket.codec.parse retry_packet with
  | .ok packet => isRetryOf connectionId packet && !isRetryOf (hex "8394 c8f0 3e51 5709") packet && !isRetryOf connectionId { packet with retry_token := "taken".toUTF8 }
  | .error _ => false

#guard retry_packet_has_its_tag

/-- spec 069 FR9: "The secret key and the nonce are values derived by calling HKDF-Expand-Label using 0xd9c9943e6101fd200021506bcc02814c73030f25c79d71ce876eca876e6fca8e as the secret, with labels being "quic key" and "quic iv" (Section 5.1)" (RFC 9001, 5.8). -/
def key_of_retry_packets : Bool :=
  let secret := hex "d9c9 943e 6101 fd20 0021 506b cc02 814c 7303 0f25 c79d 71ce 876e ca87 6e6f ca8e"
  ((PacketSuite.of .TLS_AES_128_GCM_SHA256).bind (PacketKeys.of · secret)).any fun own => own.key == Version.one.retryKey && own.iv == Version.one.retryNonce

#guard key_of_retry_packets

/-- spec 069 FR9: how many packets a key may protect and how many may fail (RFC 9001, 6.6), and a suite of TLS 1.2 is none (RFC 9001, 5.3). -/
theorem limits_of_algorithms :
    [Tls.CipherSuite.TLS_AES_128_GCM_SHA256, .TLS_AES_256_GCM_SHA384, .TLS_CHACHA20_POLY1305_SHA256, .TLS_AES_128_CCM_SHA256, .TLS_AES_128_CCM_8_SHA256, .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256].map
      (fun suite => (PacketSuite.of suite).map fun own => (own.mostPackets, own.mostForgeries)) =
    [some (2 ^ 23, 2 ^ 52), some (2 ^ 23, 2 ^ 52), some (2 ^ 62, 2 ^ 36), some (2965820, 2965820), none, none] ∧
    -- The largest number whose square is no more than 2^43.
    2965820 ^ 2 ≤ 2 ^ 43 ∧ 2 ^ 43 < 2965821 ^ 2 := by
  decide +kernel

/-! ## New keys -/

/-- Two ends with the same two secrets. -/
def ends (choices : KeyChoices := {}) : Option (KeyPhases × KeyPhases) := do
  let suite ← PacketSuite.of .TLS_AES_128_GCM_SHA256
  return (← KeyPhases.start choices suite client_initial_secret server_initial_secret, ← KeyPhases.start choices suite server_initial_secret client_initial_secret)

/-- A packet with a short header under the keys with which an end writes now, with the whole number in 4 bytes. -/
def packetOf (own : KeyPhases) (number : Nat) (payload : Bytes := hex "0100 0000") : Bytes :=
  let first : UInt8 := if own.bit then 0x47 else 0x43
  ((own.write.seal { first, middle := .empty, number := Crypto.ofNatBE 4 number } number payload).getD .empty)

/-- What an end makes of such a packet, at a time; a probe takes 100. -/
def read (own : KeyPhases) (number : Nat) (packet : Bytes) (now : Nat) : KeyPhases.Opened :=
  match own.read.unmask packet 1 with
  | some header => own.take header (header.first &&& 4 ≠ 0) number packet 100 now
  | none => .forged

/-- The end behind a packet that opens, with the phase of its keys. -/
def behind (own : KeyPhases) (number : Nat) (packet : Bytes) (now : Nat) : Option (Nat × KeyPhases) :=
  match read own number packet now with
  | .frames payload phase own => if payload == hex "0100 0000" then some (phase, own) else none
  | _ => none

/-- spec 069 FR9: who changes its keys waits until the handshake is confirmed, until a packet under the keys of now was acknowledged, and after the first change three times the time of a probe more, unless there is no time for that; and the peer, which sees it by one packet, changes its own at once (RFC 9001, 6.1, 6.2 and 6.5). -/
def keys_that_change : Bool := (do
  let (client, server) ← ends
  let early := client.renew true true 100 0
  let client := client.wrote 0 none
  let client ← (client.hear 0 0 1000).toOption
  let unconfirmed := client.renew false true 100 1000
  let turned := client.renew true true 100 1000
  let (phase, answered) ← behind server 1 (packetOf turned 1) 2000
  let server := answered.wrote 0 (some 1)
  let (phase', again) ← behind turned 0 (packetOf server 0) 2100
  let next ← ((again.wrote 1 none).hear 1 1 2100).toOption
  let (soon, later, urgent) := (next.renew true true 100 2399, next.renew true true 100 2400, { next with written := 3 * 2 ^ 21 }.renew true false 100 2100)
  return early.writePhase = 0 && soon.writePhase = 1 && later.writePhase = 2 && unconfirmed.writePhase = 0 && urgent.writePhase = 2 && turned.writePhase = 1 && turned.bit && turned.readPhase = 0 && phase = 1 && answered.writePhase = 1 && answered.readPhase = 1 &&
    answered.owed = some 1 && server.owed = none && phase' = 1 && again.readPhase = 1 && again.writePhase = 1 && !again.canTurn true true 100 9000).getD false

#guard keys_that_change

/-- spec 069 FR9: only a packet with which the peer begins a change waits for our acknowledgment: one that follows our second change is no hasty peer, though nobody has acknowledged the packet with which it followed the first one; neither is one that begins the second change itself (RFC 9001, 6.2). -/
def peer_that_follows : Bool := (do
  let (client, server) ← ends
  let first := ((← ((client.wrote 0 none).hear 0 0 1000).toOption).renew true true 100 1000).wrote 1 none
  let (_, server) ← behind server 1 (packetOf first 1) 2000
  -- Its answer has an acknowledgment alone.
  let server := server.wrote 0 (some 1)
  let (_, client) ← behind first 0 (packetOf server 0) 2100
  let second := (← (client.hear 1 1 2100).toOption).renew true true 100 5000
  let (_, followed) ← behind server 2 (packetOf second 2) 6000
  let (phase, client') ← behind second 1 (packetOf followed 1) 6100
  let (phase', _) ← behind client 1 (packetOf (← server.turn) 1) 3000
  -- The other way round: who has not acknowledged the peer's change yet begins the next one, and the peer follows.
  let (_, owes) ← behind (← ends).2 1 (packetOf first 1) 2000
  let (_, heard) ← behind first 0 (packetOf owes 0) 2100
  let begins := (← ((owes.wrote 0 none).hear 1 0 2200).toOption).renew true true 100 5000
  let (_, follows) ← behind (heard.wrote 2 none) 1 (packetOf begins 1) 5100
  let (phase'', _) ← behind begins 3 (packetOf follows 3) 5200
  guard (begins.owed = some 1 && begins.writePhase = 2 && phase'' = 2)
  return client.owed = none && second.writePhase = 2 && phase = 2 && client'.writePhase = 2 && client'.readPhase = 2 && phase' = 2).getD false

#guard peer_that_follows

/-- spec 069 FR9: packets that come late open under the keys before for three times the time of a probe, and no longer; one that was made with them and has a higher number than one under the new keys is an error, and so is one of the next keys with a lower number (RFC 9001, 6.4 and 6.5). Forged packets change nothing. -/
def packets_around_a_change : Bool := (do
  let (client, server) ← ends
  let (_, server) ← behind server 3 (packetOf client 3) 0
  let turned ← client.turn
  let (_, server) ← behind server 10 (packetOf turned 10) 1000
  let late ← behind server 7 (packetOf client 7) 1299
  let forged := packetOf turned 11 |>.set! 20 0
  let other := (packetOf client 12).set! 20 0
  let (_, last) ← behind server 20 (packetOf turned 20) 1400
  let third ← turned.turn
  let asked := last.wrote 1 (some 20)
  return late.1 = 0 && late.2.readPhase = 1 && (read server 7 (packetOf client 7) 1300 matches .forged) && (read server 11 (packetOf client 11) 1299 matches .wrong) && (read server 11 forged 1299 matches .forged) &&
    (read server 12 other 1299 matches .forged) && (server.prune 1300).previous.isNone && (server.prune 1299).previous.isSome &&
    -- A third generation between two packets of the second one, a right one, and one that nobody has waited for.
    (read asked 15 (packetOf third 15) 5000 matches .wrong) && (read asked 21 (packetOf third 21) 5000 matches .frames _ 2 _) && (read last 21 (packetOf third 21) 5000 matches .wrong)).getD false

#guard packets_around_a_change

/-- spec 069 FR9: an acknowledgment of a packet under new keys that comes under old ones is an error, and both errors are the endpoint's choice (RFC 9001, 6.2); and keys that have protected as many packets as they may protect no other one (RFC 9001, 6.6). -/
def misuse_of_keys : Bool := (do
  let (client, _) ← ends
  let (loose, _) ← ends { refusesHaste := false, refusesOldAcks := false }
  let turned := (← client.turn).wrote 5 none
  let old := (← loose.turn).wrote 5 none
  let used := { client with written := 2 ^ 23 }
  return (match turned.hear 0 5 0 with | .error code => code = 0x0e | .ok _ => false) && (turned.hear 0 4 0).toOption.isSome && (turned.hear 1 5 0).toOption.isSome && (old.hear 0 5 0).toOption.isSome &&
    used.isSpent && { client with written := 2 ^ 23 - 2 }.isNearlySpent && !client.isNearlySpent).getD false

#guard misuse_of_keys

end Net.Test.QuicProtection
