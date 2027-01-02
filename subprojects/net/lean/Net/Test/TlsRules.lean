import Compression.Bytes
import Net.Gen.Examples.Rfc9846
import Net.Test.TlsClient

/-!
# Rules of TLS 1.3 one by one

What an offer may have, what records, alerts and key updates do, how long tickets live, and which certificate goes with a
request: cases on both sides of each limit. The server of the connections here is as small as the test needs it.
-/

namespace Net.Test.TlsRules

open Compression (hex)
open Net.Tls13 hiding Step

/-- spec 069 FR2, FR10: the bytes that RFC 9846 prints: the random number of a HelloRetryRequest and the marks of a downgrade
(4.2.3), and what the signature of a server is made of for a hash of 32 bytes 01 (4.5.2). -/
def examples_of_rfc9846 : Bool :=
  retryRandom == Net.Examples.Rfc9846.retry_random &&
    downgradeMarks == [Net.Examples.Rfc9846.downgrade_to_12, Net.Examples.Rfc9846.downgrade_below_12] &&
    signedContent true ⟨Array.replicate 32 1⟩ == Net.Examples.Rfc9846.signed_content &&
    signedContent false ⟨Array.replicate 32 1⟩ != Net.Examples.Rfc9846.signed_content

#guard examples_of_rfc9846

/-! ## Offers -/

/-- Bytes from digits that a test has in a list. -/
def hexOf (digits : String) : Bytes := (Compression.hex? digits).getD .empty

/-- spec 069 FR10: which offers keep to the rules, each with one thing changed. -/
def offers : Bool :=
  let own : Offer := {}
  let extension (type : Tls.ExtensionType) (data : Bytes) : Tls.Extension := { extension_type := type, extension_data := data }
  own.isValid &&
  -- Groups (4.3.7, 9.3, B.3.1.4): twice, one that is not here, one of older versions, and one of nobody (RFC 8701).
  !{ own with groups := [.x25519, .x25519] }.isValid && !{ own with groups := [.x25519, ⟨0x0016⟩] }.isValid &&
    { own with groups := [⟨0x0a0a⟩, .x25519, .x448, .ffdhe2048, .X25519MLKEM768] }.isValid &&
      !{ own with groups := [⟨0x0a1a⟩, .x25519] }.isValid &&
  -- Shares (4.3.8): for a group that is not offered, in another order, and none.
  !{ own with shares := [.secp521r1] }.isValid && !{ own with shares := [.secp256r1, .x25519] }.isValid &&
    { own with shares := [] }.isValid &&
  -- Schemes (4.3.3): SHA-1 only at the end, none that is not here.
  !{ own with schemes := [.ecdsa_sha1, .rsa_pss_rsae_sha256] }.isValid &&
    { own with schemes := [.rsa_pss_rsae_sha256, .ecdsa_sha1] }.isValid &&
    !{ own with schemes := [⟨0x0402⟩] }.isValid && !{ own with schemes := [] }.isValid &&
      !{ own with certificateSchemes := some [⟨0x0101⟩] }.isValid &&
  -- Suites (E.5): RC4, and older ones only where TLS 1.2 is offered, those with forward secrecy and an AEAD first.
  !{ own with suites := [.TLS_RSA_WITH_RC4_128_SHA], versions := [0x0304, 0x0303] }.isValid &&
    !{ own with suites := [.TLS_AES_128_GCM_SHA256, .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256] }.isValid &&
    { own with suites := [.TLS_AES_128_GCM_SHA256, .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256, .TLS_RSA_WITH_AES_128_CBC_SHA],
               versions := [0x0304, 0x0303] }.isValid &&
    !{ own with suites := [.TLS_RSA_WITH_AES_128_CBC_SHA, .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256], versions :=
                [0x0304, 0x0303] }.isValid &&
    { own with suites := [.TLS_AES_128_CCM_SHA256, .TLS_AES_128_CCM_8_SHA256] }.isValid &&
    -- The short tag is for records alone (RFC 9001, 5.3; RFC 9147, 4.5.3).
    [Carrier.quic, .datagrams].all (fun carrier => (Suite.of .TLS_AES_128_CCM_SHA256 carrier).isSome && (Suite.of .TLS_AES_128_CCM_8_SHA256 carrier).isNone) &&
    !{ own with suites := [.TLS_SM4_GCM_SM3] }.isValid &&
  -- Of the suites of TLS 1.2 that have a name just those that are here (9.3), and the signal, which is none.
    Tls.CipherSuite.names.all (fun (number, _) => let suite : Tls.CipherSuite := ⟨number⟩
      { own with suites := [.TLS_AES_128_GCM_SHA256, suite], versions := [0x0304, 0x0303] }.isValid ==
        ((Suite.of suite).isSome || (Tls12.Suite.of suite).isSome || suite == .TLS_EMPTY_RENEGOTIATION_INFO_SCSV)) &&
    [Tls.CipherSuite.TLS_PSK_WITH_AES_128_CBC_SHA, .TLS_DH_anon_WITH_AES_256_GCM_SHA384, .TLS_RSA_WITH_3DES_EDE_CBC_SHA].all (fun suite =>
      !{ own with suites := [.TLS_AES_128_GCM_SHA256, suite], versions := [0x0304, 0x0303] }.isValid) &&
  -- Versions (E.5), and extensions that may not be there: a cookie (4.3.2), `truncated_hmac` (E.5), one twice (4.3),
  -- `trusted_ca_keys` (4.3.4).
  !{ own with versions := [0x0304, 0x0302] }.isValid && !{ own with others := [extension .cookie (hex "0001 00")] }.isValid &&
    !{ own with others := [extension .truncated_hmac .empty] }.isValid &&
      !{ own with others := [extension .trusted_ca_keys (hex "0000")] }.isValid &&
    !{ own with others := [extension .record_size_limit (hex "4001"), extension .record_size_limit (hex "4001")] }.isValid &&
    -- A limit of a record is one of 64 to 2^14 + 1 bytes (RFC 8449, 4), and a length one of four (RFC 6066, 4).
    ["0040", "4001"].all (fun limit => { own with others := [extension .record_size_limit (hexOf limit)] }.isValid) &&
    ["003f", "4002", "40", ""].all
      (fun limit => !{ own with others := [extension .record_size_limit (hexOf limit)] }.isValid) &&
    ["01", "04"].all (fun length => { own with others := [extension .max_fragment_length (hexOf length)] }.isValid) &&
    ["00", "05", "0001", ""].all
      (fun length => !{ own with others := [extension .max_fragment_length (hexOf length)] }.isValid) &&
    !{ own with others := [extension .compress_certificate (hex "02 0004")] }.isValid &&
    { own with others := [extension .compress_certificate (hex "04 0002 0001")] }.isValid &&
  -- The compatibility mode is for records (RFC 9001, 8.4; RFC 9147, 5).
  !{ own with carrier := .quic }.isValid && { own with carrier := .quic, isCompatible := false }.isValid &&
    { own with carrier := .datagrams, isCompatible := false, versions := [0xfefc, 0xfefd] }.isValid &&
    !{ own with carrier := .datagrams, isCompatible := false }.isValid &&
  -- The suites of RFC 8998 are of TLS 1.3 too, without 0x13 in front, and are not here (9.3).
  !{ own with suites := [.TLS_SM4_GCM_SM3], versions := [0x0304, 0x0303] }.isValid &&
    !{ own with suites := [.TLS_SM4_CCM_SM3, .TLS_AES_128_GCM_SHA256], versions := [0x0304, 0x0303] }.isValid &&
    { own with suites := [.TLS_AES_128_GCM_SHA256, .TLS_EMPTY_RENEGOTIATION_INFO_SCSV], versions :=
               [0x0304, 0x0303] }.isValid &&
  -- Modes for keys: one that is none, and two of the values of nobody there (RFC 8701, 2).
  !{ own with pskModes := [⟨7⟩] }.isValid && { own with pskModes := [.psk_dhe_ke, .psk_ke, ⟨0x2a⟩, ⟨0xe4⟩] }.isValid &&
    !{ own with pskModes := [⟨0x0a⟩] }.isValid &&
  -- Types of certificates: X.509 and raw keys, and never OpenPGP (4.5.1).
  { own with others := [extension .server_certificate_type (hex "02 02 00")] }.isValid &&
    !{ own with others := [extension .server_certificate_type (hex "01 01")] }.isValid &&
    !{ own with others := [extension .client_certificate_type (hex "00")] }.isValid

#guard offers

/-- spec 069 FR10, FR22: who asks for a version before TLS 1.2 (RFC 8996, 4 and 5), or for a suite with NULL or RC4 (RFC 9325,
4.1), is told that, also in datagrams, whose numbers go down (RFC 9147, 5.3). An offer that is none for something else has
no such reason, and neither has a good one. -/
def offers_that_nobody_may_make : Bool :=
  let old : Offer := { versions := [0x0304, 0x0303], suites := [.TLS_AES_128_GCM_SHA256] }
  let datagrams (last : ProtocolVersion) : Offer :=
    { carrier := .datagrams, isCompatible := false, versions := [0xfefc, 0xfefd, last] }
  let why (own : Offer) : Bool × Option Refusal := (own.isValid, own.refusal?)
  why old == (true, none) && why { old with versions := [0x3a3a, 0x0304, 0x0303] } == (true, none) &&
    why (datagrams 0x3a3a) == (true, none) && why { old with groups := [] } == (false, none) &&
  [0x0302, 0x0301, 0x0300, 0x0002].all (fun version => why { old with versions := [0x0304, version] } ==
    (false, some .oldVersion)) && why (datagrams 0xfeff) == (false, some .oldVersion) &&
  [.TLS_ECDHE_RSA_WITH_NULL_SHA, .TLS_RSA_WITH_NULL_SHA256, .TLS_RSA_WITH_RC4_128_SHA].all (fun suite =>
    why { old with suites := old.suites ++ [suite] } == (false, some .weakSuite)) &&
  -- DSA, whose suites are for TLS 1.2 alone (RFC 9846, 4.3.3).
  why { old with suites := old.suites ++ [.TLS_DHE_DSS_WITH_AES_128_GCM_SHA256] } == (false, some .oldKey) &&
  -- TLS_RSA_WITH_DES_CBC_SHA, whose name no text of TLS 1.2 has: a number that nobody knows.
  why { old with suites := old.suites ++ [⟨0x0009⟩] } == (false, none) &&
  -- No name has single DES or is for export, so that `isWeak` needs no word for them (see RFC 5246, 1.2).
  Tls.CipherSuite.names.all (fun (_, name) => ["_DES_", "DES40", "EXPORT", "IDEA"].all fun part => (name.splitOn part).length == 1)

#guard offers_that_nobody_may_make

/-- Random bytes that are none. -/
def chance : Chance :=
  { random := ⟨Array.replicate 32 5⟩, session := ⟨Array.replicate 32 6⟩, share := fun group =>
    ⟨Array.replicate (randomSize true group) 7⟩
    later := fun group => ⟨Array.replicate (randomSize true group) 8⟩ }

/-- A key of a ticket. -/
def ticket : PreShared :=
  { kind := .resumption, identity := "ticket".toUTF8, key := ⟨Array.replicate 32 9⟩, ageAdd := 2 ^ 32 - 1000, lifetime := 3600,
    mostEarly := 100 }

/-- spec 069 FR10: the first flight: what it needs, and what its message has: the extensions in the order that was asked for
with `pre_shared_key` at the end (4.3), the age of a ticket modulo 2^32 (4.3.11.1), and none that is too old (4.3.11.1,
4.7.1). -/
def first_flights : Bool :=
  let hello (offer : Offer) (psks : List (PreShared × Nat)) (hasEarly : Bool := false) : Option ClientHello := do
    let (own, _) ← Client.start offer chance psks hasEarly
    match (Handshake.received 32 .X509).parse (own.messages.headD .empty) with
    | .ok { variant := .client_hello own, .. } => some own
    | _ => none
  let types (own : Option ClientHello) := own.map fun own => own.extensions.map (·.extension_type)
  let offer : Offer := { serverName := some "a.test".toUTF8, protocols := ["h2".toUTF8], order := [.key_share, .server_name] }
  types (hello offer []) == some [.key_share, .server_name, .supported_groups, .supported_versions, .signature_algorithms,
    .application_layer_protocol_negotiation, .psk_key_exchange_modes] &&
  -- One that the order names twice is there once (4.3).
  types (hello { offer with order := [.key_share, .server_name, .key_share] } []) == types (hello offer []) &&
  (types (hello offer [(ticket, 5)])).map (·.getLast?) == some (some .pre_shared_key) &&
  (hello offer [(ticket, 5000)]).any (fun own => (extension? .pre_shared_key own.extensions).any fun data =>
    match (PreSharedKeyExtension.codec .client_hello).parse data with
    | .ok (.client_hello all) => all.identities.map (·.obfuscated_ticket_age) == [4000] && all.binders.map (·.size) == [32]
    | _ => false) &&
  (types (hello offer [(ticket, 5)] true)).any (·.contains .early_data) &&
  -- Too old, never alive, no mode for a key, early data without a key, or with one that has none.
  (hello offer [(ticket, 3600000)]).isSome && (hello offer [(ticket, 3600001)]).isNone &&
    (hello offer [({ ticket with lifetime := 0 }, 0)]).isNone &&
    (hello { offer with pskModes := [] } [(ticket, 5)]).isNone && (hello offer [] true).isNone &&
    (hello offer [({ ticket with mostEarly := 0 }, 5)] true).isNone &&
      (hello offer [({ ticket with protocol := some "h3".toUTF8 }, 5)] true).isNone &&
  -- A key whose hash no offered suite has (4.2.2).
  (hello offer [({ ticket with suite := .TLS_AES_256_GCM_SHA384 }, 5)]).isSome &&
    (hello { offer with suites := [.TLS_AES_128_GCM_SHA256] } [({ ticket with suite := .TLS_AES_256_GCM_SHA384 }, 5)]).isNone &&
  -- 512 bytes with `padding` (RFC 7685, 4).
  (let size (offer : Offer) := (Client.start offer chance [(ticket, 5)]).map fun (own, _) => (own.messages.headD .empty).size
   let long : Offer := { offer with serverName := some ⟨Array.replicate 100 0x61⟩ }
   (size offer).any (· < 256) && size { offer with isPadded := true } == size offer && (size long).any (256 ≤ ·) &&
     size { long with isPadded := true } == some 512 &&
     -- What was put in counts as asked for, so that a server that answers it is told what is wrong (4.3).
     (Client.start { long with isPadded := true } chance [(ticket, 5)]).any fun (own, _) => own.asked.contains .padding) &&
  -- A session of 32 bytes in the compatibility mode, and none elsewhere (4.2.2).
  (Client.start {} { chance with session := .empty }).isNone && (Client.start { isCompatible := false } chance).isNone &&
    (Client.start { isCompatible := false } { chance with session := .empty }).isSome

#guard first_flights

/-- spec 069 FR10: which ticket is taken for a connection: the newest one that is alive and for that server, once (4.7.1, C.4),
and none whose server has signed too long ago. -/
def tickets : Bool :=
  let of (name : String) (lifetime : Nat) : PreShared := { ticket with identity := name.toUTF8, lifetime }
  let all := [(of "old" 1, 0), (of "one" 10, 1000), (of "two" 10, 2000)]
  let (first, rest) := takeTicket all 5000 fun _ => true
  let (second, rest) := takeTicket rest 5000 fun _ => true
  first.map (fun (own, age) => (own.identity, age)) == some ("two".toUTF8, 3000) &&
    second.map (·.1.identity) == some "one".toUTF8 && rest.isEmpty &&
    (takeTicket all 5000 fun own => own.identity == "one".toUTF8).1.isSome && (takeTicket all 50000 fun _ => true).1.isNone &&
    (takeTicket all 5000 (fun _ => true) (most := 100)).1.isNone && (dropTickets all [of "one" 10]).length = 2 &&
  { ticket with serverName := some "a".toUTF8 }.isForServer (some "a".toUTF8) true false &&
    !{ ticket with serverName := some "a".toUTF8 }.isForServer (some "b".toUTF8) true false &&
    { ticket with serverName := some "a".toUTF8 }.isForServer (some "b".toUTF8) true true &&
    !{ ticket with serverName := some "a".toUTF8 }.isForServer (some "a".toUTF8) false true

#guard tickets

/-! ## Connections -/

/-- A connection of RFC 8448 up to `Finished`, and the server's side of its records. -/
def joined : Option (Connection × Direction) := do
  let simple := Net.Examples.Rfc8448.simple
  let hello ← Net.Test.TlsClient.helloOf simple
  let (offer, chance) := (← Net.Test.TlsClient.offerOf hello, Net.Test.TlsClient.chanceOf simple hello)
  let (own, _, _) := Connection.of { padding := fun _ _ => 0 } [] (← Client.firstFlight offer chance [] false)
  let records := (simple.filter fun step => step.side == "server" &&
    step.what == "send handshake record").map (Net.Test.TlsTraces.value · "complete record")
  let own := (records.take 2).foldl (fun own record => (own.received record).1) own
  let own := (own.certified (.ok { key := Net.Test.TlsClient.serverKey })).1
  -- The first record under these keys is the ticket, the third one of its records.
  let step ← (simple.filter fun step =>
    step.side == "server").find? (·.what.startsWith "derive write traffic keys for application")
  return (own, ← Direction.of (← Suite.of .TLS_AES_128_GCM_SHA256) (Net.Test.TlsTraces.value step "PRK"))

/-- What a client does with records of the server, one behind the other, each protected with the next number: the events, and
what goes out. -/
def answer (contents : List (Tls.ContentType × Bytes)) (to : Connection → Connection := id) :
  Option (List Event × Bytes × Connection) := do
  let (own, server) ← joined
  let (_, own, events, out) ← contents.foldlM (fun (server, own, events, out) (type, content) => do
    let (server, record) ← server.seal type content
    let (own, more, others) := own.received record
    return (server, own, events ++ others, out ++ more)) (server, to own, [], .empty)
  return (events, out, own)

/-- A `KeyUpdate` message. -/
def update (asks : Bool) : Bytes := hex "1800 0001" ++ ⟨#[if asks then 1 else 0]⟩

/-- spec 069 FR10: records and alerts behind the handshake: data, an empty record, both closure alerts, errors whatever their
level is, unknown alerts (6), two alerts in one record (5.1), empty ones of a handshake (5.4), and a type of record that nobody
knows (5). -/
def records_behind_a_handshake : Bool :=
  let events (contents : List (Tls.ContentType × Bytes)) := (answer contents).map (·.1)
  let data := (Tls.ContentType.application_data, "abc".toUTF8)
  events [data, (.application_data, .empty), data] == some [.data "abc".toUTF8, .data "abc".toUTF8] &&
  events [(.alert, hex "0100"), data] == some [.ended] &&
    events [(.alert, hex "015a"), data] == some [.canceled, .data "abc".toUTF8] && events [(.alert, hex "005a"), data] == some [.canceled, .data "abc".toUTF8] &&
    -- All browsers end the connection where it says that it is fatal.
    events [(.alert, hex "025a"), data] == some [.failed false .user_canceled] &&
  -- A stack that takes two of them in a row: data begin the count again, and an empty record doesn't.
  (let canceled := (Tls.ContentType.alert, hex "015a")
   let limited (contents : List (Tls.ContentType × Bytes)) :=
     (answer contents fun own => { own with choices := { own.choices with mostWarnings := some 2 } }).map (·.1)
   limited [canceled, canceled, data, canceled, canceled] == some [.canceled, .canceled, .data "abc".toUTF8, .canceled, .canceled] &&
     limited [canceled, canceled, (.application_data, .empty), canceled] == some [.canceled, .canceled, .failed true .unexpected_message]) &&
  events [(.alert, hex "0128"), data] == some [.failed false .handshake_failure] &&
    events [(.alert, hex "01ff"), data] == some [.failed false ⟨255⟩] &&
  events [(.alert, hex "0100 0100")] == some [.failed true .decode_error] &&
  events [(⟨25⟩, hex "00")] == some [.failed true .unexpected_message] &&
    events [(.change_cipher_spec, hex "01")] == some [.failed true .unexpected_message] &&
  -- A message in two records, with another record between them (5.1).
  events [(.handshake, hex "1800 00"), (.handshake, hex "0100")] == some [] &&
  events [(.handshake, hex "1800 00"), data] == some [.failed true .unexpected_message] &&
  -- The end from here: `close_notify` once, and what comes is still read (6.1).
  (do let (own, server) ← joined
      let (own, first) := own.close
      let (own, second) := own.close
      let (_, record) ← server.seal .application_data "abc".toUTF8
      return (first.size, second.size, (own.send "x".toUTF8).isNone, (own.received record).2.2)) == some (24, 0, true,
        [.data "abc".toUTF8])

#guard records_behind_a_handshake

/-- spec 069 FR10: alerts before the ServerHello, at a connection: behind a warning it goes on, also where TLS 1.3 alone was offered. Behind a HelloRetryRequest, which only TLS 1.3 has, and
behind the ServerHello every error ends it. `close_notify` closes one direction (RFC 9846, 6.1), and is answered in neither case. -/
def alerts_before_a_server_hello : Bool :=
  let record (own : Bytes) : Bytes := Tls13.recordHeader .alert 0x0303 own.size ++ own
  let heard (versions : List ProtocolVersion) (bytes : Bytes) : Option (List Event × Bytes × Bool × Bool) := do
    let (own, _, _) ← Connection.start {} { versions, suites := [.TLS_AES_128_GCM_SHA256] } chance
    let (own, out, events) := own.received bytes
    return (events, out, own.isOver, own.isReadClosed)
  let (both, newer) := ([0x0304, 0x0303], [0x0304])
  [both, newer].all (fun versions =>
    heard versions (record (hex "0170") ++ record (hex "0128")) == some ([.warned .unrecognized_name, .warned .handshake_failure], .empty, false, false) &&
      heard versions (record (hex "0228")) == some ([.failed false .handshake_failure], .empty, true, false)) &&
  [both, newer].all (fun versions => heard versions (record (hex "0100")) == some ([.ended], .empty, false, true)) &&
    heard both (record (hex "0170 0228")) == some ([.warned .unrecognized_name, .failed false .handshake_failure], .empty, true, false) &&
    heard newer (record (hex "0170 0228")) == some ([.failed true .decode_error], record (hex "0232"), true, false) &&
  (do let own ← Connection.start {} {} chance
      let behind (stage : Stage) := (({ own.1 with client := { own.1.client with stage } }).received (record (hex "0170"))).2.2
      return behind (.hello false) == [.warned .unrecognized_name] && behind (.hello true) == [.failed false .unrecognized_name] &&
        behind .extensions == [.failed false .unrecognized_name]) == some true

#guard alerts_before_a_server_hello

/-- A request behind the handshake with this context. -/
def lateRequest (context : Bytes) : Bytes :=
  (writeMessage .certificate_request (.certificate_request { certificate_request_context := context, extensions :=
    [{ extension_type := .signature_algorithms, extension_data := hex "0002 0403" }] })).getD .empty

/-- spec 069 FR10: messages behind the handshake (4.7): a type that nobody knows, one for another place, requests for a
certificate with and without the offer for them (4.7.2), the same context twice, answers in another order, each once, and
nothing any more behind our `close_notify` (6.1). -/
def messages_behind_a_handshake : Bool :=
  let events (contents : List (Tls.ContentType × Bytes)) (takes : Bool := false) := (answer contents fun own =>
    { own with client := { own.client with offer := { own.client.offer with takesLaterRequests := takes } } }).map (·.1)
  let asked (n : UInt8) : Bytes := lateRequest ⟨#[n]⟩
  events [(.handshake, hex "4d00 0000")] == some [.failed true .unexpected_message] &&
    events [(.handshake, hex "0500 0000")] == some [.failed true .unexpected_message] &&
    events [(.handshake, hex "0400 0001 00")] == some [.failed true .decode_error] &&
  events [(.handshake, asked 1)] == some [.failed true .unexpected_message] &&
    (events [(.handshake, asked 1), (.handshake, asked 2)] true).map (·.length) == some 2 &&
    (events [(.handshake, asked 1),
      (.handshake, asked 1)] true).map (·.getLast?) == some (some (.failed true .illegal_parameter)) &&
  (do let (_, _, own) ← answer [(.handshake, asked 1), (.handshake, asked 2)] fun own =>
        { own with client := { own.client with offer := { own.client.offer with takesLaterRequests := true } } }
      let request (n : UInt8) : CertificateRequest := { certificate_request_context := ⟨#[n]⟩, extensions :=
        [{ extension_type := .signature_algorithms, extension_data := hex "0002 0403" }] }
      let (own, second, _) := own.answer (request 2) {}
      let (own, again, _) := own.answer (request 2) {}
      let (own, first, _) := own.answer (request 1) {}
      let (closed, _) := own.close
      let (_, behind) := closed.alert .internal_error
      -- A Certificate without certificates, 9 bytes, and a Finished of 36, in one record.
      return (second.size, again.size, first.size, behind.size)) == some (5 + 9 + 36 + 1 + 16, 0, 5 + 9 + 36 + 1 + 16, 0)

#guard messages_behind_a_handshake

/-- spec 069 FR10: new keys (4.7.3): what comes behind a `KeyUpdate` is under the next generation, one that asks is answered
before the next data, asking twice is not allowed, a value of nobody is refused, and so is a message behind it in the same
record (5.1). -/
def key_updates : Bool :=
  (do let (own, server) ← joined
      let (server, first) ← server.seal .handshake (update true)
      let (_, second) ← (← server.next).seal .application_data "new".toUTF8
      let (own, out, events) := own.received (first ++ second)
      -- What we owe goes before the data: a record of 5 bytes, and then that of the data under the next keys.
      let (_, old) ← own.writes
      let (after, sent) ← own.send "x".toUTF8
      let (_, now) ← after.writes
      return (out.size, events, own.owesUpdate, after.owesUpdate, sent.size, now.updates - old.updates, now.sequence)) ==
    some (0, [.data "new".toUTF8], true, false, 27 + 23, 1, 1) &&
  -- Data under the old keys do not open.
  ((answer [(.handshake, update false), (.application_data, "old".toUTF8)]).map (·.1)) == some [.failed true .bad_record_mac] &&
  ((answer [(.handshake, hex "1800 0001 02")]).map (·.1)) == some [.failed true .illegal_parameter] &&
  ((answer [(.handshake, update false ++ hex "18")]).map (·.1)) == some [.failed true .unexpected_message] &&
  (do let (own, _) ← joined
      let (own, _) ← own.updateKeys true
      return ((own.updateKeys true).isNone, (own.updateKeys false).isSome)) == some (true, true) &&
  -- One that asks does not pay what is owed, and one that does not ask does.
  (do let (own, _) ← joined
      let own := { own with owesUpdate := true }
      return ((← own.updateKeys true).1.owesUpdate, (← own.updateKeys false).1.owesUpdate)) == some (true, false) &&
  -- 2^48 - 1 of them, and what then is asked for is not done.
  (do let (own, _) ← joined
      let (level, direction) ← own.writes
      let own := { own with writes := some (level, { direction with updates := 2 ^ 48 - 1 }), owesUpdate := true }
      let (after, sent) ← own.send "x".toUTF8
      return ((own.updateKeys false).isNone, sent.size, after.owesUpdate)) == some (true, 23, false) &&
  -- Keys that are spent change by themselves (5.5).
  (do let (own, _) ← joined
      let (level, direction) ← own.writes
      let own := { own with writes := some (level, { direction with sequence := direction.suite.mostRecords - 1 }) }
      let (after, _) ← own.send "x".toUTF8
      return (← after.writes).2.updates) == some 1

#guard key_updates

/-- spec 069 FR10: no record goes out behind the limit of its keys (5.5), 23,726,566 for AES-GCM, whatever it has: an answer
behind the handshake that has more records than are left goes under new keys as a whole, with a `Finished` under their secret
(4.5). -/
def limits_of_keys : Bool :=
  let request : CertificateRequest := { certificate_request_context := ⟨#[1]⟩, extensions :=
    [{ extension_type := .signature_algorithms, extension_data := hex "0002 0403" }] }
  let answered (left : Nat) : Option (Nat × Nat × Nat) := do
    let (own, server) ← joined
    let own := { own with client := { own.client with offer := { own.client.offer with takesLaterRequests := true } } }
    let (_, record) ← server.seal .handshake (lateRequest ⟨#[1]⟩)
    let (own, _, _) := own.received record
    let (level, direction) ← own.writes
    let own := { own with writes := some (level, { direction with sequence := direction.suite.mostRecords - left }) }
    let (own, out, _) := own.answer request {}
    let (_, now) ← own.writes
    return (out.size, now.updates, now.sequence)
  -- One record with both messages, and before it a `KeyUpdate` when there is not one left for that behind it.
  answered 2 == some (5 + 9 + 36 + 1 + 16, 0, 23726565) && answered 1 == some (27 + 5 + 9 + 36 + 1 + 16, 1, 1) &&
  (do let (own, _) ← joined
      let (level, direction) ← own.writes
      let at_ (sequence : Nat) := { own with writes := some (level, { direction with sequence }) }
      return ((at_ (direction.suite.mostRecords - 1)).write .alert "ab".toUTF8 |>.isSome,
        (at_ direction.suite.mostRecords).write .alert "ab".toUTF8 |>.isSome)) == some (true, false)

#guard limits_of_keys

/-- spec 069 FR10: a stack's padding is for each protected record by its type (5.4), and by itself a client hides the length of
its certificate (F.1): two chains of different length go out in as many bytes, and data have none. -/
def padding_of_records : Bool :=
  let request (context : UInt8) : CertificateRequest := { certificate_request_context := ⟨#[context]⟩, extensions :=
    [{ extension_type := .signature_algorithms, extension_data := hex "0002 0403" }] }
  let sizes (choices : RecordChoices) (length : Nat) : Option (Nat × Nat) := do
    let (own, server) ← joined
    let own := { own with choices, client := { own.client with offer := { own.client.offer with takesLaterRequests := true } } }
    let (_, record) ← server.seal .handshake (lateRequest ⟨#[1]⟩)
    let (own, _, _) := own.received record
    let identity : Identity := {
      chain := [{ variant := .X509 ⟨Array.replicate length 1⟩, extensions := [] }]
      sign := some (.ecdsa_secp256r1_sha256, fun _ => some "signature".toUTF8) }
    let (own, out, _) := own.answer (request 1) identity
    return (out.size, (← own.send "abc".toUTF8).2.size)
  sizes {} 100 == some (5 + 4096 + 16, 5 + 3 + 1 + 16) && sizes {} 1000 == sizes {} 100 &&
    sizes {} 5000 == some (5 + 8192 + 16, 5 + 3 + 1 + 16) &&
    (sizes { padding := fun _ _ => 0 } 1000).map (·.1) != (sizes { padding := fun _ _ => 0 } 100).map (·.1) &&
    (sizes { padding := fun type _ => if type == .application_data then 7 else 0 } 100).map (·.2) == some (5 + 3 + 1 + 7 + 16)

#guard padding_of_records

/-- spec 069 FR10: records by their first bytes: how long one may be without and with protection (5.1, 5.2), its version, which
counts only where a stack looks at it (E, E.5), padding (5.4), and bytes that are too few. -/
def limits_of_records : Bool :=
  let read (isProtected : Bool) (bytes : Bytes) (takes : Bool → ProtocolVersion → Bool := fun _ _ => true) : Option Nat :=
    (readRecord isProtected takes bytes).map fun
      | (.ok own, _) => own.body.size
      | (.error why, _) => 100000 + why.value
  let body (n : Nat) : Bytes := ⟨Array.replicate n 0⟩
  read false (hex "1603 01 4000" ++ body 16384) == some 16384 && read false (hex "1603 01 4001") == some 100022 &&
    read true (hex "1703 03 4100" ++ body 16640) == some 16640 && read true (hex "1703 03 4101") == some 100022 &&
    read false (hex "1603 01 0002 01") == none && read false (hex "1603 01") == none &&
    read false (hex "1602 00 0001 01") == some 1 &&
      read false (hex "1602 00 0001 01") (fun _ version => 0x0300 ≤ version) == some 100070 &&
    read true (hex "1403 01 0001 01") (fun isProtected version => !isProtected || version = 0x0303) == some 1 &&
  innerOf (hex "0102 17 0000") == some (.application_data, hex "0102") && innerOf (hex "0000") == none &&
    innerOf (hex "17") == some (.application_data, .empty) &&
  (do let suite ← Suite.of .TLS_CHACHA20_POLY1305_SHA256
      let own ← Direction.of suite ⟨Array.replicate 32 1⟩
      let (_, padded) ← own.seal .application_data "abc".toUTF8 100
      let (record, _) ← readRecord true (fun _ _ => true) padded
      let record ← record.toOption
      let opened := (own.unseal record).toOption.map fun (_, type, content) => (type, content)
      -- One more than 2^14 + 1 bytes with type and padding is too much, and so is an empty alert, or a record behind the last
      -- number (5.3).
      return (padded.size, opened, (own.seal .application_data (body 16384)).isSome,
        (own.seal .application_data (body 16384) 1).isNone,
        (own.seal .alert .empty).isNone, ({ own with sequence := 2 ^ 64 }.seal .application_data .empty).isNone,
        -- A record that came already does not open again (F.2).
        ({ own with sequence := 1 }.unseal record).isOk)) ==
    some (5 + 3 + 1 + 100 + 16, some (.application_data, "abc".toUTF8), true, true, true, true, false)

#guard limits_of_records

/-- spec 069 FR10: what the suites of TLS 1.3 put around a content, and how many full records there are for one key (RFC 9846, 5.5 and B.4): a tag of 16 bytes, or of 8 where the name says it, and for CCM 2^23
records, which RFC 9147, 4.5.3 has. -/
def sizes_and_limits_of_suites : Bool :=
  let of (suite : Tls.CipherSuite) : Option (Nat × Nat) := do
    let own ← Direction.of (← Suite.of suite) ⟨Array.replicate 48 1⟩
    let (_, sealed) ← own.seal .application_data "abc".toUTF8
    return (sealed.size - 5 - 3 - 1, own.suite.mostRecords)
  [Tls.CipherSuite.TLS_AES_128_GCM_SHA256, .TLS_AES_256_GCM_SHA384, .TLS_CHACHA20_POLY1305_SHA256, .TLS_AES_128_CCM_SHA256, .TLS_AES_128_CCM_8_SHA256].map of ==
    [some (16, 23726566), some (16, 23726566), some (16, 2 ^ 64), some (16, 2 ^ 23), some (8, 2 ^ 23)]

#guard sizes_and_limits_of_suites

/-- spec 069 FR10: how many bytes a protected record has at most by the extensions of both sides: `record_size_limit` in each
direction by itself (RFC 8449, 4) and never more than 2^14 + 1, and `max_fragment_length` in both, with the type and the padding
in it (RFC 6066, 4; 5.4). What is longer goes out in several records, and one that comes is an overflow (6.2). -/
def limits_by_extensions : Bool :=
  let all (own : List (Tls.ExtensionType × String)) : List Tls.Extension :=
    own.map fun (type, digits) => { extension_type := type, extension_data := hexOf digits }
  let of (asked answered : List (Tls.ExtensionType × String)) := (recordLimits (all asked) (all answered)).toOption
  of [] [] == some (16385, 16385) && of [(.record_size_limit, "0100")] [] == some (16385, 16385) &&
    of [(.record_size_limit, "4001")] [(.record_size_limit, "0040")] == some (64, 16385) &&
    of [(.record_size_limit, "0100")] [(.record_size_limit, "ffff")] == some (16385, 256) &&
    of [(.max_fragment_length, "01")] [(.max_fragment_length, "01")] == some (512, 512) &&
    of [(.max_fragment_length, "04")] [(.max_fragment_length, "04")] == some (4096, 4096) &&
    of [(.max_fragment_length, "05")] [(.max_fragment_length, "05")] == some (8192, 8192) &&
  (do let (own, server) ← joined
      let (theirLimit, ourLimit) ← of [(.max_fragment_length, "01")] [(.max_fragment_length, "01")]
      let own := { own with theirLimit, ourLimit }
      let (_, sent) ← own.send ⟨Array.replicate 1000 1⟩
      let came (size : Nat) : Option (List Event) := do
        let (_, record) ← server.seal .application_data ⟨Array.replicate size 1⟩
        return (own.received record).2.2
      -- Two records of 511 and 489 bytes, each with its type.
      return (sent.size, (← came 511).length, ← came 512)) ==
    some (5 + 512 + 16 + (5 + 490 + 16), 1, [.failed true .record_overflow]) &&
  -- One that is longer than such a record can be is not decrypted, so that it does not count that nobody has made it.
  (do let (own, _) ← joined
      let own := { own with ourLimit := 512 }
      let came (size : Nat) : List Event := (own.takeRecord { type := .application_data, version := 0x0303, body :=
        ⟨Array.replicate size 1⟩ } []).2.2
      return (came 528, came 529)) == some ([.failed true .bad_record_mac], [.failed true .record_overflow]) &&
  -- A limit that is longer than any record of TLS 1.3, for a stack that takes none (RFC 8449, 4).
  (let refuses (digits : String) (takesLongLimit : Bool := false) : Bool := RecordChoices.refusesLimit { takesLongLimit }
     (largestContent + 1) (all [(.record_size_limit, digits)])
   !refuses "4001" && refuses "4002" && !refuses "4002" true && !{ takesLongLimit := false : RecordChoices }.refusesLimit
     (largestContent + 1) (all []))

#guard limits_by_extensions
/-! ## Certificates -/

/-- A request for a certificate with these extensions. -/
def request (extensions : List (Tls.ExtensionType × Bytes)) : CertificateRequest :=
  { certificate_request_context := .empty, extensions := extensions.map fun (type, data) =>
    { extension_type := type, extension_data := data } }

/-- spec 069 FR10: which certificate goes with a request (4.3.4, 4.3.5, 4.5.1.2): by its key and the schemes, by its issuers,
and by the bits and purposes of its extensions; and with which scheme it signs. -/
def certificates_for_a_request : Bool :=
  let link (name issuer : String) : Link :=
    { entry := { variant := .X509 name.toUTF8, extensions := [] }, subject := name.toUTF8, issuer := issuer.toUTF8,
      signed := .scheme .ecdsa_secp256r1_sha256 }
  let elliptic : Candidate := {
    first := link "one" "between", subject := { key := .ecdsa .secp256r1 .empty, maySign := some true }
    -- Out of order, with one that belongs to nothing, and with the trust anchor.
    others := [link "stray" "other", { link "issuer" "issuer" with isSelfSigned := true }, link "between" "issuer"]
    -- digitalSignature and keyAgreement, and the purpose clientAuth with serverAuth.
    extensions := [(keyUsage, hex "0302 0388"),
      (extendedKeyUsage, hex "3014 0608 2b06 0105 0507 0302 0608 2b06 0105 0507 0301")] }
  let schemes := (Tls.ExtensionType.signature_algorithms, hex "0006 0804 0503 0403")
  let filter (oid value : Bytes) := (Tls.ExtensionType.oid_filters,
    ((OIDFilterExtension.codec.write { filters :=
                                       [{ certificate_extension_oid := oid, certificate_extension_values :=
                                          value }] }).toOption).getD .empty)
  let isFor (extensions : List (Tls.ExtensionType × Bytes)) := elliptic.isFor (request (schemes :: extensions))
  isFor [] && elliptic.scheme? (request [schemes]) == some .ecdsa_secp256r1_sha256 && !elliptic.isFor (request []) &&
    !elliptic.isFor (request [(.signature_algorithms, hex "0004 0804 0503")]) &&
    !{ elliptic with subject := { elliptic.subject with maySign := some false } }.isFor (request [schemes]) &&
    !{ elliptic with others := [{ link "between" "issuer" with signed :=
                                                               .scheme .rsa_pkcs1_sha256 }] }.isFor (request [schemes]) &&
    elliptic.links.map (·.subject) == ["one".toUTF8, "between".toUTF8] &&
  isFor [(.certificate_authorities, hex "0008 0006" ++ "issuer".toUTF8)] &&
    !isFor [(.certificate_authorities, hex "0007 0005" ++ "other".toUTF8)] &&
  -- Key Usage with digitalSignature, and with keyCertSign, which this one has not; one purpose, and another one; and an
  -- extension that nobody here knows.
  isFor [filter keyUsage (hex "0302 0780")] && !isFor [filter keyUsage (hex "0302 0204")] &&
    isFor [filter extendedKeyUsage (hex "300a 0608 2b06 0105 0507 0302")] &&
      !isFor [filter extendedKeyUsage (hex "300a 0608 2b06 0105 0507 0303")] &&
    isFor [filter (hex "0603 5504 03") (hex "0500")] &&
  -- A filter without values asks for the extension only (4.3.5).
  isFor [filter keyUsage .empty] && isFor [filter extendedKeyUsage .empty] &&
    !{ elliptic with extensions := [] }.isFor (request [schemes, filter keyUsage .empty]) &&
  -- One that is signed with its own key may be signed with anything (4.5.1.2), and one with the same two names is not that.
  (let own := { link "one" "one" with signed := .scheme .ecdsa_sha1, isSelfSigned := true }
   { elliptic with first := own, others := [] }.isFor (request [schemes]) &&
     !{ elliptic with first := { own with isSelfSigned := false }, others := [] }.isFor (request [schemes]) &&
     -- A CA's new key under its old one: both certificates have the same names, and only the last one is an anchor.
     (linksFrom (link "one" "ca") [{ link "ca" "ca" with entry := (link "new" "").entry },
       { link "ca" "ca" with entry := (link "old" "").entry, isSelfSigned := true }]).length = 2) &&
  (Identity.of (request [schemes]) (some elliptic)).chain.length = 2 &&
    (Identity.of (request []) (some elliptic)).chain.isEmpty &&
    (candidatesFor (request [schemes]) [elliptic, { elliptic with others := [] }]).length = 2

#guard certificates_for_a_request

/-- spec 069 FR10: what is wrong with a path by its signatures (4.5.1.2 and 4.5.1.3), and the alert for it (6.2). -/
def signatures_of_paths : Bool :=
  let asked : List Tls.SignatureScheme := [.rsa_pss_rsae_sha256, .rsa_pkcs1_sha256]
  pathProblem? asked [.scheme .rsa_pkcs1_sha256, .scheme .rsa_pss_rsae_sha256] == none && pathProblem? asked [] == none &&
    (pathProblem? asked [.scheme .rsa_pkcs1_sha1]).map Problem.alert == some .bad_certificate &&
      (pathProblem? asked [.md5]).map Problem.alert == some .bad_certificate &&
    (pathProblem? asked [.scheme .ed25519]).map Problem.alert == some .unsupported_certificate &&
      (pathProblem? asked [.unknown]).isSome &&
    pathProblem? (asked ++ [.rsa_pkcs1_sha1]) [.scheme .rsa_pkcs1_sha1] == none &&
  isSized 2048 16384 (.rsa { n := 2 ^ 2047, e := 3 }) && !isSized 2048 16384 (.rsa { n := 2 ^ 2047 - 1, e := 3 }) &&
    !isSized 2048 16384 (.rsa { n := 2 ^ 16384, e := 3 }) &&
  -- The parameters of RSASSA-PSS with SHA-256 and a salt of 32 bytes (RFC 4055, 3.1), and with another hash in the mask.
  pssParameters? (hex "3034 a00f 300d 0609 6086 4801 6503 0402 0105 00
    a11c 301a 0609 2a86 4886 f70d 0101 08 300d 0609 6086 4801 6503 0402 0105 00
    a203 0201 20") == some (.rsa_pss_pss_sha256, 32) &&
  pssParameters? (hex "3034 a00f 300d 0609 6086 4801 6503 0402 0105 00
    a11c 301a 0609 2a86 4886 f70d 0101 08 300d 0609 6086 4801 6503 0402 0205 00
    a203 0201 20") == none &&
  -- NULL and no parameters are the same, also where one stands inside and the other outside, and nothing else is.
  (let sha256 := Crypto.Der.objectIdentifier [2, 16, 840, 1, 101, 3, 4, 2, 1]
   let of (outer inner : Bytes) : Bytes := Crypto.Der.sequence [
     Crypto.Der.tlv 0xa0 (Crypto.Der.sequence [sha256, outer]),
     Crypto.Der.tlv 0xa1 (Crypto.Der.sequence [Crypto.Der.objectIdentifier [1, 2, 840, 113549, 1, 1, 8],
       Crypto.Der.sequence [sha256, inner]]), Crypto.Der.tlv 0xa2 (hex "0201 20")]
   let (null, none_) := (Crypto.Der.null, (.empty : Bytes))
   [(null, null), (none_, none_), (null, none_), (none_, null)].all
       (fun (outer, inner) => pssParameters? (of outer inner) == some (.rsa_pss_pss_sha256, 32)) &&
     [hex "0400", hex "0501 00", hex "0500 0500"].all fun wrong =>
       pssParameters? (of wrong wrong) == none && pssParameters? (of null wrong) == none)

#guard signatures_of_paths

/-- spec 069 FR10: the parameters of RSASSA-PSS are taken as DER and in no other form (4.3.3): in the order of their type, and without a
field that has its default, which is 20 for the salt and 1 for the trailer. OpenSSL refuses the first two of the wrong ones as well. A
salt that is shorter than the hash is told as it is, and a longer one is in no scheme of TLS. -/
def parameters_of_pss_in_der : Bool :=
  let (hash, mask, salt) := (hex "a00f 300d 0609 6086 4801 6503 0402 0105 00",
    hex "a11c 301a 0609 2a86 4886 f70d 0101 08 300d 0609 6086 4801 6503 0402 0105 00", hex "a203 0201 20")
  pssParameters? (Crypto.Der.sequence [hash, mask, salt]) == some (.rsa_pss_pss_sha256, 32) &&
    [[mask, hash, salt], [salt, hash, mask], [hash, salt, mask], [hash, mask, salt, hex "a303 0201 01"], [hash, mask, salt, salt],
      [hash, mask, hex "a203 0201 14"], [hash, mask, hex "a203 0201 21"], [hash], [hash, salt], [mask, salt]].all
      (fun wrong => pssParameters? (Crypto.Der.sequence wrong) == none) &&
    pssParameters? (Crypto.Der.sequence [hash, mask]) == some (.rsa_pss_pss_sha256, 20) &&
    pssParameters? (Crypto.Der.sequence [hash, mask, hex "a203 0201 13"]) == some (.rsa_pss_pss_sha256, 19)

#guard parameters_of_pss_in_der

/-- spec 069 FR10: a compressed certificate (RFC 8879, 4 and 5): the bytes that are in it, with another length, with one that is
too large, broken, and with an algorithm that was not offered. -/
def compressed_certificates : Bool :=
  -- "hello" in the format of RFC 1950, in one block that is stored.
  let stored := hex "7801 01 0500 faff 6865 6c6c 6f 062c 0215"
  let read (asked : List Tls.CertificateCompressionAlgorithm) (size : Nat) (bytes : Bytes) : Option Bytes × Option Nat :=
    match expand asked 1000 { algorithm := .zlib, uncompressed_length := size, compressed_certificate_message := bytes } with
    | .ok own => (some own, none)
    | .error why => (none, some why.value)
  read [.zlib] 5 stored == (some "hello".toUTF8, none) && read [.zlib] 4 stored == (none, some 42) &&
    read [.zlib] 6 stored == (none, some 42) &&
    read [.zlib] 1001 stored == (none, some 42) && read [.zlib] 5 (stored.extract 0 12) == (none, some 42) &&
      read [.brotli] 5 stored == (none, some 47)

#guard compressed_certificates

/-! ## Signatures and shares -/

/-- spec 069 FR10: a signature of ECDSA as DER (4.3.3): both numbers, and forms that are not DER. -/
def signatures_in_der : Bool :=
  Tls.ecdsaSignature? (hex "3006 0201 05 0201 7f") == some (5, 127) &&
    Tls.writeEcdsa (5, 128) == hex "3007 0201 05 0202 0080" &&
    Tls.ecdsaSignature? (Tls.writeEcdsa (2 ^ 520 + 1, 2 ^ 519)) == some (2 ^ 520 + 1, 2 ^ 519) &&
  [hex "3006 0201 05 0201 80", hex "3007 0202 0005 0201 7f", hex "3006 0201 05 0201 7f 00", hex "3081 06 0201 05 0201 7f",
    hex "3003 0201 05", hex "3080 0201 05 0201 7f 0000"].all
    fun own => (Tls.ecdsaSignature? own).isNone

#guard signatures_in_der

/-- spec 069 FR10: both sides of every group get the same secret, of the size that the text says; and a share that is a number
too small or too large (4.3.8.1), a point that is not on its curve (4.3.8.2), or a point of X25519 or X448 that gives zeros
(7.4.2), is refused. -/
def secrets_of_groups : Bool :=
  let same (group : Tls.NamedGroup) (size : Nat) : Bool := (do
    let ours : Bytes := ⟨(Array.range (randomSize true group)).map fun i => (i * 7 + 1).toUInt8⟩
    let theirs : Bytes := ⟨(Array.range (randomSize false group)).map fun i => (i * 5 + 3).toUInt8⟩
    let share ← offer group ours
    let (answer, secret) ← respond group theirs share.key_exchange
    return (← (agree group ours answer.key_exchange).toOption) == secret && secret.size = size) == some true
  let fails (group : Tls.NamedGroup) (own share : Bytes) : Option Tls.AlertDescription :=
    match agree group own share with | .ok _ => none | .error why => some why
  same .x25519 32 && same .x448 56 && same .secp256r1 32 && same .secp384r1 48 && same .secp521r1 66 && same .ffdhe2048 256 &&
    same .X25519MLKEM768 64 &&
    same .SecP256r1MLKEM768 64 && same .SecP384r1MLKEM1024 80 &&
  (let own : Bytes := ⟨Array.replicate 256 1⟩
   let prime := (finiteFields.lookup "ffdhe2048").elim 0 (·.2.2)
   [0, 1, prime - 1, prime].all (fun n => fails .ffdhe2048 own (Crypto.ofNatBE 256 n) == some .illegal_parameter) &&
     fails .ffdhe2048 own (Crypto.ofNatBE 256 2) == none &&
     fails .ffdhe2048 own (Crypto.ofNatBE 255 2) == some .illegal_parameter) &&
  fails .secp256r1 ⟨Array.replicate 32 1⟩ (hex "04" ++ ⟨Array.replicate 64 1⟩) == some .illegal_parameter &&
    fails .x25519 ⟨Array.replicate 32 1⟩ ⟨Array.replicate 32 0⟩ == some .illegal_parameter &&
    fails .x448 ⟨Array.replicate 56 1⟩ ⟨Array.replicate 56 0⟩ == some .illegal_parameter &&
  -- ML-KEM (RFC 10024, 4.2): a ciphertext of another length, one that nobody has made, and the two parts one after the other; and a key of
  -- ours that is none, which no share can be at fault for.
  (let own : Bytes := ⟨Array.replicate 96 1⟩
   let share (ciphertext point : Nat) : Bytes := ⟨Array.replicate ciphertext 5⟩ ++ ⟨Array.replicate point 9⟩
   fails .X25519MLKEM768 own (share 1088 32) == none && fails .X25519MLKEM768 own (share 1087 32) == some .illegal_parameter &&
     fails .X25519MLKEM768 own (⟨Array.replicate 1088 5⟩ ++ ⟨Array.replicate 32 0⟩) == some .illegal_parameter &&
     fails .X25519MLKEM768 ⟨Array.replicate 95 1⟩ (share 1088 32) == some .internal_error &&
     (match Part.agree ⟨Array.replicate 63 1⟩ ⟨Array.replicate 1088 5⟩ (.mlKem Crypto.MlKem.mlKem768) with
       | .error why => why == .internal_error
       | .ok _ => false))

#guard secrets_of_groups

/-- spec 069 FR10: exporters (7.5): the same value without a context and with an empty one, another one for each label, and the
same from the inner stage when the secret is gone (F.1.4). -/
def exporters : Bool :=
  (do let (own, _) ← joined
      let kept := own.client.keepExporters ["EXPORTER-a"]
      let value ← own.client.export "EXPORTER-a" .empty 40
      return (value.size, (← own.client.export "EXPORTER-b" .empty 40) != value,
        (← own.client.export "EXPORTER-a" "c".toUTF8 40) != value,
        (← kept.export "EXPORTER-a" .empty 40) == value,
          kept.export "EXPORTER-b" .empty 40)) == some (40, true, true, true, none)

#guard exporters

end Net.Test.TlsRules
