import Compression.Bytes
import Net.Test.TlsTraces
import Net.Tls.Connection

/-!
# A client in the connections of RFC 8448

The client of `Net.Tls` begins the five connections that RFC 8448 prints with the same offer and the same random numbers, gets
the records of the server, and has to send, byte for byte, those of the client.
-/

namespace Net.Test.TlsClient

open Compression (hex)
open Net.Tls13 hiding Step
open Net.Examples.Rfc8448 Net.Test.TlsTraces

/-- The first step that is so. -/
def step? (steps : List Step) (what : String) (skip : Nat := 0) : Option Step :=
  (steps.filter (·.what.startsWith what))[skip]?

/-- The ClientHello of a connection, the first or the second one. -/
def helloOf (steps : List Step) (skip : Nat := 0) : Option ClientHello := do
  -- In its records, for that of the resumed connection has its binder only there.
  let all := (steps.filter fun step => step.side == "client" && step.what == "send handshake record").filterMap fun step =>
    match (Handshake.received 32 .X509).parse (value step "payload") with
    | .ok { variant := .client_hello own, .. } => some own
    | _ => none
  all[skip]?

/-- The offer that a ClientHello is made from. -/
def offerOf (own : ClientHello) : Option Offer := do
  let list {α β : Type} (type : Tls.ExtensionType) (codec : Codec α) (get : α → β) : Option β :=
    (extension? type own.extensions).bind fun data => ((codec.parse data).toOption).map get
  let made : List Tls.ExtensionType := [.supported_versions, .supported_groups, .key_share, .signature_algorithms, .server_name,
    .psk_key_exchange_modes, .cookie, .early_data, .pre_shared_key, .padding]
  let names ← list .server_name Tls.ServerNameList.codec (·.server_name_list)
  return {
    suites := own.cipher_suites
    groups := ← list .supported_groups NamedGroupList.codec (·.named_group_list)
    shares := (← list .key_share KeyShareClientHello.codec (·.client_shares)).map (·.group)
    schemes := ← list .signature_algorithms SignatureSchemeList.codec (·.supported_signature_algorithms)
    serverName := names.head?.map fun own => match own.name with | .host_name host => host
    others := own.extensions.filter fun one => !made.contains one.extension_type
    order := [.server_name, .renegotiation_info, .supported_groups, .SessionTicket, .key_share, .early_data,
      .supported_versions, .signature_algorithms,
      .cookie, .psk_key_exchange_modes, .record_size_limit]
    isCompatible := own.legacy_session_id.size != 0
    isPadded := true
    -- The key of the server in RFC 8448 has 1,024 bits.
    keySizes := (1024, 16384) }

/-- The random numbers of the client. -/
def chanceOf (steps : List Step) (own : ClientHello) : Chance :=
  let key (what : String) : Bytes :=
    ((steps.filter (·.side == "client")).find? (·.what.startsWith what)).elim .empty (value · "private key")
  { random := own.random, session := own.legacy_session_id, share := fun _ => key "create an ephemeral x25519", later :=
    fun _ =>
    key "create an ephemeral P-256" }

/-- The public key of the server in four of the connections (RFC 8448, 2), and that of the fifth, which only its certificate
has. -/
def serverKey : Tls.PeerKey :=
  .rsa { n := 0xb4bb498f8279303d980836399b36c6988c0c68de55e1bdb826d3901a2461eafd2de49a91d015abbc9a95137ace6c1af19eaa6af98c7ced43120998e187a80ee0ccb0524b1b018c3e0b63264d449a6d38e22a5fda430846748030530ef0461c8ca9d9efbfae8ea6d1d03e2bd193eff0ab9a8002c47428a6d35a8d88d79f7f1e3f
         e := 0x010001 }

/-- What the test looks at of one side of a connection, step by step: the records of the server go in, whatever is asked is
answered, and the records of the client have to come out. -/
structure Run where
  own : Connection
  /-- Bytes that went out and that no step has printed yet. -/
  out : Bytes
  events : List Event := []
  isRight : Bool := true
  /-- How many records of the client were held to it. -/
  count : Nat := 0

/-- With what a step of the connection gives. -/
def Run.with (now : Run) (outcome : Outcome) : Run :=
  { now with own := outcome.1, out := now.out ++ outcome.2.1, events := now.events ++ outcome.2.2 }

/-- One step. -/
def Run.step (key : Tls.PeerKey) (identity : Identity) (now : Run) (step : Step) : Run :=
  let record := value step "complete record"
  if record.isEmpty then now
  else if step.side == "server" then
    let now := now.with (now.own.received record)
    let now := if now.events.any fun | .handshake (.wanted _) => now.own.client.identity.isNone | _ => false then
      now.with (now.own.identified identity)
      else now
    if now.events.any (fun | .handshake (.certificate _) => true | _ => false) && now.own.client.peerKey.isNone then
      now.with (now.own.certified (.ok { key }))
      else now
  else
    let payload := value step "payload"
    let now := if step.what == "send application_data record" then
        now.with (((now.own.send payload).map fun (own, bytes) => (own, bytes, [])).getD (now.own.fail .internal_error))
      else if step.what == "send alert record" then
        let (own, bytes) := now.own.close
        now.with (own, bytes, [])
      else now
    { now with isRight := now.isRight &&
               now.out.extract 0 record.size == record, out := now.out.extract record.size now.out.size, count :=
               now.count + 1 }

/-- A connection of RFC 8448 from its first byte to its last. -/
def run (steps : List Step) (psks : List (PreShared × Nat) := []) (hasEarly : Bool := false) (key : Tls.PeerKey :=
  serverKey) (identity : Identity := {})
    (coalesces : Bool := false) : Option Run := do
  let hello ← helloOf steps
  let begun ← Client.firstFlight (← offerOf hello) (chanceOf steps hello) psks hasEarly
  let (own, out, events) := Connection.of { coalesces, padding := fun _ _ => 0 } psks begun
  return steps.foldl (Run.step key identity) { own, out, events }

/-- What a run is in short: whether all records of the client were the printed ones, how many these are, how many bytes are
left, and what the client says. -/
def shown (own : Option Run) : String :=
  let short : Event → String
    | .data bytes => s!"data {bytes.size}"
    | .handshake (.accepted ..) => "accepted"
    | .handshake (.certificate all) => s!"certificate {all.length}"
    | .handshake .complete => "complete"
    | .handshake (.ticket own) => s!"ticket {own.identity.size}"
    | .handshake (.early isTaken) => s!"early {isTaken}"
    | .handshake (.wanted _) => "wanted"
    | .handshake (.groups own) => s!"groups {own.length}"
    | .handshake _ => "other"
    | .ended => "ended"
    | .canceled => "canceled"
    | .warned why => s!"warned {why.value}"
    | .failed isOurs why => s!"failed {isOurs} {why.value}"
    | .older _ => "older"
  own.elim "none" fun own => s!"{own.isRight} {own.count} {own.out.size}: {", ".intercalate (own.events.map short)}"

/-- The ticket of the first connection, which the second one uses (RFC 8448, 4). -/
def ticket? : Option PreShared := do
  (← run simple).events.findSome? fun
    | .handshake (.ticket own) => some own
    | _ => none

/-- The age that the second connection says, without what was added to it: `obfuscated_ticket_age` stands in its ClientHello. -/
def ageOf (own : PreShared) : Option Nat := do
  let hello ← helloOf resumed
  let data ← extension? .pre_shared_key hello.extensions
  match (PreSharedKeyExtension.codec .client_hello).parse data with
  | .ok (.client_hello all) => (all.identities.head?).map fun one => (one.obfuscated_ticket_age + 2 ^ 32 - own.ageAdd) % 2 ^ 32
  | _ => none

/-- The client's certificate and signature in the fourth connection. RFC 8448 does not show its key, so the signature is the
printed one. -/
def printedIdentity : Option Identity := do
  let of (what : String) (name : String) : Option Handshake.Variant := do
    let step ← (authenticated.filter (·.side == "client")).find? (·.what.startsWith what)
    match (Handshake.received 32 .X509).parse (value step name) with
    | .ok own => some own.variant
    | .error _ => none
  match ← of "construct a Certificate handshake" "Certificate", ← of "construct a CertificateVerify" "CertificateVerify" with
  | .certificate own, .certificate_verify verify =>
      some { chain := own.certificate_list, sign := some (verify.algorithm, fun _ => some verify.signature) }
  | _, _ => none

/-- The key of the server in the fourth connection, a point of P-256 that stands in its certificate behind the bytes for its
curve. -/
def ellipticKey : Option Tls.PeerKey := do
  let step ← step? authenticated "construct a Certificate handshake"
  let all := value step "Certificate"
  -- prime256v1, and then a BIT STRING of 66 bytes, whose first one says that no bit is left over.
  let before := hex "0608 2a86 48ce 3d03 0107 0342 00"
  let at_ ← (List.range all.size).find? fun i => all.extract i (i + before.size) == before
  return .ecdsa .secp256r1 (all.extract (at_ + before.size) (at_ + before.size + 65))

/-- spec 069 FR3, FR10: a client in the five connections of RFC 8448, with the offer, the random numbers and the keys that these
print: each of its records is the printed one, byte for byte, and it says what the text says of each. They are a handshake with
a ticket at its end, one that resumes with early data, one with a HelloRetryRequest and another group, one with a certificate of
the client, and one in the compatibility mode. -/
def connections_of_rfc8448 : Bool :=
  shown (run simple) == "true 4 0: accepted, certificate 1, complete, groups 9, ticket 178, data 50, ended" &&
  shown (do let own ← ticket?; run resumed [(own,
    ← ageOf own)] true) == "true 6 0: accepted, early true, complete, groups 9, data 50, ended" &&
  shown (run retried) == "true 4 0: accepted, certificate 1, complete, groups 3, ended" &&
  shown (do run authenticated [] false (← ellipticKey) (← printedIdentity) true) ==
    "true 3 0: accepted, wanted, certificate 1, complete, groups 9, ended" &&
  shown (run compatible) == "true 4 0: accepted, certificate 1, complete, groups 9, ended" &&
  ticket?.any fun own => own.mostEarly = 1024 && own.lifetime = 30

#guard connections_of_rfc8448

/-! ## What a server may not do -/

/-- The client of the first connection behind its ClientHello. -/
def begun : Option Client := do
  let hello ← helloOf simple
  return (← Client.firstFlight { ← offerOf hello with protocols :=
                                                 ["h2".toUTF8, "http/1.1".toUTF8] } (chanceOf simple hello) [] false).1

/-- A message of the server in the first connection. -/
def printed (what name : String) : Bytes :=
  (step? simple s!"construct {what} handshake message").elim .empty (value · name)

/-- The ServerHello of the first connection, changed. -/
def changed (to : ServerHello → ServerHello) : Option Bytes :=
  match (Handshake.received 32 .X509).parse (printed "a ServerHello" "ServerHello") with
  | .ok { variant := .server_hello own, .. } =>
    ((Handshake.received 32 .X509).write { msg_type := .server_hello, variant := .server_hello (to own) }).toOption
  | _ => none

/-- Extensions with another one of this type. -/
def with_ (type : Tls.ExtensionType) (data : Bytes) (all : List Tls.Extension) : List Tls.Extension :=
  (all.filter (·.extension_type != type)) ++ [{ extension_type := type, extension_data := data }]

/-- What the client says to these messages, one behind the other: the alert that ends it, or none. -/
def alertFor (messages : List (Option Bytes)) (from_ : Option Client := begun) : Option Tls.AlertDescription := do
  let own ← from_
  let last := messages.foldl (fun (now : Except Failure Client) message => do
    let some message := message | throw .internal_error
    return (← (← now).receive message).1) (.ok own)
  match last with
  | .ok _ => none
  | .error why => some why

/-- A handshake message. -/
def message (type : Tls.HandshakeType) (own : Handshake.Variant) : Option Bytes := writeMessage type own

/-- A ServerHello of TLS 1.2, which has no extensions, as TLS 1.3 never has it (RFC 5246, 7.4.1.3), with these last bytes of its
random number. -/
def olderHello (last : String) : Option Bytes := do
  let random : Tls12.Random := { gmt_unix_time := 0, random_bytes := ⟨Array.replicate 20 7⟩ ++
                                 (Compression.hex? last).getD .empty }
  let body ← (Tls12.ServerHello.codec.write {
    server_version := { major := 3, minor := 3 }, random, session_id := .empty
    cipher_suite := .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256, compression_method := .null, extensions := none }).toOption
  return hex "0200 00" ++ ⟨#[body.size.toUInt8]⟩ ++ body

/-- The client of the first connection, when it takes TLS 1.2 too. -/
def both : Option Client := begun.map fun own => { own with offer := { own.offer with versions := [0x0304, 0x0303] } }

/-- spec 069 FR10: what a client answers to a server that breaks a rule, each with the alert that RFC 9846 names for it. -/
def faults_of_a_server : Bool :=
  let hello := some (printed "a ServerHello" "ServerHello")
  let extensions := some (printed "an EncryptedExtensions" "EncryptedExtensions")
  let certificate := some (printed "a Certificate" "Certificate")
  let verify := some (printed "a CertificateVerify" "CertificateVerify")
  let finished := some (printed "a Finished" "Finished")
  let sh (to : ServerHello → ServerHello) := alertFor [changed to]
  let shExtensions (to : List Tls.Extension → List Tls.Extension) := sh fun own => { own with extensions := to own.extensions }
  let ee (all : List Tls.Extension) :=
    alertFor [hello, message .encrypted_extensions (.encrypted_extensions { extensions := all })]
  let retry (all : List Tls.Extension) := changed fun own => { own with random := retryRandom, extensions := all }
  let version : Tls.Extension := { extension_type := .supported_versions, extension_data := hex "0304" }
  let group (code : Tls.NamedGroup) : Tls.Extension :=
    { extension_type := .key_share, extension_data := ((Tls.NamedGroup.codec.write code).toOption).getD .empty }
  -- What the text prints has no fault.
  alertFor [hello, extensions, certificate, verify] == none &&
  -- ServerHello (4.2.3, 4.3.1, 4.3.8): its version, session, suite and compression, and its extensions.
  sh (fun own => { own with legacy_version := 0x0302 }) == some .protocol_version &&
    sh (fun own => { own with legacy_session_id_echo := hex "00" }) == some .illegal_parameter &&
    sh (fun own => { own with cipher_suite := .TLS_AES_128_CCM_SHA256 }) == some .illegal_parameter &&
    sh (fun own => { own with legacy_compression_method := 1 }) == some .illegal_parameter &&
  shExtensions (with_ .supported_versions (hex "0303")) == some .illegal_parameter &&
    shExtensions (·.filter (·.extension_type != .supported_versions)) == some .protocol_version &&
    shExtensions (·.filter (·.extension_type != .key_share)) == some .missing_extension &&
    shExtensions (with_ .cookie (hex "0001 00")) == some .unsupported_extension &&
    shExtensions (with_ .server_name (hex "")) == some .illegal_parameter &&
    shExtensions (fun all => all ++ all) == some .illegal_parameter &&
    shExtensions (with_ .key_share (hex "001d 0020 00")) == some .decode_error &&
    shExtensions (with_ .key_share (hex "001d 0002 0102")) == some .illegal_parameter &&
    shExtensions (with_ .key_share (hex "0017 0002 0102")) == some .illegal_parameter &&
    -- A share of X25519 that gives a secret of zeros (7.4.2).
    shExtensions (with_ .key_share (hex "001d 0020" ++ zeros (Carrier.kdf .records .sha256))) == some .illegal_parameter &&
  -- HelloRetryRequest (4.2.4): one that changes nothing, a group that was not offered or is there already, and a second one.
  alertFor [retry [version]] == some .illegal_parameter &&
    alertFor [retry [version, group .x25519]] == some .illegal_parameter &&
    alertFor [retry [version, group .x448]] == some .illegal_parameter &&
    alertFor [retry [version, { extension_type := .cookie, extension_data := hex "0001 07" }],
      retry [version, { extension_type := .cookie, extension_data := hex "0001 07" }]] == some .unexpected_message &&
    alertFor [retry [version, { extension_type := .cookie, extension_data := hex "0001 07" }]] == none &&
  -- EncryptedExtensions (4.4.1, 4.3.10; RFC 7301, 3.1): what was not asked for, what may not stand there, a protocol of nobody,
  -- early data.
  ee [{ extension_type := .heartbeat, extension_data := hex "01" }] == some .unsupported_extension &&
    ee [{ extension_type := .key_share, extension_data := hex "" }] == some .illegal_parameter &&
    ee [{ extension_type := .application_layer_protocol_negotiation, extension_data :=
          hex "0003 02 6833" }] == some .illegal_parameter &&
    ee [{ extension_type := .application_layer_protocol_negotiation, extension_data := hex "0003 02 6832" }] == none &&
    ee [{ extension_type := .early_data, extension_data := hex "" }] == some .unsupported_extension &&
  -- The order of messages (4), and that of a KeyUpdate (4.7.3).
  alertFor [extensions] == some .unexpected_message && alertFor [hello, certificate] == some .unexpected_message &&
    alertFor [hello, extensions, verify] == some .unexpected_message &&
      alertFor [hello, extensions, finished] == some .unexpected_message &&
    alertFor [hello, message .key_update (.key_update { request_update := .update_requested })] == some .unexpected_message &&
    alertFor [hello, message .end_of_early_data (.end_of_early_data {})] == some .unexpected_message &&
  -- Certificates (4.5.1, 4.4.2), a signature with another scheme (4.5.2), and a wrong Finished (4.5.3).
  alertFor [hello, extensions, message .certificate (.certificate { certificate_request_context := .empty, certificate_list :=
                                                                    [] })] ==
      some .decode_error &&
    alertFor [hello, extensions, message .certificate_request (.certificate_request { certificate_request_context := .empty,
                                                                                      extensions := [] })] ==
      some .missing_extension &&
    alertFor [hello, extensions, certificate,
      message .certificate_verify (.certificate_verify { algorithm := .rsa_pkcs1_sha256, signature := .empty })]
      (begun.map fun own => { own with peerKey := some serverKey }) == some .illegal_parameter &&
    alertFor [hello, extensions, certificate,
      message .certificate_verify (.certificate_verify { algorithm := .rsa_pss_rsae_sha256, signature := .empty })]
      (begun.map fun own => { own with peerKey := some serverKey }) == some .decrypt_error &&
    alertFor [hello, extensions, certificate, verify,
      message .finished (.finished { verify_data := zeros (Carrier.kdf .records .sha256) })] == some .decrypt_error &&
  -- A server that could have spoken TLS 1.3 (4.2.3), and one that can't.
  alertFor [olderHello "444f574e 47524401"] both == some .illegal_parameter &&
    alertFor [olderHello "444f574e 47524402"] both == none

#guard faults_of_a_server

/-- The client of the first connection with these extensions in its offer, and what it asks for besides. -/
def offering (others : List (Tls.ExtensionType × Bytes)) : Option Client := begun.map fun own =>
  { own with
    offer := { own.offer with
               others := own.offer.others ++ others.map fun (type, data) => { extension_type := type, extension_data := data } }
    asked := own.asked ++ others.map (·.1) }

/-- spec 069 FR10: extensions are read where they come, also those that nobody looks at later (4.3): in a CertificateRequest, in
a Certificate, in EncryptedExtensions and in a ticket; and those that only TLS 1.2 has do not come back (4.3, 4.5.1.1). -/
def values_of_extensions : Bool :=
  let hello := some (printed "a ServerHello" "ServerHello")
  let extensions := some (printed "an EncryptedExtensions" "EncryptedExtensions")
  let own (type : Tls.ExtensionType) (data : String) : Tls.Extension :=
    { extension_type := type, extension_data := (Compression.hex? data).getD .empty }
  let schemes := own .signature_algorithms "0002 0403"
  let request (all : List Tls.Extension) := alertFor [hello, extensions, message .certificate_request
    (.certificate_request { certificate_request_context := .empty, extensions := schemes :: all })]
  let entry (all : List Tls.Extension) : CertificateEntry := { variant := .X509 "one".toUTF8, extensions := all }
  let certificate (all : List Tls.Extension) (context : Bytes := .empty) := alertFor [hello, extensions, message .certificate
    (.certificate { certificate_request_context := context, certificate_list := [entry all] })]
    (offering [(.status_request, hex "01 0000 0000"), (.signed_certificate_timestamp, .empty)])
  let ee (all : List Tls.Extension) (from_ : Option Client := begun) :=
    alertFor [hello, message .encrypted_extensions (.encrypted_extensions { extensions := all })] from_
  -- A CertificateRequest (4.4.2): lists that end too early, and one OID twice (4.3.5); what nobody knows is ignored.
  request [] == none && request [own .certificate_authorities "09"] == some .decode_error &&
    request [own .oid_filters "09"] == some .decode_error &&
    request [own .signature_algorithms_cert "09"] == some .decode_error &&
    request [own .status_request "00"] == some .decode_error && request [own .status_request ""] == none &&
    request [own .compress_certificate "03 0002"] == some .decode_error &&
    request [own .oid_filters "000c 03 550403 0000 03 550403 0000"] == some .illegal_parameter &&
    request [own ⟨0x3a3a⟩ "09"] == none && request [own ⟨0x1234⟩ "09"] == none &&
    alertFor [hello, extensions, message .certificate_request (.certificate_request { certificate_request_context := .empty,
                                                                                      extensions :=
        [own .signature_algorithms "0003 0807 01"] })] == some .decode_error &&
  -- A Certificate (4.5.1, 4.5.1.1): an OCSP response and signed timestamps, and its context.
  certificate [] == none && certificate [own .status_request "09"] == some .illegal_parameter &&
    certificate [own .status_request "01 0000 02 3000"] == none &&
    certificate [own .status_request "01 0000 02 3000 00"] == some .decode_error &&
    certificate [own .signed_certificate_timestamp "09"] == some .decode_error &&
    certificate [own .signed_certificate_timestamp "0003 0001 07"] == none &&
    certificate [] (hex "07") == some .illegal_parameter &&
  -- EncryptedExtensions (4.4.1): the name of the server has nothing in it (RFC 6066, 3), and what is left over.
  ee [own .server_name "00"] == some .decode_error && ee [own .server_name ""] == none &&
    ee [own .supported_groups "0002 001d 00"] == some .decode_error &&
    ee [own .record_size_limit "40"] (offering [(.record_size_limit, hex "4001")]) == some .decode_error &&
  -- How long a record may be (RFC 8449, 4 and 5; RFC 6066, 4): a limit below 64 bytes, a length that was not asked for, one
  -- that nobody has asked for, and both extensions at once.
  ee [own .record_size_limit "0040"] (offering [(.record_size_limit, hex "4001")]) == none &&
    ee [own .record_size_limit "003f"] (offering [(.record_size_limit, hex "4001")]) == some .illegal_parameter &&
    ee [own .max_fragment_length "01"] (offering [(.max_fragment_length, hex "01")]) == none &&
    ee [own .max_fragment_length "02"] (offering [(.max_fragment_length, hex "01")]) == some .illegal_parameter &&
    ee [own .max_fragment_length "0100"] (offering [(.max_fragment_length, hex "01")]) == some .decode_error &&
    ee [own .max_fragment_length "01"] == some .unsupported_extension &&
    ee [own .max_fragment_length "01", own .record_size_limit "4001"]
      (offering [(.max_fragment_length, hex "01"), (.record_size_limit, hex "4001")]) == some .illegal_parameter &&
  -- What only TLS 1.2 has: 17, 22 and 24, and padding, which is only in a ClientHello.
  [⟨17⟩, ⟨22⟩, ⟨24⟩, .extended_master_secret, .padding].all (fun (type : Tls.ExtensionType) =>
    ee [{ extension_type := type, extension_data := .empty }] (offering [(type, .empty)]) == some .illegal_parameter) &&
  -- One of nobody that was offered comes back (RFC 8701, 3.1).
  ee [own ⟨0x3a3a⟩ ""] (offering [(⟨0x3a3a⟩, .empty)]) == some .unsupported_extension &&
    ee [own .application_layer_protocol_negotiation "0003 02 6a6a"] (begun.map fun own =>
      { own with offer := { own.offer with protocols := [hex "6a6a", "h2".toUTF8] } }) == some .illegal_parameter

#guard values_of_extensions

/-- spec 069 FR10: a request has its context once in a connection (4.4.2): one behind the handshake can't have the empty one
again that the request in the handshake had, and the first one of a connection may. -/
def contexts_of_requests : Bool :=
  let hello := some (printed "a ServerHello" "ServerHello")
  let extensions := some (printed "an EncryptedExtensions" "EncryptedExtensions")
  let request (context : Bytes) := message .certificate_request (.certificate_request {
    certificate_request_context := context
    extensions := [{ extension_type := .signature_algorithms, extension_data := hex "0002 0403" }] })
  -- The client behind these messages, as if its handshake were complete.
  let behind (messages : List (Option Bytes)) : Option Client := do
    let own ← messages.foldlM (fun own message => do return (← (Client.receive own (← message)).toOption).1) (← begun)
    return { own with stage := .connected, offer := { own.offer with takesLaterRequests := true } }
  alertFor [request .empty] (behind [hello, extensions, request .empty]) == some .illegal_parameter &&
    alertFor [request (hex "07")] (behind [hello, extensions, request .empty]) == none &&
    alertFor [request .empty] (behind [hello, extensions]) == none &&
    alertFor [request .empty, request .empty] (behind [hello, extensions]) == some .illegal_parameter

#guard contexts_of_requests

/-- spec 069 FR10: the type of a certificate is one that was offered (4.5.1, 4.5.1.2): X.509 where nothing was asked, and a raw
key only for one who has asked for it. -/
def types_of_certificates : Bool :=
  let hello := some (printed "a ServerHello" "ServerHello")
  let bytes (digits : String) : Bytes := (Compression.hex? digits).getD .empty
  let said (offered said : String) :=
    let extension : Tls.Extension := { extension_type := .server_certificate_type, extension_data := bytes said }
    alertFor [hello, message .encrypted_extensions (.encrypted_extensions { extensions := [extension] })]
      (offering [(.server_certificate_type, bytes offered)])
  said "01 00" "00" == none && said "01 00" "02" == some .illegal_parameter && said "02 02 00" "02" == none &&
    said "02 02 00" "01" == some .illegal_parameter && said "02 02 00" "03" == some .illegal_parameter &&
    said "02 02 00" "02 00" == some .decode_error && said "01 02" "00" == some .illegal_parameter

#guard types_of_certificates

/-- A key with 32 bytes, for early data. -/
def psk (name : String) (suite : Tls.CipherSuite := .TLS_AES_128_GCM_SHA256) : PreShared :=
  let size := if suite == .TLS_AES_256_GCM_SHA384 then 48 else 32
  { kind := .resumption, identity := name.toUTF8, key := ⟨Array.replicate size 9⟩, suite, lifetime := 3600, mostEarly := 100 }

/-- The client of the first connection with these keys and early data. -/
def early (psks : List (PreShared × Nat)) (to : Offer → Offer := id) : Option (Client × List Output) := do
  let hello ← helloOf simple
  Client.firstFlight (to (← offerOf hello)) (chanceOf simple hello) psks true

/-- The first connection's ServerHello as a HelloRetryRequest with a cookie. -/
def retryWithCookie : Option Bytes := changed fun own => { own with
  random := retryRandom
  extensions := [{ extension_type := .supported_versions, extension_data := hex "0304" },
    { extension_type := .cookie, extension_data := hex "0001 07" }] }

/-- What a step says of early data. -/
def saysOfEarly (step : Net.Tls13.Step) : Option (List Bool) := step.toOption.map fun (_, all) => all.filterMap fun
  | .early isTaken => some isTaken
  | _ => none

/-- spec 069 FR10: every way out of a handshake with early data says what became of them (4.3.10): a HelloRetryRequest drops
them, and so does a server that picks no key or does not name them in its EncryptedExtensions; and one that is wrong ends
all. -/
def ends_of_early_data : Bool :=
  let extensions (all : List Tls.Extension) : Bytes :=
    (message .encrypted_extensions (.encrypted_extensions { extensions := all })).getD .empty
  let empty := extensions []
  let taken := extensions [{ extension_type := .early_data, extension_data := .empty }]
  (do let (own, _) ← early [(psk "a", 5)]
      return ((saysOfEarly (own.receive (← retryWithCookie))), own.hasEarly)) == some (some [false], true) &&
  -- A ServerHello without a key: this comes behind it, for only then is it sure.
  (do let (own, _) ← early [(psk "a", 5)]
      let (own, all) ← (own.receive (printed "a ServerHello" "ServerHello")).toOption
      return ((saysOfEarly (.ok (own, all))), saysOfEarly (own.receive empty),
        (own.receive taken).toOption.isNone)) == some (some [], some [false], true) &&
  -- With the key, both ways (4.3.11).
  (do let (own, _) ← early [(psk "a", 5)]
      let hello ← changed fun own => { own with extensions := with_ .pre_shared_key (hex "0000") own.extensions }
      let (own, _) ← (own.receive hello).toOption
      return (saysOfEarly (own.receive empty), saysOfEarly (own.receive taken))) == some (some [false], some [true]) &&
  -- A server of an older version (E.3), which is looked at for a downgrade first (4.2.3).
  alertFor [olderHello "444f574e 47524401"] ((early [(psk "a", 5)] ({ · with versions := [0x0304, 0x0303] })).map (·.1)) ==
      some .illegal_parameter &&
    alertFor [olderHello "444f574e 47524402"] ((early [(psk "a", 5)] ({ · with versions := [0x0304, 0x0303] })).map (·.1)) ==
      some .protocol_version

#guard ends_of_early_data

/-- spec 069 FR10: what a second ClientHello has (4.2.2): the ages of now, and for a key without one the age that it had; no key
of another hash; the same exporter for early data as before (7.5); and no group of nobody (RFC 8701, 3.1). -/
def second_client_hellos : Bool :=
  let ages (ages : List Nat) : Option (List Nat) := do
    let (own, _) ← early [(psk "a", 1), (psk "b", 2)]
    let (own, _) ← (own.receive (← retryWithCookie) ages).toOption
    return own.psks.map (·.2)
  ages [77] == some [77, 2] && ages [77, 78] == some [77, 78] && ages [] == some [1, 2] &&
  (do let (own, _) ← early [(psk "a" .TLS_AES_256_GCM_SHA384, 1), (psk "b", 2)]
      let before ← own.exportEarly "EXPORTER-a" .empty 32
      let (own, _) ← (own.receive (← retryWithCookie)).toOption
      return (own.psks.map (·.1.identity), own.exportEarly "EXPORTER-a" .empty 32 == some before, before.size)) ==
    some (["b".toUTF8], true, 32) &&
  alertFor [changed fun own => { own with random := retryRandom, extensions :=
      [{ extension_type := .supported_versions, extension_data := hex "0304" },
      { extension_type := .key_share, extension_data := hex "3a3a" }] }]
    (begun.map fun own => { own with offer := { own.offer with groups := ⟨0x3a3a⟩ :: own.offer.groups } }) ==
      some .illegal_parameter

#guard second_client_hellos

end Net.Test.TlsClient
