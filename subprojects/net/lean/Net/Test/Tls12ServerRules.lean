import Net.Test.Tls12Server

/-!
# What a client of TLS 1.2 may not do

ClientHellos that break a rule, each with the alert that the texts name for it, and those that only have what a server does not know; what the client
says behind the server's flight; and other handshakes on the same connection.
-/

namespace Net.Test.Tls12Server

open Compression (hex)
open Crypto
open Net.Tls12
open Net.Tls13 (Offer Subject Problem Candidate SignedWith extension?)
open Net.Test.Tls12Rules (ext first body)
open Net.Test.TlsServer (put drop message with_)

/-! ## A ClientHello -/

/-- The ClientHello of the offer here, in the form that all versions share. -/
def hello : Option Tls12.ClientHello := do
  let (_, hello) ← Tls12Rules.begun offer
  (Tls13.helloOf .records hello).toOption

/-- What a server comes to with a ClientHello, behind its answer. -/
def answered (change : Tls12.ClientHello → Tls12.ClientHello := id) (service : Tls13.Service := service) (stock : Stock := stock)
    (choices : Choices.OfServer := {}) : Except Nat (Server × List Output.OfServer) := do
  let some hello := hello | .error 1000
  let step : Step.OfServer := do
    let (own, _) ← ({ service, choices } : Server).receive (message (change hello))
    own.answer stock serverChance
  step.mapError (·.value)

/-- The alert, and 0 where it has an answer. -/
def alertFor (change : Tls12.ClientHello → Tls12.ClientHello := id) (service : Tls13.Service := service) (stock : Stock := stock)
    (choices : Choices.OfServer := {}) : Nat :=
  match answered change service stock choices with | .ok _ => 0 | .error why => why

/-- The extensions of its ServerHello, and the suite. -/
def saidTo (change : Tls12.ClientHello → Tls12.ClientHello := id) (service : Tls13.Service := service) (stock : Stock := stock)
    (choices : Choices.OfServer := {}) : Option (List Tls.Extension × Tls.CipherSuite) := do
  let (own, outputs) ← (answered change service stock choices).toOption
  let extensions ← outputs.findSome? fun | .accepted _ _ all => some all | _ => none
  return (extensions, own.number)

/-- spec 069 FR10: a ClientHello of TLS 1.2 by its old fields (RFC 5246, 7.4.1.2 and E.1): a higher version is the server's own, a lower one none; the
null compression has to be there, and others may; no extension twice, what is known read whole, what is not known passed over; with no
extensions at all a client has only the suites that need none; and with something behind them, or too little, there is no ClientHello. -/
def parameters_of_an_older_client : Bool :=
  alertFor == 0 && alertFor ({ · with client_version := { major := 3, minor := 9 } }) == 0 &&
    alertFor ({ · with client_version := { major := 3, minor := 2 } }) == 70 && alertFor ({ · with client_version := { major := 3, minor := 1 } }) == 70 &&
    alertFor ({ · with client_version := { major := 2, minor := 9 } }) == 70 &&
    alertFor ({ · with compression_methods := [⟨1⟩, .null] }) == 0 && alertFor ({ · with compression_methods := [⟨1⟩] }) == 47 &&
  alertFor (with_ fun all => all ++ all.take 1) == 47 && alertFor (put .extended_master_secret (hex "00")) == 50 &&
    alertFor (put .signature_algorithms (hex "0002 0403 00")) == 50 && alertFor (put .signature_algorithms_cert (hex "0002")) == 50 &&
    alertFor (put .server_name (hex "0008 00 0001 61 00 0001 62")) == 47 && alertFor (put ⟨0x1234⟩ (hex "00")) == 0 &&
    alertFor (put ⟨0x1a1a⟩ .empty) == 0 && alertFor (put .heartbeat (hex "01")) == 0 &&
  (saidTo ({ · with extensions := none }) { service with suites := [.TLS_RSA_WITH_AES_128_CBC_SHA] }).map (·.1.length) == some 0 &&
    alertFor ({ · with extensions := none }) == 0 && (saidTo ({ · with extensions := none })).map (·.2) == some .TLS_RSA_WITH_AES_128_GCM_SHA256 &&
  (({ service } : Server).receive (hex "0100 0000")).toOption.isNone &&
  (do let own ← hello
      let bytes := message own
      let longer := hex "01" ++ ofNatBE 3 (bytes.size - 3) ++ bytes.extract 4 bytes.size ++ hex "00"
      match ({ service } : Server).receive longer with | .error why => some why.value | .ok _ => some 0) == some 50 &&
  -- A server that needs a name, one that it does not know, and a protocol that nobody has here.
  alertFor (drop .server_name) { service with needsName := true } == 109 && alertFor id service { stock with knowsName := false } == 112 &&
    alertFor id { service with takesUnknownNames := true } { stock with knowsName := false } == 0 &&
    alertFor (put .application_layer_protocol_negotiation (hex "0003 02 6833")) == 120 &&
    alertFor (put .application_layer_protocol_negotiation (hex "0003 02 6833")) service { stock with protocols := [] } == 0

#guard parameters_of_an_older_client

/-- spec 069 FR10: what the server takes with a suite: a certificate whose key and chain the client can verify (RFC 5246, 7.4.2 and 7.4.3), a scheme of its
list, a curve of its list with uncompressed points (RFC 8422, 4 and 5.1 and 5.3), or one of its finite fields (RFC 7919, 4). Where the best suite
has none of these it is the next one, and `handshake_failure` in the end. SHA-1 is taken only where the stack signs with it (RFC 9325, 4.5). -/
def suites_with_all_that_belongs_to_them : Bool :=
  let suite (change : Tls12.ClientHello → Tls12.ClientHello) (service : Tls13.Service := service) (stock : Stock := stock)
    (choices : Choices.OfServer := {}) := (saidTo change service stock choices).map (·.2)
  let chain (signed : SignedWith) : Stock := { stock with certificates := [candidate "point" onCurve signed] }
  let only (suite : Tls.CipherSuite) : Tls13.Service := { service with suites := [suite] }
  let curves := only .TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256
  let fields := only .TLS_DHE_RSA_WITH_AES_256_GCM_SHA384
  -- The schemes of the client: none for P-256, none at all, and those for certificates.
  suite (put .signature_algorithms (hex "0002 0401")) service { stock with certificates := [onPoint, candidate "rsa" ofRsa (.scheme .rsa_pkcs1_sha256)] } ==
      some .TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256 &&
    suite (put .signature_algorithms (hex "0002 0807")) service { stock with certificates := [candidate "rsa" ofRsa (.scheme .ed25519)] } ==
      some .TLS_RSA_WITH_AES_128_GCM_SHA256 &&
    alertFor (put .signature_algorithms (hex "0002 0401")) curves == 40 && alertFor id curves (chain (.scheme .rsa_pss_rsae_sha256)) == 40 &&
    alertFor (put .signature_algorithms_cert (hex "0002 0804")) curves (chain (.scheme .rsa_pss_rsae_sha256)) == 0 &&
    alertFor (put .signature_algorithms_cert (hex "0002 0804")) curves == 40 &&
  -- Without a word about signatures it is SHA-1 (7.4.1.4.1).
  alertFor (drop .signature_algorithms) curves == 40 && alertFor (drop .signature_algorithms) curves stock { signsWithSha1 := true } == 0 &&
    alertFor (drop .signature_algorithms) fields == 40 && alertFor (drop .signature_algorithms) fields stock { signsWithSha1 := true } == 0 &&
    alertFor (drop .signature_algorithms) (only .TLS_RSA_WITH_AES_128_GCM_SHA256) == 0 &&
    alertFor (put .signature_algorithms (hex "0002 0203")) curves (chain (.scheme .ecdsa_sha1)) == 40 &&
  -- The curves, of the certificate and of the exchange, and the points.
  alertFor (put .supported_groups (hex "0002 001d")) curves == 40 && alertFor (put .supported_groups (hex "0004 001e 0017")) curves == 0 &&
    alertFor (put .supported_groups (hex "0002 0018")) curves == 40 && alertFor (put .supported_groups (hex "0002 0101")) curves == 40 &&
    suite (put .supported_groups (hex "0002 0018")) == some .TLS_DHE_RSA_WITH_AES_256_GCM_SHA384 &&
    alertFor (drop .supported_groups) curves == 40 && alertFor (drop .supported_groups) curves stock { assumesCurves := true } == 0 &&
    alertFor (put .ec_point_formats (hex "01 01")) == 47 && alertFor (put .ec_point_formats (hex "02 0100")) == 0 &&
    alertFor (put .ec_point_formats (hex "01 01") ∘ put .supported_groups (hex "0002 0100")) fields == 0 &&
    alertFor (put .ec_point_formats (hex "01 01") ∘ drop .supported_groups) curves stock { assumesCurves := true } == 40 &&
    alertFor (drop .ec_point_formats) == 0 &&
  -- The finite fields: one that both have, none that both have, and a client that says nothing of them.
  alertFor (put .supported_groups (hex "0004 0104 0101")) fields == 0 && alertFor (put .supported_groups (hex "0002 0104")) fields == 71 &&
    suite (put .supported_groups (hex "0002 01ff")) == some .TLS_RSA_WITH_AES_128_GCM_SHA256 &&
    alertFor (put .supported_groups (hex "0002 0018")) fields == 0 &&
    alertFor (drop .supported_groups) fields == 0 && alertFor (drop .supported_groups) fields stock { fields := [] } == 40 &&
  -- Suites that are too weak for the server, and a certificate that there is not.
  alertFor ({ · with cipher_suites := [.TLS_RSA_WITH_AES_128_CBC_SHA, ⟨0x1234⟩] }) { curves with weakSuites := [.TLS_RSA_WITH_AES_128_CBC_SHA] } == 71 &&
    alertFor ({ · with cipher_suites := [⟨0x1234⟩, .TLS_AES_128_GCM_SHA256] }) == 40 && alertFor id service { stock with certificates := [] } == 40

#guard suites_with_all_that_belongs_to_them

/-- spec 069 FR10: how large the prime of an exchange is (RFC 7919, 4): as strong as the key of the server if the client has such a group, and the first one
that both have if not. -/
def primes_for_a_key : Bool :=
  let fields (groups : List Tls.NamedGroup) (bits : Nat) (choices : Choices.OfServer := {}) : Option Tls.NamedGroup :=
    ({ groups := some groups } : Greeting).field? { service with groups := [.ffdhe2048, .ffdhe3072, .ffdhe4096] } choices
      (.rsa { n := 2 ^ (bits - 1) + 1, e := 3 })
  fields [.ffdhe2048, .ffdhe4096] 3072 == some .ffdhe4096 && fields [.ffdhe4096, .ffdhe2048] 2048 == some .ffdhe2048 &&
    fields [.ffdhe2048] 4096 == some .ffdhe2048 && fields [.ffdhe8192] 2048 == none && fields [.x25519] 4096 == some .ffdhe4096 &&
    fields [.x25519] 2048 { fields := [.ffdhe3072] } == some .ffdhe3072

#guard primes_for_a_key

/-- spec 069 FR10: a client whose suites and groups stand in orders that contradict each other (RFC 7919, 6.1), in the three examples of the text: the groups go
first where the client's order counts, and not where the server's does, where the stack goes by the suites, or where the first suite has no group. -/
def orders_that_contradict : Bool :=
  let chosen (suites : List Tls.CipherSuite) (groups ours : List Tls.NamedGroup) (prefersOwn := false) (choices : Choices.OfServer := {}) :=
    let own : Greeting := { suites, groups := some groups, schemes := some [.rsa_pkcs1_sha256, .ecdsa_secp256r1_sha256] }
    let suites := [.TLS_DHE_RSA_WITH_AES_128_CBC_SHA, .TLS_RSA_WITH_AES_128_CBC_SHA, .TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA]
    ((own.choose { service with suites, groups := ours, prefersOwn } choices [withRsa]).toOption).map fun one => (one.number, one.ephemeral.map (·.2))
  let both : List Tls.CipherSuite := [.TLS_DHE_RSA_WITH_AES_128_CBC_SHA, .TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA]
  let mixed : List Tls.NamedGroup := [.ffdhe8192, .secp384r1, .ffdhe3072, .secp256r1]
  chosen both [.secp256r1, .ffdhe3072] mixed == some (.TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA, some .secp256r1) &&
    chosen both mixed mixed == some (.TLS_DHE_RSA_WITH_AES_128_CBC_SHA, some .ffdhe8192) &&
    chosen both mixed [.secp384r1, .ffdhe3072] == some (.TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA, some .secp384r1) &&
  chosen both [.secp256r1, .ffdhe3072] mixed false { groupsFirst := false } == some (.TLS_DHE_RSA_WITH_AES_128_CBC_SHA, some .ffdhe3072) &&
    chosen both [.secp256r1, .ffdhe3072] mixed true == some (.TLS_DHE_RSA_WITH_AES_128_CBC_SHA, some .ffdhe3072) &&
    chosen (.TLS_RSA_WITH_AES_128_CBC_SHA :: both) [.secp256r1, .ffdhe3072] mixed == some (.TLS_RSA_WITH_AES_128_CBC_SHA, none)

#guard orders_that_contradict

/-- spec 069 FR10: a server of TLS 1.2 takes a suite with a new key for each connection and an AEAD where there is one (RFC 9846, E.5), whatever stands before it in its own list or in the client's; among such suites, and among the others, the order counts
that the stack goes by; and groups take the place of no such suite. One that is told not to looks at the order alone. -/
def suites_that_are_preferred : Bool :=
  let chosen (theirs ours : List Tls.CipherSuite) (prefersOwn : Bool) (choices : Choices.OfServer := {}) (groups : List Tls.NamedGroup := [.ffdhe2048, .secp256r1]) : Option Tls.CipherSuite :=
    let own : Greeting := { suites := theirs, groups := some groups, schemes := some [.rsa_pkcs1_sha256, .ecdsa_secp256r1_sha256] }
    ((own.choose { service with suites := ours, groups := [.secp256r1, .ffdhe2048], prefersOwn } choices [withRsa]).toOption).map (·.number)
  let (gcm, cbc, fixed, chaCha, field) := (Tls.CipherSuite.TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256, Tls.CipherSuite.TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA, Tls.CipherSuite.TLS_RSA_WITH_AES_256_GCM_SHA384,
    Tls.CipherSuite.TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, Tls.CipherSuite.TLS_DHE_RSA_WITH_AES_128_CBC_SHA)
  [true, false].all fun prefersOwn =>
    chosen [cbc, fixed, gcm] [fixed, cbc, gcm] prefersOwn == some gcm && chosen [cbc, fixed, gcm] [fixed, cbc, gcm] prefersOwn { prefersStrong := false } == some (if prefersOwn then fixed else cbc) &&
      chosen [chaCha, cbc, gcm] [cbc, gcm, chaCha] prefersOwn == some (if prefersOwn then gcm else chaCha) && chosen [cbc, fixed] [fixed, cbc] prefersOwn == some (if prefersOwn then fixed else cbc) &&
      -- The field stands first among the groups, and its suite is none of these.
      chosen [gcm, field] [gcm, field] prefersOwn == some gcm && chosen [cbc, field] [cbc, field] false == some field

#guard suites_that_are_preferred

/-- spec 069 FR10: what nobody may speak makes no server (RFC 9846, E.5): a suite with RC4, or one that encrypts nothing. Others that a list can name and that are not here are taken, and never chosen. -/
def servers_that_nobody_may_run : Bool :=
  let is (suite : Tls.CipherSuite) : Bool := { service with suites := service.suites ++ [suite] }.isValid
  [.TLS_RSA_WITH_RC4_128_SHA, .TLS_ECDHE_RSA_WITH_NULL_SHA, .TLS_RSA_WITH_NULL_SHA256].all (!is ·) && is .TLS_RSA_WITH_AES_256_CBC_SHA && is .TLS_DHE_DSS_WITH_AES_128_GCM_SHA256 && is ⟨0x0009⟩

#guard servers_that_nobody_may_run

/-- spec 069 FR10: what stands in the ServerHello (RFC 5246, 7.4.1.3 and 7.4.1.4): answers to extensions that the client has, and to no others; the
signaling suite has one too (RFC 5746, 3.6); the limits of records (RFC 8449, 4; RFC 6066, 4); the status of the certificate, as a message
behind it (RFC 6066, 8), and its timestamps (RFC 6962, 3.3.1). -/
def answers_to_a_client : Bool :=
  let types (change : Tls12.ClientHello → Tls12.ClientHello) (stock : Stock := stock) : List Tls.ExtensionType :=
    (saidTo change service stock).elim [] (·.1.map (·.extension_type))
  let data (type : Tls.ExtensionType) (change : Tls12.ClientHello → Tls12.ClientHello) (service : Tls13.Service := service) : Option Bytes :=
    (saidTo change service).bind fun own => extension? type own.1
  let plain := [.renegotiation_info, .extended_master_secret, .ec_point_formats, .application_layer_protocol_negotiation]
  let withBoth : Option Candidate := do
    let entry ← Tls13.withStatus onPoint.first.entry (hex "0102")
    let entry := { entry with extensions := entry.extensions ++ [ext .signed_certificate_timestamp (hex "0004 0002 0708")] }
    return { onPoint with first := { onPoint.first with entry } }
  let more : Stock := { stock with certificates := withBoth.toList, usesName := true, hasTickets := true }
  types id == plain && types (drop .renegotiation_info) == plain.drop 1 &&
    types (fun own => drop .renegotiation_info { own with cipher_suites := .TLS_EMPTY_RENEGOTIATION_INFO_SCSV :: own.cipher_suites }) == plain &&
    types (drop .extended_master_secret ∘ drop .ec_point_formats) == [.renegotiation_info, .application_layer_protocol_negotiation] &&
    types (put .heartbeat (hex "01")) { stock with others := [ext .heartbeat (hex "01")] } == plain ++ [.heartbeat] &&
    types id { stock with others := [ext .heartbeat (hex "01")] } == plain &&
    -- Nobody gets an answer to `truncated_hmac` (RFC 9846, E.5).
    types (put .truncated_hmac .empty) { stock with others := [ext .truncated_hmac .empty] } == plain &&
    -- Two answers to one extension are none (7.4.1.4).
    types (put .heartbeat (hex "01")) { stock with others := [ext .heartbeat (hex "01"), ext .heartbeat (hex "02")] } == [] &&
  data .renegotiation_info id == some (hex "00") && data .ec_point_formats id == some (hex "0100") &&
    data .application_layer_protocol_negotiation id == some (hex "0003 02 6832") &&
    data .record_size_limit (put .record_size_limit (hex "0040")) == some (hex "4000") && alertFor (put .record_size_limit (hex "003f")) == 47 &&
    data .record_size_limit (put .record_size_limit (hex "0040")) { service with recordLimit := none } == none &&
    data .max_fragment_length (put .max_fragment_length (hex "02")) == some (hex "02") && alertFor (put .max_fragment_length (hex "05")) == 47 &&
  types (put .status_request (hex "01 0000 0000") ∘ put .signed_certificate_timestamp .empty) more ==
      [.renegotiation_info, .server_name, .extended_master_secret, .ec_point_formats, .SessionTicket, .status_request,
        .application_layer_protocol_negotiation, .signed_certificate_timestamp] &&
    (do let (_, outputs) ← (answered (put .status_request (hex "01 0000 0000")) service more).toOption
        return outputs.filterMap fun | .send message => message[0]?.map (·.toNat) | _ => none) == some [2, 11, 22, 12, 14] &&
    types (drop .SessionTicket) more == [.renegotiation_info, .server_name, .extended_master_secret, .ec_point_formats,
      .application_layer_protocol_negotiation]

#guard answers_to_a_client

/-! ## Behind the flight -/

/-- The server behind its flight, for a handshake in this suite. -/
def behindFlight (suite : Tls.CipherSuite := .TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256) (wish : Option Wish := none)
    (choices : Choices.OfServer := {}) : Option Server :=
  ((answered ({ · with cipher_suites := [suite] }) service { stock with wish } choices).toOption).map (·.1)

/-- A message of a client, in the form that the server's suite has for it. -/
def ofClient (own : Server) (type : Tls.HandshakeType) (body : Handshake.Body) : Bytes :=
  (writeMessage type body own.suite.exchange own.suite.signature).toOption.getD .empty

/-- The alert that some messages end in, and 0 where there is none. -/
def endOf (own : Option Server) (messages : Server → List Bytes) : Nat :=
  own.elim 1000 fun own => match (messages own).foldlM (fun own message => (·.1) <$> own.receive message) own with
    | .ok _ => 0
    | .error why => why.value

/-- spec 069 FR10: the share of a client: no number of the field (RFC 7919, 4), a point of another length or that is none (RFC 8422, 5.11), and the wrong
kind of message; the order of its messages (RFC 5246, 7.4); and bytes that are left over. -/
def shares_of_an_older_client : Bool :=
  let field := behindFlight .TLS_DHE_RSA_WITH_AES_256_GCM_SHA384
  let share (bytes : Bytes) (own : Server) : List Bytes := [ofClient own .client_key_exchange (.client_key_exchange (.ec_diffie_hellman { ecdh_Yc := { point := bytes } }))]
  let number (n : Nat) (own : Server) : List Bytes := [ofClient own .client_key_exchange (.client_key_exchange (.dhe_rsa (.explicit (numberBytes n))))]
  let prime := (Tls13.finiteFields.lookup "ffdhe2048").elim 0 (·.2.2)
  endOf field (number 5) == 0 && endOf field (number 1) == 40 && endOf field (number 0) == 40 && endOf field (number (prime - 1)) == 40 &&
    endOf field (number (prime - 2)) == 0 && endOf field (number prime) == 40 &&
  endOf behindFlight (share (body 32)) == 0 && endOf behindFlight (share (body 31)) == 47 &&
    endOf behindFlight (share (⟨Array.replicate 32 0⟩)) == 47 && endOf behindFlight (fun _ => [hex "1000 0000"]) == 50 &&
  endOf behindFlight (fun _ => [hex "0b00 0003 0000 00"]) == 10 && endOf behindFlight (fun _ => [hex "1400 000c" ++ body 12]) == 10 &&
    endOf behindFlight (fun own => share (body 32) own ++ [hex "1400 000c" ++ body 12]) == 10 &&
    endOf behindFlight (fun own => (share (body 32) own).map fun one => hex "1000 0022" ++ one.extract 4 one.size ++ hex "00") == 50 &&
  -- Its ChangeCipherSpec before it is due, one that says something else, and a Finished that is wrong.
  (behindFlight.any fun own => !(own.takeChange (hex "01")).isOk) &&
  (do let own ← behindFlight
      let after : Server ← ((share (body 32) own).foldlM (fun (own : Server) message => (·.1) <$> own.receive message) own).toOption
      let changed : Server × List Output.OfServer ← (after.takeChange (hex "01")).toOption
      let ends (step : Step.OfServer) : Nat := match step with | .ok _ => 0 | .error why => why.value
      return [ends (after.takeChange (hex "02")), ends (after.takeChange (hex "0101")), ends (changed.1.receive (hex "1400 000c" ++ body 12)),
        ends (changed.1.receive (hex "1400 000b" ++ body 11)), ends (changed.1.takeChange (hex "01"))]) == some [47, 50, 51, 50, 10]

#guard shares_of_an_older_client

/-- spec 069 FR10: the secret that an RSA key decrypts (RFC 5246, 7.4.7.1): whatever is wrong with it, its padding, its length or its version, the server says
nothing and goes on with another secret, by either of the two ways of the text; and the handshake ends with the client's Finished, in the same
way each time. Blinding changes nothing of what comes out. -/
def secrets_that_are_wrong : Bool :=
  let random : Bytes := ⟨Array.replicate 48 0x55⟩
  let right := hex "0303" ++ body 46
  let other := hex "0301" ++ body 46
  let opened (hides : Bool) (own : Option Bytes) := openedSecret version random hides own
  opened false (some right) == right && opened true (some right) == right &&
    opened false (some other) == right && opened true (some other) == random &&
    opened false none == hex "0303" ++ random.extract 2 48 && opened true none == random &&
    opened false (some (right ++ hex "00")) == opened false none && opened true (some (body 47)) == random &&
  (let (key, own) := rsaKey
   let encrypted := (Rsa.pkcs1Encrypt key right ⟨Array.replicate 13 7⟩).getD .empty
   Tls.decryptBlinded key own (body 64) encrypted == some right && Tls.decryptBlinded key own .empty encrypted == some right &&
     (Tls.decryptBlinded key own (body 64) (encrypted ++ hex "00")).isNone && (Tls.decryptBlinded key own (body 64) (body 64)).isNone &&
   -- On the connection: each of these gets to the client's ChangeCipherSpec.
   ([encrypted, body 64, body 10, (Rsa.pkcs1Encrypt key other ⟨Array.replicate 13 7⟩).getD .empty].all fun secret => [true, false].all fun hidesVersion =>
      endOf (behindFlight .TLS_RSA_WITH_AES_128_GCM_SHA256 none { hidesVersion }) (fun own =>
        [ofClient own .client_key_exchange (.client_key_exchange (.rsa { pre_master_secret := secret }))]) == 0))

#guard secrets_that_are_wrong

end Net.Test.Tls12Server
