import Net.Test.TlsServer
import Net.Tls.Server12
import Net.Tls.Versions

/-!
# What a client of TLS 1.3 may not do

ClientHellos that break a rule, each with the alert that RFC 9846 names for it, and ClientHellos that only have what a server does not
know.
-/

namespace Net.Test.TlsServer

open Compression (hex)
open Net.Tls13 hiding Step

/-- The ClientHello of an offer, in the form that all versions share, and as a message again with something changed. -/
def helloFor (offer : Offer := {}) : Option Tls12.ClientHello := do
  let (_, outputs) ← Client.start offer Net.Test.TlsRules.chance
  let message ← outputs.findSome? fun | .send _ message => some message | _ => none
  (helloOf .records message).toOption

def message (own : Tls12.ClientHello) : Bytes :=
  let body := ((Tls12.ClientHello.codec.write own).toOption).getD .empty
  hex "01" ++ Crypto.ofNatBE 3 body.size ++ body

/-- What a server says to a ClientHello: the alert, or `none` where it has an answer, which may be a HelloRetryRequest. -/
def alertFor (change : Tls12.ClientHello → Tls12.ClientHello) (service : Service := {}) (stock : Stock := TlsServer.stock) (offer : Offer := {}) :
    Option Tls.AlertDescription := do
  let hello ← helloFor offer
  let step : Step.OfServer := do
    let (own, _) ← ({ service } : Server).receive (message (change hello))
    own.answer stock chance
  match step with
  | .ok _ => none
  | .error why => some why

/-- With other extensions. -/
def with_ (change : List Tls.Extension → List Tls.Extension) (own : Tls12.ClientHello) : Tls12.ClientHello :=
  { own with extensions := own.extensions.map change }

/-- With this one in the place of the one of its type, or behind all others. -/
def put (type : Tls.ExtensionType) (data : Bytes) : Tls12.ClientHello → Tls12.ClientHello :=
  with_ fun all => if all.any (·.extension_type == type) then
    all.map fun one => if one.extension_type == type then { one with extension_data := data } else one
  else all ++ [{ extension_type := type, extension_data := data }]

/-- Without it. -/
def drop (type : Tls.ExtensionType) : Tls12.ClientHello → Tls12.ClientHello :=
  with_ (·.filter (·.extension_type != type))

/-- spec 069 FR10: a ClientHello by its old fields (4.2.2) and its version (4.3.1, E.2), and one that has only values that the server does
not know beside those that it does: suites (4.2.2), groups (4.2.1), protocols (RFC 7301, 3.2) and extensions (4.3). -/
def parameters_of_a_client : Bool :=
  alertFor id == none &&
  alertFor ({ · with client_version := { major := 3, minor := 4 } }) == some .protocol_version &&
    alertFor ({ · with client_version := { major := 3, minor := 1 } }) == some .protocol_version &&
    alertFor ({ · with compression_methods := [.null, ⟨1⟩] }) == some .illegal_parameter &&
    alertFor ({ · with compression_methods := [⟨1⟩] }) == some .illegal_parameter &&
  alertFor (put .supported_versions (hex "02 0303")) == some .protocol_version &&
    alertFor (put .supported_versions (hex "06 7f1c 3a3a 0304")) == none &&
    alertFor (put .supported_versions (hex "03 030403")) == some .decode_error &&
    alertFor (drop .supported_versions) == some .protocol_version && alertFor ({ · with extensions := none }) == some .protocol_version &&
  alertFor ({ · with cipher_suites := [⟨0x1a1a⟩, ⟨0x1234⟩, .TLS_AES_128_GCM_SHA256] }) == none &&
    alertFor ({ · with cipher_suites := [⟨0x1a1a⟩, .TLS_AES_128_CCM_SHA256] }) == some .handshake_failure &&
  alertFor (put .supported_groups (hex "0006 3a3a 001e 001d")) == none &&
    alertFor (put .supported_groups (hex "0004 3a3a 001d")) { groups := [.secp521r1] } == some .handshake_failure &&
    alertFor id { groups := [.secp521r1], weakGroups := [.x25519, .secp256r1] } == some .insufficient_security &&
    alertFor ({ · with cipher_suites := [.TLS_AES_128_GCM_SHA256] }) { suites := [.TLS_AES_256_GCM_SHA384], weakSuites := [.TLS_AES_128_GCM_SHA256] } ==
      some .insufficient_security &&
    alertFor id {} { stock with knowsName := false } == some .unrecognized_name &&
    alertFor id { takesUnknownNames := true } { stock with knowsName := false } == none &&
    -- A protocol that means nothing is not chosen, also where the server has it.
    alertFor (put .application_layer_protocol_negotiation (hex "0003 02 6a6a")) {} { stock with protocols := [hex "6a6a"] } ==
      some .no_application_protocol &&
  alertFor (put .application_layer_protocol_negotiation (hex "0003 02 6a6a")) == some .no_application_protocol &&
    alertFor (put .application_layer_protocol_negotiation (hex "0006 02 6a6a 02 6832")) == none &&
    alertFor (put .application_layer_protocol_negotiation (hex "0003 02 6a6a")) {} { certificates := [candidate] } == none &&
  alertFor (put ⟨0x1234⟩ (hex "00")) == none && alertFor (put ⟨0x5a5a⟩ .empty) == none && alertFor (put ⟨17⟩ (hex "0000")) == none

#guard parameters_of_a_client

/-- spec 069 FR10: what QUIC says in an extension of TLS is for QUIC alone: over TCP a server refuses it, in whichever version, and no client sends
it there (RFC 9001, 8.2). -/
def parameters_of_quic_over_tcp : Bool :=
  let quic : Tls.Extension := { extension_type := .quic_transport_parameters, extension_data := hex "0e0102" }
  let older (change : Tls12.ClientHello → Tls12.ClientHello) : Option Tls.AlertDescription := do
    let hello ← helloFor { versions := [0x0303], suites := [.TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256] }
    match ({ service := { versions := [0x0303], suites := [.TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256] } } : Tls12.Server).receive (message (change hello)) with
    | .ok _ => none
    | .error why => some why
  alertFor (put .quic_transport_parameters (hex "0e0102")) == some .unsupported_extension && older id == none && older (put .quic_transport_parameters (hex "0e0102")) == some .unsupported_extension &&
    (Tls.Connection.start {} { others := [quic] } Net.Test.TlsRules.chance).isNone && (Tls.Connection.start {} {} Net.Test.TlsRules.chance).isSome

#guard parameters_of_quic_over_tcp

/-- spec 069 FR10: extensions of a ClientHello (4.3): one twice, one that belongs elsewhere, what is left over in one, those that have to be
there (9.2), two names of the server (RFC 6066, 3), and how long a record may be (RFC 8449, 4; RFC 6066, 4). -/
def extensions_of_a_client : Bool :=
  alertFor (with_ fun all => all ++ all.take 1) == some .illegal_parameter && alertFor (put .oid_filters (hex "0000")) == some .illegal_parameter &&
    alertFor (put .signature_algorithms (hex "0002 0403 00")) == some .decode_error &&
    alertFor (put .signature_algorithms_cert (hex "0002")) == some .decode_error &&
    alertFor (put .post_handshake_auth (hex "00")) == some .decode_error && alertFor (put .cookie (hex "0001 07")) == none &&
  [Tls.ExtensionType.signature_algorithms, .supported_groups, .key_share].all (fun type => alertFor (drop type) == some .missing_extension) &&
    alertFor id { needsName := true } == some .missing_extension &&
    alertFor id { needsName := true } stock { serverName := some "a".toUTF8 } == none &&
    alertFor (put .server_name (hex "0008 00 0001 61 00 0001 62")) == some .illegal_parameter &&
  -- Too small a limit, one that is higher than any, a length that is none, and both, where the older one is not looked at.
  alertFor (put .record_size_limit (hex "003f")) == some .illegal_parameter && alertFor (put .record_size_limit (hex "ffff")) == none &&
    alertFor (put .max_fragment_length (hex "05")) == some .illegal_parameter && alertFor (put .max_fragment_length (hex "01")) == none &&
    alertFor (put .max_fragment_length (hex "05") ∘ put .record_size_limit (hex "4001")) == none &&
    alertFor (put .record_size_limit (hex "003f")) { recordLimit := none } == none &&
  -- Early data without a key: they are not taken, and that is all (4.3.10).
  alertFor (put .early_data .empty) == none && alertFor (put .early_data (hex "00")) == some .decode_error &&
  -- What the client says of OCSP is for whoever asks a responder (RFC 6066, 8).
  ({ extensions := [⟨.status_request, hex "01 0004 0002 0506 0001 07"⟩] } : Greeting).statusRequest? == some ([hex "0506"], hex "07") &&
    ({} : Greeting).statusRequest?.isNone

#guard extensions_of_a_client

/-- spec 069 FR10: a server of TLS 1.3 cuts its ServerHello too where the client has asked for shorter records with `max_fragment_length` (RFC 6066, 4), which it can't say there yet; and
`record_size_limit` says nothing of messages without protection (RFC 8449, 4). -/
def server_hello_in_pieces : Bool :=
  let sizes (type : Tls.ExtensionType) (value : Bytes) (group : Tls.NamedGroup := .X25519MLKEM768) : List Nat := (do
    let own ← meet { groups := [group], shares := [group], others := [{ extension_type := type, extension_data := value }] } { groups := [group] } {} [] none 0
    let (_, bytes, _) := (own.server.received own.toServer).1.answer TlsServer.stock chance 0
    return records bytes.size bytes).getD []
  sizes .max_fragment_length (hex "01") == [512, 512, 186] && sizes .record_size_limit (hex "0200") == [1210] && sizes .max_fragment_length (hex "01") .x25519 == [122]
where
  /-- How long the records are that go out without protection. -/
  records : Nat → Bytes → List Nat
    | 0, _ => []
    | fuel + 1, bytes => if bytes[0]? != some 22 then [] else
      let size := (bytes[3]?.getD 0).toNat * 256 + (bytes[4]?.getD 0).toNat
      size :: records fuel (bytes.extract (5 + size) bytes.size)

#guard server_hello_in_pieces

/-- spec 069 FR10: the shares of a client (4.3.8, 4.3.8.1, 7.4.2): of a group that stands there twice (4.3.7), or that is not in the list, one
that is none, one that gives a secret of zeros, and none at all; certificates that do not go with what it takes (4.3.3, 4.5.1.2); and
messages in another order (4, 4.2.2). -/
def shares_of_a_client : Bool :=
  let zeros : Bytes := ⟨Array.replicate 32 0⟩
  alertFor (put .supported_groups (hex "0004 001d 001d")) == some .illegal_parameter &&
    alertFor (put .supported_groups (hex "0002 0017")) == some .illegal_parameter &&
    alertFor (put .supported_groups (hex "0004 001d 001d")) { checksShares := false } == none &&
    alertFor (put .key_share (hex "0026 001d 0020" ++ zeros)) == some .decode_error &&
    alertFor (put .key_share (hex "0024 001d 0020" ++ zeros)) == some .illegal_parameter &&
    alertFor (put .key_share (hex "0006 001d 0002 0102")) == some .illegal_parameter && alertFor (put .key_share (hex "0000")) == none &&
  alertFor (put .signature_algorithms (hex "0002 0807")) == some .handshake_failure && alertFor id {} {} == some .handshake_failure &&
  (({} : Server).receive (hex "0200 0000")).toOption.isNone &&
  -- A ClientHello as SSL 2.0 had it is none (E.5).
  (do let own ← ServerConnection.start {} {}
      return (own.received (hex "8031 01 0303 0018 0000 0010" ++ zeros ++ zeros)).2.2.filterMap shortOfServer) == some ["failed true 10"] &&
  (do let own ← meet
      let hello ← helloFor
      match own.server.server.receive (message hello) with
      | .ok _ => none
      | .error why => some why) == some .unexpected_message

#guard shares_of_a_client

/-- spec 069 FR10: keys in a ClientHello that break a rule (4.3.9, 4.3.11): without modes, not at the end, with a wrong binder, with more
binders than keys; and who knows no key says the same of each, unless it tells (6.2, F.6). -/
def keys_of_a_client : Bool :=
  let key : PreShared := { identity := "key".toUTF8, key := ⟨Array.replicate 32 9⟩ }
  let said (change : Tls12.ClientHello → Tls12.ClientHello) (service : Service := {}) (known : List (Nat × PreShared) := [(0, key)])
      (certificates : List Candidate := [candidate]) : Option Tls.AlertDescription := do
    let (_, outputs) ← Client.start {} Net.Test.TlsRules.chance [(key, 0)]
    let raw ← outputs.findSome? fun | .send _ message => some message | _ => none
    let own ← (helloOf .records raw).toOption
    let step : Step.OfServer := do
      let (own, _) ← ({ service } : Server).receive (message (change own))
      own.answer { known, certificates } chance
    match step with
    | .ok _ => none
    | .error why => some why
  let binders (data : Bytes) : Tls12.ClientHello → Tls12.ClientHello :=
    put .pre_shared_key (hex "0009 0003 6b6579 0000 0000" ++ data)
  let zeros (n : Nat) : Bytes := ⟨Array.replicate n 0⟩
  said id == none && said (drop .psk_key_exchange_modes) == some .missing_extension &&
    said (with_ fun all => all.reverse) == some .illegal_parameter &&
    said (binders (hex "0021 20" ++ zeros 32)) == some .decrypt_error &&
    said (binders (hex "0042 20" ++ zeros 32 ++ hex "20" ++ zeros 32)) == some .illegal_parameter &&
    said (binders (hex "0020 1f" ++ zeros 31)) == some .decode_error &&
  -- A binder that nobody has to look at says nothing: "Servers SHOULD NOT attempt to validate multiple binders".
  said (binders (hex "0021 20" ++ zeros 32)) {} [] == none &&
  said id {} [] [] == some .decrypt_error && said id { tellsUnknownKeys := true } [] [] == some .unknown_psk_identity &&
    said (binders (hex "0021 20" ++ zeros 32)) {} [(0, key)] [] == some .decrypt_error &&
  -- A mode that the server does not have leaves the key out (4.3.9).
  said (put .psk_key_exchange_modes (hex "01 00")) {} [(0, key)] [] == some .decrypt_error

#guard keys_of_a_client

/-- spec 069 FR10: what a client may not change behind a HelloRetryRequest (4.2.2, 4.2.4): its random value, its suites, the group of its
share, the cookie, and early data; and a second HelloRetryRequest never goes out. -/
def second_hellos_of_a_client : Bool :=
  let again (change : Tls12.ClientHello → Tls12.ClientHello) : Option (Option Tls.AlertDescription) := do
    let hello ← helloFor { shares := [] }
    let first : Step.OfServer := do
      let (own, _) ← ({} : Server).receive (message hello)
      own.answer { stock with cookie := some fun _ _ _ => "why".toUTF8, provesAddress := true } chance
    let (own, outputs) ← first.toOption
    -- It has gone out, and the first ClientHello stands as its hash in the transcript (4.1).
    guard (outputs.any fun | .send .plain _ => true | _ => false)
    guard ((own.messages.head?.map (·.extract 0 4)) == some (hex "fe00 0020") && own.stage == .hello true)
    let share ← Net.Tls13.offer .x25519 ⟨Array.replicate 32 8⟩
    let data ← (KeyShareClientHello.codec.write { client_shares := [share] }).toOption
    let second := put .cookie (hex "0003 776879") (put .key_share data hello)
    let step : Step.OfServer := do
      let (own, _) ← own.receive (message (change second))
      own.answer stock chance
    return match step with
      | .ok _ => none
      | .error why => some why
  let isWrong (change : Tls12.ClientHello → Tls12.ClientHello) : Bool := again change == some (some .illegal_parameter)
  again id == some none && isWrong ({ · with random := { gmt_unix_time := 0, random_bytes := ⟨Array.replicate 28 0⟩ } }) &&
    isWrong ({ · with cipher_suites := [.TLS_AES_256_GCM_SHA384, .TLS_AES_128_GCM_SHA256] }) && isWrong (put .key_share (hex "0000")) &&
    isWrong (drop .cookie) && isWrong (put .cookie (hex "0001 07")) && isWrong (put .early_data .empty) &&
    again (put .supported_versions (hex "02 0303")) == some (some .protocol_version)

#guard second_hellos_of_a_client

/-- spec 069 FR10: a server that keeps nothing of the first ClientHello (4.3.2): another one goes on with the second, from what its cookie says,
and comes to the same secrets as the one that has kept it; a `change_cipher_spec` between both is the first record that it gets; and a hash
of another length, another suite and another group end it. -/
def server_without_state : Bool :=
  let service : Service := { isStateless := true }
  let way (greeting : Greeting) : Stock := { stock with
    cookie := some fun _ _ _ => "why".toUTF8
    before := if greeting.cookie.isSome then some (Crypto.Hash.sha256.digest greeting.random, .TLS_AES_128_GCM_SHA256, some .x25519) else none }
  (do -- Up to the HelloRetryRequest, whose transcript has the hash of the first ClientHello behind four bytes.
      let now ← meet { shares := [] } service { stock := way } [] none 1
      let hash ← now.server.server.messages.head?.map (·.extract 4 36)
      let before (hash : Bytes) (suite : Tls.CipherSuite) (group : Tls.NamedGroup) (greeting : Greeting) : Stock :=
        { way greeting with before := some (hash, suite, some group) }
      let fresh ← ServerConnection.start {} service
      let again (stock : Greeting → Stock) := ({ now with server := fresh, theirs := [] }.turn { stock }).turn { stock }
      let own := again (before hash .TLS_AES_128_GCM_SHA256 .x25519)
      let other := (now.turn { stock := way }).turn { stock := way }
      let value (own : Both) := own.server.server.export "EXPORTER-a" .empty 32
      guard (shown (some own) == (["accepted h2", "complete"], ["greeted", "complete"]) || shown (some own) == (["accepted nothing", "complete"], ["greeted", "complete"]))
      let ends (stock : Greeting → Stock) : Bool := (shown (some (again stock))).2 == ["greeted", "failed true 47"]
      let strict ← ServerConnection.start {} {}
      let (_, _, events) := strict.received (hex "140303 0001 01")
      return agree (some own) && agree (some other) && (value own).isSome && ends (before (hash.extract 0 31) .TLS_AES_128_GCM_SHA256 .x25519) &&
        ends (before hash .TLS_AES_128_CCM_SHA256 .x25519) && ends (before hash .TLS_AES_128_GCM_SHA256 .secp256r1) &&
        events.filterMap shortOfServer == ["failed true 10"]) == some true

#guard server_without_state

/-- spec 069 FR10: which certificate a server answers with (4.3.3, 4.3.4, 4.5.1.2): one that the client can verify, one of an authority that it
names before others, one signed with SHA-1 only where there is no other and the client takes it, and else one of its choice without
SHA-1. -/
def certificates_of_a_server : Bool :=
  let greeting (schemes : Bytes) (authorities : List String := []) : Greeting :=
    let names := ((CertificateAuthoritiesExtension.codec.write { authorities := authorities.map String.toUTF8 }).toOption).getD .empty
    { extensions := [⟨.signature_algorithms, schemes⟩] ++ if authorities.isEmpty then [] else [⟨.certificate_authorities, names⟩] }
  let plain := hex "0002 0403"
  let withOld := hex "0004 0403 0203"
  let good := candidate "good"
  let other := candidate "other" "somebody else"
  let old := candidate "old" "an authority" (.scheme .ecdsa_sha1)
  let strange := candidate "strange" "an authority" (.scheme .ed25519)
  let wrongKey := candidate "wrong" "an authority" (.scheme .ecdsa_secp256r1_sha256) (.ed25519 .empty)
  let said (greeting : Greeting) (all : List Candidate) : Option String :=
    (greeting.certificate? all).bind fun own => String.fromUTF8? own.first.subject
  said (greeting plain) [good, other] == some "good" && said (greeting plain ["somebody else"]) [good, other] == some "other" &&
    said (greeting plain ["nobody"]) [good, other] == some "good" && said (greeting plain) [wrongKey, good] == some "good" &&
    said (greeting plain) [wrongKey] == none &&
  said (greeting withOld) [old, good] == some "good" && said (greeting withOld) [old] == some "old" && said (greeting plain) [old] == none &&
    said (greeting withOld) [strange, old] == some "old" && said (greeting plain) [strange, old] == some "strange" &&
    said (greeting plain) [strange, good] == some "good"

#guard certificates_of_a_server

/-- spec 069 FR10: extensions that somebody else has made go out only where the table has them, once each, and beside none that is made here (4.3): in a ClientHello, in a request for a certificate, in
a ticket, in the `EncryptedExtensions` and with a certificate. One that nobody knows may stand in any. -/
def extensions_from_outside : Bool :=
  let of (type : Tls.ExtensionType) : Tls.Extension := ⟨type, hex "00"⟩
  let unknown : Tls.ExtensionType := ⟨0x1234⟩
  let places (all : List Tls.ExtensionType) : List Bool := ["CH", "CR", "NST", "EE", "CT"].map fun place => mayGoOut place [.early_data] (all.map of)
  places [unknown] == [true, true, true, true, true] && places [unknown, unknown] == [false, false, false, false, false] && places [.early_data] == [false, false, false, false, false] &&
    places [.oid_filters] == [false, true, false, false, false] && places [.server_name] == [true, true, false, true, false] && places [.supported_groups] == [true, false, false, true, false] && places [.status_request] == [true, true, false, false, true] &&
  ({ others := [of unknown] } : Offer).isValid && !({ others := [of .oid_filters] } : Offer).isValid && !({ others := [of unknown, of unknown] } : Offer).isValid &&
  ({ others := [of unknown] } : Wish).isValid && !({ others := [of unknown, of unknown] } : Wish).isValid && !({ others := [of .supported_groups] } : Wish).isValid &&
    !({ others := [of .signature_algorithms] } : Wish).isValid && !({ others := [of .oid_filters] } : Wish).isValid &&
  (do let now ← meet {}
      let can (all : List Tls.Extension) : Bool := (now.server.server.ticket "a".toUTF8 1 5 9 all).isSome
      return can [] && can [of ⟨0x0a0a⟩] && !can [of ⟨0x0a0a⟩, of ⟨0x0a0a⟩] && !can [of .early_data] && !can [of .server_name]) == some true &&
  (let answered (all : List Tls.Extension) : Option String := (shown (meet { others := [of unknown] } {} { stock := fun _ => { stock with others := all } })).2.getLast?
   answered [of unknown] == some "complete" && answered [of unknown, of unknown] == some "failed true 80") &&
  -- No answer stands in `EncryptedExtensions` for what may not stand there, though the client has asked: this client would end the handshake (4.3).
  (let takes : Offer := { takesLaterRequests := true }
   (shown (meet takes {} { stock := fun _ => { stock with others := [of .post_handshake_auth] } })).1.getLast? == some "complete") &&
  -- Of the extensions beside a certificate the first that the client has asked for, and none that may not stand there.
  (let status : Tls.Extension := ⟨.status_request, hex "0102"⟩
   let entry (all : List Tls.Extension) : Candidate := { candidate with first := { candidate.first with entry := { candidate.first.entry with extensions := all } } }
   let request : CertificateRequest := { certificate_request_context := .empty, extensions := (({} : Wish).request? .empty).elim [] (·.extensions) ++ [of .status_request, of .server_name] }
   (Identity.of request (some (entry [of .server_name, status, of .status_request, of unknown]))).chain.head?.map (·.extensions) == some [status])

#guard extensions_from_outside

end Net.Test.TlsServer
