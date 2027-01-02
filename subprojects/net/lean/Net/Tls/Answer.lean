import Net.Tls.Client
import Net.Tls.Greeting

/-!
# What a server of TLS 1.3 answers to a ClientHello

The upper half of the state machine of RFC 9846, A.2: a ClientHello comes, whoever runs the server says what it has for it (`Stock`),
and the server's whole flight goes out, or a HelloRetryRequest. What comes behind that is in `Net.Tls.Server`. Records are not here
(`Net.Tls.ServerConnection`).
-/

namespace Net.Tls13

open Crypto

/-- What the server does, in this order. -/
inductive Output.OfServer where
  /-- A handshake message goes out. -/
  | send (level : Level) (message : Bytes)
  /-- From here on the server writes, or reads, under this secret. -/
  | writeWith (level : Level) (suite : Tls.CipherSuite) (secret : Bytes)
  | readWith (level : Level) (suite : Tls.CipherSuite) (secret : Bytes)
  /-- A `change_cipher_spec` goes out, for the compatibility mode (RFC 9846, E.4). -/
  | changeCipherSpec
  /-- What a client asks for: the server waits for what it is given for that (`Server.answer`). -/
  | greeted (own : Greeting)
  /-- What the server has chosen: the protocol of ALPN, and its extensions in `EncryptedExtensions`. -/
  | accepted (protocol : Option Bytes) (extensions : List Tls.Extension)
  /-- Early data come, and the server takes them or passes them over. -/
  | early (isTaken : Bool)
  /-- The certificates of the client, its own first: the server waits for `Server.certified`. -/
  | certificate (chain : List CertificateEntry)
  /-- The client's `Finished` was right: "At this point, the handshake is complete" (RFC 9846, 2). -/
  | complete
  /-- A request behind the handshake has its answer, with these certificates, or none (RFC 9846, 4.7.2). -/
  | answered (context : Bytes) (chain : List CertificateEntry)
  /-- A ticket went out, for the server's database. -/
  | ticket (own : PreShared)
deriving DecidableEq

/-- A request for a certificate of the client (RFC 9846, 4.4.2). -/
structure Wish where
  /-- "The "signature_algorithms" extension MUST be specified". -/
  schemes : List Tls.SignatureScheme := ({} : Offer).schemes
  certificateSchemes : Option (List Tls.SignatureScheme) := none
  /-- "The server MAY send it in the CertificateRequest message" (RFC 9846, 4.3.4): names in DER. -/
  authorities : List Bytes := []
  filters : List OIDFilter := []
  /-- Other extensions, as values that mean nothing: "A server MAY select one or more GREASE extension values and advertise them as
  extensions with varying length and contents" (RFC 8701, 4.1). -/
  others : List Tls.Extension := []
  /-- Whether the handshake ends without one: "the server MAY at its discretion either continue the handshake without client
  authentication, or abort the handshake with a "certificate_required" alert" (RFC 9846, 4.5.1.3). -/
  isNeeded : Bool := false
deriving DecidableEq

/-- `anyExtendedKeyUsage`, 2.5.29.37.0. -/
def anyExtendedKeyUsage : Bytes := Der.objectIdentifier [2, 5, 29, 37, 0]

/-- Whether a certificate of the client has what the filters want, by its extensions, each an OID in DER and a value: "If the client ignored
some of the required certificate extension OIDs and supplied a certificate that does not satisfy the request, the server MAY at its
discretion either continue the connection without client authentication or abort the handshake with an "unsupported_certificate" alert"
(RFC 9846, 4.3.5). Whoever wants the second says `Problem.unsupported` of it. -/
def Wish.isMet (own : Wish) (extensions : List (Bytes × Bytes)) : Bool :=
  own.filters.all fun one => (extensions.lookup one.certificate_extension_oid).any
    (hasValues one.certificate_extension_oid one.certificate_extension_values)

/-- Whether a request keeps the rules of the text: its schemes are those that somebody may ask for (`areSchemes`), "Any given OID MUST NOT appear more than once in the filters list", and "[t]he special
anyExtendedKeyUsage OID MUST NOT be used in the request" (RFC 9846, 4.3.5). Its other extensions may stand in a request, once each (`mayGoOut`). [RFC 9846: 4.3.3/58, 59; C.3/10] -/
def Wish.isValid (own : Wish) : Bool :=
  let types := own.filters.map (·.certificate_extension_oid)
  !own.schemes.isEmpty && areSchemes own.schemes && own.certificateSchemes.all areSchemes && types.all (types.count · = 1) &&
    !(own.filters.any fun one => one.certificate_extension_oid == extendedKeyUsage &&
      (List.range one.certificate_extension_values.size).any fun i =>
        one.certificate_extension_values.extract i (i + anyExtendedKeyUsage.size) == anyExtendedKeyUsage) &&
    mayGoOut "CR" [.signature_algorithms, .signature_algorithms_cert, .certificate_authorities, .oid_filters] own.others

/-- The request that says so, with this context. This is for any request; `Server.answerAt` and `Server.request` hold it to the rules. -/
def Wish.request? (own : Wish) (context : Bytes) : Option CertificateRequest := do
  let list (type : Tls.ExtensionType) (all : List Tls.SignatureScheme) : Option Tls.Extension :=
    extensionOf type SignatureSchemeList.codec { supported_signature_algorithms := all }
  let extensions := [
    ← (list .signature_algorithms own.schemes).map ([·]),
    ← own.certificateSchemes.elim (some []) fun all => (list .signature_algorithms_cert all).map ([·]),
    ← if own.authorities.isEmpty then some [] else
      (extensionOf .certificate_authorities CertificateAuthoritiesExtension.codec { authorities := own.authorities }).map ([·]),
    ← if own.filters.isEmpty then some [] else
      (extensionOf .oid_filters OIDFilterExtension.codec { filters := own.filters }).map ([·]),
    own.others]
  return { certificate_request_context := context, extensions := extensions.flatten }

/-- What whoever runs a server has for a ClientHello (`Output.OfServer.greeted`). -/
structure Stock where
  /-- The protocols of ALPN, the preferred one first. -/
  protocols : List Bytes := []
  /-- Its certificates for the name that the client means, in the order of its preference. -/
  certificates : List Candidate := []
  /-- Whether there is a server of that name here, or the client has said none. `unrecognized_name` is "[s]ent by servers when no server
  exists identified by the name provided by the client" (RFC 9846, 6.2), if `Service.takesUnknownNames` does not say otherwise. -/
  knowsName : Bool := true
  /-- Whether that name has decided what is given here: "In this event, the server SHALL include an extension of type "server_name"
  in the (extended) server hello", which is empty (RFC 6066, 3). -/
  usesName : Bool := false
  /-- The keys of the client that it knows, by their places in the ClientHello (`Tickets.known`). -/
  known : List (Nat × PreShared) := []
  /-- Whether early data are fresh that come with the first key (`Replays.take`): that is looked at once its binder was right
  (`Server.isBound`). Nobody gets early data who has not asked for them: "TLS implementations MUST NOT enable 0-RTT (either sending or accepting) unless specifically
  requested by the application" (RFC 9846, F.5). -/
  isFresh : Bool := false
  /-- The request for a certificate. -/
  wish : Option Wish := none
  /-- Answers to other extensions, as QUIC's transport parameters, for whoever follows them. -/
  others : List Tls.Extension := []
  /-- What a HelloRetryRequest wants back: "the server MAY provide a "cookie" extension to the client" (RFC 9846, 4.3.2). It is made from
  the hash of the ClientHello, the suite and the group (`sealCookie`). -/
  cookie : Option (Bytes → Tls.CipherSuite → Option Tls.NamedGroup → Bytes) := none
  /-- Whether a HelloRetryRequest with that cookie goes out in any case, "to force the client to demonstrate reachability at their
  apparent network address" (RFC 9846, 4.3.2). -/
  provesAddress : Bool := false
  /-- What the cookie in the first ClientHello of a connection says of one before it, for a server that has kept nothing of that: the
  hash of that ClientHello, and the suite and the group of the HelloRetryRequest. "The server can do this by storing the hash of the
  ClientHello in the HelloRetryRequest cookie (protected with some suitable integrity protection algorithm)" (RFC 9846, 4.3.2), and
  whoever gives it here has looked at that protection. -/
  before : Option (Bytes × Tls.CipherSuite × Option Tls.NamedGroup) := none

/-- All that is random in what a server sends, new for each connection as that of a client (`Chance`): its random value "MUST be
generated independently of the ClientHello.random" (RFC 9846, 4.2.3), and "Clients and Servers MUST NOT reuse a key share for multiple
connections" (RFC 9846, 4.3.8). -/
structure Chance.OfServer where
  /-- "32 bytes generated by a secure random number generator" (RFC 9846, 4.2.3). -/
  random : Bytes
  /-- What the share of a group is made from, `randomSize false` bytes. -/
  share : Tls.NamedGroup → Bytes := fun _ => .empty

/-- Where a handshake is (RFC 9846, A.2). -/
inductive Stage.OfServer where
  /-- `START`; `isSecond` behind a HelloRetryRequest. -/
  | hello (isSecond : Bool)
  /-- `RECVD_CH`, until somebody has said what there is for it. -/
  | greeted
  /-- `WAIT_EOED` -/
  | early
  /-- `WAIT_CERT` -/
  | certificate
  /-- `WAIT_CV` -/
  | verify
  /-- `WAIT_FINISHED` -/
  | finished
  /-- The client's `Finished` was right, and nobody has said yet what its certificate is. -/
  | waiting
  /-- `CONNECTED` -/
  | connected
  /-- A client answers a request behind the handshake: what may come next. -/
  | late (next : Tls.HandshakeType)
  /-- The client speaks an older version, and this machine is over. -/
  | older
  | failed
deriving DecidableEq, Repr

/-- A request behind the handshake that waits for its answer. -/
structure Later where
  context : Bytes
  wish : Wish
  /-- The messages from the request on, for the transcript. -/
  messages : List Bytes
  chain : List CertificateEntry := []
  /-- What the client has signed, and its signature. -/
  pending : Option (Bytes × CertificateVerify) := none
deriving DecidableEq

/-- A server in a handshake. -/
structure Server where
  service : Service := {}
  stage : Stage.OfServer := .hello false
  /-- All messages so far, for the transcript. -/
  messages : List Bytes := []
  greeting : Greeting := {}
  /-- The ClientHello that waits for an answer. -/
  hello : Bytes := .empty
  /-- The first ClientHello, and what the HelloRetryRequest has said: its suite, its group and its cookie. -/
  retried : Option (Greeting × Tls.CipherSuite × Option Tls.NamedGroup × Option Bytes) := none
  suite : Tls.CipherSuite := .TLS_AES_128_GCM_SHA256
  chosen : Option (Nat × PreShared) := none
  isEarlyTaken : Bool := false
  protocol : Option Bytes := none
  wish : Option Wish := none
  /-- The secrets while they are needed, as in `Client`. -/
  mainSecret : Bytes := .empty
  handshake : HandshakeSecrets := { client := .empty, server := .empty }
  application : MainSecrets := { client := .empty, server := .empty, exporter := .empty }
  resumption : Bytes := .empty
  /-- `early_exporter_secret`, where early data are taken. -/
  earlyExporter : Bytes := .empty
  /-- The inner stages of the exporters that were kept (`Server.keepExporters`). -/
  exporters : List (String × Bytes) := []
  /-- The certificates of the client, and what is said of the first one. -/
  chain : List CertificateEntry := []
  peerKey : Option Tls.PeerKey := none
  /-- The client's `CertificateVerify`, until the key is there: what was signed, and the signature. -/
  pending : Option (Bytes × CertificateVerify) := none
  /-- When keys began that come of this connection, in milliseconds: with the client's signature, where it has signed, and else with the
  handshake, or in the connection that it resumes (`Server.answerAt`). -/
  signedAt : Nat := 0
  /-- The contexts of all requests: "The certificate_request_context MUST be unique within the scope of this connection" (RFC 9846,
  4.4.2). -/
  contexts : List Bytes := []
  later : List Later := []
  /-- Those that are answered, until somebody says what the certificate is (`Server.judge`). -/
  answered : List Later := []
  /-- The nonces of the tickets: each is "unique across all tickets issued on this connection" (RFC 9846, 4.7.1). -/
  tickets : Nat := 0

/-- What a step gives. -/
abbrev Step.OfServer := Except Failure (Server × List Output.OfServer)

/-- The hash of the suite of a connection. -/
def Server.hash (own : Server) : Kdf :=
  ((Suite.of own.suite own.service.carrier).map (·.hash)).getD (own.service.carrier.kdf .sha256)

/-- The transcript hash of all messages so far. -/
def Server.transcript (own : Server) : Bytes :=
  transcriptHash own.hash own.messages

/-! ## The ClientHello -/

/-- A ClientHello. Its version is chosen first, and where that is an older one this machine is over (RFC 9846, E.2). Behind a
HelloRetryRequest it has to be the first one again: "the client MUST send the same ClientHello without modification, except" for what
RFC 9846, 4.2.2 lists, without early data, with one share of the group that was asked for, and with the cookie. What QUIC says in an
extension is for QUIC alone: "A fatal unsupported_extension alert MUST be sent by an implementation that supports this extension if the
extension is received when the transport is not QUIC" (RFC 9001, 8.2), whatever the version is. -/
def Server.takeHello (own : Server) (raw : Bytes) : Step.OfServer := do
  let hello ← helloOf own.service.carrier raw
  if own.service.carrier != .quic && (hello.extensions.getD []).any (·.extension_type == .quic_transport_parameters) then
    throw .unsupported_extension
  if (← own.service.version hello) != own.service.carrier.version13 then
    if own.retried.isSome then throw .illegal_parameter
    return ({ own with stage := .older }, [])
  let greeting ← own.service.greeting hello
  if let some (first, suite, group, cookie) := own.retried then
    let isSame := greeting.random == first.random && greeting.session == first.session && greeting.suites == first.suites
    if !isSame || greeting.hasEarly || !greeting.suites.contains suite || greeting.cookie != cookie then throw .illegal_parameter
    if group.any fun group => greeting.shares.map (·.group) != [group] then throw .illegal_parameter
  return ({ own with greeting, hello := raw, stage := .greeted }, [.greeted greeting])

/-- A ServerHello or a HelloRetryRequest as a message: "It MUST set the ServerHello.legacy_version field to 0x0303", and has "a
"supported_versions" extension containing the selected version value (0x0304)" (RFC 9846, 4.3.1); the session is that of the client,
"echoed even if the client's value corresponded to a cached pre-TLS 1.3 session", and the compression is 0 (RFC 9846, 4.2.3). -/
def Server.writeHello (own : Server) (random : Bytes) (suite : Tls.CipherSuite) (more : List Tls.Extension) :
    Except Failure Bytes := do
  let carrier := own.service.carrier
  let version ← sure (extensionOf .supported_versions (SupportedVersions.codec .server_hello) (.server_hello carrier.version13))
  let hello : ServerHello := { legacy_version := carrier.version12, random, legacy_session_id_echo := own.greeting.session
                               cipher_suite := suite, extensions := own.service.inOrder (version :: more) }
  sure (((Handshake.received 32 .X509).write { msg_type := .server_hello, variant := .server_hello hello }).toOption)

/-- The message of a HelloRetryRequest (RFC 9846, 4.2.4): "the minimal set of extensions necessary for the client to generate a correct
ClientHello pair". -/
def Server.writeRetry (own : Server) (suite : Tls.CipherSuite) (group : Option Tls.NamedGroup) (cookie : Option Bytes) :
    Except Failure Bytes := do
  let share ← group.elim (pure []) fun group =>
    (fun one => [one]) <$> sure (extensionOf .key_share KeyShareHelloRetryRequest.codec { selected_group := group })
  let asked ← cookie.elim (pure []) fun cookie => (fun one => [one]) <$> sure (extensionOf .cookie Cookie.codec { cookie })
  own.writeHello retryRandom suite (share ++ asked)

/-- A HelloRetryRequest (RFC 9846, 4.2.4): "If the server selects an asymmetric key exchange group and the client did not offer a
compatible "key_share" extension in the initial ClientHello, the server MUST respond with a HelloRetryRequest" (RFC 9846, 4.2.1). It
has "the minimal set of extensions necessary for the client to generate a correct ClientHello pair". The first ClientHello stands as
its hash in the transcript from then on (RFC 9846, 4.1), with the hash of the suite, which stays the same. In the compatibility mode a
`change_cipher_spec` follows the first message of the server (RFC 9846, E.4). Early data are passed over, whatever they are: "A client
MUST NOT include the "early_data" extension in its followup ClientHello" (RFC 9846, 4.3.10). -/
def Server.retry (own : Server) (suite : Tls.CipherSuite) (group : Option Tls.NamedGroup)
    (cookie : Option (Bytes → Tls.CipherSuite → Option Tls.NamedGroup → Bytes)) : Step.OfServer := do
  if own.retried.isSome then throw .illegal_parameter
  let own := { own with suite }
  let cookie := cookie.map fun make => make (own.hash.digest own.hello) suite group
  let message ← own.writeRetry suite group cookie
  let isCompatible := own.greeting.session.size != 0 && own.service.carrier == .records
  return ({ own with
      stage := .hello true, retried := some (own.greeting, suite, group, cookie), hello := .empty
      messages := [messageHash own.hash own.hello, message] },
    [.send .plain message] ++ (if isCompatible then [.changeCipherSpec] else []) ++
      if own.greeting.hasEarly then [.early false] else [])

/-- A server that has kept nothing of the first ClientHello goes on with what its cookie says (`Stock.before`): the transcript has its
hash, and the HelloRetryRequest as it was (RFC 9846, 4.1). Early data are not in a second ClientHello, and its one share is of the
group that was asked for (RFC 9846, 4.2.2). -/
def Server.restore (own : Server) (first : Bytes) (suite : Tls.CipherSuite) (group : Option Tls.NamedGroup) : Except Failure Server := do
  let own := { own with suite }
  if own.greeting.hasEarly || !own.greeting.suites.contains suite || first.size != own.hash.outputSize then throw .illegal_parameter
  if group.any fun group => own.greeting.shares.map (·.group) != [group] then throw .illegal_parameter
  let message ← own.writeRetry suite group own.greeting.cookie
  return { own with
    messages := [⟨#[0xfe, 0, 0, first.size.toUInt8]⟩ ++ first, message], retried := some (own.greeting, suite, group, own.greeting.cookie) }

/-- Whether the binder of a key is right, for whoever remembers the ClientHellos whose early data were taken: "The server MUST derive
the storage key only from validated sections of the ClientHello" (RFC 9846, 8.2). -/
def Server.isBound (own : Server) (place : Nat) (key : PreShared) : Bool :=
  (own.greeting.checkBinder own.service.carrier own.hello own.messages place key).toOption.isSome

/-! ## The flight -/

/-- The `EncryptedExtensions` (RFC 9846, 4.4.1), which "the server MUST send […] immediately after the ServerHello message". Each
answers one of the client: "Implementations MUST NOT send extension responses […] if the remote endpoint did not send the corresponding
extension requests" (RFC 9846, 4.3), and is one that may stand there, so never `psk_key_exchange_modes`, `post_handshake_auth` or
`oid_filters`. All groups of the server go along when one of these is better than those that the client has sent shares for: then "it
SHOULD send "supported_groups" to update the client's view of its preferences; this extension SHOULD contain all groups the server
supports" (RFC 9846, 4.3.7). A server that has used the name of the ClientHello says so behind a ticket too: "In TLS 1.3, the SNI value
is always explicitly specified in the resumption handshake" (RFC 9846, 4.3.11), so what RFC 6066, 3 forbids there is for the sessions
of TLS 1.2, which keep their names. Who has two answers to one extension has made a mistake: "There MUST NOT be more than one extension of the same type in a given extension block" (RFC 9846, 4.3). -/
def Server.encrypted (own : Server) (stock : Stock) (isEarly : Bool) : Except Failure (List Tls.Extension) := do
  if !isEachOnce stock.others then throw .internal_error
  let greeting := own.greeting
  let when_ (is : Bool) (one : Option Tls.Extension) : Except Failure (List Tls.Extension) :=
    if is then (fun one => [one]) <$> sure one else pure []
  let better := own.service.groups.takeWhile fun group => !greeting.shares.any (·.group == group)
  let made := [
    ← when_ stock.usesName (extensionOf .server_name Codec.nothing ()),
    ← own.protocol.elim (pure []) fun protocol =>
      when_ true (extensionOf .application_layer_protocol_negotiation Tls.ProtocolNameList.codec { protocol_name_list := [protocol] }),
    ← when_ (own.service.tellsGroups || !greeting.shares.isEmpty && !better.isEmpty)
      (extensionOf .supported_groups NamedGroupList.codec { named_group_list := own.service.groups }),
    ← when_ greeting.recordLimit.isSome (extensionOf .record_size_limit Tls.RecordSizeLimit.codec (own.service.recordLimit.getD 64)),
    -- "[A] "MaxFragmentLength" whose value is the same as the requested maximum fragment length" (RFC 6066, 4).
    if greeting.fragmentLength.isSome then greeting.extensions.filter (·.extension_type == .max_fragment_length) else [],
    ← when_ isEarly (extensionOf .early_data (EarlyDataIndication.codec .encrypted_extensions) (.encrypted_extensions {}))].flatten
  let others := stock.others.filter fun one => !made.any (·.extension_type == one.extension_type)
  return own.service.inOrder ((made ++ others).filter fun one =>
    greeting.has one.extension_type && !Tls.isGrease one.extension_type.value && mayStand "EE" one.extension_type)

/-- What goes out for a ClientHello, once somebody has said what there is for it (RFC 9846, 4.2.1 and A.2).

* The suite, the key, the protocol, the certificate and the group are chosen (`Net.Tls.Greeting`), and the key's binder is looked at. Where
  more than one of them fails no text says which alert goes out, and here it is that of the first one.
* Without a key there have to be a group that both have and a certificate that the client can verify. Where there is none, the handshake
  ends: "it MUST abort the handshake with either a "handshake_failure" or "insufficient_security" fatal alert" (RFC 9846, 4.2.1); and
  "[i]f a server is authenticating via a certificate and the client has not sent a "signature_algorithms" extension, then the server
  MUST abort the handshake with a "missing_extension" alert" (RFC 9846, 4.3.3). A server without certificates says of a key that it does
  not know the same as of a wrong binder, unless it tells (`Service.tellsUnknownKeys`).
* In the mode `psk_ke` "the server MUST NOT supply a "key_share" value" (RFC 9846, 4.3.9).
* Early data are taken with the first key of the client only, and with its suite and its protocol (RFC 9846, 4.3.10), never behind a
  HelloRetryRequest, and only as often as somebody says that they are fresh (RFC 9846, 8).
* Behind a HelloRetryRequest the suite is the one that it has said: "Servers MUST ensure that they negotiate the same cipher suite when
  receiving a conformant updated ClientHello" (RFC 9846, 4.2.4).
* A certificate is asked for only where the server has one itself: "servers which are authenticating with a resumption PSK MUST NOT send
  the CertificateRequest message in the main handshake", nor those with one from outside (RFC 9846, 4.4.2). -/
def Server.answer (own : Server) (stock : Stock) (chance : Chance.OfServer) : Step.OfServer := do
  if own.stage != .greeted then return (own, [])
  if !stock.knowsName && !own.service.takesUnknownNames then throw .unrecognized_name
  let own ← match stock.before, own.retried with
    | some (first, suite, group), none => own.restore first suite group
    | _, _ => pure own
  let greeting := own.greeting
  let service := own.retried.elim own.service fun (_, suite, _, _) => { own.service with suites := [suite] }
  let (suite, key) ← service.suiteAndKey greeting stock.known
  let carrier := service.carrier
  if let some (place, key) := key then greeting.checkBinder carrier own.hello own.messages place key
  let protocol ← protocolFor stock.protocols greeting.protocols
  let mode := if key.isSome then service.mode? greeting else none
  let needsGroup := mode != some .psk_ke
  if key.isNone && stock.certificates.isEmpty && !greeting.keys.identities.isEmpty then
    throw (if service.tellsUnknownKeys then .unknown_psk_identity else .decrypt_error)
  if key.isNone && !greeting.has .signature_algorithms then throw .missing_extension
  let identity ← if key.isSome then pure {} else match greeting.certificate? stock.certificates with
    | some own => pure (Identity.of greeting.wanted (some own))
    | none => throw .handshake_failure
  let group ← if !needsGroup then pure none else match service.group? greeting with
    | some group => pure (some group)
    | none => throw (if greeting.groups.any service.weakGroups.contains then .insufficient_security else .handshake_failure)
  let share := group.bind fun group => greeting.shares.find? (·.group == group)
  if group.isSome && share.isNone then return ← own.retry suite group stock.cookie
  if stock.provesAddress && stock.cookie.isSome && own.retried.isNone then return ← own.retry suite none stock.cookie
  let isEarly := greeting.hasEarly && own.retried.isNone && stock.isFresh && key.any fun (place, key) =>
    place = 0 && 0 < key.mostEarly && key.suite == suite && key.protocol == protocol
  -- From here on nothing of the client is refused but its share.
  let agreed ← match share with
    | none => pure none
    | some share =>
      if !hasScalar share.group (chance.share share.group) then throw .internal_error
      let some agreed := respond share.group (chance.share share.group) share.key_exchange | throw .illegal_parameter
      pure (some agreed)
  let own := { own with suite, chosen := key, protocol, isEarlyTaken := isEarly, messages := own.messages ++ [own.hello], hello := .empty }
  let hash := own.hash
  let early := earlySecret hash (key.map (·.2.key))
  let earlySecrets ← sure (EarlySecrets.of hash early own.transcript)
  let shareOut ← agreed.elim (pure []) fun (own, _) =>
    (fun one => [one]) <$> sure (extensionOf .key_share KeyShareServerHello.codec { server_share := own })
  let keyOut ← key.elim (pure []) fun (place, _) =>
    (fun one => [one]) <$> sure (extensionOf .pre_shared_key (PreSharedKeyExtension.codec .server_hello) (.server_hello place))
  let hello ← own.writeHello chance.random suite (shareOut ++ keyOut)
  let own := { own with messages := own.messages ++ [hello] }
  let secret ← sure (nextSecret hash early (agreed.map (·.2)))
  let handshake ← sure (HandshakeSecrets.of hash secret own.transcript)
  let mainSecret ← sure (nextSecret hash secret none)
  let extensions ← own.encrypted stock isEarly
  let encrypted ← sure (writeMessage .encrypted_extensions (.encrypted_extensions { extensions }))
  let wish := if key.isSome then none else stock.wish
  let request ← wish.elim (pure []) fun wish => do
    let request ← sure (wish.request? .empty)
    (fun one => [one]) <$> sure (writeMessage .certificate_request (.certificate_request request))
  let own := { own with messages := own.messages ++ encrypted :: request }
  let certified ← if key.isSome then pure []
    else authenticate hash .X509 own.messages { greeting.wanted with certificate_request_context := .empty } identity (isServer := true)
  let own := { own with messages := own.messages ++ certified }
  let finished ← sure (writeMessage .finished (.finished { verify_data := ← sure (verifyData hash handshake.server own.transcript) })
    hash.outputSize)
  let own := { own with messages := own.messages ++ [finished] }
  let application ← sure (MainSecrets.of hash mainSecret own.transcript)
  let isCompatible := greeting.session.size != 0 && carrier == .records && own.retried.isNone
  let next : Stage.OfServer := if isEarly && carrier == .records then .early else if wish.isSome then .certificate else .finished
  let own := { own with
    stage := next, wish, mainSecret, handshake, application, contexts := if wish.isSome then [.empty] else []
    earlyExporter := if isEarly then earlySecrets.exporter else .empty
    signedAt := (key.map (·.2.signedAt)).getD 0 }
  -- The limits for records stand in the extensions, and count from the first protected message on (RFC 8449, 4).
  return (own, [.send .plain hello] ++ (if isCompatible then [.changeCipherSpec] else []) ++
    [.accepted protocol extensions, .writeWith .handshake suite handshake.server,
      if isEarly then .readWith .early suite earlySecrets.client else .readWith .handshake suite handshake.client] ++
    (encrypted :: request ++ certified ++ [finished]).map (.send .handshake) ++
    [.writeWith .application suite application.server] ++
    if greeting.hasEarly then [.early isEarly] else [])

/-- The same at `now`, in milliseconds. Where no ticket was used, keys begin with this handshake, whose own signature is made here, and what
comes of them later counts from now (`Known.isAlive`); with one they still count from where its own began. When the client signs too, that
is the time (`Server.certified`). A request for a certificate that nobody may send ends the handshake (`Wish.isValid`). -/
def Server.answerAt (own : Server) (stock : Stock) (chance : Chance.OfServer) (now : Nat) : Step.OfServer := do
  if own.stage == .greeted && !stock.wish.all (·.isValid) then throw .internal_error
  let (own, outputs) ← own.answer stock chance
  return ({ own with signedAt := (own.chosen.map (·.2.signedAt)).getD now }, outputs)

end Net.Tls13
