import Net.Gen.Tls.Dtls12
import Net.Tls.Certificates
import Net.Tls.Hello

/-!
# What a server of TLS reads in a ClientHello, and what it chooses

Any ClientHello is read by the form that all versions share, and the version is chosen first (RFC 9846, 4.3.1; RFC 9846, E.2). For
TLS 1.3 its extensions are read next, with the rules for what has to be there (RFC 9846, 9.2), and then each parameter is chosen
by itself: "the server independently selects a cipher suite, an asymmetric key exchange group and key share for key
establishment, and a signature algorithm/certificate pair to authenticate itself to the client" (RFC 9846, 4.2.1). Values that
nobody knows, and those that mean nothing, are passed over: "servers MUST NOT treat GREASE values differently from any unknown
value" (RFC 8701, 3.2), so nothing here asks which ones these are.
-/

namespace Net.Tls13

open Crypto

/-! ## What a server has -/

/-- What a server speaks, each list in the order of its own preference. What depends on the name that a client asks for is not here
but in `Stock`. -/
structure Service where
  /-- What carries the handshake. -/
  carrier : Carrier := .records
  versions : List ProtocolVersion := [0x0304]
  suites : List Tls.CipherSuite := [.TLS_AES_128_GCM_SHA256, .TLS_AES_256_GCM_SHA384, .TLS_CHACHA20_POLY1305_SHA256]
  groups : List Tls.NamedGroup := [.x25519, .secp256r1, .secp384r1]
  /-- What it does not speak because it is too weak for it. A client that has nothing else hears that: `insufficient_security` is
  "[r]eturned instead of "handshake_failure" when a negotiation has failed specifically because the server requires parameters more
  secure than those supported by the client" (RFC 9846, 6.2). -/
  weakSuites : List Tls.CipherSuite := []
  weakGroups : List Tls.NamedGroup := []
  /-- Whether its own order of suites and groups counts, or that of the client. -/
  prefersOwn : Bool := true
  /-- Whether a group that the client has sent a share for goes before a better one without: "Selecting a group based on
  KeyShareEntry may result in the use of a less preferred group than the client and server mutually support, though saving the
  round trip of HelloRetryRequest. Servers that wish to respect the client's group preferences SHOULD first select a group based on
  "supported_groups" and then either send a ServerHello or a HelloRetryRequest" (RFC 9846, 4.3.8), which is `false` here and in
  `prefersOwn`. -/
  savesRoundTrip : Bool := true
  /-- How it uses pre-shared keys, the preferred way first. -/
  pskModes : List Tls.PskKeyExchangeMode := [.psk_dhe_ke]
  /-- Whether shares are refused that break the rules for them: "Servers MAY check for violations of these rules and abort the
  handshake with an "illegal_parameter" alert if one is violated" (RFC 9846, 4.3.8), and so for a group that is there twice (RFC
  9846, 4.3.7). -/
  checksShares : Bool := true
  /-- Whether a ClientHello without `supported_versions` is taken that says a version above TLS 1.2 in its old field: "Servers MAY
  abort the handshake upon receiving a ClientHello with legacy_version 0x0304 or later" (RFC 9846, 4.3.1). -/
  takesHighVersion : Bool := true
  /-- Whether a client has to say which server it means: "Servers MAY require clients to send a valid "server_name" extension" (RFC
  9846, 9.2). -/
  needsName : Bool := false
  /-- Whether it goes on for a client that asks for a server that is not here (`Stock.knowsName`): "a server that does not recognize the
  presented server name SHOULD NOT continue the handshake and instead SHOULD fail with a fatal-level unrecognized_name(112) alert"
  (RFC 9325, 3.7), and to go on is the other way that RFC 6066, 3 has. -/
  takesUnknownNames : Bool := false
  /-- What it takes in a record, which goes out to a client that says the same of itself: "Endpoints SHOULD advertise the
  "record_size_limit" extension, even if they have no need to limit the size of records" (RFC 8449, 4). `none` for a server that
  does not know that extension. -/
  recordLimit : Option Nat := some (largestContent + 1)
  /-- Whether it follows a client that asks for shorter records with `max_fragment_length`: servers "MAY accept the requested maximum
  fragment length" (RFC 6066, 4). -/
  takesFragmentLength : Bool := true
  /-- Whether a client hears that nobody knows its key: "Sending this alert is OPTIONAL; servers MAY instead choose to send a
  "decrypt_error" alert to merely indicate an invalid PSK identity" (RFC 9846, 6.2). Without it a wrong binder and a key that is not
  there look the same, so that nobody can find out which identities there are (RFC 9846, F.6). -/
  tellsUnknownKeys : Bool := false
  /-- Whether it keeps nothing of a ClientHello that it answers with a HelloRetryRequest but what stands in the cookie (`Stock.before`).
  -/
  isStateless : Bool := false
  /-- How many bytes of early data that it does not take are passed over (RFC 9846, 4.3.10). -/
  mostSkipped : Nat := 65536
  /-- How long a handshake message can be, compressed or not, as in `Offer`. -/
  mostMessage : Nat := 2 ^ 24 - 1
  /-- How many bits an RSA key of a client has at least and at most, as in `Offer`. -/
  keySizes : Nat × Nat := (2048, 16384)
  /-- Whether its groups go along in `EncryptedExtensions` each time, and not only when it prefers another one: "As of TLS 1.3, servers
  are permitted to send the "supported_groups" extension to the client" (RFC 9846, 4.3.7). -/
  tellsGroups : Bool := false
  /-- In which order its extensions stand, as in `Offer`: they "MAY appear in any order" (RFC 9846, 4.3). -/
  order : List Tls.ExtensionType := []
  /-- How many bytes the nonce of a ticket has. -/
  nonceSize : Nat := 4
  /-- How many tickets go out at the end of each handshake: "Servers SHOULD issue new tickets with every connection", and "SHOULD
  offer at least as many tickets as the number of connections that a client might use; for example, a web browser using HTTP/1.1
  [RFC9112] might open six connections to a server" (RFC 9846, C.4). -/
  tickets : Nat := 6
deriving DecidableEq, Repr

/-- Whether what a server speaks is here and allowed: TLS 1.3 and TLS 1.2 by the numbers of its carrier, for TLS 1.0 and TLS 1.1
"MUST NOT be negotiated for any reason" (RFC 9846, E.5), and RFC 8996 takes both out of use; suites of TLS 1.3 that are here, or, where TLS
1.2 is spoken, others that are not too weak (`isWeak`); groups and modes that are here, none twice; and a limit for records of 64 to 2^14 + 1 bytes (RFC 8449,
4). -/
def Service.isValid (own : Service) : Bool :=
  let (new, old) := (own.carrier.version13, own.carrier.version12)
  let isOnce {α : Type} [BEq α] (all : List α) : Bool := all.all fun one => all.count one = 1
  !own.versions.isEmpty && own.versions.all [new, old].contains && isOnce own.versions &&
    isOnce own.suites && (!own.versions.contains new || own.suites.any fun suite => (Suite.of suite own.carrier).isSome) &&
    own.suites.all (fun suite => (Suite.of suite own.carrier).isSome || own.versions.contains old && !isWeak suite) &&
    isOnce own.groups && own.groups.all isGroup && own.pskModes.all [.psk_ke, .psk_dhe_ke].contains && isOnce own.pskModes &&
    own.recordLimit.all fun limit => 64 ≤ limit && limit ≤ largestContent + 1

/-- Extensions in the order that the server has for them; those that it does not name come behind the others. -/
def Service.inOrder (own : Service) (all : List Tls.Extension) : List Tls.Extension :=
  own.order.eraseDups.flatMap (fun type => all.filter (·.extension_type == type)) ++ all.filter fun one => !own.order.contains one.extension_type

/-! ## Reading -/

/-- A ClientHello by the form that all versions share (RFC 5246, 7.4.1.2): "TLS 1.3 servers might receive ClientHello messages
without an extensions field from prior versions of TLS. The presence of extensions can be detected by determining whether there are
bytes following the compression_methods field at the end of the ClientHello" (RFC 9846, 4.2.2), which are `none` then. A server
"MUST check that the message either contains no data after legacy_compression_methods or that it contains a valid extensions block with
no data following. If not, then it MUST abort the handshake with a "decode_error" alert" (RFC 9846, 4.2.2). That of DTLS has a cookie, which is empty here (RFC 9147, 5.3). -/
def helloOf (carrier : Carrier) (raw : Bytes) : Except Failure Tls12.ClientHello := do
  let body := raw.extract 4 raw.size
  if carrier == .datagrams then
    let own ← (Dtls12.ClientHello.codec.parse body).mapError fun _ => Tls.AlertDescription.decode_error
    if own.cookie.size != 0 then throw .illegal_parameter
    return { client_version := own.client_version, random := own.random, session_id := own.session_id
             cipher_suites := own.cipher_suites, compression_methods := own.compression_methods, extensions := own.extensions }
  (Tls12.ClientHello.codec.parse body).mapError fun _ => Tls.AlertDescription.decode_error

/-- The number of `TLS_FALLBACK_SCSV`, with which a client says that it has come back with an older version. The text about it is out of
use, for TLS 1.3 has another way to find this (see RFC 8996, 1.1); the alert for it is still there. -/
def fallback : Tls.CipherSuite := ⟨0x5600⟩

/-- The version of a connection: the first one of the server's that the client has.

* "If this extension is present in the ClientHello, servers MUST NOT use the ClientHello.legacy_version value for version negotiation
  and MUST use only the "supported_versions" extension to determine client preferences. Servers MUST only select a version of TLS
  present in that extension and MUST ignore any unknown versions that are present in that extension" (RFC 9846, 4.3.1), also where
  0x0304 is not among them.
* Without it, "servers which are compliant with this specification and which also support TLS 1.2 MUST negotiate TLS 1.2 or prior"
  (RFC 9846, 4.3.1): "the server MUST negotiate the minimum of ClientHello.legacy_version and TLS 1.2. […] If the
  "supported_versions" extension is absent and the server only supports versions greater than ClientHello.legacy_version, the server
  MUST abort the handshake with a "protocol_version" alert" (RFC 9846, E.2).
* One that has come back with less than both have is told so: `inappropriate_fallback` is "[s]ent by a server in response to an
  invalid connection retry attempt from a client" (RFC 9846, 6.2).

[RFC 8996: 4/6, 10; 5/4, 11] -/
def Service.version (own : Service) (hello : Tls12.ClientHello) : Except Failure ProtocolVersion := do
  let (new, old) := (own.carrier.version13, own.carrier.version12)
  let said := 256 * hello.client_version.major + hello.client_version.minor
  let theirs ← match (hello.extensions.getD []).find? (·.extension_type == .supported_versions) with
    | some one => match ← parseAs (SupportedVersions.codec .client_hello) one.extension_data with
      | .client_hello all => pure all
      | _ => throw .decode_error
    | none =>
      -- The numbers of DTLS go down (RFC 9147, 5.3).
      let isAbove := if own.carrier == .datagrams then said < old else old < said
      let isBelow := if own.carrier == .datagrams then old < said else said < old
      if isBelow || isAbove && !own.takesHighVersion then throw .protocol_version
      pure [old]
  let some version := [new, old].find? fun one => own.versions.contains one && theirs.contains one | throw .protocol_version
  if version != new && own.versions.contains new && hello.cipher_suites.contains fallback then throw .inappropriate_fallback
  return version

/-- What a ClientHello says to a server of TLS 1.3, its extensions read. -/
structure Greeting where
  random : Bytes := .empty
  session : Bytes := .empty
  suites : List Tls.CipherSuite := []
  /-- All extensions as they stand. -/
  extensions : List Tls.Extension := []
  groups : List Tls.NamedGroup := []
  shares : List KeyShareEntry := []
  modes : List Tls.PskKeyExchangeMode := []
  /-- The identities of its keys with their ages, and the binders. -/
  keys : OfferedPsks := { identities := [], binders := [] }
  /-- The name of the server that it means (RFC 6066, 3). -/
  serverName : Option Bytes := none
  /-- The protocols of ALPN, and `none` where it says nothing of them. -/
  protocols : Option (List Bytes) := none
  hasEarly : Bool := false
  cookie : Option Bytes := none
  /-- `post_handshake_auth`: it takes requests for a certificate behind the handshake (RFC 9846, 4.3.6). -/
  takesLaterRequests : Bool := false
  /-- What it takes in a record: `record_size_limit`, or the length that `max_fragment_length` asks for. -/
  recordLimit : Option Nat := none
  fragmentLength : Option Nat := none
deriving DecidableEq, Repr

/-- Whether an extension is there. -/
def Greeting.has (own : Greeting) (type : Tls.ExtensionType) : Bool :=
  own.extensions.any (·.extension_type == type)

/-- The name in a `server_name` (RFC 6066, 3): "The ServerNameList MUST NOT contain more than one name of the same name_type", and
host names are the only type that there is. -/
def serverNameOf (data : Bytes) : Except Failure (Option Bytes) := do
  match (← parseAs Tls.ServerNameList.codec data).server_name_list with
  | [{ name := .host_name host, .. }] => return some host
  | _ => throw .illegal_parameter

/-- The length in a `max_fragment_length`: "If a server receives a maximum fragment length negotiation request for a value other than
the allowed values, it MUST abort the handshake with an "illegal_parameter" alert" (RFC 6066, 4). -/
def fragmentLengthOf (data : Bytes) : Except Failure Nat := do
  let code := (← parseAs Tls.MaxFragmentLength.codec data).value
  if code < 1 || 4 < code then throw .illegal_parameter
  return 2 ^ (8 + code)

/-- A ClientHello for which TLS 1.3 was chosen, by the rules of RFC 9846:

* "A server which receives a legacy_version value not equal to 0x0303 MUST abort the handshake with a "protocol_version" alert", and
  one compression method that is not null, or more than one, ends in `illegal_parameter` (RFC 9846, 4.2.2).
* No extension is there twice, and none that is known and belongs to another message (RFC 9846, 4.3), such as `oid_filters` (RFC 9846,
  4.3.5); "Servers MUST ignore unrecognized extensions" (RFC 9846, 4.2.2).
* `pre_shared_key` is the last one: "Servers MUST check that it is the last extension and otherwise fail the handshake with an
  "illegal_parameter" alert" (RFC 9846, 4.3.11). "If clients offer "pre_shared_key" without a "psk_key_exchange_modes" extension,
  servers MUST abort the handshake" (RFC 9846, 4.3.9).
* "If not containing a "pre_shared_key" extension, it MUST contain both a "signature_algorithms" extension and a "supported_groups"
  extension", and that one and `key_share` are both there or none of them: "Servers receiving a ClientHello which does not conform to
  these requirements MUST abort the handshake with a "missing_extension" alert" (RFC 9846, 9.2), and so for a name that the server
  needs.
* A limit for records below 64 is an `illegal_parameter`, and a higher one than there can be is not: "A server MUST NOT enforce this
  restriction" (RFC 8449, 4). Where both extensions about the length of a record are there, a server that knows the newer one "MUST
  ignore a "max_fragment_length"" (RFC 8449, 5).
* Early data without a key end nothing: "If any of these checks fail, the server MUST NOT respond with the extension and must discard
  all the first-flight data" (RFC 9846, 4.3.10), and no key is the first of these. -/
def Service.greeting (own : Service) (hello : Tls12.ClientHello) : Except Failure Greeting := do
  let all := hello.extensions.getD []
  if 256 * hello.client_version.major + hello.client_version.minor != own.carrier.version12 then throw .protocol_version
  if hello.compression_methods != [.null] then throw .illegal_parameter
  if !isEachOnce all then throw .illegal_parameter
  for one in all do if (placesOf one.extension_type).any (!·.contains "CH") then throw .illegal_parameter
  let has (type : Tls.ExtensionType) : Bool := all.any (·.extension_type == type)
  let read {α β : Type} (type : Tls.ExtensionType) (codec : Codec α) (get : α → β) (none_ : β) : Except Failure β :=
    match extension? type all with
    | none => .ok none_
    | some data => get <$> parseAs codec data
  if has .pre_shared_key && (all.getLast?.map (·.extension_type)) != some .pre_shared_key then throw .illegal_parameter
  if has .pre_shared_key && !has .psk_key_exchange_modes then throw .missing_extension
  if !has .pre_shared_key && !(has .signature_algorithms && has .supported_groups) then throw .missing_extension
  if has .supported_groups != has .key_share then throw .missing_extension
  if own.needsName && !has .server_name then throw .missing_extension
  let groups ← read .supported_groups NamedGroupList.codec (·.named_group_list) []
  let shares ← read .key_share KeyShareClientHello.codec (·.client_shares) []
  if own.checksShares && !(groups.all (groups.count · = 1) && (shares.map (·.group)).isSublist groups) then
    throw .illegal_parameter
  for type in [Tls.ExtensionType.signature_algorithms, .signature_algorithms_cert] do
    read type SignatureSchemeList.codec (fun _ => ()) ()
  read .certificate_authorities CertificateAuthoritiesExtension.codec (fun _ => ()) ()
  let keys ← match extension? .pre_shared_key all with
    | none => pure { identities := [], binders := [] }
    | some data => match ← parseAs (PreSharedKeyExtension.codec .client_hello) data with
      | .client_hello keys => pure keys
      | _ => throw .decode_error
  -- "A series of HMAC values, one for each value in the identities list and in the same order" (RFC 9846, 4.3.11).
  if keys.identities.length != keys.binders.length then throw .illegal_parameter
  let hasEarly ← read .early_data (EarlyDataIndication.codec .client_hello) (fun _ => true) false
  
  let recordLimit ← if own.recordLimit.isNone then pure none
    else read .record_size_limit Tls.RecordSizeLimit.codec some none
  if recordLimit.any (· < 64) then throw .illegal_parameter
  let fragmentLength ← match if own.takesFragmentLength && recordLimit.isNone then extension? .max_fragment_length all else none with
    | none => pure none
    | some data => some <$> fragmentLengthOf data
  return {
    random := raw32 hello.random, session := hello.session_id, suites := hello.cipher_suites, extensions := all
    groups, shares, keys, hasEarly, recordLimit, fragmentLength
    modes := ← read .psk_key_exchange_modes PskKeyExchangeModes.codec (·.ke_modes) []
    serverName := ← (extension? .server_name all).elim (.ok none) serverNameOf
    protocols := ← read .application_layer_protocol_negotiation Tls.ProtocolNameList.codec (fun own => some own.protocol_name_list) none
    cookie := ← read .cookie Cookie.codec (fun own => some own.cookie) none
    takesLaterRequests := ← read .post_handshake_auth PostHandshakeAuth.codec (fun _ => true) false }
where
  /-- The 32 bytes of a random value that TLS 1.2 has in two parts. -/
  raw32 (own : Tls12.Random) : Bytes := ofNatBE 4 own.gmt_unix_time ++ own.random_bytes

/-- What a client says of OCSP (RFC 6066, 8), for whoever asks a responder: "If OCSP is requested, they SHOULD use the information contained
in the extension when selecting an OCSP responder and SHOULD include request_extensions in the OCSP request", which are the names or
keys of the responders that it trusts, and those extensions in DER. What the responder says goes out with the certificate
(`withStatus`). -/
def Greeting.statusRequest? (own : Greeting) : Option (List Bytes × Bytes) := do
  let data ← extension? .status_request own.extensions
  match (Tls.CertificateStatusRequest.codec.parse data).toOption with
  | some { request := .ocsp own, .. } => return (own.responder_id_list, own.request_extensions)
  | _ => none

/-! ## Choosing -/

/-- What both have, in the order that counts. -/
def Service.shared {α : Type} [BEq α] (own : Service) (ours theirs : List α) : List α :=
  if own.prefersOwn then ours.filter theirs.contains else theirs.filter ours.contains

/-- The group of a connection, if both have one. Where a round trip is to be saved the best one with a share goes first. -/
def Service.group? (own : Service) (greeting : Greeting) : Option Tls.NamedGroup :=
  let all := own.shared own.groups greeting.groups
  let sent := all.filter fun group => greeting.shares.any (·.group == group)
  if own.savesRoundTrip then sent.head? <|> all.head? else all.head?

/-- The protocol of a connection (RFC 7301, 3.2): "the server SHOULD select the most highly preferred protocol that it supports and
that is also advertised by the client. In the event that the server supports no protocols that the client advertises, then the server
SHALL respond with a fatal "no_application_protocol" alert". A server without protocols, or a client that says none, has none: servers
"MAY return a suitable protocol selection response to the client" (RFC 7301, 3.1). One that means nothing is never it (RFC 8701, 3.2). -/
def protocolFor (ours : List Bytes) (theirs : Option (List Bytes)) : Except Failure (Option Bytes) :=
  match ours, theirs with
  | [], _ | _, none => .ok none
  | ours, some theirs => match ours.find? fun own => theirs.contains own && !(own.size = 2 && Tls.isGrease (toNatBE own)) with
    | some protocol => .ok (some protocol)
    | none => .error .no_application_protocol

/-- What a client says of certificates, in the form in which a server asks for one: both have the same extensions for it (RFC 9846,
4.5.1.2), so that a server's certificate is chosen as a client's is (`Candidate.isFor`). -/
def Greeting.wanted (own : Greeting) : CertificateRequest :=
  { certificate_request_context := .empty, extensions := own.extensions }

/-- Whether a certificate of a chain is signed with SHA-1 and somebody has to validate that. -/
def Candidate.hasOldHash (own : Candidate) : Bool :=
  own.links.any fun link => !link.isSelfSigned && [.scheme .rsa_pkcs1_sha1, .scheme .ecdsa_sha1].contains link.signed

/-- The certificate that a server answers with, of those that it has for the name that was asked for, in their order (RFC 9846,
4.5.1.2): its key signs with a scheme that the client takes, its chain is signed with such ones, and one of the authorities that the
client names has issued it. "TLS 1.3 servers MUST NOT offer a SHA-1 signed certificate unless no valid certificate chain can be
produced without it" (RFC 9846, 4.3.3), so those go last. "If the sender is the server, and the server cannot produce a certificate chain that is signed only via
the indicated supported algorithms, then it SHOULD continue the handshake by sending a certificate chain of its choice that may
include algorithms that are not known to be supported by the client. This fallback chain MUST NOT use the deprecated SHA-1 hash,
unless the client specifically advertises that it is willing to accept SHA-1", and who does has such a chain before that. An authority
that nobody has is only a wish: one "SHOULD be issued by one of the listed CAs". -/
def Greeting.certificate? (own : Greeting) (all : List Candidate) : Option Candidate :=
  let wanted := own.wanted
  let anywhere : CertificateRequest :=
    { wanted with extensions := wanted.extensions.filter (·.extension_type != .certificate_authorities) }
  let isNew (one : Candidate) : Bool := !one.hasOldHash
  all.find? (fun one => one.isFor wanted && isNew one) <|> all.find? (fun one => one.isFor anywhere && isNew one) <|>
    all.find? (·.isFor anywhere) <|> all.find? fun one => (one.scheme? wanted).isSome && isNew one

/-- How a pre-shared key is used: "it MUST also select a key establishment mode from the list indicated by the client's
"psk_key_exchange_modes" extension" (RFC 9846, 4.2.1), and "[s]ervers MUST NOT select a key exchange mode that is not listed by the
client" (RFC 9846, 4.3.9). The one with a key exchange needs a group that both have; "if the PSK can be used without asymmetric key
exchange, then non-overlap in the "supported_groups" parameters need not be fatal" (RFC 9846, 4.2.1). -/
def Service.mode? (own : Service) (greeting : Greeting) : Option Tls.PskKeyExchangeMode :=
  own.pskModes.find? fun mode => greeting.modes.contains mode && (mode != .psk_dhe_ke || (own.group? greeting).isSome)

/-- The suite of a connection, and the pre-shared key with its place in the ClientHello, if one of those that the server knows,
`known`, can be used. "[T]he most straightforward way to implement the PSK/cipher suite matching requirements is to negotiate the
cipher suite first and then exclude any incompatible PSKs", and "client-provided, externally established PSKs SHOULD influence cipher
suite selection" (RFC 9846, 4.3.11): where there is such a key its hash goes first. Of the keys that fit it is the first one of the
client. Without a suite that both have the handshake ends: "If no common cryptographic parameters can be negotiated, the server MUST
abort the handshake with an appropriate alert" (RFC 9846, 2.1). "If the list contains cipher suites that the server does not
recognize, support, or wish to use, the server MUST ignore those cipher suites and process the remaining ones as usual" (RFC 9846,
4.2.2). -/
def Service.suiteAndKey (own : Service) (greeting : Greeting) (known : List (Nat × PreShared)) :
    Except Failure (Tls.CipherSuite × Option (Nat × PreShared)) :=
  let suites := (own.shared own.suites greeting.suites).filter fun suite => (Suite.of suite own.carrier).isSome
  let known := if (own.mode? greeting).isSome then known else []
  let isFor (suite : Tls.CipherSuite) (one : Nat × PreShared) : Bool :=
    (Suite.of suite own.carrier).any fun suite => one.2.isFor suite.hash
  let external := known.filter (·.2.kind == .external)
  match suites.find? (fun suite => external.any (isFor suite)) <|> suites.head? with
  | none => .error (if greeting.suites.any own.weakSuites.contains then .insufficient_security else .handshake_failure)
  | some suite => .ok (suite, known.find? (isFor suite))

/-- Whether the binder of a key is right: "Prior to accepting PSK key establishment, the server MUST validate the corresponding
binder value", and "[i]f this value is not present or does not validate, the server MUST abort the handshake. Servers SHOULD NOT attempt
to validate multiple binders; rather, they SHOULD select a single PSK and validate solely the binder that corresponds to that PSK"
(RFC 9846, 4.3.11). It is over the ClientHello, `raw`, up to its binders, behind the messages `before` it (RFC 9846, 4.3.11.2). -/
def Greeting.checkBinder (own : Greeting) (carrier : Carrier) (raw : Bytes) (before : List Bytes) (place : Nat) (key : PreShared) :
    Except Failure Unit := do
  let some binder := own.keys.binders[place]? | throw .illegal_parameter
  let truncated := raw.extract 0 (raw.size - (2 + (own.keys.binders.map (·.size + 1)).sum))
  let right := do
    let hash ← key.hash? carrier
    verifyData hash (← binderKey hash (earlySecret hash (some key.key)) key.kind) (transcriptHash hash (before ++ [truncated]))
  -- "[U]nable to correctly verify a signature or validate a Finished message or a PSK binder" (RFC 9846, 6.2).
  if right != some binder then throw .decrypt_error

end Net.Tls13
