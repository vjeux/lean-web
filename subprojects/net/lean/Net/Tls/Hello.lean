import Net.Gen.Registries.Tls
import Net.Gen.Tls.Ct
import Net.Gen.Tls.Dtls13
import Net.Gen.Tls.Ech
import Net.Tls.Advice
import Net.Tls.Agreement
import Net.Tls.Keys
import Net.Tls.Keys12
import Net.Tls.Records
import Net.Tls.Signature

/-!
# What a client of TLS 1.3 offers

The ClientHello (RFC 9846, 4.2.2) with its extensions, the pre-shared keys that go into it with their binders (RFC 9846,
4.3.11), and which extensions may stand in which message (RFC 9846, 4.3). What a client offers is an `Offer`, and all that is
random is a `Chance`; the bytes are a function of both. The same offer goes over records, QUIC and datagrams (`Carrier`).
-/

namespace Net.Tls13

open Crypto

/-! ## Reading and writing -/

/-- A value from all of these bytes: "Peers which receive a message which cannot be parsed according to the syntax […] MUST
terminate the connection with a "decode_error" alert", and so where "there is data left over after parsing the structure" of an
extension (RFC 9846, 4.3). One that is "syntactically correct but semantically invalid (e.g., a DHE share of p - 1, or an
invalid enum)" has an "illegal_parameter" alert (RFC 9846, 6): a number of nobody that decides what stands behind it, or another
one than the only one that may be there. -/
def parseAs {α : Type} (codec : Codec α) (bytes : Bytes) : Except Failure α :=
  match codec.parse bytes with
  | .ok own => .ok own
  | .error { wrong := .variant, .. } | .error { wrong := .value, .. } => .error .illegal_parameter
  | .error _ => .error .decode_error

/-- What an extension has, when it is there. -/
def extension? (type : Tls.ExtensionType) (all : List Tls.Extension) : Option Bytes :=
  (all.find? (·.extension_type == type)).map (·.extension_data)

/-- An extension from its structure. -/
def extensionOf {α : Type} (type : Tls.ExtensionType) (codec : Codec α) (own : α) : Option Tls.Extension :=
  (codec.write own).toOption.map fun data => { extension_type := type, extension_data := data }

/-- A handshake message with its type and length (RFC 9846, 4). -/
def writeMessage (type : Tls.HandshakeType) (own : Handshake.Variant) (hashSize : Nat := 32) : Option Bytes :=
  ((Handshake.codec hashSize .X509).write { msg_type := type, variant := own }).toOption

/-- The number of TLS 1.3, and of DTLS 1.3 in datagrams: "The value 0xfefc is used to indicate DTLS 1.3" (RFC 9147, 5.3). -/
def Carrier.version13 (own : Carrier) : ProtocolVersion :=
  if own == .datagrams then 0xfefc else 0x0304

/-- The number of the version before it, which `legacy_version` always has (RFC 9846, 4.2.2 and 4.2.3): 0xfefd for DTLS 1.2 (RFC
9147, 5.3 and 5.4). -/
def Carrier.version12 (own : Carrier) : ProtocolVersion :=
  if own == .datagrams then 0xfefd else 0x0303

/-- A ClientHello as a message of the transcript. That of DTLS 1.3 has another `legacy_version` and an empty `legacy_cookie`
(RFC 9147, 5.3), and "the message transcript is computed over the original TLS 1.3-style Handshake messages" (RFC 9147, 5.2). -/
def Carrier.writeHello (carrier : Carrier) (own : ClientHello) : Option Bytes :=
  if carrier != .datagrams then writeMessage .client_hello (.client_hello own)
  else do
    let body ← (Dtls13.ClientHello.codec.write {
      random := own.random, legacy_session_id := own.legacy_session_id, legacy_cookie := .empty, cipher_suites :=
        own.cipher_suites
      legacy_compression_methods := own.legacy_compression_methods, extensions := own.extensions }).toOption
    return ⟨#[Tls.HandshakeType.client_hello.value.toUInt8, (body.size / 65536).toUInt8, (body.size / 256).toUInt8,
      body.size.toUInt8]⟩ ++ body

/-! ## Which extension may stand where -/

/-- In which messages an extension may stand, by the table of RFC 9846, 4.3: `CH`, `SH`, `EE`, `CT`, `CR`, `NST` and `HRR`. That
"includes only extensions marked "Recommended"", and these are known here too:

* signed timestamps, which a certificate can have with it (RFC 9846, 4.5.1), and trust anchors (draft-ietf-tls-trust-anchor-ids,
  12.1);
* `max_fragment_length`, which `record_size_limit` replaces without forbidding it (RFC 8449, 5). A server answers it (RFC 6066,
  4) as it does "any which are not needed to establish the cryptographic context but which are not associated with individual
  certificates" (RFC 9846, 4.4.1);
* those that only TLS 1.2 has, which no message of TLS 1.3 but the ClientHello can have: servers "MUST NOT send the
  status_request_v2 extension in the EncryptedExtensions, CertificateRequest, or Certificate messages" (RFC 9846, 4.5.1.1), and
  `encrypt_then_mac` (22) and `token_binding` (24) are about its records and its secret.

`none` for one that nobody here knows. [draft-ietf-tls-trust-anchor-ids: 12.1/2] -/
def placesOf (type : Tls.ExtensionType) : Option (List String) :=
  let listed : Option (List String) := do
    let name ← Tls.ExtensionType.names.lookup type.value
    let (_, places) ← extensionPlaces.find? fun (own, _) => (own.splitOn " ").head? == some name
    return places.splitOn ", "
  let others : List (Tls.ExtensionType × List String) :=
    [(.signed_certificate_timestamp, ["CH", "CR", "CT"]), (.trust_anchors, ["CH", "EE", "CR", "CT"]),
    (.max_fragment_length, ["CH", "EE"]),
    (.renegotiation_info, ["CH"]), (.extended_master_secret, ["CH"]), (.SessionTicket, ["CH"]), (.ec_point_formats, ["CH"]),
    (.client_certificate_url, ["CH"]), (.trusted_ca_keys, ["CH"]), (.truncated_hmac, ["CH"]),
    (Tls.ExtensionType.mk 17, ["CH"]), (Tls.ExtensionType.mk 22, ["CH"]), (Tls.ExtensionType.mk 24, ["CH"])]
  listed.orElse fun _ => others.lookup type

/-! ## What an extension has -/

/-- How the extensions are written that a server sends, by the message in which they stand. A number of nobody in a list is no
fault: "[c]lients MUST correctly ignore unknown values offered by the server" (RFC 8701, 4.2). Those of a ServerHello and a
HelloRetryRequest are read where they are used (`Client.accept`, `Client.retry`). `none` for one that is not implemented here:
the rule for what is left over "does not apply if the receiver does not implement or is configured to ignore an extension" (RFC
9846, 4.3). -/
def valueOf? (place : String) (type : Tls.ExtensionType) (data : Bytes) : Option (Except Failure Unit) :=
  let read {α : Type} (codec : Codec α) (isRight : α → Bool := fun _ => true) : Option (Except Failure Unit) :=
    some (parseAs codec data >>= fun own => if isRight own then .ok () else .error .illegal_parameter)
  match place, type with
  | "CR", .signature_algorithms | "CR", .signature_algorithms_cert => read SignatureSchemeList.codec
  | "CR", .certificate_authorities => read CertificateAuthoritiesExtension.codec
  -- "Any given OID MUST NOT appear more than once in the filters list" (RFC 9846, 4.3.5).
  | "CR", .oid_filters => read OIDFilterExtension.codec fun own =>
    let types := own.filters.map (·.certificate_extension_oid)
    types.all (types.count · = 1)
  -- "an empty "status_request" extension in its CertificateRequest message" (RFC 9846, 4.5.1.1); the same for timestamps.
  | "CR", .status_request | "CR", .signed_certificate_timestamp => read Codec.nothing
  | "CR", .compress_certificate => read CertificateCompressionAlgorithms.codec
  | "CR", .trust_anchors => read RequestedTrustAnchorList.codec
  | "CT", .status_request => read Tls.CertificateStatus.codec
  | "CT", .signed_certificate_timestamp => read Ct.SignedCertificateTimestampList.codec
  | "CT", .trust_anchors => read Codec.nothing
  -- That the server has gone by the name it says without a word: the extension is empty (RFC 6066, 3).
  | "EE", .server_name => read Codec.nothing
  | "EE", .application_layer_protocol_negotiation => read Tls.ProtocolNameList.codec
  | "EE", .supported_groups => read NamedGroupList.codec
  | "EE", .client_certificate_type | "EE", .server_certificate_type => read Tls.CertificateType.codec
  | "EE", .record_size_limit => read Tls.RecordSizeLimit.codec
  | "EE", .max_fragment_length => read Tls.MaxFragmentLength.codec
  | "EE", .use_srtp => read Tls.UseSRTPData.codec
  | "EE", .trust_anchors => read AvailableTrustAnchorList.codec
  | "EE", .early_data => read (EarlyDataIndication.codec .encrypted_extensions)
  | "EE", .encrypted_client_hello => read Ech.ECHEncryptedExtensions.codec
  | "HRR", .encrypted_client_hello => read Ech.ECHHelloRetryRequest.codec
  | "NST", .early_data => read (EarlyDataIndication.codec .new_session_ticket)
  | _, _ => none

/-- Whether no extension is there twice: "There MUST NOT be more than one extension of the same type in a given extension block"
(RFC 9846, 4.3). -/
def isEachOnce (all : List Tls.Extension) : Bool :=
  let types := all.map (·.extension_type)
  types.all fun type => types.count type = 1

/-- Whether an extension may stand in a message, by the table (`placesOf`). One that nobody here knows may stand in any. -/
def mayStand (place : String) (type : Tls.ExtensionType) : Bool :=
  (placesOf type).all (·.contains place)

/-- Whether extensions that somebody else has made may go out in a message of ours: each may stand there, no type comes twice, and none is one of those that are made here. [RFC 9846: 4.3/20, 26] -/
def mayGoOut (place : String) (made : List Tls.ExtensionType) (others : List Tls.Extension) : Bool :=
  isEachOnce others && others.all fun one => mayStand place one.extension_type && !made.contains one.extension_type

/-- Whether the extensions of a message may be there. In an answer each has been asked for: "Upon receiving such an extension,
an endpoint MUST abort the handshake with an "unsupported_extension" alert", but for `cookie` in a HelloRetryRequest, and one of
nobody never comes back, for "the client MUST fail the connection" there (RFC 8701, 3.1); and "[i]f an implementation receives
an extension which it recognizes and which is not specified for the message in which it appears, it MUST abort the handshake
with an "illegal_parameter" alert" (RFC 9846, 4.3). `asked` is `none` where the server asks or tells: in a CertificateRequest
and a NewSessionTicket "[c]lients MUST ignore unrecognized extensions" (RFC 9846, 4.4.2 and 4.7.1). What is in each is read
here, also where nobody looks at it later: "receivers MUST abort the handshake with a "decode_error" alert if there is data left
over after parsing the structure" (RFC 9846, 4.3). -/
def checkExtensions (place : String) (asked : Option (List Tls.ExtensionType)) (all : List Tls.Extension) :
  Except Failure Unit := do
  if !isEachOnce all then throw .illegal_parameter
  for own in all do
    let type := own.extension_type
    if let some asked := asked then
      if (!asked.contains type || Tls.isGrease type.value) && !(place == "HRR" && type == .cookie) then
        throw .unsupported_extension
    if let some places := placesOf type then
      if !places.contains place then throw .illegal_parameter
    if let some value := valueOf? place type own.extension_data then value

/-- How many bytes a protected record has at most with its type and its padding, for what we send and for what we get, by what
was asked for and what the server's EncryptedExtensions answer; 2^14 + 1 for both when they say nothing (RFC 9846, 5.4).

* `record_size_limit` is what each side takes: "an endpoint MUST NOT generate a protected record with plaintext that is larger
  than the RecordSizeLimit value it receives from its peer", nor may a value be below 64, "and generate an "illegal_parameter"
  alert" for one that is (RFC 8449, 4).
* `max_fragment_length` is one length for both, 2^9 to 2^12 bytes, and the one that was asked for: "if a client receives a
  maximum fragment length negotiation response that differs from the length it requested, it MUST also abort the handshake with
  an "illegal_parameter" alert" (RFC 6066, 4). The type and the padding are in it: "If the maximum fragment length is reduced
  […] then the reduced limit applies to the full plaintext, including the content type and padding" (RFC 9846, 5.4).
* "A client MUST treat receipt of both "max_fragment_length" and "record_size_limit" as a fatal error" (RFC 8449, 5). -/
def recordLimits (asked answered : List Tls.Extension) : Except Failure (Nat × Nat) := do
  let most := largestContent + 1
  match extension? .max_fragment_length answered, extension? .record_size_limit answered with
  | none, none => return (most, most)
  | some _, some _ => throw .illegal_parameter
  | some data, none =>
    if extension? .max_fragment_length asked != some data then throw .illegal_parameter
    let length := 2 ^ (8 + (← parseAs Tls.MaxFragmentLength.codec data).value)
    return (min length most, min length most)
  | none, some data =>
    let theirs ← parseAs Tls.RecordSizeLimit.codec data
    if theirs < 64 then throw .illegal_parameter
    let ours := (extension? .record_size_limit asked).bind fun data => (Tls.RecordSizeLimit.codec.parse data).toOption
    return (min theirs most, min (ours.getD most) most)

/-! ## What is offered -/

/-- What a client offers, each list "in descending order of client preference" (RFC 9846, 4.2.2). The values here are what every
client of RFC 9846, 9.1 can do; a browser's are for its profile. -/
structure Offer where
  /-- What carries the handshake. -/
  carrier : Carrier := .records
  /-- The versions of `supported_versions`: "minimally 0x0304, but if previous versions of TLS are allowed to be negotiated,
  they MUST be present as well" (RFC 9846, 4.3.1). -/
  versions : List ProtocolVersion := [0x0304]
  suites : List Tls.CipherSuite := [.TLS_AES_128_GCM_SHA256, .TLS_AES_256_GCM_SHA384, .TLS_CHACHA20_POLY1305_SHA256]
  /-- "the named groups which the client supports for key exchange" (RFC 9846, 4.3.7). -/
  groups : List Tls.NamedGroup := [.x25519, .secp256r1, .secp384r1]
  /-- The groups for which it sends a share at once: they "MAY be a non-contiguous subset of the "supported_groups" extension",
  or none "to request group selection from the server, at the cost of an additional round trip" (RFC 9846, 4.3.8). -/
  shares : List Tls.NamedGroup := [.x25519]
  /-- The schemes for `CertificateVerify`, and for certificates where `certificateSchemes` says nothing else (RFC 9846,
  4.3.3). -/
  schemes : List Tls.SignatureScheme :=
    [.ecdsa_secp256r1_sha256, .rsa_pss_rsae_sha256, .rsa_pkcs1_sha256, .ecdsa_secp384r1_sha384,
    .rsa_pss_rsae_sha384, .rsa_pkcs1_sha384, .rsa_pss_rsae_sha512, .rsa_pkcs1_sha512]
  certificateSchemes : Option (List Tls.SignatureScheme) := none
  /-- The name of the server, where it has one: "clients SHOULD send this extension when the server is identified by name" (RFC
  9846, 4.5.1.2). -/
  serverName : Option Bytes := none
  /-- The protocols of ALPN, the preferred one first. -/
  protocols : List Bytes := []
  /-- "the key exchange modes that may be used with PSKs" (RFC 9846, 4.2.1). -/
  pskModes : List Tls.PskKeyExchangeMode := [.psk_dhe_ke]
  /-- "to indicate that a client is willing to perform post-handshake authentication" (RFC 9846, 4.3.6). -/
  takesLaterRequests : Bool := false
  /-- Other extensions, as they stand. Whoever gives one here does what it says, for a client "MUST support all non-GREASE
  [RFC8701] parameters advertised in it" (RFC 9846, 9.3), and gets the answers in `Output`. -/
  others : List Tls.Extension := []
  /-- In which order they stand: "the extensions MAY appear in any order, with the exception of "pre_shared_key"" (RFC 9846,
  4.3). Those that it does not name come behind the others. -/
  order : List Tls.ExtensionType := []
  /-- The compatibility mode of RFC 9846, E.4: "The client always provides a non-empty session ID", and a `change_cipher_spec`
  goes out. -/
  isCompatible : Bool := true
  /-- A ClientHello of 256 to 511 bytes gets the extension `padding`, so that it has 512, "because at least one TLS
  implementation is known to hang the connection when such a ClientHello record is received" (RFC 7685, 4). -/
  isPadded : Bool := false
  /-- What the server has to answer, each with the alert for when it does not: "In the event that a client requests additional
  functionality using extensions and this functionality is not supplied by the server, the client MAY abort the handshake" (RFC
  9846, 4.2.2). QUIC needs its transport parameters and a protocol (RFC 9001, 8.1 and 8.2). -/
  needed : List (Tls.ExtensionType × Failure) := []
  /-- It is another handshake of a connection of TLS 1.2: a client that gets TLS 1.3 then "MUST abort the handshake with a
  "protocol_version" alert" (RFC 9846, 4.2.3). -/
  isRenegotiation : Bool := false
  /-- How long a handshake message can be, compressed or not: 2^24 - 1 bytes by its length (RFC 9846, 4), "and implementations
  MAY impose a limit that is lower than that; in both cases, they MUST apply the same limit as if no compression were used" (RFC
  8879, 5). -/
  mostMessage : Nat := 2 ^ 24 - 1
  /-- How many bits an RSA key of the server has at least and at most: "Applications SHOULD also enforce minimum and maximum key
  sizes" (RFC 9846, C.2). -/
  keySizes : Nat × Nat := (2048, 16384)
deriving DecidableEq, Repr

/-- The schemes for signatures in certificates: "If no "signature_algorithms_cert" extension is present, then the
"signature_algorithms" extension also applies to signatures appearing in certificates" (RFC 9846, 4.3.3). -/
def Offer.inCertificates (own : Offer) : List Tls.SignatureScheme :=
  own.certificateSchemes.getD own.schemes

/-- The types in `client_certificate_type` or `server_certificate_type` of an offer: one byte for each, behind a length of one
byte (RFC 7250, 3). None when the extension is not there. -/
def Offer.certificateTypes (own : Offer) (type : Tls.ExtensionType) : List Tls.CertificateType :=
  ((extension? type own.others).bind fun data =>
    (((Whole.many Tls.CertificateType.codec).counted 1 1 255).parse data).toOption).getD []

/-- All that is random in what a client sends. "TLS requires a cryptographically secure pseudorandom number generator" (RFC
9846, C.1): who gives these bytes has one, and gives other ones for each connection. [RFC 10024: 6/14] -/
structure Chance where
  /-- "32 bytes generated by a secure random number generator" (RFC 9846, 4.2.2). -/
  random : Bytes
  /-- 32 bytes of which nobody can guess the next ones: "This value need not be random but SHOULD be unpredictable" (RFC 9846,
  4.2.2). Or the session of an older version: "A client which has a cached session ID set by a pre-TLS 1.3 server SHOULD set
  this field to that value". -/
  session : Bytes := .empty
  /-- What the share of each group is made from, `randomSize` bytes. -/
  share : Tls.NamedGroup → Bytes := fun _ => .empty
  /-- The same for the share that a HelloRetryRequest asks for. -/
  later : Tls.NamedGroup → Bytes := fun _ => .empty

/-- Whether these may stand in `signature_algorithms`: each is one that is here or a value of nobody, so that none has MD5, SHA-224 or DSA, and SHA-1 only
behind all others: "Clients offering these values MUST list them as the lowest priority" (RFC 9846, 4.3.3). What a server asks for in a certificate has the same rules (`Wish.isValid`, and
`Net.Tls12.Wish.request?`), for of such old pairs the text says: "They MUST NOT be offered or negotiated by any implementation. In particular, MD5 [SLOTH], SHA-224, and DSA MUST NOT be used" (RFC 9846, 4.3.3). [RFC 9846: C.3/10] -/
def areSchemes (all : List Tls.SignatureScheme) : Bool :=
  let isOld (scheme : Tls.SignatureScheme) : Bool := [.rsa_pkcs1_sha1, .ecdsa_sha1].contains scheme
  all.all (fun scheme => (Tls.algorithm? scheme).isSome || Tls.isGrease scheme.value) && !(all.dropWhile (!isOld ·)).any (!isOld ·)

/-- The name of a suite, empty for a number without one. -/
def suiteName (suite : Tls.CipherSuite) : String :=
  (Tls.CipherSuite.names.lookup suite.value).getD ""

/-- Whether a suite is too weak for every version, by its name: one with RC4, for "Implementations MUST NOT offer or negotiate RC4 cipher suites for any version of TLS for any reason" (RFC 9846, E.5), or one that only
authenticates, for "Ciphers with a strength less than 112 bits MUST NOT be offered or negotiated for any version of TLS for any reason" (RFC 9846, E.5). Those with single DES and those for export have no name here, since TLS 1.2
has them no more: "Removed IDEA and DES cipher suites" (see RFC 5246, 1.2). So nobody can offer them, and no server chooses them. -/
def isWeak (suite : Tls.CipherSuite) : Bool :=
  ["RC4", "NULL"].any fun part => ((suiteName suite).splitOn part).length > 1

/-- Whether a suite of TLS 1.2 has a new key for each connection and an AEAD, by its name. -/
def isStrong (suite : Tls.CipherSuite) : Bool :=
  ((suiteName suite).startsWith "TLS_ECDHE_" || (suiteName suite).startsWith "TLS_DHE_") &&
    ["_GCM_", "_CCM", "_POLY1305_"].any fun part => ((suiteName suite).splitOn part).length > 1

/-- Suites of TLS 1.2 in the order in which they are preferred: "Implementations negotiating the use of older versions of TLS SHOULD prefer forward secret and AEAD cipher suites, when available" (RFC 9846, E.5). Among those, and
among the others, they stay as they were. -/
def strongFirst (suites : List Tls.CipherSuite) : List Tls.CipherSuite :=
  suites.filter isStrong ++ suites.filter (!isStrong ·)

/-- Whether an offer keeps the rules of the text:

* "The "named_group_list" MUST NOT contain any duplicate entries" (RFC 9846, 4.3.7), no group of older versions stands there
  (RFC 9846, B.3.1.4), and each is one that is here or a value of nobody (RFC 8701): "A client sending a ClientHello MUST
  support all non-GREASE [RFC8701] parameters advertised in it" (RFC 9846, 9.3).
* The shares are for some of these groups "and MUST appear in the same order", one for each (RFC 9846, 4.3.8).
* The schemes of signatures are those that may stand there (`areSchemes`).
* Without a pre-shared key there are `signature_algorithms` and `supported_groups`, and one of `supported_groups` and
  `key_share` brings the other (RFC 9846, 9.2).
* Each suite is one that is here, or a value of nobody, and it is for a version that is offered: "A client sending a ClientHello MUST support all non-GREASE
  [RFC8701] parameters advertised in it" (RFC 9846, 9.3). `TLS_EMPTY_RENEGOTIATION_INFO_SCSV` is a signal and no suite. None is too weak (`isWeak`), and those for TLS 1.2 stand as `strongFirst` has them. No version is older than TLS 1.2:
  SSL 2.0 and 3.0, TLS 1.0 and 1.1 "MUST NOT be negotiated for any reason" (RFC 9846, E.5).
* The modes for pre-shared keys are the two of the text or values of nobody, which are other ones there (RFC 8701, 2). Types of
  certificates are X.509 and raw keys: "The OpenPGP certificate type [RFC6091] MUST NOT be used with TLS 1.3" (RFC 9846, 4.5.1).
* Those in `others` may stand in a ClientHello, once each, and none is made here (`mayGoOut`): so there is no cookie, for "[c]lients MUST NOT use cookies in
  their initial ClientHello in subsequent connections" (RFC 9846, 4.3.2). `truncated_hmac` never stands there (RFC 9846, E.5),
  and `trusted_ca_keys`, which "is not used in TLS 1.3", only where TLS 1.2 is offered (RFC 9846, 4.3.4). Compressions of
  certificates are those that are here. A `record_size_limit` is one of 64 to 2^14 + 1 bytes: "Endpoints MUST NOT send a
  "record_size_limit" extension with a value smaller than 64" (RFC 8449, 4), and `max_fragment_length` one of its four.
* The compatibility mode is for records only (RFC 9001, 8.4; RFC 9147, 5). -/
def Offer.isValid (own : Offer) : Bool :=
  let (new, old) := (own.carrier.version13, own.carrier.version12)
  let isGrease := Tls.isGrease
  let isOnce (all : List Tls.NamedGroup) : Bool := all.all fun group => all.count group = 1
  let made : List Tls.ExtensionType :=
    [.supported_versions, .supported_groups, .key_share, .signature_algorithms, .signature_algorithms_cert,
    .server_name, .application_layer_protocol_negotiation, .psk_key_exchange_modes, .post_handshake_auth, .cookie, .early_data,
      .pre_shared_key,
    .padding, .truncated_hmac]
  let isMode (mode : Tls.PskKeyExchangeMode) : Bool := [.psk_ke, .psk_dhe_ke].contains mode || mode.value % 31 = 11
  let areTypes (type : Tls.ExtensionType) : Bool := (extension? type own.others).isNone ||
    !(own.certificateTypes type).isEmpty && (own.certificateTypes type).all [.X509, .RawPublicKey].contains
  let isOfOld (suite : Tls.CipherSuite) : Bool := (Tls12.Suite.of suite).isSome
  let isKnown (suite : Tls.CipherSuite) : Bool :=
    isGrease suite.value || own.versions.contains new && (Suite.of suite own.carrier).isSome ||
      own.versions.contains old && (isOfOld suite || suite == .TLS_EMPTY_RENEGOTIATION_INFO_SCSV)
  let olders := own.suites.filter isOfOld
  let compressions := ((extension? .compress_certificate own.others).bind fun data =>
    (CertificateCompressionAlgorithms.codec.parse data).toOption).elim [] (·.algorithms)
  let isLimit (type : Tls.ExtensionType) (first last : Nat) : Bool := (extension? type own.others).all fun data =>
    data.size = (if last < 256 then 1 else 2) && first ≤ toNatBE data && toNatBE data ≤ last
  (own.carrier == .records || !own.isCompatible) &&
    isLimit .record_size_limit 64 (largestContent + 1) && isLimit .max_fragment_length 1 4 &&
    compressions.all (fun algorithm => [.zlib, .brotli, .zstd].contains algorithm || isGrease algorithm.value) &&
    (own.versions.contains old || (extension? .trusted_ca_keys own.others).isNone) &&
    own.suites.all isKnown && olders == strongFirst olders &&
    own.pskModes.all isMode && areTypes .server_certificate_type && areTypes .client_certificate_type &&
  !own.versions.isEmpty && own.versions.all (fun version => version = new || version = old || isGrease version) &&
    isOnce own.groups && own.groups.all (fun group => isGroup group || isGrease group.value) &&
    own.shares.isSublist own.groups &&
    !own.schemes.isEmpty && !own.groups.isEmpty && areSchemes own.schemes && own.certificateSchemes.all areSchemes &&
    !own.suites.isEmpty && own.suites.all (fun suite => !isWeak suite) &&
    mayGoOut "CH" made own.others

/-- What somebody can ask for in an offer that no text here lets one have, for who has to say why there is none. -/
inductive Refusal where
  /-- A version before TLS 1.2: "TLS 1.0 MUST NOT be used" (RFC 8996, 4), and "TLS 1.1 MUST NOT be used" (RFC 8996, 5); and SSL. -/
  | oldVersion
  /-- A suite of those that "[i]mplementations MUST NOT negotiate" (RFC 9325, 4.1): one that encrypts nothing, or one with RC4. Those
  with a key that is too short have no name in the texts of TLS 1.2, so they are numbers that nobody knows here. -/
  | weakSuite
  /-- A suite whose server has a key for DSA: "MD5 [SLOTH], SHA-224, and DSA MUST NOT be used" (RFC 9846, 4.3.3). -/
  | oldKey
deriving DecidableEq, Repr

/-- Why an offer is none, where it asks for one of these. -/
def Offer.refusal? (own : Offer) : Option Refusal :=
  let isOld (version : ProtocolVersion) : Bool := !Tls.isGrease version && if own.carrier == .datagrams then 0xfefd < version
    else version < 0x0303
  let isOfDsa (suite : Tls.CipherSuite) : Bool := ((suiteName suite).splitOn "_").contains "DSS"
  if own.versions.any isOld then some .oldVersion else if own.suites.any isWeak then some .weakSuite
  else if own.suites.any isOfDsa then some .oldKey else none

/-- A place of a ClientHello where a client can put a value of nobody (RFC 8701, 3.1). -/
inductive Place where
  /-- In front of the cipher suites. -/
  | suite
  /-- In front of the groups, and of their shares. -/
  | group
  /-- In front of the versions. -/
  | version
  /-- In front of the schemes of signatures. -/
  | scheme
  /-- In front of the modes for pre-shared keys. -/
  | mode
  /-- In front of the protocols. -/
  | protocol
  /-- An extension without a value, in front of all others. -/
  | first
  /-- One of one byte, behind them. -/
  | last
deriving DecidableEq, Repr

/-- An offer with values of nobody at some places, each made from a random byte of its own: "Implementations advertising GREASE
values SHOULD select them at random" (RFC 8701, 5). Their places are always the same, for "[i]mplementations SHOULD balance
diversity in GREASE advertisements with determinism" (RFC 8701, 5): a server that a place is too much for then fails each time.
Two extensions never have the same value: "Implementations sending multiple GREASE extensions in a single block must therefore
ensure the same value is not selected twice" (RFC 8701, 5). A value goes only into an extension that is sent without it too: "A
client MAY select one or more GREASE ALPN identifiers and advertise them in the "application_layer_protocol_negotiation"
extension, if sent" (RFC 8701, 3.1), for a server refuses one that has no other protocol. Nothing takes them out again, so another
try has them too (`Client.withoutEarly`): "Implementations SHOULD NOT retry with GREASE disabled on connection failure" (RFC
8701, 7). Chromium has `suite`, `group`, `version`, `scheme`, `first` and
`last`. -/
def Offer.greased (own : Offer) (places : List (Place × UInt8)) : Offer :=
  let of (place : Place) (make : Nat → Offer → Offer) (own : Offer) : Offer :=
    (places.lookup place).elim own fun byte => make (Tls.grease byte) own
  let other (value : Nat) (own : Offer) : Nat :=
    if own.others.any (·.extension_type.value = value) then Tls.grease ((value % 256).toUInt8 ^^^ 0x10) else value
  let isNew := own.versions.contains own.carrier.version13
  let front {α : Type} (value : α) (all : List α) (isSent : Bool := !all.isEmpty) : List α := if isSent then value :: all else all
  of .suite (fun value own => { own with suites := front ⟨value⟩ own.suites }) <|
  of .group (fun value own => { own with groups := front ⟨value⟩ own.groups, shares := front ⟨value⟩ own.shares isNew }) <|
  of .version (fun value own => { own with versions := front value own.versions isNew }) <|
  of .scheme (fun value own => { own with schemes := front ⟨value⟩ own.schemes }) <|
  of .mode (fun value own => { own with pskModes := front ⟨11 + 31 * (value / 4096 / 2)⟩ own.pskModes }) <|
  of .protocol (fun value own => { own with protocols := front (ofNatBE 2 value) own.protocols }) <|
  of .last (fun value own => { own with others := own.others ++ [⟨⟨other value own⟩, ⟨#[0]⟩⟩] }) <|
  of .first (fun value own => { own with others := ⟨⟨value⟩, .empty⟩ :: own.others, order := ⟨value⟩ :: own.order }) own

/-! ## Pre-shared keys -/

/-- A pre-shared key, of a ticket or from outside of TLS (RFC 9846, 4.3.11), with what belongs to it: "Each PSK is associated
with a single Hash algorithm", which is that of its suite, "or default to SHA-256 if no such algorithm is defined"; and for
early data "[t]he parameters for the 0-RTT data (version, symmetric cipher suite, Application-Layer Protocol Negotiation (ALPN)
[RFC7301] protocol, etc.) are those associated with the PSK in use" (RFC 9846, 4.3.10). [RFC 9001: 4.5/5; 4.6/4] -/
structure PreShared where
  kind : PskKind := .external
  /-- "A label for a key": the ticket, or what both sides call it. -/
  identity : Bytes
  key : Bytes
  suite : Tls.CipherSuite := .TLS_AES_128_GCM_SHA256
  /-- `ticket_age_add` -/
  ageAdd : Nat := 0
  /-- `ticket_lifetime`, in seconds. -/
  lifetime : Nat := 0
  /-- How many bytes of early data the server takes with it: `max_early_data_size`. -/
  mostEarly : Nat := 0
  protocol : Option Bytes := none
  /-- "Clients, however, SHOULD store the SNI with the PSK to fulfill the requirements of Section 4.7.1" (RFC 9846, 4.3.11). -/
  serverName : Option Bytes := none
  /-- When the server has signed with its certificate for the last time, in milliseconds: tickets of a resumed connection have
  the time of the one before. -/
  signedAt : Nat := 0
deriving DecidableEq, Repr

/-- The hash that belongs to it. -/
def PreShared.hash? (own : PreShared) (carrier : Carrier := .records) : Option Kdf :=
  (Suite.of own.suite carrier).map (·.hash)

/-- Whether a key belongs to the hash of a suite. The hashes of TLS 1.3 have different lengths. -/
def PreShared.isFor (own : PreShared) (hash : Kdf) : Bool :=
  own.hash?.any (·.outputSize = hash.outputSize)

/-- Whether a ticket can still be used when it is `age` milliseconds old: "Clients MUST NOT attempt to use tickets which have
ages greater than the "ticket_lifetime" value which was provided with the ticket" (RFC 9846, 4.3.11.1), nor "for longer than 7
days after issuance, regardless of the ticket_lifetime", and one with a lifetime of zero "should be discarded immediately" (RFC
9846, 4.7.1). A key from outside has no age. [RFC 9001: 4.6/8] -/
def PreShared.isAlive (own : PreShared) (age : Nat) : Bool :=
  own.kind == .external || own.lifetime != 0 && age ≤ 1000 * min own.lifetime 604800

/-- Whether a ticket can be used for a server by its name: "Clients MUST only resume if the new SNI value is valid for the
server certificate presented in the original session, and SHOULD only resume if the SNI value matches the one used in the
original session" (RFC 9846, 4.7.1). `isNamed` says that the certificate of that session names the server, and `isAllowed` that
the server has said by other means that it takes a ticket for another name of it. -/
def PreShared.isForServer (own : PreShared) (serverName : Option Bytes) (isNamed isAllowed : Bool) : Bool :=
  own.kind == .external || isNamed && (own.serverName == serverName || isAllowed)

/-- `obfuscated_ticket_age`: "taking the age in milliseconds and adding the "ticket_age_add" value that was included with the
ticket […], modulo 2^32" (RFC 9846, 4.3.11.1). "For identities established externally, an obfuscated_ticket_age of 0 SHOULD be
used" (RFC 9846, 4.3.11). -/
def PreShared.obfuscatedAge (own : PreShared) (age : Nat) : Nat :=
  if own.kind == .external then 0 else (age + own.ageAdd) % 2 ^ 32

/-- The tickets that a client keeps, each with when it came, in milliseconds, and the best one for a server, which is taken out:
"Clients SHOULD NOT reuse a ticket for multiple connections" (RFC 9846, C.4). Its age "is the time since the receipt of the
NewSessionTicket message" (RFC 9846, 4.3.11.1). `isFor` says whether a ticket may be used now, by its server and by who asks:
"Client applications SHOULD NOT offer tickets across connections that are meant to be uncorrelated" (RFC 9846, C.4). Tickets
that go from one connection to the next do not live for ever: "It is RECOMMENDED that implementations place limits on the total
lifetime of such keying material", by "the time since the peer's online CertificateVerify signature" (RFC 9846, 4.7.1), which is
`most` milliseconds here. -/
def takeTicket (all : List (PreShared × Nat)) (now : Nat) (isFor : PreShared → Bool) (most : Nat := 604800000) :
    Option (PreShared × Nat) × List (PreShared × Nat) :=
  let alive := all.filter fun (own, came) => own.isAlive (now - came) && now - own.signedAt ≤ most
  match alive.reverse.find? fun (own, _) => isFor own with
  | none => (none, alive)
  | some (own, came) => (some (own, now - came), alive.erase (own, came))

/-- Without the tickets of a connection that failed: "Servers and clients MUST forget the secret values and keys established in
failed connections, with the exception of the PSKs associated with session tickets, which SHOULD be discarded if possible" (RFC
9846, 6). -/
def dropTickets (all : List (PreShared × Nat)) (failed : List PreShared) : List (PreShared × Nat) :=
  all.filter fun (own, _) => !failed.contains own

/-! ## The message -/

/-- What changes between a first and a second ClientHello. -/
structure Parts where
  shares : List KeyShareEntry
  cookie : Option Bytes := none
  hasEarly : Bool := false

/-- The extensions of a ClientHello in their order, but for `pre_shared_key`: "The "pre_shared_key" extension MUST be the last
extension in the ClientHello" (RFC 9846, 4.3.11). -/
def Offer.extensions (own : Offer) (parts : Parts) : Option (List Tls.Extension) := do
  let when_ (is : Bool) (one : Option Tls.Extension) : Option (List Tls.Extension) := if is then one.map ([·]) else some []
  let name (host : Bytes) : Option Tls.Extension :=
    extensionOf .server_name Tls.ServerNameList.codec { server_name_list :=
                                                        [{ name_type := .host_name, name := .host_name host }] }
  let isNew := own.versions.contains own.carrier.version13
  let made := [
    ← own.serverName.elim (some []) fun host => (name host).map ([·]),
    ← when_ true (extensionOf .supported_groups NamedGroupList.codec { named_group_list := own.groups }),
    ← when_ isNew (extensionOf .key_share KeyShareClientHello.codec { client_shares := parts.shares }),
    ← when_ isNew (extensionOf .supported_versions (SupportedVersions.codec .client_hello) (.client_hello own.versions)),
    ← when_ true (extensionOf .signature_algorithms SignatureSchemeList.codec { supported_signature_algorithms :=
                                                                                own.schemes }),
    ← own.certificateSchemes.elim (some []) fun all =>
      when_ true (extensionOf .signature_algorithms_cert SignatureSchemeList.codec { supported_signature_algorithms := all }),
    ← when_ (!own.protocols.isEmpty) (extensionOf .application_layer_protocol_negotiation Tls.ProtocolNameList.codec
      { protocol_name_list := own.protocols }),
    ← when_ (isNew && !own.pskModes.isEmpty) (extensionOf .psk_key_exchange_modes PskKeyExchangeModes.codec { ke_modes :=
                                                                                                              own.pskModes }),
    ← when_ own.takesLaterRequests (extensionOf .post_handshake_auth PostHandshakeAuth.codec {}),
    ← when_ parts.hasEarly (extensionOf .early_data (EarlyDataIndication.codec .client_hello) (.client_hello {})),
    ← parts.cookie.elim (some []) fun cookie => when_ true (extensionOf .cookie Cookie.codec { cookie }),
    own.others]
  let all := made.flatten
  -- One that `order` names twice still stands there once.
  return own.order.eraseDups.flatMap (fun type => all.filter (·.extension_type == type)) ++
    all.filter fun one => !own.order.contains one.extension_type

/-- Whether the ClientHello has the groups. TLS 1.3 needs them (RFC 9846, 9.2). Before it they are for the suites over elliptic
curves: "The client MUST NOT include these extensions in the ClientHello message if it does not propose any ECC cipher suites"
(RFC 8422, 4). So a client that offers DHE alone does not say which finite fields it has, though it "can advertise its
capabilities" there (RFC 7919, 3). -/
def Offer.sendsGroups (own : Offer) : Bool :=
  let parts := own.suites.flatMap fun suite => ((Tls.CipherSuite.names.lookup suite.value).getD "").splitOn "_"
  own.versions.contains own.carrier.version13 || ["ECDHE", "ECDH"].any parts.contains

/-- Extensions whose answer changes what comes behind it, in a way that nobody here follows: `status_request_v2`, behind which a
server sends the responses for all of its certificates in one message. Neither Chromium nor Firefox asks for it (`Net.Test.Browsers`),
nor does Node. -/
def notFollowed : List Tls.ExtensionType :=
  [Tls.ExtensionType.mk 17]

/-- The ClientHello of an offer without its keys (RFC 9846, 4.2.2): `legacy_version` is 0x0303, and the one compression method
is 0. The groups are there only where they mean something (`Offer.sendsGroups`). `none` when it asks for what nobody here can do
once a server has said yes. -/
def Offer.hello (own : Offer) (chance : Chance) (parts : Parts) : Option ClientHello := do
  guard (!own.others.any (notFollowed.contains ·.extension_type))
  let extensions ← own.extensions parts
  return { random := chance.random, legacy_session_id := chance.session, cipher_suites := own.suites,
           legacy_compression_methods := ⟨#[0]⟩,
           extensions := extensions.filter fun one => own.sendsGroups || one.extension_type != .supported_groups }

/-- The message with the binders of its keys. "Each entry in the binders list is computed as an HMAC over a transcript hash […]
containing a partial ClientHello up to and including the PreSharedKeyExtension.identities field", where "[t]he length fields for
the message […] are all set as if binders of the correct lengths were present"; it "is computed in the same way as the Finished
message (Section 4.5.3) but with the BaseKey being the binder_key derived via the key schedule from the corresponding PSK" (RFC
9846, 4.3.11.2). `before` are the messages in front of a second ClientHello: "If the handshake includes a HelloRetryRequest, the
initial ClientHello and HelloRetryRequest are included in the transcript along with the new ClientHello." -/
def ClientHello.bound (own : ClientHello) (carrier : Carrier) (psks : List (PreShared × Nat)) (before : List Bytes) :
  Option Bytes := do
  if psks.isEmpty then return ← carrier.writeHello own
  let hashes ← psks.mapM (·.1.hash? carrier)
  let identities := psks.map fun (psk, age) =>
    { identity := psk.identity, obfuscated_ticket_age := psk.obfuscatedAge age : PskIdentity }
  let with_ (binders : List Bytes) : Option Bytes := do
    let last ← extensionOf .pre_shared_key (PreSharedKeyExtension.codec .client_hello) (.client_hello { identities, binders })
    carrier.writeHello { own with extensions := own.extensions ++ [last] }
  let whole ← with_ (hashes.map zeros)
  let truncated := whole.extract 0 (whole.size - (2 + (hashes.map fun hash => 1 + hash.outputSize).sum))
  let binders ← (psks.zip hashes).mapM fun ((psk, _), hash) => do
    let key ← binderKey hash (earlySecret hash (some psk.key)) psk.kind
    verifyData hash key (transcriptHash hash (before ++ [truncated]))
  with_ binders

/-- The same, and with `padding` where the message would have 256 to 511 bytes: "an extension" takes at least four, and that one
stands before `pre_shared_key` (RFC 7685, 4). It comes with the ClientHello as it went out, whose extensions a server can
answer. -/
def ClientHello.message (own : ClientHello) (offer : Offer) (psks : List (PreShared × Nat)) (before : List Bytes := []) :
    Option (ClientHello × Bytes) := do
  let message ← own.bound offer.carrier psks before
  if !offer.isPadded || message.size < 256 || 512 ≤ message.size then return (own, message)
  let padding : Tls.Extension := { extension_type := .padding, extension_data := ⟨Array.replicate (512 - message.size - 4) 0⟩ }
  let own := { own with extensions := own.extensions ++ [padding] }
  return (own, ← own.bound offer.carrier psks before)

end Net.Tls13
