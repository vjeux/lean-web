import Net.Tls.Client
import Net.Tls.Records12

/-!
# The parts of a handshake of TLS 1.2

What a client keeps of a session, what the extensions of a ServerHello may say, how the two sides agree on a secret, and which
signatures and certificates go with a cipher suite (RFC 5246, 7.4; RFC 5077; RFC 7627; RFC 8422). Who takes which message when
is in `Net.Tls.Client12`.
-/

namespace Net.Tls12

open Crypto
open Net.Tls13 (Failure Offer Subject parseAs extension?)

/-! ## Sessions -/

/-- What a client keeps of a session, to begin others with it (RFC 5246, 7): "Many connections can be instantiated using the
same session through the resumption feature of the TLS Handshake Protocol." -/
structure Session where
  /-- "An arbitrary byte sequence chosen by the server to identify an active or resumable session state." Empty for one that
  only its ticket names. -/
  id : Bytes := .empty
  /-- The ticket of a server that keeps nothing itself (RFC 5077, 3.3). -/
  ticket : Option Bytes := none
  suite : Tls.CipherSuite
  master : Bytes
  /-- Whether the master secret is the extended one: peers "need to differentiate between sessions that use legacy and extended
  master secrets by adding a flag to the session state" (RFC 7627, 5.4). -/
  isExtended : Bool := false
  /-- "The client SHOULD include the same server_name extension in the session resumption request as it did in the full
  handshake that established the session" (RFC 6066, 3). -/
  serverName : Option Bytes := none
  /-- `ticket_lifetime_hint`, in seconds, where "[a] value of zero is reserved to indicate that the lifetime of the ticket is
  unspecified" (RFC 5077, 3.3). -/
  lifetime : Nat := 0
  /-- `max_fragment_length`, where it was agreed: "The negotiated length applies for the duration of the session including
  session resumptions" (RFC 6066, 4). -/
  fragment : Option Nat := none
  /-- The certificates of the server, X.509, its own first: "This element of the state may be null" (RFC 5246, 7). -/
  chain : List Bytes := []
deriving DecidableEq

/-- Whether a session can still be used after `age` milliseconds: "An upper limit of 24 hours is suggested for session ID
lifetimes, since an attacker who obtains a master_secret may be able to impersonate the compromised party until the
corresponding session ID is retired" (RFC 5246, F.1.4); a ticket goes "when the time expires" (RFC 5077, 3.3), and its server
may know it for longer than a day. A session with the older master secret is not offered: "The client SHOULD NOT offer an
abbreviated handshake to resume a session that does not use an extended master secret" (RFC 7627, 5.3). -/
def Session.isAlive (own : Session) (age : Nat) (most : Nat := 86400000) : Bool :=
  own.isExtended && if own.ticket.isSome && own.lifetime != 0 then age ≤ 1000 * own.lifetime else age ≤ most

/-! ## The extensions of a ServerHello -/

/-- The extensions that a ServerHello of TLS 1.2 can have here, each with how it is written. All of them are empty but the
timestamps, the point formats, ALPN, the two limits of records, the binding of a renegotiation, and what SRTP uses. -/
def valueOf? (type : Tls.ExtensionType) (data : Bytes) : Option (Except Failure Unit) :=
  let read {α : Type} (codec : Codec α) (isRight : α → Bool := fun _ => true) : Option (Except Failure Unit) :=
    some (parseAs codec data >>= fun own => if isRight own then .ok () else .error .illegal_parameter)
  match type with
  -- "The "extension_data" field of this extension SHALL be empty" (RFC 6066, 3); and "with empty "extension_data"" (RFC 6066,
  -- 8).
  | .server_name | .status_request | .extended_master_secret | .SessionTicket => read Codec.nothing
  | .signed_certificate_timestamp => read Ct.SignedCertificateTimestampList.codec
  -- "The Supported Point Formats Extension, when used, MUST contain the value 0 (uncompressed) as one of the items in the list
  -- of point formats" (RFC 8422, 5.2).
  | .ec_point_formats => read ECPointFormatList.codec fun own => own.ec_point_format_list.contains .uncompressed
  | .application_layer_protocol_negotiation => read Tls.ProtocolNameList.codec
  | .record_size_limit => read Tls.RecordSizeLimit.codec
  | .max_fragment_length => read Tls.MaxFragmentLength.codec
  | .renegotiation_info => read Tls.RenegotiationInfo.codec
  | .use_srtp => read Tls.UseSRTPData.codec
  | _ => none

/-- The extensions that no ServerHello of TLS 1.2 has: "If an implementation receives an extension which it recognizes and which
is not specified for the message in which it appears, it MUST abort the handshake with an "illegal_parameter" alert" (RFC 9846,
4.3). Most of them are of TLS 1.3. Of `signature_algorithms` TLS 1.2 says so itself, "Servers MUST NOT send this extension" (RFC
5246, 7.4.1.4.1), and `supported_groups` stands in a ClientHello only: the answer to it is the curve in the ServerKeyExchange
(RFC 8422, 5.1). -/
def onlyInOthers : List Tls.ExtensionType :=
  [.signature_algorithms, .supported_groups, .key_share, .pre_shared_key, .psk_key_exchange_modes, .early_data, .cookie,
    .supported_versions, .certificate_authorities, .oid_filters, .post_handshake_auth, .signature_algorithms_cert,
    .quic_transport_parameters, .encrypted_client_hello, .ech_outer_extensions, .trust_anchors, .padding,
    .delegated_credential, .ticket_request]

/-- Whether the extensions of a ServerHello may be there: "If a client receives an extension type in ServerHello that it did not
request in the associated ClientHello, it MUST abort the handshake with an unsupported_extension fatal alert", and "[t]here MUST
NOT be more than one extension of the same type" (RFC 5246, 7.4.1.4). None of nobody comes back (RFC 8701, 3.1). A signaling
suite in the ClientHello asks for `renegotiation_info`, too: "it has the same semantics as an empty "renegotiation_info"
extension" (RFC 5746, 3.3). -/
def checkExtensions (asked : List Tls.ExtensionType) (hasSignal : Bool) (all : List Tls.Extension) : Except Failure Unit := do
  if !Tls13.isEachOnce all then throw .illegal_parameter
  for own in all do
    let type := own.extension_type
    if !asked.contains type && !(hasSignal && type == .renegotiation_info) || Tls.isGrease type.value then
      throw .unsupported_extension
    if onlyInOthers.contains type then throw .illegal_parameter
    if let some value := valueOf? type own.extension_data then value

/-! ## Signatures -/

/-- The scheme that a pair of a hash and an algorithm is. In TLS 1.2 the two bytes of a `SignatureScheme` are "a single
hash/signature pair" (RFC 5246, 7.4.1.4.1). -/
def schemeOf (own : SignatureAndHashAlgorithm) : Tls.SignatureScheme :=
  ⟨256 * own.hash.value + own.signature.value⟩

/-- And the other way. -/
def pairOf (own : Tls.SignatureScheme) : SignatureAndHashAlgorithm :=
  { hash := ⟨own.value / 256⟩, signature := ⟨own.value % 256⟩ }

/-- Whether the point of a certificate's key is written as both sides here have said that they take points, "uncompressed, as
that is the only point format still supported" (RFC 8422, 5.6): "The public key MUST use a curve and point format supported by
the client" (RFC 5246, 7.4.2), and a client's by the server (RFC 5246, 7.4.6). A key that is no point has nothing to say of
that. -/
def hasPlainPoint : Tls.PeerKey → Bool
  | .ecdsa _ point => point[0]? == some 4
  | _ => true

/-- Whether the key of a certificate goes with a suite (RFC 5246, 7.4.2; RFC 8422, 5.3): "RSA public key; the certificate MUST
allow the key to be used for encryption (the keyEncipherment bit MUST be set if the key usage extension is present)" for an
exchange with RSA; for the ephemeral ones a key that signs, "the digitalSignature bit MUST be set if the key usage extension is
present": of RSA, or "an ECDSA- or EdDSA-capable public key". The curve of such a key is one that the client has offered: "the
public key in the server's certificate MUST respect the client's choice of elliptic curves" (RFC 8422, 5.3). -/
def isForSuite (suite : Suite) (groups : List Tls.NamedGroup) (subject : Subject) : Bool :=
  match suite.exchange, suite.signature, subject.key with
  | .rsa, _, .rsa _ => subject.mayEncrypt.getD true
  | .rsa, _, _ => false
  | _, .rsa, .rsa _ | _, .rsa, .rsaPss _ _ => subject.maySign.getD true
  | _, .ecdsa, .ecdsa curve _ => groups.contains curve && hasPlainPoint subject.key && subject.maySign.getD true
  | _, .ecdsa, .ed25519 _ => subject.maySign.getD true
  | _, _, _ => false

/-- Whether a `digitally-signed` element is right: "the signature algorithm and hash algorithm MUST be a pair listed in that
extension", and "the hash and signature algorithms MUST be compatible with the key in the server's end-entity certificate" (RFC
5246, 7.4.3). "For hash algorithms without parameters (which includes SHA-1), the DigestInfo.AlgorithmIdentifier.parameters
field MUST be NULL, but implementations MUST accept both without parameters and with NULL parameters" (RFC 5246, 4.7), which
`takesAbsent` says. -/
def checkSigned (offered : List Tls.SignatureScheme) (key : Tls.PeerKey) (content : Bytes) (signed : DigitallySigned)
    (takesAbsent : Bool := true) : Except Failure Unit := do
  let scheme := schemeOf signed.algorithm
  if !offered.contains scheme || !Tls.isCompatible false scheme key then throw .illegal_parameter
  -- "A handshake cryptographic operation failed, including being unable to correctly verify a signature" (RFC 5246, 7.2.2).
  if !Tls.verify scheme key content signed.signature (takesAbsent := takesAbsent) then throw .decrypt_error

/-! ## The exchange of a secret -/

/-- All that is random in what a client sends behind the ServerHello, from whoever has "a strong and, most importantly, properly
seeded random number generator (see Appendix D.1) for generating the premaster secret (for RSA key exchange), Diffie-Hellman
private values" and the rest (RFC 5246, D.4), and new for each handshake: "Implementations SHOULD generate a
new X for each handshake when using DHE cipher suites" (RFC 5246, F.1.1.3). -/
structure Chance where
  /-- The private part for a curve, `Tls13.randomSize` bytes. -/
  share : Tls.NamedGroup → Bytes := fun _ => .empty
  /-- The exponent for a prime of so many bytes. -/
  exponent : Nat → Bytes := fun _ => .empty
  /-- "46 securely-generated random bytes" (RFC 5246, 7.4.7.1). -/
  preMaster : Bytes := .empty
  /-- So many bytes that are not 0, for the padding of RSAES-PKCS1-v1_5. -/
  padding : Nat → Bytes := fun _ => .empty

/-- A number as an `opaque` vector: "leading zero octets are not required even if the most significant bit is set" (RFC 5246,
4.4). -/
def numberBytes (n : Nat) : Bytes :=
  if n = 0 then ⟨#[0]⟩ else ofNatBE ((n.log2 + 8) / 8) n

/-- What the client sends for an exchange, and the premaster secret. -/
abbrev Agreed := ClientKeyExchange × Bytes

/-- Over an elliptic curve: "The client generates an ECDH key pair on the same curve as the server's ephemeral ECDH key and
sends its public key in the ClientKeyExchange message" (RFC 8422, 2.1), and the premaster secret is what `Tls13.agree` gives: a
point that is not on its curve gives none, and "[w]ith X25519 and X448, a receiving party MUST check whether the computed
premaster secret is the all-zero value and abort the handshake if so" (RFC 8422, 5.11). The curve is one that was offered, and
none of nobody (RFC 8701, 3.1). -/
def agreeOnCurve (groups : List Tls.NamedGroup) (chance : Chance) (params : ServerECDHParams) : Except Failure Agreed := do
  let .named_curve curve := params.curve_params.variant
  let group : Tls.NamedGroup := ⟨curve.value⟩
  -- Only one curve: no pair with ML-KEM, and no finite field, is one of TLS 1.2's exchanges.
  let isCurve := match Tls13.partsOf group with | [.curve _] | [.x25519] | [.x448] => true | _ => false
  if !groups.contains group || !isCurve then throw .illegal_parameter
  let random := chance.share group
  let some own := Tls13.offer group random | throw .internal_error
  let some secret := Tls13.agree group random params.public.point | throw .illegal_parameter
  return (.ec_diffie_hellman { ecdh_Yc := { point := own.key_exchange } }, secret)

/-- Over a finite field with the server's parameters: "the client should verify that the DH group is of suitable size as defined
by local policy. The client SHOULD also verify that the DH public exponent appears to be of adequate size" (RFC 5246, F.1.1.3),
which are at least `least` bits here and `1 < dh_Ys < dh_p - 1`: "If dh_Ys is not in this range, the client MUST terminate the
connection with a fatal handshake_failure(40) alert" (RFC 7919, 3). A group that the client has offered is good as it is, and
of another one it "MAY decide to continue the connection if the selected group is acceptable under local policy, or it MAY
decide to terminate the connection with a fatal insufficient_security(71) alert" (RFC 7919, 3); "compatible clients that accept
some custom groups from the server MUST do at least cursory checks on group size", and "MUST reject any group with |dh_p| < 768
bits" (RFC 7919, 3.1), whatever `least` says. "Leading bytes of Z that contain all zero bits are stripped
before it is used as the pre_master_secret" (RFC 5246, 8.1.2). The exponent of the client is for this handshake only (`Chance`),
so that a small subgroup says nothing of another one: "If the same DH keypair is to be used for multiple handshakes […] care
must be taken to prevent small subgroup attacks" (RFC 5246, F.1.1.3). -/
def agreeOnField (least : Nat) (offered : List Tls.NamedGroup) (chance : Chance) (params : ServerDHParams) :
    Except Failure Agreed := do
  let (p, g, theirs) := (toNatBE params.dh_p, toNatBE params.dh_g, toNatBE params.dh_Ys)
  let isOffered := offered.any fun group => Tls13.finiteFields.any fun (_, number, base, prime) => group.value = number && p = prime && g = base
  if p = 0 || p % 2 = 0 || !isOffered && p.log2 + 1 < max least 768 then throw .insufficient_security
  if !(1 < theirs && theirs < p - 1) || !(1 < g && g < p - 1) then throw .handshake_failure
  let x := toNatBE (chance.exponent ((p.log2 + 8) / 8))
  let own := Nat.powMod g x p
  -- An exponent that makes nothing of the generator is no secret: another handshake has another one.
  if own ≤ 1 then throw .internal_error
  return (.dhe_rsa (.explicit (numberBytes own)), numberBytes (Nat.powMod theirs x p))

/-- With the server's RSA key: "the client generates a 48-byte premaster secret, encrypts it using the public key from the
server's certificate, and sends the result in an encrypted premaster secret message" (RFC 5246, 7.4.7.1), with RSAES-PKCS1-v1_5
(RFC 5246, 4.7). It begins with "the version offered by the client in the ClientHello.client_version, not the version negotiated
for the connection" (RFC 5246, 7.4.7.1), which is 3.3 also where TLS 1.3 was offered. -/
def encryptSecret (chance : Chance) (key : Rsa.PublicKey) (offered : ProtocolVersion := version) : Except Failure Agreed := do
  let secret ← Tls13.sure ((PreMasterSecret.codec.write { client_version := offered, random := chance.preMaster }).toOption)
  let room := (key.n.log2 + 8) / 8
  -- 48 bytes of secret and 3 around them.
  let some encrypted := Rsa.pkcs1Encrypt key secret (chance.padding (room - 51)) | throw .internal_error
  return (.rsa { pre_master_secret := encrypted }, secret)

/-! ## The ClientHello -/

/-- The offer with `encrypt_then_mac`, which is empty, where it has a suite in CBC mode for TLS 1.2: "this only applies to standard block ciphers that have
distinct encrypt and MAC operations" (RFC 7366, 3). One that the offer has already stays where it stands. -/
def askingFirst (offer : Offer) : Offer :=
  let hasBlocks := offer.versions.contains offer.carrier.version12 && offer.suites.any fun suite => (Suite.of suite).any (·.isBlock)
  if !hasBlocks || offer.others.any (·.extension_type == .encrypt_then_mac) then offer
  else { offer with others := offer.others ++ [{ extension_type := .encrypt_then_mac, extension_data := .empty }] }

/-- The offer and the session ID of a ClientHello that TLS 1.2 can have an answer to.

* It says that it supports secure renegotiation: "The client MUST include either an empty "renegotiation_info" extension, or the
  TLS_EMPTY_RENEGOTIATION_INFO_SCSV signaling cipher suite value in the ClientHello. Including both is NOT RECOMMENDED" (RFC
  5746, 3.4).
* "In all handshakes, a client implementing this document MUST send the "extended_master_secret" extension in its ClientHello"
  (RFC 7627, 5.2).
* With suites over elliptic curves it has their point formats, which is "exactly one value: the uncompressed point format (0)"
  (RFC 8422, 5.1.2), and without such suites it has none: "The client MUST NOT include these extensions in the ClientHello
  message if it does not propose any ECC cipher suites" (RFC 8422, 4).
* Where a client takes tickets, `takesTickets`, "it MUST include a zero-length ticket in the SessionTicket extension", or the
  ticket of the session that it offers (RFC 5077, 3.2). Then "the client MAY generate and include a Session ID in the TLS
  ClientHello" (RFC 5077, 3.4), which is `random`. "Alternatively, the client MAY include an empty Session ID in the
  ClientHello" (RFC 5077, 3.4), without `namesTicket`; one that offers TLS 1.3 too has an ID always. A session without a ticket
  is offered by its own ID.
* The suites have that of the session: "this vector MUST include at least the cipher_suite from that session" (RFC 5246,
  7.4.1.2), and the offer has the name that the session was made for (RFC 6066, 3).
* Its random value is that of TLS 1.3, 32 random bytes. TLS 1.2 has a time in the first four of them, for which "[c]locks are
  not required to be set correctly by the basic TLS protocol" (RFC 5246, 7.4.1.2).

An extension that the offer has already stays where it stands. `none` where the session does not go with the offer. -/
def helloFor (offer : Offer) (takesTickets : Bool) (session : Option Session) (random : Bytes) (namesTicket : Bool := true) :
    Option (Offer × Bytes) := do
  guard (session.all fun session => offer.suites.contains session.suite && session.serverName == offer.serverName)
  let own (type : Tls.ExtensionType) (data : Bytes) : Tls.Extension := { extension_type := type, extension_data := data }
  let hasSignal := offer.suites.contains .TLS_EMPTY_RENEGOTIATION_INFO_SCSV
  let hasCurves := offer.suites.any fun suite => (Suite.of suite).any (·.exchange == .ec_diffie_hellman)
  let formats ← (ECPointFormatList.codec.write { ec_point_format_list := [.uncompressed] }).toOption
  let bound ← (Tls.RenegotiationInfo.codec.write { renegotiated_connection := .empty }).toOption
  let wanted := (if hasSignal then [] else [own .renegotiation_info bound]) ++ [own .extended_master_secret .empty] ++
    (if hasCurves then [own .ec_point_formats formats] else []) ++
    if takesTickets then [own .SessionTicket ((session.bind (·.ticket)).getD .empty)] else []
  let kept := offer.others.filterMap fun one =>
    if [.renegotiation_info, .extended_master_secret, .ec_point_formats, .SessionTicket].contains one.extension_type then
      wanted.find? (·.extension_type == one.extension_type)
    else some one
  let more := wanted.filter fun one => !kept.contains one
  let id := match session with
    | some session => if session.ticket.isNone then session.id else if namesTicket || offer.isCompatible then random else .empty
    | none => if offer.isCompatible then random else .empty
  return ({ offer with others := kept ++ more }, id)

end Net.Tls12
