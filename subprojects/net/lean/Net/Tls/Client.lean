import Net.Gen.Tls.Tls12
import Net.Tls.Certificates
import Net.Tls.Channel
import Net.Tls.Hello

/-!
# A client's handshake of TLS 1.3

The state machine of RFC 9846, A.1. A step takes one whole handshake message of the server and gives what the client does:
messages to send, each with the keys that it goes under, new keys, and what whoever asked gets to know. Records are not here
(`Net.Tls.Connection`), so QUIC, which carries the same messages in frames of its own (RFC 9001, 4), and DTLS, which has other
records (RFC 9147, 5), use the same machine: `Offer.carrier` says which one it is.

A certificate is looked at by whoever can: the machine gives it away and waits for what is said of it (`Client.certified`). So a
request of a server for a certificate is answered with one that somebody has picked (`Identity`).
-/

namespace Net.Tls13

open Crypto

/-- What the client does, in this order. -/
inductive Output where
  /-- A handshake message goes out. -/
  | send (level : Level) (message : Bytes)
  /-- From here on the client writes under this secret. -/
  | writeWith (level : Level) (suite : Tls.CipherSuite) (secret : Bytes)
  /-- From here on it reads under this one: "Handshake messages MUST NOT span key changes", so no piece of a message may be left
  then (RFC 9846, 5.1). -/
  | readWith (level : Level) (suite : Tls.CipherSuite) (secret : Bytes)
  /-- A `change_cipher_spec` goes out, for the compatibility mode (RFC 9846, E.4). -/
  | changeCipherSpec
  /-- What the server has chosen in `EncryptedExtensions`: the protocol of ALPN, and its extensions as they stand. -/
  | accepted (protocol : Option Bytes) (extensions : List Tls.Extension)
  /-- Whether the server takes the early data: not behind a HelloRetryRequest, and else by its `EncryptedExtensions`. If not,
  "the client application MAY opt to retransmit the Application Data previously sent in early data once the handshake has been
  completed" (RFC 9846, 4.3.10); nothing here does that by itself. When the connection fails before this comes, nobody knows. -/
  | early (isAccepted : Bool)
  /-- The certificates of the server with their extensions, the first one its own: the client waits for `Client.certified`. "For
  maximum compatibility, all implementations SHOULD be prepared to handle potentially extraneous certificates and arbitrary
  orderings from any TLS version, with the exception of the end-entity certificate which MUST be first" (RFC 9846, 4.5.1), so
  they are given as they came. -/
  | certificate (chain : List CertificateEntry)
  /-- The server wants a certificate. -/
  | wanted (request : CertificateRequest)
  /-- "At this point, the handshake is complete" (RFC 9846, 2): "TLS implementations MUST provide a way for the application to
  determine if the handshake has completed" (RFC 9846, F.5). -/
  | complete
  /-- A ticket for another connection. -/
  | ticket (own : PreShared)
  /-- The groups that the server supports, for the shares of other connections: "Clients MUST NOT act upon any information found
  in "supported_groups" prior to successful completion of the handshake but MAY use the information learned from a successfully
  completed handshake" (RFC 9846, 4.3.7). -/
  | groups (own : List Tls.NamedGroup)
deriving DecidableEq

/-- What a client answers to a request for a certificate: "If the server requests certificate-based client authentication but no
suitable certificate is available, the client MUST send a Certificate message containing no certificates" (RFC 9846, 4.5.1). -/
structure Identity where
  /-- The chain, "[t]he sender's certificate MUST come in the first CertificateEntry in the list" (RFC 9846, 4.5.1). Empty for
  nobody. -/
  chain : List CertificateEntry := []
  /-- The scheme of the signature, and what signs. -/
  sign : Option (Tls.SignatureScheme × (Bytes → Option Bytes)) := none

/-- The answer with a certificate that the request wants, and with none for `none`: "If it declines, it MUST send a Certificate
message containing no certificates followed by Finished" (RFC 9846, 4.7.2). Its extensions "MUST correspond to extensions in the
CertificateRequest message" (RFC 9846, 4.5.1), so others go, and so do those that may not stand with a certificate (`mayStand`) and a second one of a type. -/
def Identity.of (request : CertificateRequest) (own : Option Candidate) : Identity :=
  match own.bind fun own => (own.scheme? request).map (own, ·) with
  | none => {}
  | some (own, scheme) =>
    let asked := request.extensions.map (·.extension_type)
    { chain := (own.links.map (·.entry)).map fun one =>
      { one with extensions := (one.extensions.filter fun one => asked.contains one.extension_type && mayStand "CT" one.extension_type).eraseDupsBy (·.extension_type == ·.extension_type) }
      sign := some (scheme, own.sign scheme) }

/-- Where a handshake is (RFC 9846, A.1). -/
inductive Stage where
  /-- `WAIT_SH`; `isSecond` behind a HelloRetryRequest. -/
  | hello (isSecond : Bool)
  /-- `WAIT_EE` -/
  | extensions
  /-- `WAIT_CERT_CR` and `WAIT_CERT` -/
  | certificate (canRequest : Bool)
  /-- `WAIT_CV` -/
  | verify
  /-- `WAIT_FINISHED` -/
  | finished
  /-- The server's `Finished` was right, and the client's part waits for what is said of the certificates or for its own. -/
  | answer
  /-- `CONNECTED` -/
  | connected
  /-- The server speaks an older version, and this machine is over (RFC 9846, E.1). -/
  | older
  | failed
deriving DecidableEq, Repr

/-- The handshake messages that can come there. -/
def Stage.expected : Stage → List Tls.HandshakeType
  | .hello _ => [.server_hello]
  | .extensions => [.encrypted_extensions]
  | .certificate canRequest => (if canRequest then [.certificate_request] else []) ++ [.certificate, .compressed_certificate]
  | .verify => [.certificate_verify]
  | .finished => [.finished]
  | .connected => [.new_session_ticket, .certificate_request]
  | .answer | .older | .failed => []

/-- A client in a handshake. -/
structure Client where
  offer : Offer
  chance : Chance
  /-- The keys that it has offered, in their order, with their ages. -/
  psks : List (PreShared × Nat) := []
  hasEarly : Bool := false
  stage : Stage := .hello false
  /-- All messages so far, for the transcript. -/
  messages : List Bytes := []
  /-- The types of the extensions of its last ClientHello. -/
  asked : List Tls.ExtensionType := []
  /-- The group and the bytes of each share that it has sent. -/
  shares : List (Tls.NamedGroup × Bytes) := []
  /-- What the HelloRetryRequest has said: its suite and its group. -/
  retried : Option (Tls.CipherSuite × Option Tls.NamedGroup) := none
  suite : Tls.CipherSuite := .TLS_AES_128_GCM_SHA256
  /-- The place of the key that the server has picked, and that key. -/
  chosen : Option (Nat × PreShared) := none
  /-- Whether the early data are taken. -/
  isEarlyTaken : Bool := false
  protocol : Option Bytes := none
  /-- The secrets while they are needed: "Once all the values which are to be derived from a given secret have been computed,
  that secret SHOULD be erased" (RFC 9846, 7.1). -/
  mainSecret : Bytes := .empty
  handshake : HandshakeSecrets := { client := .empty, server := .empty }
  application : MainSecrets := { client := .empty, server := .empty, exporter := .empty }
  resumption : Bytes := .empty
  /-- `early_exporter_secret` with the hash of the key that it is from, the first one that was offered. -/
  earlyExporter : Option (Kdf × Bytes) := none
  /-- The inner stages of exporters by their labels, where the secret itself is gone (`Client.keepExporters`). -/
  exporters : List (String × Bytes) := []
  /-- The server's request during the handshake. -/
  request : Option CertificateRequest := none
  chain : List CertificateEntry := []
  /-- What is said of the certificates: the key of the first one. -/
  peerKey : Option Tls.PeerKey := none
  /-- The certificate type that the server uses, X.509 unless both sides have said another one (RFC 7250). -/
  certificateType : Tls.CertificateType := .X509
  /-- That of the client's. -/
  ownType : Tls.CertificateType := .X509
  /-- The `CertificateVerify`, until the key is there: what was signed, and the signature. -/
  pending : Option (Bytes × CertificateVerify) := none
  /-- The groups in the server's `EncryptedExtensions`. -/
  theirGroups : List Tls.NamedGroup := []
  /-- When this connection began, for its tickets, in milliseconds, or when the server has signed in the one that it resumes. -/
  signedAt : Nat := 0
  identity : Option Identity := none
  /-- The contexts of the server's requests, that of the one in the handshake too: "The certificate_request_context MUST be
  unique within the scope of this connection" (RFC 9846, 4.4.2). -/
  contexts : List Bytes := []
  /-- Those that wait for an answer. -/
  waiting : List Bytes := []

/-- What a step gives. -/
abbrev Step := Except Failure (Client × List Output)

/-- The special `Random` of a HelloRetryRequest: "the SHA-256 of "HelloRetryRequest"" (RFC 9846, 4.2.3). -/
def retryRandom : Bytes :=
  Hash.sha256.digest "HelloRetryRequest".toUTF8

/-- The last eight bytes of the `Random` of a server that can do TLS 1.3 and answers with an older version: 44 4F 57 4E 47 52 44
01 for TLS 1.2, and with 00 at the end for those before it (RFC 9846, 4.2.3). -/
def downgradeMarks : List Bytes :=
  ["DOWNGRD\x01".toUTF8, "DOWNGRD\x00".toUTF8]

/-- The parts of a suite in a handshake. -/
def Client.suiteOf (own : Client) (suite : Tls.CipherSuite) : Option Suite :=
  Suite.of suite own.offer.carrier

/-- The hash of the suite of a connection. -/
def Client.hash (own : Client) : Kdf :=
  ((own.suiteOf own.suite).map (·.hash)).getD (own.offer.carrier.kdf .sha256)

/-- The transcript hash of all messages so far. -/
def Client.transcript (own : Client) : Bytes :=
  transcriptHash own.hash own.messages

/-- A computation that cannot fail here, for its lengths are those of the hash; if it did it would be "[a]n internal error
unrelated to the peer or the correctness of the protocol" (RFC 9846, 6.2), and so one of ours. -/
def sure {α : Type} : Option α → Except Failure α
  | some own => .ok own
  | none => .error .internal_error

/-! ## The first flight -/

/-- The first ClientHello: "When a client first connects to a server, it is REQUIRED to send the ClientHello as its first TLS
message" (RFC 9846, 4.2.2). A share for each group of `Offer.shares` is made now. Early data go with the first of the keys: "The
PSK used to encrypt the early data MUST be the first PSK listed in the client's "pre_shared_key" extension", which needs both
extensions (RFC 9846, 4.3.10). This one takes any offer; `Client.start` holds it to the rules. -/
def Client.firstFlight (offer : Offer) (chance : Chance) (psks : List (PreShared × Nat)) (hasEarly : Bool) (now : Nat := 0) :
    Option (Client × List Output) := do
  let first := psks.head?.map (·.1)
  let entries ← offer.shares.mapM fun group => Tls13.offer group (chance.share group)
  let hello ← offer.hello chance { shares := entries, hasEarly }
  let (hello, message) ← hello.message offer psks
  let own : Client := {
    offer, chance, psks, hasEarly, signedAt := now, messages := [message], shares := offer.shares.map fun group =>
      (group, chance.share group)
    asked := hello.extensions.map (·.extension_type) ++ if psks.isEmpty then [] else [.pre_shared_key] }
  let sent := [Output.send .plain message]
  match if hasEarly then first else none with
  | none => return (own, sent)
  | some psk =>
    let hash ← psk.hash? offer.carrier
    let secrets ← EarlySecrets.of hash (earlySecret hash (some psk.key)) (transcriptHash hash [message])
    -- "If offering early data, the record is placed immediately after the first ClientHello" (RFC 9846, E.4).
    return ({ own with earlyExporter := some (hash, secrets.exporter) },
      sent ++ (if offer.isCompatible then [.changeCipherSpec] else []) ++ [.writeWith .early psk.suite secrets.client])

/-- The same for an offer that keeps the rules, or `none`. "TLS implementations MUST NOT enable 0-RTT (either sending or
accepting) unless specifically requested by the application" (RFC 9846, F.5), which is `hasEarly`: "clients […] MUST only send
early data which they deem safe to be replayed" (RFC 9846, 8). They need a key that the server takes them with, and an offer
with what belongs to that key. An offer "SHOULD advertise at least one cipher suite indicating a Hash associated with the PSK"
(RFC 9846, 4.2.2). `now` is the time in milliseconds. [RFC 9000: 7/10] -/
def Client.start (offer : Offer) (chance : Chance) (psks : List (PreShared × Nat) := []) (hasEarly : Bool :=
  false) (now : Nat := 0) :
    Option (Client × List Output) := do
  guard (offer.isValid && chance.random.size = 32)
  -- "In compatibility mode (see Appendix E.4), this field MUST be non-empty, so a client not offering a pre-TLS 1.3 session
  -- MUST generate a new 32-byte value. […] Otherwise, it MUST be set as a zero-length list" (RFC 9846, 4.2.2), unless it is the
  -- session of an older version.
  let canBeOld := offer.versions.contains offer.carrier.version12
  guard (if offer.isCompatible then chance.session.size = 32 || chance.session.size != 0 && canBeOld
    else chance.session.size = 0 || canBeOld)
  -- "To use PSKs, clients MUST also send a "psk_key_exchange_modes" extension" (RFC 9846, 4.3.9), and none is offered that its
  -- age forbids.
  guard (psks.isEmpty || !offer.pskModes.isEmpty && offer.versions.contains offer.carrier.version13 &&
    psks.all fun (psk, age) =>
    psk.isAlive age && offer.suites.any fun suite => (Suite.of suite offer.carrier).any fun suite => psk.isFor suite.hash)
  guard (!hasEarly || (psks.head?.map (·.1)).any fun psk =>
    0 < psk.mostEarly && offer.suites.contains psk.suite && psk.protocol.all offer.protocols.contains)
  Client.firstFlight offer chance psks hasEarly now

/-! ## ServerHello and HelloRetryRequest -/

/-- The version of `supported_versions` in a ServerHello. That of a HelloRetryRequest and that of the ServerHello behind it are
the same: "a client MUST abort the handshake with an "illegal_parameter" alert if the value changes" (RFC 9846, 4.2.4), and here
both are TLS 1.3. -/
def Client.checkVersion (own : Client) (hello : ServerHello) : Except Failure Unit := do
  let some data := extension? .supported_versions hello.extensions | throw .missing_extension
  let .server_hello version ← parseAs (SupportedVersions.codec .server_hello) data | throw .decode_error
  if version != own.offer.carrier.version13 || !own.offer.versions.contains version then throw .illegal_parameter

/-- What a ServerHello and a HelloRetryRequest have in common (RFC 9846, 4.2.3; RFC 9846, 4.2.4): the session of the client
again, one of its suites, compression 0, and `legacy_version` 0x0303, which "MUST abort the handshake with a "protocol_version"
alert" if it is another one. "If this extension is present, clients MUST ignore the ServerHello.legacy_version value and MUST
use only the "supported_versions" extension to determine the selected version"; "[i]f the "supported_versions" extension in the
ServerHello contains a version not offered by the client or contains a version prior to TLS 1.3, the client MUST abort the
handshake with an "illegal_parameter" alert" (RFC 9846, 4.3.1). In a ServerHello the version is looked at "prior to processing
the rest", and in a HelloRetryRequest, `isRetry`, behind the older fields (RFC 9846, 4.2.4). -/
def Client.checkHello (own : Client) (isRetry : Bool) (hello : ServerHello) : Except Failure Unit := do
  if own.offer.isRenegotiation then throw .protocol_version
  if !isRetry then own.checkVersion hello
  if hello.legacy_version != own.offer.carrier.version12 then throw .protocol_version
  if hello.legacy_session_id_echo != own.chance.session then throw .illegal_parameter
  if !own.offer.suites.contains hello.cipher_suite || (own.suiteOf hello.cipher_suite).isNone then throw .illegal_parameter
  if hello.legacy_compression_method != 0 then throw .illegal_parameter
  if isRetry then own.checkVersion hello
  checkExtensions (if isRetry then "HRR" else "SH") (some own.asked) hello.extensions

/-- The second ClientHello behind a HelloRetryRequest (RFC 9846, 4.2.2): "the client MUST send the same ClientHello without
modification", but for one share of the group that was asked for, no early data, the cookie, new ages and binders, and without
the keys that do not belong to the hash of the suite. "Clients MUST abort the handshake with an "illegal_parameter" alert if the
HelloRetryRequest would not result in any change in the ClientHello" (RFC 9846, 4.2.4), where new ages and binders are none, and
so when the group was not offered or its share was already there (RFC 9846, 4.3.8). "Clients MUST reject GREASE values when
negotiated by the server" (RFC 8701, 3.1): a group of nobody that was offered, too. `ages` are the ages of the keys now, in the
order of the first ClientHello; a key without one keeps its first age. -/
def Client.retry (own : Client) (raw : Bytes) (hello : ServerHello) (ages : List Nat) : Step := do
  own.checkHello true hello
  let group ← match extension? .key_share hello.extensions with
    | none => pure none
    | some data => (some ·.selected_group) <$> parseAs KeyShareHelloRetryRequest.codec data
  let cookie ← match extension? .cookie hello.extensions with
    | none => pure none
    | some data => (some ·.cookie) <$> parseAs Cookie.codec data
  if group.any fun group => !own.offer.groups.contains group || !isGroup group || own.shares.any (·.1 == group) then
    throw .illegal_parameter
  let own := { own with suite := hello.cipher_suite }
  let hash := own.hash
  let shares := match group with
    | some group => [(group, own.chance.later group)]
    | none => own.shares
  let entries ← sure (shares.mapM fun (group, random) => Tls13.offer group random)
  let psks := ((own.psks.zip (ages ++ (own.psks.drop ages.length).map (·.2))).map fun ((psk, _), age) => (psk, age)).filter
    fun (psk, _) => psk.isFor hash
  if group.isNone && cookie.isNone && !own.hasEarly && psks.length = own.psks.length then throw .illegal_parameter
  -- "Note that the "message_hash" will be hashed with the negotiated function, which may or may not match the hash associated
  -- with the PSK" (RFC 9846, 4.3.11.2).
  let before := [messageHash hash (own.messages.head?.getD .empty), raw]
  -- The first ClientHello had bytes, so one that has none is too long by the server's cookie.
  let asked {α : Type} (own : Option α) : Except Failure α := own.elim (.error .illegal_parameter) .ok
  let (next, message) ← asked do (← own.offer.hello own.chance { shares := entries, cookie }).message own.offer psks before
  -- "Early data is not permitted after a HelloRetryRequest" (RFC 9846, 4.2.2), so what went out is gone, and whoever sent it
  -- gets to know that now.
  let lost := if own.hasEarly then [Output.early false] else []
  let own := { own with
    stage := .hello true, psks, shares, hasEarly := false, retried := some (hello.cipher_suite, group)
    messages := before ++ [message], asked := next.extensions.map (·.extension_type) ++ if psks.isEmpty then []
      else [.pre_shared_key] }
  -- "This may either be before its second ClientHello or before its encrypted handshake flight" (RFC 9846, E.4). With early
  -- data it is out already.
  return (own, lost ++ (if own.offer.isCompatible && own.earlyExporter.isNone then [.changeCipherSpec] else []) ++
    [.send .plain message])

/-- The ServerHello: "The combination of the ClientHello and the ServerHello determines the shared keys" (RFC 9846, 2). -/
def Client.accept (own : Client) (raw : Bytes) (hello : ServerHello) : Step := do
  own.checkHello false hello
  -- "clients MUST check that the cipher suite supplied in the ServerHello is the same as that in the HelloRetryRequest", and
  -- the group too (RFC 9846, 4.2.4 and 4.3.8).
  if own.retried.any (·.1 != hello.cipher_suite) then throw .illegal_parameter
  let share ← match extension? .key_share hello.extensions with
    | none => pure none
    | some data => (some ·.server_share) <$> parseAs KeyShareServerHello.codec data
  let place ← match extension? .pre_shared_key hello.extensions with
    | none => pure none
    | some data => match ← parseAs (PreSharedKeyExtension.codec .server_hello) data with
      | .server_hello place => pure (some place)
      | _ => throw .decode_error
  let own := { own with suite := hello.cipher_suite, messages := own.messages ++ [raw] }
  let hash := own.hash
  -- "Clients MUST verify that the server's selected_identity is within the range supplied by the client, that the server
  -- selected a cipher suite indicating a Hash associated with the PSK, and that a server "key_share" extension is present if
  -- required by the ClientHello "psk_key_exchange_modes" extension" (RFC 9846, 4.3.11).
  let chosen ← match place with
    | none => pure none
    | some place => match own.psks[place]? with
      | some (psk, _) => if psk.isFor hash then pure (some (place, psk)) else throw .illegal_parameter
      | none => throw .illegal_parameter
  let mode : Tls.PskKeyExchangeMode := if share.isSome then .psk_dhe_ke else .psk_ke
  if chosen.isSome && !own.offer.pskModes.contains mode then throw .illegal_parameter
  -- "If PSK is not being used, then asymmetric key exchange and certificate-based authentication are always used" (RFC 9846,
  -- 4.2.1).
  if chosen.isNone && share.isNone then throw .missing_extension
  let shared ← match share with
    | none => pure none
    | some share =>
      if own.retried.any fun (_, group) => group.any (· != share.group) then throw .illegal_parameter
      -- "This value MUST be in the same group as the KeyShareEntry value offered by the client that the server has selected"
      -- (RFC 9846, 4.3.8).
      let some (group, random) := own.shares.find? (·.1 == share.group) | throw .illegal_parameter
      let secret ← agree group random share.key_exchange
      pure (some secret)
  let early := earlySecret hash (chosen.map (·.2.key))
  let handshake ← sure (nextSecret hash early shared)
  let secrets ← sure (HandshakeSecrets.of hash handshake own.transcript)
  let mainSecret ← sure (nextSecret hash handshake none)
  -- What the shares were made from has done its work.
  let chance := { own.chance with share := fun _ => .empty, later := fun _ => .empty }
  let own := { own with
    stage := .extensions, chosen, mainSecret, handshake := secrets, chance, shares := [], signedAt :=
      (chosen.map (·.2.signedAt)).getD own.signedAt }
  -- Early data go on under their own keys until the server's Finished, if it takes them; the rest of the flight changes them
  -- then.
  return (own, [.readWith .handshake own.suite secrets.server] ++
    if own.hasEarly then [] else [.writeWith .handshake own.suite secrets.client])

/-- A ServerHello of an older version (RFC 9846, 4.2.3): "TLS 1.3 clients receiving a ServerHello indicating TLS 1.2 or below
MUST check that the last 8 bytes are not equal to either of these values", and "[i]f a match is found, the client MUST abort the
handshake with an "illegal_parameter" alert", whatever else is wrong with it: a client that offers early data has to be TLS 1.3.
"[A] client that attempts to send 0-RTT data MUST fail a connection if it receives a ServerHello with TLS 1.2 or older" (RFC
9846, E.3). "If the version chosen by the server is not supported by the client (or is not acceptable), the client MUST abort
the handshake with a "protocol_version" alert" (RFC 9846, E.1): that is one that was not offered, and TLS 1.1 is always one, so
there nobody has to look for the second value, as TLS 1.2 clients should. -/
def Client.older (own : Client) (hello : ServerHello) : Step := do
  if own.retried.isSome then throw .illegal_parameter
  if own.offer.carrier == .quic then throw .protocol_version
  if !own.offer.versions.contains hello.legacy_version || hello.legacy_version = own.offer.carrier.version13 then
    throw .protocol_version
  if own.offer.versions.contains own.offer.carrier.version13 && downgradeMarks.contains (hello.random.extract 24 32) then
    throw .illegal_parameter
  if own.hasEarly then throw .protocol_version
  return ({ own with stage := .older }, [])

/-- The ServerHello of a handshake message by the form that all versions share, that of TLS 1.2: "The presence of extensions can
be detected by determining whether there are bytes following the compression_method field at the end of the ServerHello" (RFC
5246, 7.4.1.3), where TLS 1.3 has at least one. The first four bytes of `Random` were a time then. -/
def serverHelloOf (raw : Bytes) : Except Failure ServerHello := do
  match Tls12.ServerHello.codec.parse (raw.extract 4 raw.size) with
  | .ok own =>
    return {
      legacy_version := 256 * own.server_version.major + own.server_version.minor
      random := raw.extract 6 38
      legacy_session_id_echo := own.session_id
      cipher_suite := own.cipher_suite
      legacy_compression_method := own.compression_method.value
      extensions := own.extensions.getD [] }
  | .error _ => throw .decode_error

/-- A message of type `server_hello`: "implementations MUST first examine the Random value and, if it matches this value,
process it as described in Section 4.2.4" (RFC 9846, 4.2.3), then look for `supported_versions` "prior to processing the rest of
the ServerHello" (RFC 9846, 4.3.1). "If a client receives a second HelloRetryRequest in the same connection […], it MUST abort
the handshake with an "unexpected_message" alert" (RFC 9846, 4.2.4). -/
def Client.takeHello (own : Client) (raw : Bytes) (isSecond : Bool) (hello : ServerHello) (ages : List Nat) : Step :=
  if hello.random == retryRandom then
    if isSecond then .error .unexpected_message else own.retry raw hello ages
  else if (extension? .supported_versions hello.extensions).isNone then own.older hello
  else own.accept raw hello

/-! ## The server's flight -/

/-- The `EncryptedExtensions` (RFC 9846, 4.4.1): "The client MUST check EncryptedExtensions for the presence of any forbidden
extensions". The protocol of ALPN is one of those that were offered, and just one (RFC 7301, 3.1), and none of nobody (RFC 8701,
2 and 3.1). A type of certificate is one of those that were offered, too: it "MUST be X.509v3 [RFC5280], unless explicitly
negotiated otherwise" (RFC 9846, 4.5.1.2), so where one has asked with X.509 only, a raw key is none; and "[t]he OpenPGP
certificate type [RFC6091] MUST NOT be used with TLS 1.3" (RFC 9846, 4.5.1). Early data are taken only with the first key: "If
the server supplies an "early_data" extension, the client MUST verify that the server's selected_identity is 0" (RFC 9846,
4.3.11), and with the parameters that belong to that key. With a pre-shared key `Finished` comes next: "implementations MUST NOT
combine external PSKs with certificate-based authentication of either the client or server" (RFC 9846, F.1). -/
def Client.takeExtensions (own : Client) (all : List Tls.Extension) : Step := do
  checkExtensions "EE" (some own.asked) all
  let _ ← recordLimits own.offer.others all
  let protocol ← match extension? .application_layer_protocol_negotiation all with
    | none => pure none
    | some data => match (← parseAs Tls.ProtocolNameList.codec data).protocol_name_list with
      | [protocol] =>
        let isOfNobody := protocol.size = 2 && Tls.isGrease (toNatBE protocol)
        if own.offer.protocols.contains protocol && !isOfNobody then pure (some protocol) else throw .illegal_parameter
      | _ => throw .illegal_parameter
  for (type, why) in own.offer.needed do if (extension? type all).isNone then throw why
  let typeOf (type : Tls.ExtensionType) : Except Failure Tls.CertificateType := match extension? type all with
    | none => pure .X509
    | some data => do
      let said ← parseAs Tls.CertificateType.codec data
      if [.X509, .RawPublicKey].contains said && (own.offer.certificateTypes type).contains said then return said
      throw .illegal_parameter
  let certificateType ← typeOf .server_certificate_type
  let ownType ← typeOf .client_certificate_type
  let theirGroups ← match extension? .supported_groups all with
    | none => pure []
    | some data => (·.named_group_list) <$> parseAs NamedGroupList.codec data
  -- "A recipient MAY abort a connection with a fatal "illegal_parameter" alert if it detects a duplicate entry" (RFC 9846,
  -- 4.3.7).
  if !theirGroups.all fun group => theirGroups.count group = 1 then throw .illegal_parameter
  let isTaken ← match extension? .early_data all with
    | none => pure false
    | some data =>
      let _ ← parseAs (EarlyDataIndication.codec .encrypted_extensions) data
      match own.chosen with
      | some (0, psk) => if psk.suite == own.suite && psk.protocol == protocol then pure true else throw .illegal_parameter
      | _ => throw .illegal_parameter
  let own := { own with protocol, isEarlyTaken := isTaken, certificateType, ownType, theirGroups, stage :=
                        if own.chosen.isSome then
                        .finished
                        else .certificate true }
  -- Data that are not taken stop here, and the client's flight goes on under the keys of the handshake.
  return (own, [.accepted protocol all] ++ if own.hasEarly then
    [.early isTaken] ++ (if isTaken then [] else [.writeWith .handshake own.suite own.handshake.client]) else [])

/-- A `CertificateRequest` (RFC 9846, 4.4.2): it has `signature_algorithms`, and in the handshake its context is empty: "This
field SHALL be zero length unless used for the post-handshake authentication exchanges". -/
def checkRequest (isLate : Bool) (request : CertificateRequest) : Except Failure Unit := do
  checkExtensions "CR" none request.extensions
  if (extension? .signature_algorithms request.extensions).isNone then throw .missing_extension
  if !isLate && request.certificate_request_context.size != 0 then throw .illegal_parameter

/-- The certificates of the server (RFC 9846, 4.5.1). Their context is empty: "in the case of server authentication", this field
"SHALL be zero length". There is at least one: "If the server supplies an empty Certificate message, the client MUST abort the
handshake with a "decode_error" alert" (RFC 9846, 4.5.1.3). Their extensions answer those of the ClientHello. With a raw public
key there is "no more than one". -/
def Client.takeCertificate (own : Client) (certificate : Certificate) : Step := do
  if certificate.certificate_request_context.size != 0 then throw .illegal_parameter
  if certificate.certificate_list.isEmpty then throw .decode_error
  if own.certificateType == .RawPublicKey && certificate.certificate_list.length != 1 then throw .illegal_parameter
  for entry in certificate.certificate_list do checkExtensions "CT" (some own.asked) entry.extensions
  return ({ own with chain := certificate.certificate_list, stage := .verify }, [.certificate certificate.certificate_list])

/-- The same in a `CompressedCertificate` (RFC 8879, 4), "processed as if it were encoded without being compressed" (RFC 8879,
5). The transcript has the message as it came. -/
def Client.takeCompressed (own : Client) (compressed : CompressedCertificate) : Step := do
  let some data := extension? .compress_certificate own.offer.others | throw .unexpected_message
  let asked ← sure ((CertificateCompressionAlgorithms.codec.parse data).toOption)
  let bytes ← expand asked.algorithms own.offer.mostMessage compressed
  own.takeCertificate (← parseAs (Certificate.codec own.certificateType) bytes)

/-- Whether the signature of a `CertificateVerify` is right: with a scheme that was offered, that a handshake can have, and that
goes with the key of the certificate (RFC 9846, 4.5.2). -/
def Client.checkSignature (own : Client) (key : Tls.PeerKey) (content : Bytes) (verify : CertificateVerify) :
  Except Failure Unit := do
  if !own.offer.schemes.contains verify.algorithm || !isForHandshake verify.algorithm then throw .illegal_parameter
  if !Tls.isCompatible true verify.algorithm key then throw .illegal_parameter
  -- "If the verification fails, the receiver MUST terminate the handshake with a "decrypt_error" alert" (RFC 9846, 4.5.2).
  if !Tls.verify verify.algorithm key content verify.signature then throw .decrypt_error

/-- A `CertificateVerify`. While nobody has said what the key of the certificate is, it waits. -/
def Client.takeVerify (own : Client) (verify : CertificateVerify) : Step := do
  let content := signedContent true own.transcript
  match own.peerKey with
  | some key =>
    own.checkSignature key content verify
    return ({ own with stage := .finished }, [])
  | none => return ({ own with stage := .finished, pending := some (content, verify) }, [])

/-! ## The client's flight -/

/-- `Certificate` and `CertificateVerify` of a client with their transcript (RFC 9846, 4.5): it "MUST send a Certificate message
if and only if the server has requested certificate-based client authentication", with the context of the request, and a
signature "whenever authenticating via a certificate (i.e., when the Certificate message is non-empty)" with one of the schemes
of the request (RFC 9846, 4.5.2). Those of a server, `isServer`, have the schemes of the ClientHello: "Servers MUST send this message
when authenticating via a certificate" (RFC 9846, 4.5.2), and "[t]he server's certificate_list MUST always be non-empty" (RFC 9846,
4.5.1). -/
def authenticate (hash : Kdf) (type : Tls.CertificateType) (messages : List Bytes) (request : CertificateRequest) (identity :
  Identity) (isServer : Bool := false) :
    Except Failure (List Bytes) := do
  if isServer && identity.chain.isEmpty then throw .internal_error
  let certificate : Certificate :=
    { certificate_request_context := request.certificate_request_context, certificate_list := identity.chain }
  let certificate ← sure
    ((Handshake.codec hash.outputSize type).write { msg_type := .certificate, variant := .certificate certificate }).toOption
  -- With a raw key there is "no more than one CertificateEntry" (RFC 9846, 4.5.1).
  if type == .RawPublicKey && 1 < identity.chain.length then throw .internal_error
  if identity.chain.isEmpty then return [certificate]
  let some (scheme, sign) := identity.sign | throw .internal_error
  let wanted ← match extension? .signature_algorithms request.extensions with
    | some data => (·.supported_signature_algorithms) <$> parseAs SignatureSchemeList.codec data
    | none => throw .missing_extension
  if !wanted.contains scheme || !isForHandshake scheme then throw .internal_error
  let signature ← sure (sign (signedContent isServer (transcriptHash hash (messages ++ [certificate]))))
  let verify ← sure (writeMessage .certificate_verify (.certificate_verify { algorithm := scheme, signature }) hash.outputSize)
  return [certificate, verify]

/-- What the client sends behind the server's `Finished`, when all is said: "Upon receiving the server's messages, the client
responds with its Authentication messages, namely Certificate and CertificateVerify (if requested), and Finished" (RFC 9846, 2).
With early data that were taken an `EndOfEarlyData` goes before them under the early keys: "the client MUST send an
EndOfEarlyData message after receiving the server Finished", and without that answer "the client MUST NOT send an EndOfEarlyData
message" (RFC 9846, 4.6); QUIC and DTLS never have one (RFC 9001, 8.3; RFC 9147, 5.6). The keys for application data come from
the transcript up to the server's `Finished` (RFC 9846, 7.1). [RFC 9001: 8.2/14; 8.3/1, 3, 5] -/
def Client.finish (own : Client) : Step := do
  if own.stage != .answer || own.pending.isSome || own.chosen.isNone && own.peerKey.isNone then return (own, [])
  if own.request.isSome && own.identity.isNone then return (own, [])
  let hash := own.hash
  let ended ← if own.isEarlyTaken && own.offer.carrier == .records then
    (fun message => [message]) <$> sure (writeMessage .end_of_early_data (.end_of_early_data {})) else pure []
  let before := own.messages ++ ended
  let authentication ← match own.request, own.identity with
    | some request, some identity => authenticate hash own.ownType before request identity
    | _, _ => pure []
  let messages := before ++ authentication
  let verify_data ← sure (verifyData hash own.handshake.client (transcriptHash hash messages))
  let finished ← sure (writeMessage .finished (.finished { verify_data }) hash.outputSize)
  let messages := messages ++ [finished]
  let resumption ← sure (resumptionSecret hash own.mainSecret (transcriptHash hash messages))
  let level := if own.isEarlyTaken then
    ended.map (Output.send .early) ++ [.writeWith .handshake own.suite own.handshake.client] else []
  -- "If not offering early data, the client sends a dummy change_cipher_spec record […] immediately before its second flight"
  -- (RFC 9846, E.4).
  let dummy := if own.offer.isCompatible && own.earlyExporter.isNone && own.retried.isNone then [Output.changeCipherSpec]
    else []
  let secret := own.application.client
  -- The secrets for application data are in the records' keys from here on, which forget them with the next generation (RFC
  -- 9846, 7.2).
  let own := { own with
    messages, resumption, stage := .connected, mainSecret := .empty, handshake := { client := .empty, server := .empty },
      request := none
    psks := own.psks.map fun (psk, age) => ({ psk with key := .empty }, age), chosen := own.chosen.map fun (place, psk) =>
      (place, { psk with key := .empty })
    application := { client := .empty, server := .empty, exporter := own.application.exporter } }
  return (own, dummy ++ level ++ (authentication ++ [finished]).map (Output.send .handshake) ++
    [.writeWith .application own.suite secret, .complete] ++ if own.theirGroups.isEmpty then []
      else [.groups own.theirGroups])

/-- The server's `Finished` (RFC 9846, 4.5.3): "Recipients of Finished messages MUST verify that the contents are correct and if
incorrect MUST terminate the connection with a "decrypt_error" alert." -/
def Client.takeFinished (own : Client) (raw : Bytes) (finished : Finished) : Step := do
  let expected ← sure (verifyData own.hash own.handshake.server own.transcript)
  if finished.verify_data != expected then throw .decrypt_error
  let own := { own with messages := own.messages ++ [raw] }
  let application ← sure (MainSecrets.of own.hash own.mainSecret own.transcript)
  let own := { own with application, stage := .answer }
  let (own, more) ← own.finish
  return (own, [.readWith .application own.suite application.server] ++ more)

/-- What somebody says of the server's certificates: the first one's key and whether that may sign, or what is wrong with them
(RFC 9846, 4.5.1.2 and 4.5.1.3). -/
def Client.certified (own : Client) (said : Except Problem Subject) : Step := do
  if own.chain.isEmpty || own.peerKey.isSome then return (own, [])
  let subject ← said.mapError Problem.alert
  if !subject.maySign.getD true || !isSized own.offer.keySizes.1 own.offer.keySizes.2 subject.key then
    throw .unsupported_certificate
  let key := subject.key
  if let some (content, verify) := own.pending then own.checkSignature key content verify
  { own with peerKey := some key, pending := none }.finish

/-- The client's certificate, or that it has none, for the request of the server. -/
def Client.identified (own : Client) (identity : Identity) : Step :=
  { own with identity := some identity }.finish

/-! ## Behind the handshake -/

/-- A ticket (RFC 9846, 4.7.1): its key is `HKDF-Expand-Label(resumption_secret, "resumption", ticket_nonce, Hash.length)`, and
it "MUST only be resumed with a cipher suite that has the same KDF hash algorithm". `early_data` says how many bytes of early
data it is good for. One that lives for no time is thrown away. -/
def Client.takeTicket (own : Client) (ticket : NewSessionTicket) : Step := do
  -- One that is for nothing that the client can do is ignored: "Clients which receive a NewSessionTicket message but do not
  -- support resumption MUST silently ignore this message" (RFC 9846, 4.7.1).
  if own.offer.pskModes.isEmpty then return (own, [])
  checkExtensions "NST" none ticket.extensions
  let mostEarly ← match extension? .early_data ticket.extensions with
    | none => pure 0
    | some data => match ← parseAs (EarlyDataIndication.codec .new_session_ticket) data with
      | .new_session_ticket most => pure most
      | _ => throw .decode_error
  let key ← sure (ticketKey own.hash own.resumption ticket.ticket_nonce)
  if ticket.ticket_lifetime = 0 then return (own, [])
  return (own, [.ticket {
    kind := .resumption, identity := ticket.ticket, key, suite := own.suite, ageAdd := ticket.ticket_age_add, lifetime :=
      ticket.ticket_lifetime
    mostEarly, protocol := own.protocol, serverName := own.offer.serverName, signedAt := own.signedAt }])

/-- The answer to a request behind the handshake (RFC 9846, 4.7.2): "The client MUST respond with the appropriate Authentication
messages", all of them one behind the other. Their transcript is that of the handshake with the request: "subsequent
post-handshake authentications do not include each other, just the messages through the end of the main handshake" (RFC 9846,
4.1), and the MAC is under the client's traffic secret of now, `secret` (RFC 9846, 4.5). Only a request that waits for it has
one, and in any order (RFC 9846, 4.7.2). -/
def Client.answer (own : Client) (request : CertificateRequest) (raw secret : Bytes) (identity : Identity) : Step := do
  if !own.waiting.contains request.certificate_request_context then return (own, [])
  let own := { own with waiting := own.waiting.erase request.certificate_request_context }
  let context := own.messages ++ [raw]
  let authentication ← authenticate own.hash own.ownType context request identity
  let verify_data ← sure (verifyData own.hash secret (transcriptHash own.hash (context ++ authentication)))
  let finished ← sure (writeMessage .finished (.finished { verify_data }) own.hash.outputSize)
  return (own, (authentication ++ [finished]).map (Output.send .application))

/-! ## One message -/

/-- What a client does with a handshake message, which is whole: "Protocol messages MUST be sent in the order defined in Section
4.1", and "[a] peer which receives a handshake message in an unexpected order MUST abort the handshake with an
"unexpected_message" alert" (RFC 9846, 4). `ages` are the ages of the offered keys now, for a second ClientHello. A `KeyUpdate`
is for the records (`Net.Tls.Connection`). -/
def Client.receive (own : Client) (raw : Bytes) (ages : List Nat := []) : Step := do
  if !(own.stage.expected.map (·.value.toUInt8)).contains (raw[0]?.getD 0) then throw .unexpected_message
  if let .hello isSecond := own.stage then
    -- "implementations MUST first examine the Random value", so nobody asks here which version it is (RFC 9846, 4.2.3).
    return ← own.takeHello raw isSecond (← serverHelloOf raw) ages
  let message ← parseAs (Handshake.received own.hash.outputSize own.certificateType) raw
  let done (step : Step) : Step := step.map fun (own, outputs) => ({ own with messages := own.messages ++ [raw] }, outputs)
  match own.stage, message.variant with
  | .extensions, .encrypted_extensions all => done (own.takeExtensions all.extensions)
  | .certificate true, .certificate_request request =>
    checkRequest false request
    let contexts := request.certificate_request_context :: own.contexts
    done (.ok ({ own with request := some request, contexts, stage := .certificate false }, [.wanted request]))
  | .certificate _, .certificate certificate => done (own.takeCertificate certificate)
  | .certificate _, .compressed_certificate compressed => done (own.takeCompressed compressed)
  | .verify, .certificate_verify verify => done (own.takeVerify verify)
  | .finished, .finished finished => own.takeFinished raw finished
  | .connected, .new_session_ticket ticket => own.takeTicket ticket
  | .connected, .certificate_request request =>
    -- "A client that receives a post-handshake CertificateRequest message without having sent the "post_handshake_auth"
    -- extension MUST send an "unexpected_message" fatal alert" (RFC 9846, 4.7.2).
    if !own.offer.takesLaterRequests then throw .unexpected_message
    checkRequest true request
    let context := request.certificate_request_context
    if own.contexts.contains context then throw .illegal_parameter
    return ({ own with contexts := context :: own.contexts, waiting := context :: own.waiting }, [.wanted request])
  | _, _ => throw .unexpected_message

/-- The value of an exporter of a connection (RFC 9846, 7.5): "Implementations MUST use the exporter_secret unless explicitly
specified by the application", and the early one has a function of its own. `none` before the server's `Finished`, and for a
label that was not kept. -/
def Client.export (own : Client) (label : String) (context : Bytes) (length : Nat) : Option Bytes := do
  let stage ← (own.exporters.lookup label).orElse fun _ =>
    if own.application.exporter.isEmpty then none else exporterStage own.hash own.application.exporter label
  expandLabel own.hash stage "exporter" (own.hash.digest context) length

/-- With exporters for these labels only, and without the secret: "If the total set of exporter labels is known, then
implementations SHOULD pre-compute the inner Derive-Secret stage of the exporter computation for all those labels, then erase
the [early_]exporter_secret, followed by each inner values as soon as it is known that it will not be needed again" (RFC 9846,
F.1.4). Without any label nothing is kept. -/
def Client.keepExporters (own : Client) (labels : List String) : Client :=
  { own with
    exporters := labels.filterMap fun label => ((own.exporters.lookup label).orElse fun _ =>
      if own.application.exporter.isEmpty then none else exporterStage own.hash own.application.exporter label).map (label, ·)
    application := { own.application with exporter := .empty }
    earlyExporter := own.earlyExporter.map fun (hash, _) => (hash, .empty) }

/-- The name of the server that an application gets to know: "On resumption, if reporting an SNI value to the calling
application, implementations MUST use the value sent in the resumption ClientHello rather than the value sent in the previous
session" (RFC 9846, 4.7.1). -/
def Client.serverName (own : Client) : Option Bytes :=
  own.offer.serverName

/-- Whether the secrets of the connection are bound to its transcript: "implementations which support both TLS 1.3 and earlier
versions SHOULD indicate the use of the Extended Main Secret extension in their APIs whenever TLS 1.3 is used" (RFC 9846, E). -/
def Client.isExtended (own : Client) : Bool :=
  own.stage != .older

/-- Another connection behind one that failed since the server speaks an older version and got early data: "It can then retry
the connection with 0-RTT disabled. To avoid a downgrade attack, the client SHOULD NOT disable TLS 1.3, only 0-RTT" (RFC 9846,
E.3). -/
def Client.withoutEarly (own : Client) (chance : Chance) (now : Nat) : Option (Client × List Output) :=
  Client.start own.offer chance own.psks false now

/-- The same from `early_exporter_secret`, "for use in settings where an exporter is needed for 0-RTT data" (RFC 9846, 7.5),
with the hash of the key that it is from, which stays the same when a HelloRetryRequest drops that key. -/
def Client.exportEarly (own : Client) (label : String) (context : Bytes) (length : Nat) : Option Bytes := do
  let (hash, secret) ← own.earlyExporter.filter (!·.2.isEmpty)
  exporter hash secret label context length

end Net.Tls13
