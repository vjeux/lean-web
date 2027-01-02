import Net.Tls.Session12

/-!
# A client's handshake of TLS 1.2

What RFC 5246, 7.3 and 7.4 say of a client, with session tickets (RFC 5077), secure renegotiation (RFC 5746), the extended
master secret (RFC 7627) and False Start (RFC 7918). It begins with the ServerHello, for the ClientHello is that of
`Net.Tls.Client`, whose answer decides which version the connection has. A step takes one whole handshake message of the server,
or its ChangeCipherSpec, and gives what the client does. Records are not here (`Net.Tls.Connection12`), so DTLS 1.2 has the same
machine.

As in TLS 1.3 the machine gives certificates away and waits for what is said of them, and one of the client is picked by others.
-/

namespace Net.Tls12

open Crypto
open Net.Tls13 (Failure Offer Subject Problem parseAs extension? sure)

/-- What the client does, in this order. -/
inductive Output where
  /-- A handshake message goes out. -/
  | send (message : Bytes)
  /-- A ChangeCipherSpec goes out, and the client writes with these keys from then on: "Immediately after sending this message,
  the sender MUST instruct the record layer to make the write pending state the write active state" (RFC 5246, 7.1). -/
  | writeWith (suite : Tls.CipherSuite) (keys : Keys)
  /-- The ChangeCipherSpec of the server was right, and what comes now is under these keys: its reception "causes the receiver
  to instruct the record layer to immediately copy the read pending state into the read current state" (RFC 5246, 7.1). -/
  | readWith (suite : Tls.CipherSuite) (keys : Keys)
  /-- What the server has chosen in its ServerHello. -/
  | accepted (protocol : Option Bytes) (extensions : List Tls.Extension)
  /-- The certificates of the server, X.509, its own first, with the OCSP response that came with them, if one was asked for and
  came: the client waits for `Client.certified`. For a resumed session these are those of its first handshake, and nobody waits.
  -/
  | certificate (chain : List Bytes) (status : Option Bytes) (isResumed : Bool)
  /-- The server wants a certificate. -/
  | wanted (request : CertificateRequest)
  /-- Application data may go out before the server's Finished (RFC 7918, 4). "Note that the TLS client cannot infer the
  presence of an authenticated server until all handshake messages have been received", which `complete` says. -/
  | falseStart
  /-- "At this point, the handshake is complete, and the client and server may begin to exchange application layer data" (RFC
  5246, 7.3). -/
  | complete
  /-- A session for other connections. -/
  | session (own : Session)
deriving DecidableEq

/-- What a client answers to a CertificateRequest: a chain, X.509, its own first, and what signs with its key; or nothing. -/
structure Identity where
  chain : List Bytes := []
  sign : Option (Tls.SignatureScheme × (Bytes → Option Bytes)) := none

/-- With which key exchanges application data go out before the server's Finished: "Implementations may have their own
whitelists of key exchange methods, parameters, and client certificate types (and may additionally allow the application layer
to specify whitelists)" (RFC 7918, 5.3). What stands here is what the text recommends. -/
structure EarlyRules where
  /-- "DHE_RSA, ECDHE_RSA, DHE_DSS, ECDHE_ECDSA", for they have forward secrecy. Others are a choice too: implementations "might
  whitelist further key exchange methods and client certificate types", and "if an implementation that supports only key exchange methods from [RFC5246] and [RFC4492] does not support any of
  the above key exchange methods, all of its supported key exchange methods can be whitelisted for False Start use" (RFC 7918, 5.3). -/
  exchanges : List Tls.KeyExchangeAlgorithm := [.dhe_rsa, .ec_diffie_hellman]
  /-- How many bits a prime has at least: "well-known DH groups (at least 3,072 bits)" (RFC 7918, 5.3). -/
  leastField : Nat := 3072
  /-- Whether they go out when the client has signed too: "Client certificate types: none" (RFC 7918, 5.3). -/
  withCertificate : Bool := false
  /-- Only where the server has chosen a protocol of ALPN, as BoringSSL has it for browsers: `NoFalseStart-NoALPN` in
  <https://boringssl.googlesource.com/boringssl/+/7968531b8f882e3ab4c38fac8d8674231f40442e/ssl/test/runner/basic_tests.go>. -/
  needsProtocol : Bool := false
deriving DecidableEq, Repr

/-- What a stack chooses about TLS 1.2. -/
structure Choices where
  /-- Whether it goes on with a server that does not answer `extended_master_secret`: it "SHOULD abort the handshake if it does
  not wish to interoperate with legacy servers" (RFC 7627, 5.2). -/
  takesOldSecret : Bool := true
  /-- Whether it goes on with a server that does not answer `renegotiation_info`: "If clients wish to ensure that such attacks
  are impossible, they need to terminate the connection immediately upon failure to receive the extension" (RFC 5746, 4.1). -/
  takesOldServer : Bool := true
  /-- Whether application data go out before the server's Finished, where the rules of RFC 7918 let them. -/
  startsEarly : Bool := false
  early : EarlyRules := {}
  /-- How many bits the prime of an exchange over a finite field has at least, where the server has chosen a group that the client
  has not offered. One of less than 768 is never taken, and one "SHOULD reject any group with |dh_p| < 1024 bits" (RFC 7919,
  3.1). -/
  leastField : Nat := 2048
  /-- Whether the server may have other certificates in another handshake of the same connection. Stacks "may also wish to offer
  the applications the option to abort the renegotiation if the peer tries to authenticate with a different certificate" (RFC
  5746, 5), as BoringSSL does for browsers: `Renegotiation-CertificateChange` in
  <https://boringssl.googlesource.com/boringssl/+/7968531b8f882e3ab4c38fac8d8674231f40442e/ssl/test/runner/renegotiation_tests.go>. -/
  takesOtherCertificate : Bool := true
  /-- Whether there are other handshakes once the client has said who it is. They "may alternatively offer the option to disable
  renegotiation once the client certificate has been authenticated" (RFC 5746, 5). -/
  renegotiatesIdentified : Bool := true
  /-- Whether a ClientHello with suites in CBC mode asks for `encrypt_then_mac`: "the client includes the encrypt_then_mac extension in its
  client_hello if it wishes to use encrypt-then-MAC" (RFC 7366, 2), and such a suite "SHOULD NOT be used unless the encrypt_then_mac extension
  [RFC7366] is also successfully negotiated" (RFC 9325, 4.2). Browsers don't ask. -/
  encryptsFirst : Bool := true
  /-- Whether a suite in CBC mode is used also where the other side doesn't say `encrypt_then_mac`, and the MAC goes first. It "SHOULD NOT be used unless
  the encrypt_then_mac extension [RFC7366] is also successfully negotiated. This requirement applies to both client and server implementations" (RFC 9325,
  4.2). All three browsers use it all the same, and Node, so that this one does too; without this a client follows the text. -/
  takesMacFirst : Bool := true
  /-- Whether another handshake of a connection can go from a MAC that goes first to encryption that goes first (`staysFirst`). -/
  upgradesMac : Bool := false
  /-- How many blocks of padding a record has beyond those that it needs (`Channel.moreBlocks`). -/
  moreBlocks : Nat := 0
  /-- Whether a signature of RSASSA-PKCS1-v1_5 can leave out the parameters of its hash (`checkSigned`), as RFC 5246, 4.7
  says. -/
  takesAbsentParameters : Bool := true
deriving DecidableEq, Repr

/-- What binds a renegotiation to the handshake before it (RFC 5746, 3.1): whether the server supports this, and the
`verify_data` of both sides. -/
structure Binding where
  isSecure : Bool
  client : Bytes
  server : Bytes
  /-- The certificates that the server had there. -/
  chain : List Bytes := []
deriving DecidableEq

/-- Where a handshake is, by what has to come next (RFC 5246, 7.3). -/
inductive Stage where
  /-- Behind the ServerHello of a full handshake: the certificates of the server. -/
  | certificate
  /-- A `CertificateStatus`, where the server has said that it can send one, or what is behind it (RFC 6066, 8). -/
  | status
  /-- The ServerKeyExchange of an ephemeral exchange, which its suite needs. -/
  | keyExchange
  /-- A CertificateRequest or the ServerHelloDone. -/
  | request
  /-- The ServerHelloDone. -/
  | done
  /-- All of the server's flight has come: the client waits for what is said of the certificates, or for its own. -/
  | answer
  /-- A NewSessionTicket, which the server has announced. -/
  | ticket
  /-- The ChangeCipherSpec of the server. -/
  | changeCipherSpec
  /-- Its Finished, under the new keys. -/
  | finished
  | connected
deriving DecidableEq, Repr

/-- The handshake messages that can come there, by their types: "The handshake protocol messages are presented below in the
order they MUST be sent; sending handshake messages in an unexpected order results in a fatal error. Unneeded handshake messages
can be omitted, however" (RFC 5246, 7.4). `isEphemeral` is whether the suite needs a ServerKeyExchange: "It is not legal to send
the ServerKeyExchange message for the following key exchange methods", RSA among them (RFC 5246, 7.4.3). -/
def Stage.expected (isEphemeral : Bool) : Stage → List Tls.HandshakeType
  | .certificate => [.certificate]
  | .status => .certificate_status :: if isEphemeral then [.server_key_exchange] else [.certificate_request, .server_hello_done]
  | .keyExchange => [.server_key_exchange]
  | .request => [.certificate_request, .server_hello_done]
  | .done => [.server_hello_done]
  | .ticket => [.session_ticket]
  | .finished => [.finished]
  | .answer | .changeCipherSpec | .connected => []

/-- A client behind the ServerHello. -/
structure Client where
  offer : Offer
  choices : Choices
  chance : Chance
  stage : Stage := .certificate
  /-- All handshake messages from the ClientHello on, "not including any HelloRequest messages" (RFC 5246, 7.4.9). -/
  messages : List Bytes
  number : Tls.CipherSuite
  suite : Suite
  clientRandom : Bytes
  serverRandom : Bytes
  /-- The session ID in the ServerHello. -/
  id : Bytes
  /-- What binds this handshake to the one before it, when it is a renegotiation. -/
  before : Option Binding := none
  /-- `secure_renegotiation`: whether the server has answered with the extension (RFC 5746, 3.1). -/
  isSecure : Bool := false
  isExtended : Bool := false
  protocol : Option Bytes := none
  /-- Whether the server has said that a CertificateStatus and a NewSessionTicket can come. -/
  hasStatus : Bool := false
  hasTicket : Bool := false
  /-- The session that goes on, when one does. -/
  resumed : Option Session := none
  /-- One that may go on, which the next message says (`Client.decided`). -/
  undecided : Option Session := none
  chain : List Bytes := []
  status : Option Bytes := none
  /-- What is said of the server's certificates. -/
  subject : Option Subject := none
  /-- The parameters of its ephemeral key, with what was signed, and the signature. -/
  params : Option (ServerKeyExchange × Bytes) := none
  request : Option CertificateRequest := none
  identity : Option Identity := none
  master : Bytes := .empty
  /-- The keys that the server writes with. -/
  reads : Option Keys := none
  /-- `verify_data` of the client, once it has sent it, and that of the server. -/
  clientData : Bytes := .empty
  serverData : Bytes := .empty
  /-- `max_fragment_length` in the ServerHello, or that of the session. -/
  fragment : Option Nat := none
  /-- The ticket that came in this handshake, and how long it is good for. -/
  newTicket : Option (Bytes × Nat) := none

/-- What a step gives. -/
abbrev Step := Except Failure (Client × List Output)

/-- One that has come nowhere, for a connection that is over: it has no secret, and no message is due. -/
def Client.failed (offer : Offer) (choices : Choices) : Client :=
  { offer, choices, chance := {}, stage := .connected, messages := [], number := .TLS_NULL_WITH_NULL_NULL
    suite := { exchange := .rsa, signature := .rsa, keySize := 0, protection := .aead (fun _ => none) 0 0, hash := .sha256 }
    clientRandom := .empty, serverRandom := .empty, id := .empty }

/-- The hash of all messages so far. -/
def Client.transcript (own : Client) : Bytes :=
  handshakeHash own.suite.hash own.messages

/-- Whether an exchange has a ServerKeyExchange. -/
def Suite.isEphemeral (own : Suite) : Bool :=
  own.exchange != .rsa

/-- A handshake message with its type and length (RFC 5246, 7.4). -/
def writeMessage (type : Tls.HandshakeType) (body : Handshake.Body) (exchange : Tls.KeyExchangeAlgorithm := .rsa)
    (signature : Tls.SignatureAlgorithm := .anonymous) : Except Failure Bytes :=
  sure ((Handshake.codec exchange .explicit signature 12).write { msg_type := type, body }).toOption

/-! ## The ServerHello -/

/-- A session goes on. Its suite is that of the session: "If a session is resumed, it must be resumed using the same cipher
suite it was originally negotiated with" (RFC 5246, 7.4.1.3), and so is whether its secret is extended: "If the original session
did not use the "extended_master_secret" extension but the new ServerHello contains the extension, the client MUST abort the
handshake", and the other way round (RFC 7627, 5.3). -/
def Client.resume (own : Client) (session : Session) : Step := do
  if session.suite != own.number then throw .illegal_parameter
  if session.isExtended != own.isExtended then throw .handshake_failure
  let (_, reads) := own.suite.keys session.master own.clientRandom own.serverRandom
  return ({ own with
      resumed := some session, undecided := none, fragment := session.fragment, master := session.master, chain := session.chain
      reads := some reads, stage := if own.hasTicket then .ticket else .changeCipherSpec },
    [.certificate session.chain none true])

/-- What a message behind the ServerHello says of a session whose ticket went out without an ID: "In this case, the client
ignores the Session ID sent in the ServerHello and determines if the server is resuming a session by the subsequent handshake
messages" (RFC 5077, 3.4). It goes on, `goesOn`, when a NewSessionTicket or a ChangeCipherSpec comes at once, and a Certificate
begins a full handshake. -/
def Client.decided (own : Client) (goesOn : Bool) : Step :=
  match own.undecided with
  | none => .ok (own, [])
  | some session => if goesOn then own.resume session else .ok ({ own with undecided := none }, [])

/-- The bytes that the ServerHello's `renegotiation_info` has to have (RFC 5746, 3.4 and 3.5): none in the first handshake of a
connection, and in others "the concatenation of client_verify_data and server_verify_data" (RFC 5746, 3.2). In a renegotiation
with a server that supports it "the client MUST verify that the "renegotiation_info" extension is present", and with one that
does not "the client MUST verify that it does not contain" it (RFC 5746, 4.2). Whatever is wrong ends in "a fatal
handshake_failure alert". -/
def checkBinding (before : Option Binding) (takesOldServer : Bool) (all : List Tls.Extension) : Except Failure Bool := do
  let said ← match extension? .renegotiation_info all with
    | none => pure none
    | some data => (some ·.renegotiated_connection) <$> parseAs Tls.RenegotiationInfo.codec data
  match before, said with
  | none, none => if takesOldServer then return false else throw .handshake_failure
  | none, some said => if said.size = 0 then return true else throw .handshake_failure
  | some before, none => if before.isSecure then throw .handshake_failure else return false
  | some before, some said =>
    if before.isSecure && said == before.client ++ before.server then return true else throw .handshake_failure

/-- The ServerHello of TLS 1.2 (RFC 5246, 7.4.1.3), which `Net.Tls.Client` has found to have the version. `messages` are the
ClientHello and this message, `offered` the session ID in the ClientHello, and `session` the one that it has offered.

* The suite is "[t]he single cipher suite selected by the server from the list in ClientHello.cipher_suites", and one of TLS
  1.2; none of nobody (RFC 8701, 3.1), and not the signaling one, which "cannot be negotiated" (RFC 5746, 3.3).
* The compression is null, the only one that is offered.
* The session goes on when the server says its ID again: "This indicates a resumed session and dictates that the parties must
  proceed directly to the Finished messages." With a ticket the ID is the client's own, so that this "allows the client to
  easily differentiate when the server is resuming a session from when it is falling back to a full handshake" (RFC 5077, 3.4).
  An empty ID never says so, and where no session was offered the ID "will contain a different value identifying the new
  session" (RFC 5246, 7.4.1.3), also from the one that a client of TLS 1.3 makes up. When a ticket went out without an ID the
  next message says it (`Client.decided`).
* In a full handshake a client can want the extended secret (RFC 7627, 5.2).
* The protocol of ALPN is one that was offered, and just one (RFC 7301, 3.1), and none of nobody (RFC 8701, 3.1).
* With the limits of records it is as in TLS 1.3 (`recordLimits`). -/
def Client.start (offer : Offer) (choices : Choices) (chance : Chance) (messages : List Bytes) (hello : Tls13.ServerHello)
    (clientRandom offered : Bytes) (session : Option Session) (before : Option Binding := none) : Step := do
  let number := hello.cipher_suite
  if !offer.suites.contains number || Tls.isGrease number.value then throw .illegal_parameter
  let some suite := Suite.of number | throw .illegal_parameter
  if hello.legacy_compression_method != 0 then throw .illegal_parameter
  let asked := offer.others.map (·.extension_type) ++
    [.supported_groups, .signature_algorithms, .signature_algorithms_cert, .supported_versions, .key_share,
      .psk_key_exchange_modes, .post_handshake_auth] ++
    (if offer.serverName.isSome then [.server_name] else []) ++
    if offer.protocols.isEmpty then [] else [.application_layer_protocol_negotiation]
  checkExtensions asked (offer.suites.contains .TLS_EMPTY_RENEGOTIATION_INFO_SCSV) hello.extensions
  let has (type : Tls.ExtensionType) : Bool := (extension? type hello.extensions).isSome
  let isSecure ← checkBinding before choices.takesOldServer hello.extensions
  let _ ← recordLimits offer.others hello.extensions
  let protocol ← match extension? .application_layer_protocol_negotiation hello.extensions with
    | none => pure none
    | some data => match (← parseAs Tls.ProtocolNameList.codec data).protocol_name_list with
      | [protocol] =>
        let isOfNobody := protocol.size = 2 && Tls.isGrease (toNatBE protocol)
        if offer.protocols.contains protocol && !isOfNobody then pure (some protocol) else throw .illegal_parameter
      | _ => throw .illegal_parameter
  let fragment ← match extension? .max_fragment_length hello.extensions with
    | none => pure none
    | some data => (fun own => some (2 ^ (8 + own.value))) <$> parseAs Tls.MaxFragmentLength.codec data
  let isExtended := has .extended_master_secret
  let id := hello.legacy_session_id_echo
  let isAgain := id.size != 0 && id == offered
  if isAgain && session.isNone then throw .illegal_parameter
  let own : Client := {
    offer, choices, chance, messages, number, suite, clientRandom, serverRandom := hello.random, id, before, isSecure
    isExtended, fragment, protocol, hasStatus := has .status_request, hasTicket := has .SessionTicket
    undecided := if offered.size = 0 then session.filter (·.ticket.isSome) else none }
  match if isAgain then session else none with
  | some session =>
    let (own, outputs) ← own.resume session
    return (own, .accepted protocol hello.extensions :: outputs)
  | none =>
    if !isExtended && !choices.takesOldSecret then throw .handshake_failure
    return (own, [.accepted protocol hello.extensions])

end Net.Tls12
