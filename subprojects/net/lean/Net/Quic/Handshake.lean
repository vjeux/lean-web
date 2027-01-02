import Net.Quic.KeyPhases
import Net.Quic.Outgoing
import Net.Quic.Parameters
import Net.Quic.Spaces
import Net.Tls.Client
import Net.Tls.Server

/-!
# The handshake of QUIC

"QUIC uses the CRYPTO frame (Section 19.6) to transmit the cryptographic handshake" (RFC 9000, 7), which is that of TLS 1.3: "QUIC carries TLS handshake data in CRYPTO frames, each of which consists of a contiguous block of handshake data identified by an offset and length. Those frames are packaged into QUIC packets and encrypted under the current encryption level" (RFC 9001, 4).

`Handshake` has the machine of TLS for one of the ends, and what stands between it and the packets: the bytes of its messages in both directions, one stream for each of three levels, and the keys of all levels. "As shown in Figure 4, the interface from QUIC to TLS consists of four primary functions:" (see RFC 9001, 4.1)

* "* Sending and receiving handshake messages" (RFC 9001, 4.1): `push`, `next` and `receive`;
* "* Processing stored transport and application state from a resumed session and determining if it is valid to generate or accept 0-RTT data" (RFC 9001, 4.1): `Handshake.client` with a ticket;
* "* Rekeying (both transmit and receive)" (RFC 9001, 4.1): `apply`;
* "* Updating handshake state" (RFC 9001, 4.1): the events that `receive` gives.

"In particular, QUIC and TLS need to agree on which is responsible for validation of peer credentials, such as certificate validation [RFC5280]" (RFC 9001, 4.1): neither is. Whoever runs the connection gets the certificates as an event and says what they are (`certified`), as with TLS over TCP.
-/

namespace Net.Quic

/-- The machine of TLS: "This document describes how TLS 1.3 [TLS13] is used with QUIC" (see RFC 9001, 4.2). -/
inductive Engine where
  | client (own : Tls13.Client)
  | server (own : Tls13.Server)

/-- What a handshake finds out. [RFC 9000: 5.3/7, 15] -/
inductive HandshakeEvent where
  /-- The server's certificates, or the client's: the machine waits for what somebody says of them. "A client MUST authenticate the identity of the server. This typically involves verification that the identity of the server is included in a certificate and that the certificate is issued by a trusted entity (see for example [RFC2818])" (RFC 9001, 4.4). -/
  | certificate (chain : List Tls13.CertificateEntry)
  /-- The server wants a certificate. -/
  | wanted (request : Tls13.CertificateRequest)
  /-- What a client asks for: the server waits for `answer`. -/
  | greeted (own : Tls13.Greeting)
  /-- The protocol that both speak, and the bytes of the server's transport parameters, which count once the handshake is complete. -/
  | accepted (protocol : Option Bytes) (parameters : Option Bytes)
  /-- Whether the early data are taken: "A server accepts 0-RTT by sending an early_data extension in the EncryptedExtensions; see Section 4.2.10 of [TLS13]", and "A server rejects 0-RTT by sending the EncryptedExtensions without an early_data extension" (RFC 9001, 4.6.2). -/
  | early (isAccepted : Bool)
  /-- "In this document, the TLS handshake is considered complete when the TLS stack has reported that the handshake is complete. This happens when the TLS stack has both sent a Finished message and verified the peer's Finished message" (RFC 9001, 4.1.1). -/
  | complete
  /-- A ticket for another connection: "QUIC can use the session resumption feature of TLS 1.3. It does this by carrying NewSessionTicket messages in CRYPTO frames after the handshake is complete" (RFC 9001, 4.5). -/
  | ticket (own : Tls13.PreShared)
  | groups (own : List Tls.NamedGroup)
deriving DecidableEq

/-- What an endpoint chooses about its handshake. -/
structure HandshakeChoices where
  /-- How many bytes of CRYPTO frames wait at most for those before them: "Implementations MUST support buffering at least 4096 bytes of data received in out-of-order CRYPTO frames. Endpoints MAY choose to allow more data to be buffered during the handshake" (RFC 9000, 7.5). -/
  mostBuffered : Nat := 65536
  /-- How many it may be until the handshake is complete, where that is more: "If an endpoint's buffer is exceeded during the handshake, it can expand its buffer temporarily to complete the handshake" (RFC 9000, 7.5). Here it has all of that room from the beginning. -/
  mostInHandshake : Nat := 65536
  /-- Whether more than that behind the handshake is thrown away, and all that follows it, where else the connection ends: "Once the handshake completes, if an endpoint is unable to buffer all data in a CRYPTO frame, it MAY discard that CRYPTO frame and all CRYPTO frames received in the future, or it MAY close the connection with a CRYPTO_BUFFER_EXCEEDED error code" (RFC 9000, 7.5). Its packet counts as one that came: "Packets containing discarded CRYPTO frames MUST be acknowledged because the packet has been received and processed by the transport even though the CRYPTO frame was discarded" (RFC 9000, 7.5). -/
  dropsLate : Bool := false
  /-- Whether the peer hears only that the handshake has failed: "QUIC permits the use of a generic code in place of a specific error code; see Section 11 of [QUIC-TRANSPORT]. For TLS alerts, this includes replacing any alert with a generic alert, such as handshake_failure (0x0128 in QUIC). Endpoints MAY use a generic error code to avoid possibly exposing confidential information" (RFC 9001, 4.8). -/
  hidesAlerts : Bool := false
  keys : KeyChoices := {}
deriving DecidableEq, Repr

/-- The handshake messages of one level in both directions: "The CRYPTO frame can be sent in different packet number spaces (Section 12.3). The offsets used by CRYPTO frames to ensure ordered delivery of cryptographic handshake data start from zero in each packet number space" (RFC 9000, 7). "Each encryption level is associated with a different sequence of bytes, which is reliably transmitted to the peer in
CRYPTO frames" (RFC 9001, 4.1.3). [RFC 9000: 7/4; 19.6/3, 12, 13] -/
structure CryptoStream where
  /-- What goes out: "If QUIC needs to retransmit that data, it MUST use the same keys even if TLS has already updated to newer keys" (RFC 9001, 4), and so each level keeps its own. -/
  out : Outgoing := {}
  /-- What came, and of that the bytes of a message that isn't whole: "Implementations need to maintain a buffer of CRYPTO data received out of order" (RFC 9000, 7.5). "TLS is responsible for buffering handshake bytes that have arrived in order. QUIC is responsible for buffering handshake bytes that arrive out of order or for encryption levels that are not yet ready" (RFC 9001, 4.1.3). -/
  pieces : Pieces := {}
  buffer : Bytes := .empty
deriving DecidableEq, Repr

/-- The handshake of one end, and the keys that it gives: "Four encryption levels are used, producing keys for Initial, 0-RTT, Handshake, and 1-RTT packets. CRYPTO frames are carried in just three of these levels, omitting the 0-RTT level" (RFC 9001, 4.1.3). "At any time, the TLS stack at an endpoint will have a current sending encryption level and a receiving encryption level" (RFC 9001, 4.1.3). -/
structure Handshake where
  choices : HandshakeChoices := {}
  engine : Engine
  /-- The version of the first packet, and the one that is used. -/
  original : Version := .one
  version : Version := .one
  streams : PerSpace CryptoStream := .same {}
  /-- The level from which TLS reads now. -/
  level : NumberSpace := .initial
  /-- The keys of Initial packets: what is written has one version, and what comes can have another one for a while. -/
  initialWrite : Option PacketKeys := none
  initialReads : List (Version × PacketKeys) := []
  /-- Those of 0-RTT packets, with which a client writes and a server reads. -/
  early : Option PacketKeys := none
  /-- Those of Handshake packets, for writing and for reading. -/
  handshake : Option (PacketKeys × PacketKeys) := none
  /-- The secrets of 1-RTT packets, for writing and for reading, and the keys once both are there, which for a server is as soon as it has answered: "Even though 1-RTT keys are available to a server after receiving the first handshake messages from a client, it is missing assurances on the client state" (RFC 9001, 5.7). "Therefore, the server's use of 1-RTT keys before the handshake is complete is limited to sending data" (RFC 9001, 5.7), and nobody reads with them before
  `isComplete`: "Endpoints in either role MUST NOT decrypt 1-RTT packets from their peer prior to completing the handshake" (RFC 9001, 5.7). -/
  writeSecret : Option (Tls.CipherSuite × Bytes) := none
  readSecret : Option (Tls.CipherSuite × Bytes) := none
  application : Option KeyPhases := none
  isComplete : Bool := false
  /-- Whether nothing of CRYPTO frames is kept any more (`HandshakeChoices.dropsLate`). -/
  isDeaf : Bool := false
  /-- When it began. -/
  begun : Nat := 0

/-! ## Errors -/

/-- The code for an alert of TLS: "A TLS alert is converted into a QUIC connection error. The AlertDescription value is added to 0x0100 to produce a QUIC error code from the range reserved for CRYPTO_ERROR; see Section 20.1 of [QUIC-TRANSPORT]. The resulting value is sent in a QUIC CONNECTION_CLOSE frame of type 0x1c" (RFC 9001, 4.8). "QUIC CRYPTO frames only carry TLS handshake messages. TLS alerts are turned into QUIC
CONNECTION_CLOSE error codes; see Section 4.8" (RFC 9001, 4.1.3). Every one of them ends the connection: "a QUIC endpoint MUST treat any alert from TLS as if it were at the "fatal" level" (see RFC 9001, 4.8).
[RFC 9001: 4.8/1, 5] -/
def codeOfAlert (alert : Tls13.Failure) (isHidden : Bool := false) : Nat :=
  ErrorCode.CRYPTO_ERROR.1 + (if isHidden then Tls.AlertDescription.handshake_failure else alert).value

/-- What a step of a handshake gives, or the code of an error that ends the connection. -/
abbrev HandshakeStep := Except Nat (Handshake × List HandshakeEvent)

namespace Handshake

def isServer (own : Handshake) : Bool :=
  own.engine matches .server _

/-! ## What TLS does -/

/-- What one of the two machines does, for both alike. A `change_cipher_spec` never comes from them here: "QUIC also provides no means to carry a change_cipher_spec record" (see RFC 9001, 8.4). -/
inductive Done where
  | send (level : Tls13.Level) (message : Bytes)
  | keys (isOurs : Bool) (level : Tls13.Level) (suite : Tls.CipherSuite) (secret : Bytes)
  | event (own : HandshakeEvent)
  | nothing

def Done.ofClient : Tls13.Output → Done
  | .send level message => .send level message
  | .writeWith level suite secret => .keys true level suite secret
  | .readWith level suite secret => .keys false level suite secret
  | .changeCipherSpec => .nothing
  | .accepted protocol extensions => .event (.accepted protocol (Tls13.extension? .quic_transport_parameters extensions))
  | .early isAccepted => .event (.early isAccepted)
  | .certificate chain => .event (.certificate chain)
  | .wanted request => .event (.wanted request)
  | .complete => .event .complete
  | .ticket own => .event (.ticket own)
  | .groups own => .event (.groups own)

def Done.ofServer : Tls13.Output.OfServer → Done
  | .send level message => .send level message
  | .writeWith level suite secret => .keys true level suite secret
  | .readWith level suite secret => .keys false level suite secret
  | .changeCipherSpec | .answered _ _ => .nothing
  | .greeted own => .event (.greeted own)
  | .accepted protocol _ => .event (.accepted protocol none)
  | .early isTaken => .event (.early isTaken)
  | .certificate chain => .event (.certificate chain)
  | .complete => .event .complete
  | .ticket own => .event (.ticket own)

/-- The space of a level: "Each encryption level corresponds to a packet number space" (RFC 9001, 4). [RFC 9001: 4.1.3/8] -/
def spaceOf : Tls13.Level → NumberSpace
  | .plain => .initial
  | .handshake => .handshake
  | .early | .application => .application

/-- TLS reads from another level from now on: "When TLS provides keys for a higher encryption level, if there is data from a previous encryption level that TLS has not consumed, this MUST be treated as a connection error of type PROTOCOL_VIOLATION" (RFC 9001, 4.1.3). -/
def move (own : Handshake) (space : NumberSpace) : Except Nat Handshake :=
  let one := own.streams.get own.level
  if own.level = space then .ok own
  else if !one.buffer.isEmpty || !one.pieces.waiting.isEmpty then .error ErrorCode.PROTOCOL_VIOLATION
  else .ok { own with level := space }

/-- The keys of 1-RTT packets, once both secrets are there. -/
def withApplication (own : Handshake) : Except Nat Handshake :=
  match own.application, own.writeSecret, own.readSecret with
  | none, some (suite, write), some (_, read) =>
    match (PacketSuite.of suite own.version).bind (KeyPhases.start own.choices.keys · write read) with
    | some phases => .ok { own with application := some phases, writeSecret := none, readSecret := none }
    | none => .error ErrorCode.INTERNAL_ERROR
  | _, _, _ => .ok own

/-- Do one of the things that TLS says: "After processing inputs, TLS might produce handshake bytes, keys for new encryption levels, or both" (RFC 9001, 4.1.4).

* "When TLS provides handshake bytes to be sent, they are appended to the handshake bytes for the current encryption level" (RFC 9001, 4.1.3), and "The encryption level then determines the type of packet that the resulting CRYPTO frame is carried in; see Table 1" (RFC 9001, 4.1.3).
* "As keys at a given encryption level become available to TLS, TLS indicates to QUIC that reading or writing keys at that encryption level are available" (RFC 9001, 4.1.4): a secret, with "* An Authenticated Encryption with Associated Data (AEAD) function" and "* A Key Derivation Function (KDF)" (RFC 9001, 4.1.4) by the suite. "These values are based on the values that TLS negotiates and are used by QUIC to
  generate packet and header protection keys; see Section 5 and Section 5.4" (RFC 9001, 4.1.4).
* The keys of Handshake packets come for both directions at once: "QUIC also needs access to keys that might not ordinarily be available to a TLS implementation. For instance, a client might need to acknowledge Handshake packets before it is ready to send CRYPTO frames at that encryption level. TLS therefore needs to provide keys to QUIC before it might produce them for its own use" (RFC 9001, 4.1.4). Records have one level at a time, so a server
  that takes early data gets their keys in place of those, and both are here. They are made once, for TLS forgets these secrets when it has sent its Finished.
* "a client SHOULD discard 0-RTT keys as soon as it installs 1-RTT keys as they have no use after that moment" (see RFC 9001, 4.9.3).

Keys that can't be made are a mistake of ours. [RFC 9001: 4.1.3/16, 36; 4.1.5/5 to 7; 8.3/2] -/
def apply (own : Handshake) (done : Done) : HandshakeStep := do
  let keysOf (version : Version) (suite : Tls.CipherSuite) (secret : Bytes) : Except Nat PacketKeys :=
    ((PacketSuite.of suite version).bind (PacketKeys.of · secret)).elim (.error ErrorCode.INTERNAL_ERROR) .ok
  let ofHandshake (own : Handshake) (suite : Tls.CipherSuite) : Except Nat Handshake := do
    if own.handshake.isSome then return own
    let secrets := match own.engine with | .client tls => tls.handshake | .server tls => tls.handshake
    let (client, server) := (← keysOf own.version suite secrets.client, ← keysOf own.version suite secrets.server)
    return { own with handshake := some (if own.isServer then (server, client) else (client, server)) }
  match done with
  | .nothing => return (own, [])
  | .send level message =>
    return ({ own with streams := own.streams.modify (spaceOf level) fun one => { one with out := one.out.push message } }, [])
  | .keys _ .plain _ _ => return (own, [])
  | .keys _ .early suite secret =>
    let own := { own with early := some (← keysOf own.original suite secret) }
    if own.isServer then return (← (← ofHandshake own suite).move .handshake, []) else return (own, [])
  | .keys isOurs .handshake suite _ =>
    let own ← ofHandshake own suite
    return (← if isOurs then .ok own else own.move .handshake, [])
  | .keys true .application suite secret =>
    let read := match own.engine with | .client _ => own.readSecret | .server tls => some (suite, tls.application.client)
    return (← { own with writeSecret := some (suite, secret), readSecret := read }.withApplication, [])
  | .keys false .application suite secret => return (← { ← own.move .application with readSecret := some (suite, secret) }.withApplication, [])
  | .event .complete =>
    if own.application.isNone then throw ErrorCode.INTERNAL_ERROR
    return ({ own with writeSecret := none, readSecret := none, isComplete := true, early := if own.isServer then own.early else none }, [.complete])
  -- "A client SHOULD stop sending 0-RTT data if it receives an indication that 0-RTT data has been rejected" (RFC 9001, 5.6).
  | .event (.early false) => return (if own.isServer then own else { own with early := none }, [.early false])
  | .event event => return (own, [event])

def perform (own : Handshake) (all : List Done) : HandshakeStep :=
  all.foldlM (fun (own, events) done => do let (own, more) ← own.apply done; return (own, events ++ more)) (own, [])

/-- A step of the client's machine, or of the server's. -/
def ofClient (own : Handshake) : Tls13.Step → HandshakeStep
  | .ok (tls, outputs) => { own with engine := .client tls }.perform (outputs.map .ofClient)
  | .error alert => .error (codeOfAlert alert own.choices.hidesAlerts)

def ofServer (own : Handshake) : Tls13.Step.OfServer → HandshakeStep
  | .ok (tls, outputs) => { own with engine := .server tls }.perform (outputs.map .ofServer)
  | .error alert => .error (codeOfAlert alert own.choices.hidesAlerts)

/-! ## Beginning -/

/-- An offer of TLS as QUIC needs it, with the transport parameters of the client: "Before starting the handshake, QUIC provides TLS with the transport parameters (see Section 8.2) that it wishes to carry" (RFC 9001, 4.1.3).

* "QUIC transport parameters are carried in a TLS extension" (RFC 9001, 8.2), for "QUIC includes the encoded transport parameters in the cryptographic handshake" (RFC 9000, 7.4). "The quic_transport_parameters extension is carried in the ClientHello and the EncryptedExtensions messages during the handshake. Endpoints MUST send the quic_transport_parameters extension; endpoints that receive ClientHello or EncryptedExtensions messages without the
  quic_transport_parameters extension MUST close the connection with an error of type 0x016d (equivalent to a fatal TLS missing_extension alert, see Section 4.8)" (RFC 9001, 8.2).
* "TLS uses Application-Layer Protocol Negotiation [ALPN] to select an application protocol" (RFC 9001, 8.1): "When using ALPN, endpoints MUST immediately close a connection (see Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS alert (QUIC error code 0x0178; see Section 4.8) if an application protocol is not negotiated. While [ALPN] only specifies that servers use this alert, QUIC clients MUST use error 0x0178 to terminate a
  connection when ALPN negotiation fails" (RFC 9001, 8.1). "Endpoints MUST explicitly negotiate an application protocol" (RFC 9000, 7).
* "Clients MUST NOT offer TLS versions older than 1.3" (RFC 9001, 4.2).
* "A client MUST NOT request the use of the TLS 1.3 compatibility mode" (RFC 9001, 8.4).

[RFC 9000: 7/13; 7.4/1; RFC 9001: 4.2/7; 8.1/3] -/
def offerOf (offer : Tls13.Offer) (parameters : Bytes) : Tls13.Offer :=
  { offer with
    carrier := .quic, isCompatible := false, takesLaterRequests := false
    versions := offer.versions.filter fun version => version = Tls13.Carrier.quic.version13 || Tls.isGrease version
    others := offer.others.filter (·.extension_type != .quic_transport_parameters) ++ [⟨.quic_transport_parameters, parameters⟩]
    needed := [(.application_layer_protocol_negotiation, .no_application_protocol), (.quic_transport_parameters, .missing_extension)] }

/-- The keys of Initial packets for a connection ID: "The Destination Connection ID field from the first Initial packet sent by a client is used to determine packet protection keys for Initial packets" (RFC 9000, 7.2), and "These keys change after receiving a Retry packet; see Section 5.2 of [QUIC-TLS]" (RFC 9000, 7.2). -/
def withInitialKeys (own : Handshake) (connectionId : Bytes) (version : Version) (keepsReads : Bool := false) : Option Handshake := do
  let (client, server) ← initialKeys connectionId version
  let (write, read) := if own.isServer then (server, client) else (client, server)
  return { own with initialWrite := some write, initialReads := (version, read) :: if keepsReads then own.initialReads else [] }

/-- A client begins: "A QUIC client starts TLS by requesting TLS handshake bytes from TLS. The client acquires handshake bytes before sending its first packet" (RFC 9001, 4.1.3). Its first packet goes to `connectionId`.

With a ticket in `psks` it goes on with a session of before, and `hasEarly` sends application data at once: "A client that wishes to send 0-RTT packets uses the early_data extension in the ClientHello message of a subsequent handshake; see Section 4.2.10 of [TLS13]. It then sends application data in 0-RTT packets" (RFC 9001, 4.6.1). "If 0-RTT is possible, it is ready after the client sends a TLS ClientHello message or the server receives that
message" (RFC 9001, 4.1.4). "Accordingly, the max_early_data_size parameter is repurposed to hold a sentinel value 0xffffffff to indicate that the server is willing to accept QUIC 0-RTT data" (RFC 9001, 4.6.1), so only such a ticket can do that.

`none` for an offer that nobody may make, and for one without a protocol. [RFC 9000: 17.2.2/22; RFC 9001: 4.1.5/5; 4.3/1; 4.5/3] -/
def client (offer : Tls13.Offer) (parameters connectionId : Bytes) (version : Version) (chance : Tls13.Chance) (choices : HandshakeChoices := {}) (psks : List (Tls13.PreShared × Nat) := []) (hasEarly : Bool := false) (now : Nat := 0) :
    Option (Handshake × List HandshakeEvent) := do
  guard (!offer.protocols.isEmpty && (!hasEarly || (psks.head?).any (·.1.mostEarly = 0xffffffff)))
  let (tls, outputs) ← Tls13.Client.start (offerOf offer parameters) { chance with session := .empty } psks hasEarly (now / 1000)
  let own ← ({ choices, engine := .client tls, original := version, version, begun := now } : Handshake).withInitialKeys connectionId version
  (own.perform (outputs.map .ofClient)).toOption

/-- A server begins with the first Initial packet of a client, which went to `connectionId`: "A QUIC server starts the process by providing TLS with the client's handshake bytes" (see RFC 9001, 4.1.3).
[RFC 9001: 4.1.5/6] -/
def server (service : Tls13.Service) (connectionId : Bytes) (version : Version) (choices : HandshakeChoices := {}) (now : Nat := 0) : Option Handshake := do
  let service := { service with carrier := .quic, versions := [Tls13.Carrier.quic.version13], recordLimit := none, takesFragmentLength := false }
  guard service.isValid
  ({ choices, engine := .server { service }, original := version, version, begun := now } : Handshake).withInitialKeys connectionId version

/-- The server has chosen another version than that of the first packet (RFC 9369, 4.1): "Once the client has learned the negotiated version, it SHOULD send subsequent Initial packets using that version" (RFC 9369, 4.1). A server goes on reading Initial packets of the first one. -/
def adopt (own : Handshake) (connectionId : Bytes) (version : Version) : Option Handshake :=
  ({ own with version }).withInitialKeys connectionId version own.isServer

/-! ## What comes -/

/-- One message, which is whole, goes to TLS. Three things are otherwise than with records:

* "QUIC clients MUST use error 0x0178 to terminate a connection when ALPN negotiation fails" (see RFC 9001, 8.1), also where the server has chosen a protocol that the client has not named: "Similarly, a client MUST treat the selection of an incompatible application protocol by a server as a connection error of type 0x0178" (RFC 9001, 8.1). Over TCP that is an `illegal_parameter`.

* "clients MUST treat receipt of such messages as a connection error of type PROTOCOL_VIOLATION" (see RFC 9001, 4.4), which are requests for a certificate behind the handshake;
* "A client MUST treat receipt of a NewSessionTicket that contains an early_data extension with any other value as a connection error of type PROTOCOL_VIOLATION" (RFC 9001, 4.6.1), any but 0xffffffff.

And a KeyUpdate is none that TLS expects: "Endpoints MUST treat the receipt of a TLS KeyUpdate message as a connection error of type 0x010a, equivalent to a fatal TLS alert of unexpected_message; see Section 4.8" (RFC 9001, 6). "From the perspective of QUIC, HelloRetryRequest is not differentiated from other cryptographic handshake messages that are carried in Initial packets" (RFC 9001, 4.7).
[RFC 9001: 4.1.3/20; 4.1.5/7] -/
def take (own : Handshake) (message : Bytes) (now : Nat) : HandshakeStep := do
  match own.engine with
  | .server tls => own.ofServer (tls.receive message)
  | .client tls =>
    let isConnected := tls.stage == .connected
    if isConnected && message[0]? = some Tls.HandshakeType.certificate_request.value.toUInt8 then throw ErrorCode.PROTOCOL_VIOLATION
    match (Tls13.Handshake.received tls.hash.outputSize .X509).parse message with
    | .ok { variant := .new_session_ticket ticket, .. } =>
      if isConnected && (Tls13.extension? .early_data ticket.extensions).any (· != Crypto.ofNatBE 4 0xffffffff) then throw ErrorCode.PROTOCOL_VIOLATION
    | .ok { variant := .encrypted_extensions said, .. } =>
      let chosen := ((Tls13.extension? .application_layer_protocol_negotiation said.extensions).bind fun data => (Tls.ProtocolNameList.codec.parse data).toOption).elim [] (·.protocol_name_list)
      if !chosen.all tls.offer.protocols.contains then throw (codeOfAlert .no_application_protocol own.choices.hidesAlerts)
    | _ => pure ()
    own.ofClient (tls.receive message (tls.psks.map fun (_, age) => age + (now - own.begun) / 1000))

/-- Give TLS all messages that are whole. How long one may be TLS says itself: "To avoid excessive buffering at multiple layers, QUIC implementations SHOULD provide an interface for the cryptographic protocol implementation to communicate its buffering limits" (RFC 9000, 4), which is `mostMessage`. "If the result of this process is that new data is available, then it is delivered to TLS in order" (RFC 9001, 4.1.3). When TLS moves to another level, what came there before goes on with it: "Once TLS moves to receiving from this encryption level, saved data can be provided to TLS" (RFC 9001, 4.1.3). Each round takes a message or moves, so `fuel` is enough with one for each byte and each level. A message that is longer
than the client takes ends the connection at once. [RFC 9001: 4.1.3/30, 42; 4.1.5/12] -/
def deliver (now : Nat) : (fuel : Nat) → Handshake → List HandshakeEvent → HandshakeStep
  | 0, own, events => .ok (own, events)
  | fuel + 1, own, events => do
    let one := own.streams.get own.level
    let (bytes, pieces) := one.pieces.read one.pieces.ready
    let buffer := one.buffer ++ bytes
    let most := match own.engine with | .client tls => tls.offer.mostMessage | .server tls => tls.service.mostMessage
    let length := Crypto.toNatBE (buffer.extract 1 4)
    if 4 ≤ buffer.size && most < length then throw (codeOfAlert .decode_error own.choices.hidesAlerts)
    if buffer.size < 4 || buffer.size < 4 + length then return ({ own with streams := own.streams.set own.level { one with pieces, buffer } }, events)
    let own := { own with streams := own.streams.set own.level { one with pieces, buffer := buffer.extract (4 + length) buffer.size } }
    let (own, more) ← own.take (buffer.extract 0 (4 + length)) now
    deliver now fuel own (events ++ more)

/-- A CRYPTO frame came in a packet of this space: "When an endpoint receives a QUIC packet containing a CRYPTO frame from the network, it proceeds as follows:" (see RFC 9001, 4.1.3)

* "* If the packet uses the current TLS receiving encryption level, sequence the data into the input flow as usual. As with STREAM frames, the offset is used to find the proper location in the data sequence" (RFC 9001, 4.1.3).
* "* If the packet is from a previously installed encryption level, it MUST NOT contain data that extends past the end of previously received data in that flow. Implementations MUST treat any violations of this requirement as a connection error of type PROTOCOL_VIOLATION" (RFC 9001, 4.1.3). All that came there was read.
* "* If the packet is from a new encryption level, it is saved for later processing by TLS" (RFC 9001, 4.1.3).

"The largest offset delivered on a stream -- the sum of the offset and data length -- cannot exceed 2^62-1. Receipt of a frame that exceeds this limit MUST be treated as a connection error of type FRAME_ENCODING_ERROR or CRYPTO_BUFFER_EXCEEDED" (RFC 9000, 19.6). "QUIC does not provide any means of flow control for CRYPTO frames; see Section 7.5 of [QUIC-TRANSPORT]" (RFC 9001, 4.1.3), so what waits has a limit of its own: "If an endpoint does not expand
its buffer, it MUST close the connection with a CRYPTO_BUFFER_EXCEEDED error code" (RFC 9000, 7.5), also behind the handshake, where the room can be less than in it.
[RFC 9000: 4/5; RFC 9001: 4.1.3/2, 41] -/
def receive (own : Handshake) (space : NumberSpace) (place : Nat) (data : Bytes) (now : Nat) : HandshakeStep := do
  let stop := place + data.size
  if 2 ^ 62 ≤ stop then throw ErrorCode.FRAME_ENCODING_ERROR
  let one := own.streams.get space
  if own.isDeaf then return (own, [])
  if rank space < rank own.level then
    if one.pieces.start < stop then throw ErrorCode.PROTOCOL_VIOLATION
    return (own, [])
  let pieces := one.pieces.add place data
  let most := if own.isComplete then own.choices.mostBuffered else max own.choices.mostBuffered own.choices.mostInHandshake
  if most < pieces.size - pieces.ready then
    if own.isComplete && own.choices.dropsLate then return ({ own with isDeaf := true }, [])
    throw ErrorCode.CRYPTO_BUFFER_EXCEEDED
  let own := { own with streams := own.streams.set space { one with pieces } }
  if space = own.level then deliver now (own.streams.toList.foldl (fun all (_, one) => all + one.pieces.size + one.buffer.size) 3) own [] else return (own, [])
where
  rank : NumberSpace → Nat
    | .initial => 0
    | .handshake => 1
    | .application => 2

/-! ## What somebody says -/

/-- What the certificates of the peer are. `now` is in microseconds here and in `answer`, and TLS counts milliseconds. -/
def certified (own : Handshake) (said : Except Tls13.Problem Tls13.Subject) (now : Nat) : HandshakeStep :=
  match own.engine with
  | .client tls => own.ofClient (tls.certified said)
  | .server tls => own.ofServer (tls.certified said (now / 1000))

/-- The certificate of a client, or that it has none. -/
def identified (own : Handshake) (identity : Tls13.Identity) : HandshakeStep :=
  match own.engine with
  | .client tls => own.ofClient (tls.identified identity)
  | .server _ => .ok (own, [])

/-- What a server has for a client. -/
def answer (own : Handshake) (stock : Tls13.Stock) (chance : Tls13.Chance.OfServer) (now : Nat) : HandshakeStep :=
  match own.engine with
  | .server tls => own.ofServer (tls.answerAt stock chance (now / 1000))
  | .client _ => .ok (own, [])

/-- A ticket of a server, good for 0-RTT with `isEarly`. -/
def giveTicket (own : Handshake) (identity : Bytes) (ageAdd lifetime : Nat) (isEarly : Bool) : HandshakeStep :=
  match own.engine with
  | .server tls => match tls.ticket identity ageAdd lifetime (if isEarly then 0xffffffff else 0) with
    | some step => own.ofServer (.ok step)
    | none => .ok (own, [])
  | .client _ => .ok (own, [])

/-! ## What goes out -/

/-- Whether a level has handshake bytes to send. -/
def hasCrypto (own : Handshake) (space : NumberSpace) : Bool :=
  let out := (own.streams.get space).out
  !out.lost.parts.isEmpty || out.sent < out.stop

/-- The next CRYPTO frame of a level, in at most this many bytes, and which bytes it has. "Each chunk of data that is produced by TLS is associated with the set of keys that TLS is currently using" (RFC 9001, 4). Its type has 1 byte, and its length 1 or 2.
[RFC 9000: 17.2.2/14, 23, 25; RFC 9001: 4.1.3/2, 15; 4.1.4/20; 4.9/4] -/
def next (own : Handshake) (space : NumberSpace) (bytes : Nat) : Option (CryptoFrame × (Nat × Nat) × Handshake) := do
  let one := own.streams.get space
  let front := 1 + VarInt.shortest one.out.place
  let most := if front + 1 + 63 ≤ bytes then bytes - front - 2 else bytes - front - 1
  let ((first, data), out) ← one.out.next (min most 16383) one.out.stop
  return ({ offset := .of first, crypto_data := data }, (first, first + data.size), { own with streams := own.streams.set space { one with out } })

/-- What became of such a frame: "* Data sent in CRYPTO frames is retransmitted according to the rules in [QUIC-RECOVERY], until all data has been acknowledged" (RFC 9000, 13.3). [RFC 9001: 4/3] -/
def acked (own : Handshake) (space : NumberSpace) (first last : Nat) : Handshake :=
  { own with streams := own.streams.modify space fun one => { one with out := one.out.ack first last } }

/-- [RFC 9001: 4/3] -/
def lost (own : Handshake) (space : NumberSpace) (first last : Nat) : Handshake :=
  { own with streams := own.streams.modify space fun one => { one with out := one.out.lose first last } }

/-- Without the keys of a level, and what it still had to send: "Any data in CRYPTO frames is discarded -- and no longer retransmitted -- when Initial keys are discarded" (RFC 9000, 17.2.2.1), and "Like Initial packets (see Section 17.2.2.1), data in CRYPTO frames for Handshake packets is discarded -- and no longer retransmitted -- when Handshake protection keys are discarded" (RFC 9000, 17.2.4). "Data in CRYPTO frames for Initial and Handshake packets is discarded when
keys for the corresponding packet number space are discarded" (RFC 9000, 13.3). -/
def discard (own : Handshake) (space : NumberSpace) : Handshake :=
  let own := { own with streams := own.streams.modify space fun one => { one with out := {}, buffer := .empty } }
  match space with
  | .initial => { own with initialWrite := none, initialReads := [] }
  | .handshake => { own with handshake := none }
  | .application => own

/-- A Retry packet came: everything goes out again from the beginning, the same bytes: "A client MUST use the same cryptographic handshake message it included in this packet" (RFC 9000, 17.2.5.3).
[RFC 9000: 17.2.2/15] -/
def again (own : Handshake) : Handshake :=
  { own with streams := own.streams.modify .initial fun one => { one with out := one.out.lose 0 one.out.sent } }

end Handshake

end Net.Quic
