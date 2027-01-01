import Net.Tls.Hello12

/-!
# A client's handshake of TLS 1.2, behind the ServerHello

The messages of the server one after the other, and what the client sends behind them (RFC 5246, 7.3 and 7.4). `Net.Tls.Hello12`
has the machine and its beginning.
-/

namespace Net.Tls12

open Crypto
open Net.Tls13 (Failure Subject Problem parseAs extension? sure)

/-! ## The server's flight -/

/-- The certificates of the server (RFC 5246, 7.4.2): "This message will always immediately follow the ServerHello message." In
all exchanges here it is authenticated, so one certificate has to be there; and in another handshake it is the one of before,
where the stack takes no other (RFC 5746, 5). -/
def Client.takeCertificate (own : Client) (certificate : Certificate) : Step := do
  let chain := certificate.certificate_list
  if chain.isEmpty then throw .decode_error
  if !own.choices.takesOtherCertificate && own.before.any (·.chain != chain) then throw .illegal_parameter
  let stage : Stage := if own.hasStatus then .status else if own.suite.isEphemeral then .keyExchange else .request
  let outputs := if own.hasStatus then [] else [.certificate chain none false]
  return ({ own with chain, stage }, outputs)

/-- A `CertificateStatus`, "immediately after the "Certificate" message" (RFC 6066, 8), or none: "Note that a server MAY also
choose not to send a "CertificateStatus" message". Whoever looks at the certificates gets it with them and answers for it:
clients "MUST check the OCSP response and abort the handshake if the response is not satisfactory with
bad_certificate_status_response(113) alert" (`Problem.status`). -/
def Client.withStatus (own : Client) (status : Option Tls.CertificateStatus) : Client × List Output :=
  let answer := status.map fun status => match status.response with | .ocsp answer => answer
  ({ own with status := answer, stage := if own.suite.isEphemeral then .keyExchange else .request },
    [.certificate own.chain answer false])

/-- What the server signs for an ephemeral key: `client_random`, `server_random` and `params` (RFC 5246, 7.4.3; RFC 8422, 5.4).
In TLS 1.2 "[t]emporary parameters are hashed with the hello.random values before signing to ensure that attackers do not replay
old parameters" (RFC 5246, F.1.1.3). -/
def Client.signedParams (own : Client) : ServerKeyExchange → Option Bytes
  | .dhe_rsa params _ => (ServerKeyExchange.Signed.codec.write
      { client_random := own.clientRandom, server_random := own.serverRandom, params }).toOption
  | .ec_diffie_hellman params _ => (Signature.rsa.Signed.codec.write
      { client_random := own.clientRandom, server_random := own.serverRandom, params }).toOption
  | _ => none

/-- The signature of a ServerKeyExchange. -/
def signatureOf : ServerKeyExchange → Option DigitallySigned
  | .dhe_rsa _ signed => some signed
  | .ec_diffie_hellman _ (.ecdsa signed) | .ec_diffie_hellman _ (.ed25519 signed) | .ec_diffie_hellman _ (.ed448 signed) |
    .ec_diffie_hellman _ (.rsa signed) => some signed
  | _ => none

/-- The key of a server and what goes with it, as whoever has verified the certificates says (`Client.certified`): it goes with
the suite, "[t]he certificate MUST be appropriate for the negotiated cipher suite's key exchange algorithm" (RFC 5246, 7.4.2),
its size is one that the client takes, for "[a]pplications should also enforce minimum and maximum key sizes" (RFC 5246, D.3),
and the signature of the ephemeral key is right, "a signature over the server's key exchange parameters" (RFC 5246, 7.4.3). -/
def Client.checkSubject (own : Client) (subject : Subject) : Except Failure Unit := do
  if !isForSuite own.suite own.offer.groups subject || !Tls13.isSized own.offer.keySizes.1 own.offer.keySizes.2 subject.key then
    throw .unsupported_certificate
  if let some (exchange, content) := own.params then
    let some signed := signatureOf exchange | throw .illegal_parameter
    checkSigned own.offer.schemes subject.key content signed own.choices.takesAbsentParameters

/-- A ServerKeyExchange with an ephemeral key. While nobody has said what the server's key is, its signature waits. -/
def Client.takeKeyExchange (own : Client) (exchange : ServerKeyExchange) : Step := do
  let some content := own.signedParams exchange | throw .illegal_parameter
  let own := { own with params := some (exchange, content), stage := .request }
  if let some subject := own.subject then own.checkSubject subject
  return (own, [])

/-- A CertificateRequest: "A non-anonymous server can optionally request a certificate from the client, if appropriate for the
selected cipher suite" (RFC 5246, 7.4.4). -/
def Client.takeRequest (own : Client) (request : CertificateRequest) : Client × List Output :=
  ({ own with request := some request, stage := .done }, [.wanted request])

/-! ## The client's flight -/

/-- Whether a certificate type goes with a scheme: `rsa_sign` for RSA keys, and `ecdsa_sign` for ECDSA's, where "client
certificates with EdDSA public keys also use this mechanism" (RFC 8422, 3). -/
def isOfType (types : List Tls.ClientCertificateType) (scheme : Tls.SignatureScheme) : Bool :=
  let isRsa := [.rsa_pkcs1_sha1, .rsa_pkcs1_sha256, .rsa_pkcs1_sha384, .rsa_pkcs1_sha512, .rsa_pss_rsae_sha256,
    .rsa_pss_rsae_sha384, .rsa_pss_rsae_sha512, .rsa_pss_pss_sha256, .rsa_pss_pss_sha384, .rsa_pss_pss_sha512].contains scheme
  types.contains (if isRsa then .rsa_sign else .ecdsa_sign)

/-- The scheme that a certificate signs with for a request (RFC 5246, 7.4.4 and 7.4.8): "The hash and signature algorithms used
in the signature MUST be one of those present in the supported_signature_algorithms field of the CertificateRequest message",
the first one of these, for they are "listed in descending order of preference", that goes with its key and with the types of
certificates that the server wants; and its key is a point that the server can read (`hasPlainPoint`). -/
def schemeFor (request : CertificateRequest) (key : Tls.PeerKey) : Option Tls.SignatureScheme :=
  (request.supported_signature_algorithms.map schemeOf).find? fun scheme =>
    (Tls.algorithm? scheme).isSome && Tls.isCompatible false scheme key && hasPlainPoint key &&
      isOfType request.certificate_types scheme

/-- Whether a certificate is what a request wants (RFC 5246, 7.4.4 and 7.4.6): its key signs as was asked; its certificates
"MUST be signed using a hash/signature algorithm pair found in supported_signature_algorithms", but for one that is signed with
its own key; and "[i]f the certificate_authorities list in the certificate request message was non-empty, one of the
certificates in the certificate chain SHOULD be issued by one of the listed CAs". -/
def isWanted (request : CertificateRequest) (own : Tls13.Candidate) : Bool :=
  let asked := request.supported_signature_algorithms.map schemeOf
  own.subject.maySign.getD true && (schemeFor request own.subject.key).isSome &&
    (Tls13.pathProblem? asked ((own.links.filter (!·.isSelfSigned)).map (·.signed))).isNone &&
    (request.certificate_authorities.isEmpty || own.links.any (request.certificate_authorities.contains ·.issuer))

/-- The answer with a certificate, and with none for `none`: "If no suitable certificate is available, the client MUST send a
certificate message containing no certificates" (RFC 5246, 7.4.6). -/
def Identity.of (request : CertificateRequest) (own : Option Tls13.Candidate) : Identity :=
  match own.bind fun own => (schemeFor request own.subject.key).map (own, ·) with
  | none => {}
  | some (own, scheme) =>
    { chain := own.links.filterMap fun link => match link.entry.variant with | .X509 bytes => some bytes | _ => none
      sign := some (scheme, own.sign scheme) }

/-- Whether application data may go out behind the client's Finished (RFC 7918, 4 and 5): the stack wants it; the cipher is an
AEAD with keys of 128 bits or more, for "none of the ciphers specified in [RFC4492] and [RFC5246] can be recommended"; TLS 1.2
is the latest version that has it; and the exchange, its parameters and the client's certificate are on the lists of the stack
(`EarlyRules`): a curve of at least 256 bits, which all curves here have, or one of the "well-known DH groups" of as many bits
as it wants, and no signature of the client (RFC 7918, 5.3). Over a finite field the client also has to have offered one that is
that strong, as it "SHOULD offer at least one of these in the initial handshake if they contemplate using the False Start protocol
modification with an FFDHE cipher suite", and it "MUST NOT use the False Start protocol modification if the server […] sends a
group that is not cryptographically strong from the client's perspective" (RFC 7919, 8.9). -/
def Client.canStartEarly (own : Client) : Bool :=
  let rules := own.choices.early
  let isStrong := match own.suite.protection with | .aead .. => 16 ≤ own.suite.keySize | .block .. => false
  let isListed := rules.exchanges.contains own.suite.exchange && match own.params with
    | some (.dhe_rsa params _, _) =>
      let strong := Tls13.finiteFields.filter fun (_, _, _, p) => rules.leastField ≤ p.log2 + 1
      strong.any (fun (_, _, g, p) => toNatBE params.dh_p = p && toNatBE params.dh_g = g) &&
        strong.any fun (_, number, _) => own.offer.groups.contains ⟨number⟩
    | some _ => true
    | none => !own.suite.isEphemeral
  own.choices.startsEarly && isStrong && isListed && (rules.withCertificate || (own.identity.map (·.chain)).getD [] = []) &&
    (!rules.needsProtocol || own.protocol.isSome)

/-- What the client sends once the server's flight is there, its certificates are good, and its request has an answer (RFC 5246,
7.3 and 7.4): "If the server has sent a CertificateRequest message, the client MUST send the Certificate message. The
ClientKeyExchange message is now sent"; a CertificateVerify, "only sent following a client certificate that has signing
capability", over all messages before it (RFC 5246, 7.4.8); and Finished under the new keys, whose `verify_data` is over all of
these (RFC 5246, 7.4.9). The premaster secret goes: it "should be deleted from memory once the master_secret has been computed"
(RFC 5246, 8.1). -/
def Client.finish (own : Client) : Step := do
  let some subject := own.subject | return (own, [])
  if own.stage != .answer || own.request.isSome && own.identity.isNone then return (own, [])
  let (exchange, secret) ← match own.params, subject.key with
    | some (.ec_diffie_hellman params _, _), _ => agreeOnCurve own.offer.groups own.chance params
    | some (.dhe_rsa params _, _), _ => agreeOnField own.choices.leastField own.offer.groups own.chance params
    | none, .rsa key => encryptSecret own.chance key
    | _, _ => throw .illegal_parameter
  let certificate ← match own.request, own.identity with
    | some _, some identity =>
      (fun message => [message]) <$> writeMessage .certificate (.certificate { certificate_list := identity.chain })
    | _, _ => pure []
  let keyExchange ← writeMessage .client_key_exchange (.client_key_exchange exchange) own.suite.exchange
  let first := certificate ++ [keyExchange]
  let own := { own with messages := own.messages ++ first }
  let master := if own.isExtended then extendedMasterSecret own.suite.hash secret own.transcript
    else masterSecret own.suite.hash secret own.clientRandom own.serverRandom
  let verify ← match own.identity.filter (!·.chain.isEmpty), own.request with
    | some identity, some request =>
      let some (scheme, sign) := identity.sign | throw .internal_error
      if !(request.supported_signature_algorithms.map schemeOf).contains scheme then throw .internal_error
      -- "Here handshake_messages refers to all handshake messages sent or received, starting at client hello and up to, but not
      -- including, this message" (RFC 5246, 7.4.8).
      let some signature := sign (own.messages.foldl (· ++ ·) .empty) | throw .internal_error
      (fun message => [message]) <$>
        writeMessage .certificate_verify (.certificate_verify { signed := { algorithm := pairOf scheme, signature } })
    | _, _ => pure []
  let own := { own with messages := own.messages ++ verify, master, chance := {} }
  let (writes, reads) := own.suite.keys master own.clientRandom own.serverRandom
  let clientData := verifyData own.suite.hash true master own.transcript
  let finished ← writeMessage .finished (.finished { verify_data := clientData })
  let early := if own.canStartEarly then [Output.falseStart] else []
  let own := { own with messages := own.messages ++ [finished], clientData, reads := some reads
                        stage := if own.hasTicket then .ticket else .changeCipherSpec }
  return (own, (first ++ verify).map .send ++ [.writeWith own.number writes, .send finished] ++ early)

/-- What somebody says of the server's certificates: the first one's key and what it may do, or what is wrong with them. -/
def Client.certified (own : Client) (said : Except Problem Subject) : Step := do
  if own.chain.isEmpty || own.subject.isSome || own.resumed.isSome then return (own, [])
  let subject ← said.mapError Problem.alert
  own.checkSubject subject
  { own with subject := some subject }.finish

/-- The client's certificate, or that it has none, for the request of the server. -/
def Client.identified (own : Client) (identity : Identity) : Step :=
  { own with identity := some identity }.finish

/-- The ServerHelloDone: "This message means that the server is done sending messages to support the key exchange, and the
client can proceed with its phase of the key exchange" (RFC 5246, 7.4.5). -/
def Client.takeDone (own : Client) : Step :=
  { own with stage := .answer }.finish

/-! ## The end of the handshake -/

/-- A NewSessionTicket (RFC 5077, 3.3): it stands "before the ChangeCipherSpec message", and it "MUST be sent if the server
included a SessionTicket extension in the ServerHello". A ticket without a byte is none. -/
def Client.takeTicket (own : Client) (ticket : NewSessionTicket) : Client :=
  { own with stage := .changeCipherSpec, newTicket :=
               if ticket.ticket.size = 0 then none else some (ticket.ticket, ticket.ticket_lifetime_hint) }

/-- The ChangeCipherSpec of the server, "a single byte of value 1" (RFC 5246, 7.1). It comes only where it is due: "It is a
fatal error if a Finished message is not preceded by a ChangeCipherSpec message at the appropriate point in the handshake" (RFC
5246, 7.4.9), and before the keys are there it would be wrong too: "It is illegal to make a state that has not been initialized
with security parameters a current state" (RFC 5246, 6.1). Behind the ServerHello at once it says that a session goes on (RFC
5077, 3.4). -/
def Client.takeChange (own : Client) (content : Bytes) : Step := do
  let (own, first) ← own.decided true
  if own.stage != .changeCipherSpec then throw .unexpected_message
  -- "The message consists of a single byte of value 1" (RFC 5246, 7.1): another one is a "field in the handshake" that is "out
  -- of range" (RFC 5246, 7.2.2).
  if (← parseAs ChangeCipherSpec.codec content).type != .change_cipher_spec then throw .illegal_parameter
  let some keys := own.reads | throw .unexpected_message
  return ({ own with stage := .finished, reads := none }, first ++ [.readWith own.number keys])

/-- What others can go on with: the session of this handshake (RFC 5246, 7.4.1.2: "a SessionID becomes valid when the handshake
negotiating it completes with the exchange of Finished messages"), with its ticket. "If the client receives a session ticket
from the server, then it discards any Session ID that was sent in the ServerHello" (RFC 5077, 3.4); a session that goes on keeps
its ticket when no new one comes. `none` where there is nothing that a server would know it by. It goes to whoever asked, for as
long as that one is there: "Applications that may be run in relatively insecure environments should not write session IDs to
stable storage" (RFC 5246, F.1.4). -/
def Client.session? (own : Client) : Option Session :=
  let old := own.resumed.bind (·.ticket)
  let ticket := (own.newTicket.map (·.1)).orElse fun _ => old
  let lifetime := match own.newTicket, own.resumed with
    | some (_, lifetime), _ => lifetime
    | none, some session => session.lifetime
    | none, none => 0
  if own.id.size = 0 && ticket.isNone then none
  else some {
    id := if ticket.isSome then .empty else own.id
    ticket, suite := own.number, master := own.master, isExtended := own.isExtended
    serverName := own.offer.serverName, lifetime, fragment := own.fragment
    chain := own.chain }

/-- The Finished of the server: "Recipients of Finished messages MUST verify that the contents are correct" (RFC 5246, 7.4.9),
and one that is not is a failed "handshake cryptographic operation" (RFC 5246, 7.2.2). In a resumed session the client's own
comes behind it, whose hash has the server's too: "the one that is sent second will include the prior one". -/
def Client.takeFinished (own : Client) (raw : Bytes) (finished : Finished) : Step := do
  let expected := verifyData own.suite.hash false own.master own.transcript
  if finished.verify_data != expected then throw .decrypt_error
  let own := { own with messages := own.messages ++ [raw], serverData := expected }
  let (own, sent) ← match own.resumed with
    | none => pure (own, [])
    | some _ =>
      let (writes, _) := own.suite.keys own.master own.clientRandom own.serverRandom
      let clientData := verifyData own.suite.hash true own.master own.transcript
      let message ← writeMessage .finished (.finished { verify_data := clientData })
      pure ({ own with messages := own.messages ++ [message], clientData }, [.writeWith own.number writes, .send message])
  let session := own.session?.elim [] fun session => [Output.session session]
  return ({ own with stage := .connected }, sent ++ [.complete] ++ session)

/-! ## One message -/

/-- What a client does with a handshake message, which is whole. A HelloRequest is for the connection: it "SHOULD be ignored by
the client if it arrives in the middle of a handshake" (RFC 5246, 7.4), and it "MUST NOT be included in the message hashes" (RFC
5246, 7.4.1.1). A type that is not due "should never be observed in communication between proper implementations", and gets
`unexpected_message` (RFC 5246, 7.2.2). -/
def Client.receive (own : Client) (raw : Bytes) : Step := do
  let type : Tls.HandshakeType := ⟨(raw[0]?.getD 0).toNat⟩
  if type == .hello_request then
    let _ ← parseAs (Handshake.received .rsa .explicit .anonymous 12) raw
    return (own, [])
  let (own, first) ← own.decided (type == .session_ticket)
  if !(own.stage.expected own.suite.isEphemeral).contains type then throw .unexpected_message
  let message ← parseAs (Handshake.received own.suite.exchange .explicit own.suite.signature 12) raw
  let own' := { own with messages := own.messages ++ [raw] }
  match message.body with
  | .certificate certificate => own'.takeCertificate certificate
  | .certificate_status status =>
    let (own, outputs) := own'.withStatus (some status)
    return (own, outputs)
  | .server_key_exchange exchange =>
    let (own, outputs) := if own.stage == .status then own'.withStatus none else (own', [])
    let (own, more) ← own.takeKeyExchange exchange
    return (own, outputs ++ more)
  | .certificate_request request =>
    let (own, outputs) := if own.stage == .status then own'.withStatus none else (own', [])
    let (own, more) := own.takeRequest request
    return (own, outputs ++ more)
  | .server_hello_done _ =>
    let (own, outputs) := if own.stage == .status then own'.withStatus none else (own', [])
    let (own, more) ← own.takeDone
    return (own, outputs ++ more)
  | .session_ticket ticket => return (own'.takeTicket ticket, first)
  | .finished finished => own.takeFinished raw finished
  | _ => throw .unexpected_message

/-- What binds the next handshake of the connection to this one (RFC 5746, 3.4 and 3.5): "When the handshake has completed, the
client needs to save the client_verify_data and server_verify_data values for future use." Only that handshake gets them, and no
application: "the client or server MUST NOT use the current handshake's "verify_data" for application-level authentication" on a
session without the extended master secret (RFC 7627, 5.4). -/
def Client.binding (own : Client) : Binding :=
  { isSecure := own.isSecure, client := own.clientData, server := own.serverData, chain := own.chain }

/-- The value of an exporter (RFC 5705, 4). A session without the extended master secret has none: "the client or server MUST
NOT export any key material based on the new master secret for any subsequent application-level authentication. In particular,
it MUST disable [RFC5705]" (RFC 7627, 5.4). `none` before the handshake is complete. -/
def Client.export (own : Client) (label : String) (context : Option Bytes) (length : Nat) : Option Bytes := do
  guard (own.stage == .connected && own.isExtended)
  exporter own.suite.hash own.master own.clientRandom own.serverRandom label context length

end Net.Tls12
