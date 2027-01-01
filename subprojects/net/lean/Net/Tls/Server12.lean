import Net.Tls.Answer12

/-!
# A server's handshake of TLS 1.2, behind its flight

The client's answers one after the other (RFC 5246, 7.3 and 7.4), the secret that both agree on, and the end of the handshake with a ticket (RFC
5077, 3.3). What the server says to a ClientHello is in `Net.Tls.Answer12`.
-/

namespace Net.Tls12

open Crypto
open Net.Tls13 (Failure Subject Problem parseAs extension? sure)

/-! ## The secret -/

/-- The premaster secret of an exchange with RSA (RFC 5246, 7.4.7.1), from what came out of the decryption, `none` where "the PKCS#1 padding is not
correct". The client's version is there as it was in the ClientHello, and R are 48 random bytes, or the last 46 of them. By the first way
of the text the version is set to what it has to be:

    If the PKCS#1 padding is not correct, or the length of message M is not exactly 48 bytes:
       pre_master_secret = ClientHello.client_version || R
    else … pre_master_secret = ClientHello.client_version || M[2..47]

which gives another secret than the client's when the client has sent a wrong one; and with `hidesVersion` such a secret is R as a whole, which
is the second way: "the first construction described is RECOMMENDED". "In any case, a TLS server MUST NOT generate an alert if processing
an RSA-encrypted premaster secret message fails, or the version number is not as expected. Instead, it MUST continue the handshake with
a randomly generated premaster secret" (RFC 5246, 7.4.7.1): so this has always a value, and the client's Finished will be wrong. "If
ClientHello.client_version <= TLS 1.0, and version number check is explicitly disabled" is for versions that nobody here speaks. -/
def openedSecret (version : ProtocolVersion) (random : Bytes) (hidesVersion : Bool) (opened : Option Bytes) : Bytes :=
  let said : Bytes := ⟨#[version.major.toUInt8, version.minor.toUInt8]⟩
  match opened.filter (·.size = 48) with
  | none => if hidesVersion then random.extract 0 48 else said ++ random.extract 2 48
  | some own => if !hidesVersion then said ++ own.extract 2 48 else if own.extract 0 2 == said then own else random.extract 0 48

/-- The premaster secret from the client's ClientKeyExchange. The server "retrieves the client's ephemeral ECDH public key from the
ClientKeyExchange message and checks that it is on the same elliptic curve as the server's ECDH key" (RFC 8422, 5.7); over a finite field it
"MUST verify that 1 < dh_Yc < dh_p - 1. If dh_Yc is out of range, the server MUST terminate the connection with a fatal
handshake_failure(40) alert" (RFC 7919, 4), and the secret has no zeros in front (RFC 5246, 8.1.2). -/
def Server.agreed (own : Server) (exchange : ClientKeyExchange) : Except Failure Bytes :=
  match exchange, own.ephemeral with
  | .rsa encrypted, none =>
    .ok (openedSecret own.greeting.version own.secret own.choices.hidesVersion (own.decrypt encrypted.pre_master_secret))
  | .dhe_rsa (.explicit theirs), some (group, random) =>
    match Tls13.partsOf group with
    | [.field p _] =>
      let y := toNatBE theirs
      if 1 < y && y < p - 1 then .ok (numberBytes (Nat.powMod y (toNatBE random) p)) else .error .handshake_failure
    | _ => .error .internal_error
  | .ec_diffie_hellman theirs, some (group, random) =>
    match Tls13.agree group random theirs.ecdh_Yc.point with
    | some secret => .ok secret
    | none => .error .illegal_parameter
  | _, _ => .error .illegal_parameter

/-- The ClientKeyExchange: the master secret comes out of it, the extended one over all messages up to this one (RFC 7627, 4), and the premaster
secret goes. A certificate of the client has to be followed by its signature. -/
def Server.takeKeyExchange (own : Server) (exchange : ClientKeyExchange) : Step.OfServer := do
  let secret ← own.agreed exchange
  let master := if own.isExtended then extendedMasterSecret own.suite.hash secret own.transcript
    else masterSecret own.suite.hash secret own.greeting.random own.serverRandom
  let (reads, _) := own.suite.keys master own.greeting.random own.serverRandom
  return ({ own with
    master, reads := some reads, ephemeral := none, decrypt := fun _ => none, secret := .empty
    stage := if own.chain.isEmpty then .changeCipherSpec else .verify }, [])

/-! ## The client's certificate -/

/-- The certificates of the client (RFC 5246, 7.4.6): an empty list is a client without one, and "the server MAY at its discretion either continue the
handshake without client authentication, or respond with a fatal handshake_failure alert", which `Wish.isNeeded` says. In another handshake it
can have to be the one of before (RFC 5746, 5). -/
def Server.takeCertificate (own : Server) (certificate : Certificate) : Step.OfServer := do
  let chain := certificate.certificate_list
  if chain.isEmpty && own.wish.any (·.isNeeded) then throw .handshake_failure
  if !own.choices.takesOtherCertificate && own.before.any (·.chain != chain) then throw .illegal_parameter
  return ({ own with chain, stage := .keyExchange }, if chain.isEmpty then [] else [.certificate chain])

/-- The handshake messages of a client are right that come behind its certificate: the key goes with one of the types that were asked for, "[t]he
end-entity certificate provided by the client MUST contain a key that is compatible with certificate_types" (RFC 5246, 7.4.4); "the public key
MUST use a curve and point format supported by the server" (RFC 5246, 7.4.6); and its signature is right, with a pair "present in the supported_signature_algorithms field of the CertificateRequest message" (RFC 5246,
7.4.4 and 7.4.8): the server "verifies the signature using the public key it received in the client's Certificate message" (RFC 8422, 5.8).
One that means nothing is never taken (RFC 8701, 4.1). -/
def Server.checkClient (own : Server) (key : Tls.PeerKey) (content : Bytes) (signed : DigitallySigned) : Except Failure Unit := do
  let some wish := own.wish | throw .internal_error
  let scheme := schemeOf signed.algorithm
  if Tls.isGrease scheme.value || !isOfType wish.types scheme then throw .illegal_parameter
  let isSupported := match key with | .ecdsa curve _ => own.service.groups.contains curve && hasPlainPoint key | _ => true
  if !isSupported then throw .illegal_parameter
  checkSigned wish.schemes key content signed own.choices.takesAbsentParameters

/-! ## The end of the handshake -/

/-- What is left once the client's Finished was right and somebody has said what its certificate is: the ticket that was announced, for which the server
waits, or its own Finished at once. "[T]he server MUST verify the client's Finished message before sending the ticket" (RFC 5077, 3.3). A
session goes into the cache where it has an ID: "a SessionID becomes valid when the handshake negotiating it completes with the exchange
of Finished messages" (RFC 5246, 7.4.1.2). -/
def Server.finish (own : Server) : Step.OfServer := do
  if own.stage != .waiting || own.pending.isSome || !own.chain.isEmpty && own.peerKey.isNone then return (own, [])
  if own.hasTicket then return ({ own with stage := .ticket }, [.wantsTicket own.kept])
  let (own, sent) ← own.sayFinished none
  return ({ own with stage := .connected }, sent ++ [.complete] ++ if own.id.isEmpty then [] else [.session own.kept])

/-- The ticket that was announced in the ServerHello (RFC 5077, 3.3): "This message MUST be sent if the server included a SessionTicket extension in the
ServerHello", so an empty one goes out where there is none: "If the server determines that it does not want to include a ticket after it has
included the SessionTicket extension in the ServerHello, then it sends a zero-length ticket". Its lifetime is a hint, in seconds. With a
session that goes on the client's Finished is still to come, and "[t]he server MUST NOT assume that the client actually received the
updated ticket until it successfully verifies the client's Finished message". -/
def Server.issue (own : Server) (ticket : Bytes) (lifetime : Nat) : Step.OfServer := do
  if own.stage != .ticket then return (own, [])
  let (own, sent) ← own.sayFinished (some { ticket_lifetime_hint := min lifetime (2 ^ 32 - 1), ticket })
  if own.resumed.isSome then return ({ own with stage := .changeCipherSpec }, sent)
  return ({ own with stage := .connected }, sent ++ [.complete])

/-- What somebody says of the client's certificates: the key of the first one, or what is wrong with them: "the server MAY at its discretion either
continue the handshake (considering the client unauthenticated) or send a fatal alert" (RFC 5246, 7.4.6). Who says a key goes on, and who says a
problem ends it. Its size is one that the server takes (RFC 5246, D.3). -/
def Server.certified (own : Server) (said : Except Problem Subject) : Step.OfServer := do
  if own.chain.isEmpty || own.peerKey.isSome || own.resumed.isSome then return (own, [])
  let subject ← said.mapError Problem.alert
  let (least, most) := own.service.keySizes
  if !subject.maySign.getD true || !Tls13.isSized least most subject.key then throw .unsupported_certificate
  if let some (content, signed) := own.pending then own.checkClient subject.key content signed
  { own with peerKey := some subject.key, pending := none }.finish

/-- The ChangeCipherSpec of the client, where it is due (RFC 5246, 7.1 and 7.4.9), as that of a server (`Client.takeChange`). -/
def Server.takeChange (own : Server) (content : Bytes) : Step.OfServer := do
  if own.stage != .changeCipherSpec then throw .unexpected_message
  if (← parseAs ChangeCipherSpec.codec content).type != .change_cipher_spec then throw .illegal_parameter
  let some keys := own.reads | throw .unexpected_message
  return ({ own with stage := .finished, reads := none }, [.readWith own.number keys])

/-- The Finished of the client (RFC 5246, 7.4.9): "Recipients of Finished messages MUST verify that the contents are correct." In a session that
goes on it is the last message, and else the server says its own behind it (`Server.finish`). -/
def Server.takeFinished (own : Server) (raw : Bytes) (finished : Finished) : Step.OfServer := do
  let expected := verifyData own.suite.hash true own.master own.transcript
  if finished.verify_data != expected then throw .decrypt_error
  let own := { own with messages := own.messages ++ [raw], clientData := expected }
  if own.resumed.isSome then return ({ own with stage := .connected }, [.complete])
  { own with stage := .waiting }.finish

/-! ## One message -/

/-- What a server does with a handshake message, which is whole, in the order of RFC 5246, 7.4; one that is not due gets `unexpected_message` (RFC
5246, 7.2.2). A certificate's signature is over "all handshake messages sent or received, starting at client hello and up to, but not
including, this message" (RFC 5246, 7.4.8). -/
def Server.receive (own : Server) (raw : Bytes) : Step.OfServer := do
  let type : Tls.HandshakeType := ⟨(raw[0]?.getD 0).toNat⟩
  if !own.stage.expected.contains type then throw .unexpected_message
  if type == .client_hello then return ← own.takeHello raw
  let message ← parseAs (Handshake.received own.suite.exchange .explicit own.suite.signature 12) raw
  let next := { own with messages := own.messages ++ [raw] }
  match message.body with
  | .certificate certificate => next.takeCertificate certificate
  | .client_key_exchange exchange => next.takeKeyExchange exchange
  | .certificate_verify verify =>
    let content := own.messages.foldl (· ++ ·) .empty
    match own.peerKey with
    | some key =>
      own.checkClient key content verify.signed
      return ({ next with stage := .changeCipherSpec }, [])
    | none => return ({ next with stage := .changeCipherSpec, pending := some (content, verify.signed) }, [])
  | .finished finished => own.takeFinished raw finished
  | _ => throw .unexpected_message

/-! ## What comes out of it -/

/-- What binds the next handshake of the connection to this one (RFC 5746, 3.6): "When the handshake has completed, the server needs to save the
client_verify_data and server_verify_data values for future use." -/
def Server.binding (own : Server) : Binding :=
  { isSecure := own.isSecure, client := own.clientData, server := own.serverData, chain := own.chain }

/-- The value of an exporter, as that of a client (`Client.export`): RFC 5705, 4; RFC 7627, 5.4. -/
def Server.export (own : Server) (label : String) (context : Option Bytes) (length : Nat) : Option Bytes := do
  guard (own.stage == .connected && own.isExtended)
  exporter own.suite.hash own.master own.greeting.random own.serverRandom label context length

/-- Another handshake on the same connection begins (RFC 5246, 7.4.1.1; RFC 5746, 3.7), and nothing is left of the one before it but what binds the
two. -/
def Server.again (own : Server) : Server :=
  { service := own.service, choices := own.choices, greeting := own.greeting, before := some own.binding, stage := .hello }

end Net.Tls12
