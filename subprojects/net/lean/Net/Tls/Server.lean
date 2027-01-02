import Net.Tls.Answer

/-!
# A server's handshake of TLS 1.3, behind its flight

The lower half of the state machine of RFC 9846, A.2: the client's `EndOfEarlyData`, its certificate and its `Finished`, and then the
tickets that go out, requests for a certificate behind the handshake, and exporters. What the server answers to a ClientHello is in
`Net.Tls.Answer`.
-/

namespace Net.Tls13

open Crypto

/-- The handshake messages that can come at a stage. -/
def Stage.OfServer.expected (hasCompression : Bool) : Stage.OfServer → List Tls.HandshakeType
  | .hello _ => [.client_hello]
  | .early => [.end_of_early_data]
  | .certificate | .late .certificate => .certificate :: if hasCompression then [.compressed_certificate] else []
  | .verify => [.certificate_verify]
  | .finished => [.finished]
  | .late next => [next]
  | .connected => .certificate :: if hasCompression then [.compressed_certificate] else []
  | .greeted | .waiting | .older | .failed => []

/-! ## The client's certificate -/

/-- The certificates of the client for a request (RFC 9846, 4.5.1): their context is that of the request, and their extensions answer
those in it: "Extensions in the Certificate message from the client MUST correspond to extensions in the CertificateRequest message
from the server"; one that means nothing "MUST fail the connection" (RFC 8701, 4.1). An empty list is a client without one: "the server
MAY at its discretion either continue the handshake without client authentication, or abort the handshake with a "certificate_required"
alert" (RFC 9846, 4.5.1.3), which `Wish.isNeeded` says. -/
def checkCertificate (wish : Wish) (context : Bytes) (certificate : Certificate) : Except Failure Unit := do
  if certificate.certificate_request_context != context then throw .illegal_parameter
  if certificate.certificate_list.isEmpty then
    if wish.isNeeded then throw .certificate_required else return
  let asked := (wish.request? context).elim [] fun one => one.extensions.map (·.extension_type)
  for entry in certificate.certificate_list do checkExtensions "CT" (some asked) entry.extensions

/-- The `Certificate` in a compressed one (RFC 8879, 4), which is one of the algorithms that the request has named. -/
def Server.expanded (own : Server) (wish : Wish) (compressed : CompressedCertificate) : Except Failure Certificate := do
  let some one := wish.others.find? (·.extension_type == .compress_certificate) | throw .unexpected_message
  let asked ← sure ((CertificateCompressionAlgorithms.codec.parse one.extension_data).toOption)
  parseAs (Certificate.codec .X509) (← expand asked.algorithms own.service.mostMessage compressed)

/-- Whether the signature of a client is right (RFC 9846, 4.5.2): with a scheme that the request has, for "[s]ervers MUST reject GREASE
values when negotiated by the client", also as "[t]he signature algorithm in a client CertificateVerify signature" (RFC 8701, 4.1),
with one that a handshake can have, and that goes with the key. -/
def checkClientSignature (wish : Wish) (key : Tls.PeerKey) (content : Bytes) (verify : CertificateVerify) : Except Failure Unit := do
  if !wish.schemes.contains verify.algorithm || !isForHandshake verify.algorithm || Tls.isGrease verify.algorithm.value then
    throw .illegal_parameter
  if !Tls.isCompatible true verify.algorithm key then throw .illegal_parameter
  if !Tls.verify verify.algorithm key content verify.signature then throw .decrypt_error

/-- The handshake is complete once the client's `Finished` is there and somebody has said what its certificate is: a server that asks
for a certificate has to wait for both (RFC 9846, 4.5.3). The secrets that nobody needs any more
go (RFC 9846, 7.1). -/
def Server.finish (own : Server) : Server × List Output.OfServer :=
  if own.stage != .waiting || own.pending.isSome || !own.chain.isEmpty && own.peerKey.isNone then (own, [])
  else ({ own with
      stage := .connected, mainSecret := .empty, handshake := { client := .empty, server := .empty }
      chosen := own.chosen.map fun (place, psk) => (place, { psk with key := .empty })
      application := { client := .empty, server := .empty, exporter := own.application.exporter } }, [.complete])

/-- What somebody says of the client's certificates: the key of the first one, or what is wrong with them. "[I]f some aspect of the
certificate chain was unacceptable (e.g., it was not signed by a known, trusted CA), the server MAY at its discretion either continue
the handshake (considering the client unauthenticated) or abort the handshake" (RFC 9846, 4.5.1.3); also where it does not have what the
filters want: "either continue the connection without client authentication or abort the handshake with an "unsupported_certificate"
alert" (RFC 9846, 4.3.5). Who says a key goes on, and who says a problem ends it. The signature is looked at in both cases where there
is a key: "If the verification fails, the receiver MUST terminate the handshake with a "decrypt_error" alert" (RFC 9846, 4.5.2). -/
def Server.certified (own : Server) (said : Except Problem Subject) (now : Nat := 0) : Step.OfServer := do
  if own.chain.isEmpty || own.peerKey.isSome then return (own, [])
  let subject ← said.mapError Problem.alert
  let (least, most) := own.service.keySizes
  if !subject.maySign.getD true || !isSized least most subject.key then throw .unsupported_certificate
  if let (some (content, verify), some wish) := (own.pending, own.wish) then checkClientSignature wish subject.key content verify
  return { own with peerKey := some subject.key, pending := none, signedAt := now }.finish

/-- The client's `Finished` (RFC 9846, 4.5.3): "Recipients of Finished messages MUST verify that the contents are correct and if
incorrect MUST terminate the connection with a "decrypt_error" alert." From here on what comes is under the keys for application
data. -/
def Server.takeFinished (own : Server) (raw : Bytes) (finished : Finished) : Step.OfServer := do
  let expected ← sure (verifyData own.hash own.handshake.client own.transcript)
  if finished.verify_data != expected then throw .decrypt_error
  let own := { own with messages := own.messages ++ [raw] }
  let resumption ← sure (resumptionSecret own.hash own.mainSecret own.transcript)
  let secret := own.application.client
  let (own, more) := { own with resumption, stage := .waiting }.finish
  return (own, .readWith .application own.suite secret :: more)

/-! ## Behind the handshake -/

/-- The `resumption_master_secret` before the client's `Finished` is there: "a server which does not request certificate-based client
authentication MAY compute the remainder of the transcript independently and then send a NewSessionTicket immediately upon sending its
Finished rather than waiting for the client Finished" (RFC 9846, 4.7.1). What is left are an `EndOfEarlyData` where early data are taken
and that `Finished`, and both can only be right in one way. `none` where a certificate was asked for. -/
def Server.resumptionAhead (own : Server) : Option Bytes := do
  guard (own.wish.isNone && (own.stage == .early || own.stage == .finished))
  let end_ ← writeMessage .end_of_early_data (.end_of_early_data {})
  let messages := if own.stage == .early then own.messages ++ [end_] else own.messages
  let data ← verifyData own.hash own.handshake.client (transcriptHash own.hash messages)
  let finished ← writeMessage .finished (.finished { verify_data := data }) own.hash.outputSize
  resumptionSecret own.hash own.mainSecret (transcriptHash own.hash (messages ++ [finished]))

/-- A ticket (RFC 9846, 4.7.1), which goes out "at any time after it has received the client Finished message" or with the server's own
(`Server.resumptionAhead`), for a client whose
`psk_key_exchange_modes` have a way in which this server uses keys: "Servers SHOULD NOT send NewSessionTicket with tickets that are not
compatible with the advertised modes" (RFC 9846, 4.3.9). It lives for `lifetime` seconds, at most 604,800: "Servers MUST NOT use any
value greater than 604800 seconds (7 days)"; `ageAdd` is "[a] securely generated, random 32-bit value", which "MUST" be "a fresh value
for each ticket"; its nonce is how many there were before. `identity` is what names it in the server's database, and the key is the one
that the client computes. With `mostEarly` it is good for so many bytes of early data, where "[a] server MAY select one or more GREASE
extension values", `others`, too (RFC 8701, 4.1). `none` where no ticket can go out, or not with these (`mayGoOut`). -/
def Server.ticket (own : Server) (identity : Bytes) (ageAdd lifetime : Nat) (mostEarly : Nat := 0) (others : List Tls.Extension := []) :
    Option (Server × List Output.OfServer) := do
  let resumption ← if own.stage == .connected then some own.resumption else own.resumptionAhead
  guard (own.service.pskModes.any own.greeting.modes.contains && 0 < lifetime && identity.size != 0)
  guard (mayGoOut "NST" [.early_data] others)
  -- A nonce never comes again.
  guard (own.service.nonceSize < 256 && own.tickets < 256 ^ own.service.nonceSize)
  let nonce := ofNatBE own.service.nonceSize own.tickets
  let lifetime := min lifetime 604800
  let early ← if mostEarly = 0 then some [] else
    (extensionOf .early_data (EarlyDataIndication.codec .new_session_ticket) (.new_session_ticket mostEarly)).map ([·])
  let key ← ticketKey own.hash resumption nonce
  let message ← writeMessage .new_session_ticket (.new_session_ticket {
    ticket_lifetime := lifetime, ticket_age_add := ageAdd, ticket_nonce := nonce, ticket := identity, extensions := early ++ others })
  let known : PreShared := {
    kind := .resumption, identity, key, suite := own.suite, ageAdd, lifetime, mostEarly, protocol := own.protocol
    serverName := own.greeting.serverName, signedAt := own.signedAt }
  return ({ own with tickets := own.tickets + 1 }, [.send .application message, .ticket known])

/-- A request for a certificate behind the handshake (RFC 9846, 4.7.2), for a client that has offered that: "Servers MUST NOT send a
post-handshake CertificateRequest to clients which do not offer this extension" (RFC 9846, 4.3.6); never on a connection with a key from
outside: these servers "MUST NOT […] request post-handshake authentication" (RFC 9846, 4.4.2). `context` is random, which "the server
SHOULD make […] unpredictable to the client", and none that was there before. `none` too for a request that nobody may send (`Wish.isValid`). -/
def Server.request (own : Server) (wish : Wish) (context : Bytes) : Option (Server × List Output.OfServer) := do
  guard (own.stage == .connected && own.greeting.takesLaterRequests && context.size != 0 && !own.contexts.contains context && wish.isValid)
  guard !(own.chosen.any (·.2.kind == .external))
  let message ← writeMessage .certificate_request (.certificate_request (← wish.request? context))
  return ({ own with contexts := context :: own.contexts, later := own.later ++ [{ context, wish, messages := [message] }] },
    [.send .application message])

/-- A message of an answer to a request behind the handshake. "All of the client's messages for a given response MUST appear
consecutively", so once its `Certificate` is there, its other messages come next; before that "servers MUST be prepared for some delay,
including receiving an arbitrary number of other messages", and the answers can have "a different order than they were received" (RFC
9846, 4.7.2): the context says which request it is. The MAC is under `secret`, the traffic secret of the client at that time, and its
transcript that of the handshake with this request only (RFC 9846, 4.5). Who reads the certificates gets them at the end, and says what
they are (`Server.judge`). -/
def Server.takeLater (own : Server) (raw secret : Bytes) (message : Handshake.Variant) : Step.OfServer := do
  let begin_ (certificate : Certificate) : Step.OfServer := do
    let some one := own.later.find? (·.context == certificate.certificate_request_context) | throw .illegal_parameter
    checkCertificate one.wish one.context certificate
    let one := { one with messages := one.messages ++ [raw], chain := certificate.certificate_list }
    let next : Tls.HandshakeType := if one.chain.isEmpty then .finished else .certificate_verify
    return ({ own with stage := .late next, later := one :: own.later.filter (·.context != one.context) }, [])
  match message, own.later with
  | .certificate certificate, _ => begin_ certificate
  | .compressed_certificate compressed, all =>
    -- The context is inside, and each request has the same algorithms or none.
    let some wish := (all.map (·.wish)).find? (·.others.any (·.extension_type == .compress_certificate)) | throw .unexpected_message
    begin_ (← own.expanded wish compressed)
  | .certificate_verify verify, one :: rest =>
    let content := signedContent false (transcriptHash own.hash (own.messages ++ one.messages))
    return ({ own with
      stage := .late .finished
      later := { one with messages := one.messages ++ [raw], pending := some (content, verify) } :: rest }, [])
  | .finished finished, one :: rest =>
    let expected ← sure (verifyData own.hash secret (transcriptHash own.hash (own.messages ++ one.messages)))
    if finished.verify_data != expected then throw .decrypt_error
    let answered := if one.chain.isEmpty then own.answered else one :: own.answered
    return ({ own with stage := .connected, later := rest, answered }, [.answered one.context one.chain])
  | _, _ => throw .unexpected_message

/-- What somebody says of the certificates in such an answer: as in the handshake, a problem ends the connection, and so does a wrong
signature. "[T]he server might send a new ticket after post-handshake authentication thus encapsulating the additional client
authentication state" (RFC 9846, 4.7.1): its tickets count from this signature on. -/
def Server.judge (own : Server) (context : Bytes) (said : Except Problem Subject) (now : Nat := 0) : Step.OfServer := do
  let some one := own.answered.find? (·.context == context) | return (own, [])
  let subject ← said.mapError Problem.alert
  let (least, most) := own.service.keySizes
  if !subject.maySign.getD true || !isSized least most subject.key then throw .unsupported_certificate
  if let some (content, verify) := one.pending then checkClientSignature one.wish subject.key content verify
  return ({ own with
    answered := own.answered.filter (·.context != context), chain := one.chain, peerKey := some subject.key, signedAt := now }, [])

/-! ## One message -/

/-- What a server does with a handshake message, which is whole, in the order of RFC 9846, 4. `secret` is the traffic secret that the
client writes with now. "Because TLS 1.3 forbids renegotiation, if a server has negotiated TLS 1.3 and receives a ClientHello at any
other time, it MUST terminate the connection with an "unexpected_message" alert" (RFC 9846, 4.2.2), as for every message that is not due.
A `KeyUpdate` is for the records. -/
def Server.receive (own : Server) (raw : Bytes) (secret : Bytes := .empty) : Step.OfServer := do
  let wishes := own.wish.toList ++ own.later.map (·.wish)
  let hasCompression := wishes.any (·.others.any (·.extension_type == .compress_certificate))
  let isDue := ((own.stage.expected hasCompression).map (·.value.toUInt8)).contains (raw[0]?.getD 0)
  if !isDue || own.stage == .connected && own.later.isEmpty then throw .unexpected_message
  if own.stage matches .hello _ then return ← own.takeHello raw
  let message ← parseAs (Handshake.received own.hash.outputSize .X509) raw
  let next := { own with messages := own.messages ++ [raw] }
  let take (certificate : Certificate) : Step.OfServer := do
    let some wish := own.wish | throw .unexpected_message
    checkCertificate wish .empty certificate
    let chain := certificate.certificate_list
    return ({ next with chain, stage := if chain.isEmpty then .finished else .verify }, if chain.isEmpty then [] else [.certificate chain])
  match own.stage, message.variant with
  | .early, .end_of_early_data _ =>
    return ({ next with stage := if own.wish.isSome then .certificate else .finished },
      [.readWith .handshake own.suite own.handshake.client])
  | .certificate, .certificate certificate => take certificate
  | .certificate, .compressed_certificate compressed =>
    let some wish := own.wish | throw .unexpected_message
    take (← own.expanded wish compressed)
  | .verify, .certificate_verify verify =>
    let content := signedContent false own.transcript
    match own.peerKey, own.wish with
    | some key, some wish =>
      checkClientSignature wish key content verify
      return ({ next with stage := .finished }, [])
    | _, _ => return ({ next with stage := .finished, pending := some (content, verify) }, [])
  | .finished, .finished finished => own.takeFinished raw finished
  | _, message => own.takeLater raw secret message

/-! ## What comes out of it -/

/-- The value of an exporter, as that of a client (`Client.export`): RFC 9846, 7.5. `none` before the handshake is complete. -/
def Server.export (own : Server) (label : String) (context : Bytes) (length : Nat) : Option Bytes := do
  guard (own.stage != .waiting && own.application.client.isEmpty)
  let stage ← (own.exporters.lookup label).orElse fun _ =>
    if own.application.exporter.isEmpty then none else exporterStage own.hash own.application.exporter label
  expandLabel own.hash stage "exporter" (own.hash.digest context) length

/-- With exporters for these labels only, and without the secrets, as that of a client (`Client.keepExporters`): "because these secrets can
be used to compute any exporter value, they SHOULD be erased as soon as possible" (RFC 9846, F.1.4). Without any label nothing is
kept. -/
def Server.keepExporters (own : Server) (labels : List String) : Server :=
  { own with
    exporters := labels.filterMap fun label => ((own.exporters.lookup label).orElse fun _ =>
      if own.application.exporter.isEmpty then none else exporterStage own.hash own.application.exporter label).map (label, ·)
    application := { own.application with exporter := .empty }
    earlyExporter := .empty }

/-- The same for early data, where the server takes them (RFC 9846, 7.5). -/
def Server.exportEarly (own : Server) (label : String) (context : Bytes) (length : Nat) : Option Bytes := do
  guard (!own.earlyExporter.isEmpty)
  exporter own.hash own.earlyExporter label context length

end Net.Tls13
