import Net.Tls.Kept12

/-!
# What a server of TLS 1.2 reads in a ClientHello, and what it chooses

The version is chosen already (`Net.Tls.Greeting`). A suite, a certificate, a scheme of signatures and a group go together in TLS 1.2, so they are
chosen together: the first suite of the better side for which there is all of it (RFC 5246, 7.4.2 and 7.4.3; RFC 8422, 5.1; RFC 7919, 4).
-/

namespace Net.Tls12

open Crypto
open Net.Tls13 (Failure extension? parseAs)

/-- What a stack chooses about its server of TLS 1.2, beside what it has for both versions (`Net.Tls13.Service`). -/
structure Choices.OfServer where
  /-- Whether it goes on with a client that does not say `extended_master_secret`: it "SHOULD abort the handshake if it does not wish to
  interoperate with legacy clients" (RFC 7627, 5.2). -/
  takesOldSecret : Bool := true
  /-- Whether a session with the older master secret goes on for such a client: "If neither the original session nor the new ClientHello
  uses the extension, the server SHOULD abort the handshake" (RFC 7627, 5.3). -/
  resumesOldSecret : Bool := false
  /-- Whether it goes on with a client that says nothing of secure renegotiation: "If servers wish to ensure that such attacks are
  impossible, they need to terminate the connection immediately upon failure to negotiate the use of secure renegotiation" (RFC 5746,
  4.3). -/
  takesOldClient : Bool := true
  /-- Whether a client may begin another handshake: "TLS implementations SHOULD provide a mechanism to disable and enable renegotiation"
  (RFC 5746, 5), and "[m]any servers can mitigate this attack simply by refusing to renegotiate at all". One that the server has asked for
  is taken in any case. -/
  renegotiates : Bool := false
  /-- Whether that is so also where nothing binds it to the handshake before it: "It is RECOMMENDED that servers not permit legacy
  renegotiation" (RFC 5746, 4.4). -/
  renegotiatesUnbound : Bool := false
  /-- Whether the client may have another certificate or ask for another server in another handshake (RFC 5746, 5). -/
  takesOtherCertificate : Bool := true
  /-- Whether it signs with SHA-1. TLS 1.2 had it as the default where a client says nothing of signatures (`Greeting.takenFor`), and now
  "SHA-1 or MD5 MUST NOT be used" (RFC 9325, 4.5), so that there is nothing to sign with for such a client. -/
  signsWithSha1 : Bool := false
  /-- Whether it takes a suite over curves for a client that has such suites and names no curves, with the first one of its own: then "the server is
  free to choose any one of the elliptic curves or point formats" (RFC 8422, 4), and nobody has said that the client knows that one. -/
  assumesCurves : Bool := false
  /-- Its groups over a finite field for a client that names none: then it "MAY select an FFDHE cipher suite and offer an FFDHE group of its
  choice to the client" (RFC 7919, 4), and "[t]he server MAY choose to assist the client by providing a known group" (RFC 5246, F.1.1.3). -/
  fields : List Tls.NamedGroup := [.ffdhe2048, .ffdhe3072, .ffdhe4096]
  /-- Whether the client's groups go before its suites where its order counts and the two contradict each other: a server "SHOULD give priority to
  the Supported Groups extension […] but MAY resolve the contradiction any way it sees fit" (RFC 7919, 6.1). -/
  groupsFirst : Bool := true
  /-- Whether suites with new keys for each connection and an AEAD go before the others, whoever's order counts (`Tls13.strongFirst`): "Implementations negotiating the use of older versions of TLS SHOULD prefer forward secret and AEAD cipher
  suites, when available" (RFC 9846, E.5). -/
  prefersStrong : Bool := true
  /-- Whether an RSA-encrypted secret with a wrong version is taken as one with wrong padding, which is the second of the two ways
  (`openedSecret`). -/
  hidesVersion : Bool := false
  /-- Whether it follows a client that asks for `encrypt_then_mac`, as RFC 9325, 4.2 wants it for suites in CBC mode. -/
  encryptsFirst : Bool := true
  /-- Whether a suite in CBC mode is used also where the other side doesn't say `encrypt_then_mac`, and the MAC goes first. It "SHOULD NOT be used unless
  the encrypt_then_mac extension [RFC7366] is also successfully negotiated. This requirement applies to both client and server implementations" (RFC 9325,
  4.2). No browser asks for it, so that none of them would get through to a server that has only such suites, and Node's takes them; without this a server follows the text. -/
  takesMacFirst : Bool := true
  /-- Whether another handshake of a connection can go from a MAC that goes first to encryption that goes first (`staysFirst`). -/
  upgradesMac : Bool := false
  /-- How many blocks of padding a record has beyond those that it needs (`Channel.moreBlocks`). -/
  moreBlocks : Nat := 0
  /-- Whether a signature of a client can leave out the parameters of its hash, as in `Choices`. -/
  takesAbsentParameters : Bool := true
deriving DecidableEq, Repr

/-! ## Reading -/

/-- A ClientHello, its extensions read. -/
structure Greeting where
  /-- `client_version`, "[t]he version of the TLS protocol by which the client wishes to communicate during this session" (RFC 5246,
  7.4.1.2), which stands in an encrypted secret again. -/
  version : ProtocolVersion := Tls12.version
  random : Bytes := .empty
  session : Bytes := .empty
  suites : List Tls.CipherSuite := []
  /-- All extensions as they stand. -/
  extensions : List Tls.Extension := []
  /-- The groups, the point formats and the schemes of signatures, and `none` for a client that says nothing of them. -/
  groups : Option (List Tls.NamedGroup) := none
  formats : Option (List Tls.ECPointFormat) := none
  schemes : Option (List Tls.SignatureScheme) := none
  /-- The schemes for certificates, if they are others: "TLS 1.2 implementations SHOULD also process this extension" (RFC 9846, 4.3.3). -/
  certificateSchemes : Option (List Tls.SignatureScheme) := none
  serverName : Option Bytes := none
  protocols : Option (List Bytes) := none
  /-- The `SessionTicket`, empty for a client that has no ticket and takes one (RFC 5077, 3.2). -/
  ticket : Option Bytes := none
  isExtended : Bool := false
  /-- What `renegotiation_info` has, and whether the signaling suite is there (RFC 5746, 3.3). -/
  bound : Option Bytes := none
  hasSignal : Bool := false
  recordLimit : Option Nat := none
  fragmentLength : Option Nat := none
deriving DecidableEq, Repr

/-- Whether an extension is there. -/
def Greeting.has (own : Greeting) (type : Tls.ExtensionType) : Bool :=
  own.extensions.any (·.extension_type == type)

/-- Whether a group is one elliptic curve: no pair with ML-KEM, and no finite field. -/
def isCurve (group : Tls.NamedGroup) : Bool :=
  match Tls13.partsOf group with
  | [.curve _] | [.x25519] | [.x448] => true
  | _ => false

/-- A ClientHello for which TLS 1.2 was chosen.

* Any compression method may be there, and the null one has to: "This vector MUST contain, and all implementations MUST support,
  CompressionMethod.null" (RFC 5246, 7.4.1.2).
* No extension is there twice (RFC 5246, 7.4.1.4), each that the server knows is read whole, and the others count for nothing: servers
  "MUST ignore any unknown extensions offered by the client" (RFC 5746, 3.6).
* A client that names curves reads uncompressed points: "If the client sends the extension and the extension does not contain the
  uncompressed point format, and the client has used the Supported Groups extension to indicate support for any of the curves defined in
  this specification, then the server MUST abort the handshake and return an illegal_parameter alert" (RFC 8422, 5.1.2).
* The limits for records are as in TLS 1.3 (`Tls13.Service.greeting`).

[RFC 9846: 4.2.2/38] -/
def greetingOf (service : Tls13.Service) (hello : ClientHello) : Except Failure Greeting := do
  let all := hello.extensions.getD []
  if !hello.compression_methods.contains .null then throw .illegal_parameter
  if !Tls13.isEachOnce all then throw .illegal_parameter
  let read {α β : Type} (type : Tls.ExtensionType) (codec : Codec α) (get : α → β) : Except Failure (Option β) :=
    match extension? type all with
    | none => .ok none
    | some data => (some ∘ get) <$> parseAs codec data
  let groups ← read .supported_groups Tls13.NamedGroupList.codec (·.named_group_list)
  let formats ← read .ec_point_formats ECPointFormatList.codec (·.ec_point_format_list)
  if formats.any (!·.contains .uncompressed) && (groups.getD []).any isCurve then throw .illegal_parameter
  let recordLimit ← if service.recordLimit.isNone then pure none else read .record_size_limit Tls.RecordSizeLimit.codec id
  if recordLimit.any (· < 64) then throw .illegal_parameter
  let fragmentLength ← match if service.takesFragmentLength && recordLimit.isNone then extension? .max_fragment_length all else none with
    | none => pure none
    | some data => some <$> Tls13.fragmentLengthOf data
  if service.needsName && (extension? .server_name all).isNone then throw .missing_extension
  return {
    version := hello.client_version, random := ofNatBE 4 hello.random.gmt_unix_time ++ hello.random.random_bytes
    session := hello.session_id, suites := hello.cipher_suites, extensions := all, groups, formats, recordLimit, fragmentLength
    schemes := ← read .signature_algorithms Tls13.SignatureSchemeList.codec (·.supported_signature_algorithms)
    certificateSchemes := ← read .signature_algorithms_cert Tls13.SignatureSchemeList.codec (·.supported_signature_algorithms)
    serverName := ← (extension? .server_name all).elim (.ok none) Tls13.serverNameOf
    protocols := ← read .application_layer_protocol_negotiation Tls.ProtocolNameList.codec (·.protocol_name_list)
    ticket := extension? .SessionTicket all
    isExtended := (← read .extended_master_secret Codec.nothing id).isSome
    bound := ← read .renegotiation_info Tls.RenegotiationInfo.codec (·.renegotiated_connection)
    hasSignal := hello.cipher_suites.contains .TLS_EMPTY_RENEGOTIATION_INFO_SCSV }

/-! ## What binds a handshake to the one before it -/

/-- Whether the client supports secure renegotiation (RFC 5746, 3.6 and 3.7 and 4.4). In the first handshake of a connection either signal
says so, and the extension is empty; in another one the signaling suite is not there, and the extension "is equal to the saved
client_verify_data value". Where nobody has bound the first one the extension is not there either. All else ends the handshake. -/
def Greeting.isSecure (own : Greeting) (before : Option Binding) (takesOldClient : Bool) : Except Failure Bool :=
  match before, own.bound with
  | none, some bound => if bound.size = 0 then .ok true else .error .handshake_failure
  | none, none => if own.hasSignal then .ok true else if takesOldClient then .ok false else .error .handshake_failure
  | some before, bound =>
    if own.hasSignal || bound != if before.isSecure then some before.client else none then .error .handshake_failure
    else .ok before.isSecure

/-- What the ServerHello says to that: an empty `renegotiation_info`, or one "containing the saved client_verify_data and
server_verify_data" (RFC 5746, 3.7). It answers the signaling suite too, which is "an explicit exception to the prohibition" of answers to
extensions that are not there (RFC 5746, 3.6). -/
def boundBy (before : Option Binding) : Option Tls.Extension :=
  Tls13.extensionOf .renegotiation_info Tls.RenegotiationInfo.codec
    { renegotiated_connection := before.elim .empty fun own => own.client ++ own.server }

/-! ## A session that goes on -/

/-- The session that a client wants to go on with, if the server has it. "If a ticket is presented by the client, the server MUST NOT attempt
to use the Session ID in the ClientHello for stateful session resumption" (RFC 5077, 3.4), and with the ticket "the server MUST NOT rely upon
the Session ID having a particular value". -/
def Greeting.session? (own : Greeting) (vault : TicketVault) (sessions : Sessions) (now : Nat) : Option Kept :=
  match own.ticket with
  | some ticket => if ticket.size = 0 then sessions.session? own.session now else vault.open? ticket now
  | none => sessions.session? own.session now

/-- Whether that session can go on. Its suite is one that both still have: "If a session is resumed, it must be resumed using the same cipher
suite it was originally negotiated with" (RFC 5246, 7.4.1.3). A server "MUST NOT accept the request to resume the session if the server_name
extension contains a different name. Instead, it proceeds with a full handshake" (RFC 6066, 3). The master secrets go as RFC 7627, 5.3 says:
with the extension only a session that had it, and where the session had it and the ClientHello does not "the server MUST abort the
abbreviated handshake". A client that has to show a certificate has shown one there. -/
def Greeting.goesOn (own : Greeting) (service : Tls13.Service) (choices : Choices.OfServer) (session : Kept) (needsCertificate : Bool) :
    Except Failure Bool := do
  if !(own.suites.contains session.suite && service.suites.contains session.suite && (Suite.of session.suite).isSome) then return false
  if extension? .server_name own.extensions != session.serverName then return false
  if needsCertificate && session.chain.isEmpty then return false
  match session.isExtended, own.isExtended with
  | true, true => return true
  | false, true => return false
  | true, false => throw .handshake_failure
  | false, false => if choices.resumesOldSecret then return true else throw .handshake_failure

/-! ## A suite with all that belongs to it -/

/-- The schemes that the client takes of the server for a suite. "If the client does not send the signature_algorithms extension, the server MUST
do the following" (RFC 5246, 7.4.1.4.1): it is as if the client had sent SHA-1 with the algorithm of the server's key, {sha1,rsa} or
{sha1,ecdsa}. -/
def Greeting.takenFor (own : Greeting) (suite : Suite) : List Tls.SignatureScheme :=
  own.schemes.getD (if suite.signature == .ecdsa then [.ecdsa_sha1] else [.rsa_pkcs1_sha1])

/-- The scheme with which a key signs for a suite: the first one of the client's that goes with the key: "the signature algorithm and hash
algorithm MUST be a pair listed in that extension", and "the hash and signature algorithms MUST be compatible with the key in the server's
end-entity certificate" (RFC 5246, 7.4.3). -/
def Greeting.schemeFor (own : Greeting) (choices : Choices.OfServer) (suite : Suite) (key : Tls.PeerKey) : Option Tls.SignatureScheme :=
  (own.takenFor suite).find? fun scheme =>
    (Tls.algorithm? scheme).isSome && Tls.isCompatible false scheme key &&
      (choices.signsWithSha1 || ![.rsa_pkcs1_sha1, .ecdsa_sha1].contains scheme)

/-- The curve of an exchange: "A server that receives a ClientHello containing one or both of these extensions MUST use the client's
enumerated capabilities to guide its selection of an appropriate cipher suite" (RFC 8422, 5.1). For a client that says nothing of curves
there is one only where the stack guesses (`Choices.OfServer.assumesCurves`). -/
def Greeting.curve? (own : Greeting) (service : Tls13.Service) (choices : Choices.OfServer) : Option Tls.NamedGroup :=
  let ours := service.groups.filter isCurve
  if own.formats.any (!·.contains .uncompressed) then none
  else match own.groups with
    | some theirs => (service.shared ours theirs).head?
    | none => if choices.assumesCurves then ours.head? else none

/-- The groups over finite fields that a ClientHello names, "any codepoint between 256 and 511, inclusive, even if unknown to the server" (RFC
7919, 4). -/
def Greeting.fields (own : Greeting) : List Tls.NamedGroup :=
  (own.groups.getD []).filter fun group => 256 ≤ group.value && group.value ≤ 511

/-- How many bits the prime of such a group has. -/
def fieldSize (group : Tls.NamedGroup) : Nat :=
  match Tls13.partsOf group with
  | [.field p _] => p.log2 + 1
  | _ => 0

/-- The finite field of an exchange (RFC 7919, 4): one of the client's where it names any, for a server "MUST NOT select a named FFDHE group that
was not offered by a compatible client", and else one of the server's own for this. The first one is taken that is "at least as strong as the
server's public key", if there is one. -/
def Greeting.field? (own : Greeting) (service : Tls13.Service) (choices : Choices.OfServer) (key : Tls.PeerKey) : Option Tls.NamedGroup :=
  let ours := service.groups.filter (fieldSize · != 0)
  let all := if own.fields.isEmpty then choices.fields.filter (fieldSize · != 0) else service.shared ours own.fields
  let strength := match key with | .rsa key | .rsaPss key _ => key.n.log2 + 1 | _ => 0
  all.find? (fun group => strength ≤ fieldSize group) <|> all.head?

/-- Whether the certificates of a chain are signed as the client takes it: "If the client provided a "signature_algorithms" extension, then all
certificates provided by the server MUST be signed by a hash/signature algorithm pair that appears in that extension" (RFC 5246, 7.4.2), or in
`signature_algorithms_cert` where that is there. -/
def Greeting.takesChain (own : Greeting) (candidate : Tls13.Candidate) : Bool :=
  (own.certificateSchemes <|> own.schemes).all fun asked =>
    (Tls13.pathProblem? asked ((candidate.links.filter (!·.isSelfSigned)).map (·.signed))).isNone

/-- What a server has chosen for a full handshake. -/
structure Chosen where
  number : Tls.CipherSuite
  suite : Suite
  certificate : Tls13.Candidate
  /-- The scheme and the group of an ephemeral exchange. -/
  ephemeral : Option (Tls.SignatureScheme × Tls.NamedGroup) := none

/-- A suite with a certificate, if they go together for this client (RFC 5246, 7.4.2; RFC 8422, 5.3): "The server MUST check any candidate cipher
suites against the "signature_algorithms" extension before selecting them" is why all of it is looked at first. -/
def Greeting.chosenFor (own : Greeting) (service : Tls13.Service) (choices : Choices.OfServer) (number : Tls.CipherSuite)
    (certificate : Tls13.Candidate) : Option Chosen := do
  let suite ← Suite.of number
  let key := certificate.subject.key
  guard (isForSuite suite (own.groups.getD [.secp256r1, .secp384r1, .secp521r1]) certificate.subject && own.takesChain certificate)
  if !suite.isEphemeral then return { number, suite, certificate }
  let scheme ← own.schemeFor choices suite key
  let group ← if suite.exchange == .dhe_rsa then own.field? service choices key else own.curve? service choices
  return { number, suite, certificate, ephemeral := some (scheme, group) }

/-- Of several choices the one whose group stands first in the client's list. A client that has suites over curves and over finite fields can have them in
another order than their groups: "A server configured to respect client preferences and with support for only secp384p1 and ffdhe3072 SHOULD
select TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA with secp384p1" (RFC 7919, 6.1). -/
def Greeting.byGroups (own : Greeting) (all : List Chosen) : Option Chosen :=
  (own.groups.getD []).findSome? fun group => all.find? (·.ephemeral.any (·.2 == group))

/-- The suite, and what belongs to it: the first one in the order that counts for which there is a certificate. "If the list contains cipher suites
the server does not recognize, support, or wish to use, the server MUST ignore those cipher suites, and process the remaining ones as usual"
(RFC 5246, 7.4.1.2); "if no acceptable choices are presented, return a handshake failure alert and close the connection", or
`insufficient_security` where the client has only suites that are too weak (RFC 5246, 7.2.2), and where it names finite fields: "If the
extension is present with FFDHE groups, none of the client's offered groups are acceptable by the server, and none of the client's
proposed non-FFDHE cipher suites are acceptable to the server, the server MUST end the connection with a fatal TLS alert of type
insufficient_security(71)" (RFC 7919, 4), which says it of these fields and of no curve. Where the client's order counts, and its first suite has a
group, that of its groups goes first (`Greeting.byGroups`).

In both orders those with new keys and an AEAD come before the others (`Choices.OfServer.prefersStrong`), and no group takes the place of that: RFC 7919, 6.1 lets a server "resolve the contradiction any way it sees fit". [RFC 9846: E.5/1] -/
def Greeting.choose (own : Greeting) (service : Tls13.Service) (choices : Choices.OfServer) (certificates : List Tls13.Candidate) :
    Except Failure Chosen :=
  let shared := service.shared service.suites own.suites
  let suites := if choices.prefersStrong then Tls13.strongFirst shared else shared
  let chosen (number : Tls.CipherSuite) := certificates.findSome? (own.chosenFor service choices number)
  match suites.findSome? chosen with
  | some first =>
    let goesByGroups := !service.prefersOwn && choices.groupsFirst && first.ephemeral.isSome
    let isAsGood (number : Tls.CipherSuite) : Bool := !choices.prefersStrong || Tls13.isStrong number == Tls13.isStrong first.number
    .ok (if goesByGroups then (own.byGroups ((suites.filter isAsGood).filterMap chosen)).getD first else first)
  | none =>
    let hasWeakFields := !own.fields.isEmpty && own.fields.all (!service.groups.contains ·)
    .error (if own.suites.any service.weakSuites.contains || hasWeakFields then .insufficient_security else .handshake_failure)

end Net.Tls12
