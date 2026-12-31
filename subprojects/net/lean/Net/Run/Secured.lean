import Net.Http.Http2
import Net.Run.Read
import Net.Tls.Advice
import Net.Tls.Datagrams12
import Net.Tls.Versions

/-!
# What else TLS has, one value in and one out

- `advice` says what a ClientHello, `bytes`, does against the advice of BCP 195, and which of that is required; `isDatagram` is
  for one of DTLS.
- `candidates` says which certificates of a client answer a `request` of the server, by the `version` of the protocol: each of
  `all` has a `key`, and can have `links`, `[<subject>, <issuer>, <how it is signed>]` from itself up, `extensions`, `[<oid>,
  <value>]`, and `maySign`. How one is signed is a scheme's number, `md5`, `self`, or nothing for what nobody knows.
- `path` says what is wrong with how the certificates of a server are `signed`, by the schemes that were `asked` for.
- `pss` reads the parameters of an RSA-PSS key in a certificate, and `timestamps` the ones of Certificate Transparency in the
  extensions of a certificate; `withStatus` puts an OCSP response into one.
- `tickets` has tickets, each `[<when it came>, <lifetime>, <name of the server>]`, and says at `now` which one goes into a
  connection with a server of this `name`, and which are left.
- `exporter` computes a value of TLS 1.3 from its `secret`, `serverName` says what goes into the handshake for a `host`, and
  `secured` whether a connection of TLS is good enough for HTTP/2.
- `datagrams` reads records of DTLS 1.2 in `datagrams`, with the keys of a `suite` from the `master` secret and the random bytes
  of both sides, as the `client` or the server; `datagram` writes one.
-/

namespace Net.Run

open Protocol (Json)
open Net.Tls

/-- A scheme, or another way of signing. -/
def signedWith : Json → Tls13.SignedWith
  | .num (.ofNat n) => .scheme ⟨n⟩
  | .str "md5" => .md5
  | _ => .unknown

def schemes (r : Json) (name : String) : Except String (List SignatureScheme) :=
  r.getD name (fun own => own.arr?.bind (·.mapM fun one => one.nat?.map SignatureScheme.mk)) []

def advice (r : Json) : Answer := do
  let bytes ← r.get "bytes" Json.hex?
  let offered : Option Offered ← if ← flag r "isDatagram" then
      pure ((Dtls12.ClientHello.codec.parse bytes).toOption.map fun own => {
        version := 256 * own.client_version.major + own.client_version.minor, suites := own.cipher_suites
        compression := ⟨(own.compression_methods.map fun one => one.value.toUInt8).toArray⟩,
          extensions := own.extensions.getD [] })
    else pure ((Tls12.ClientHello.codec.parse bytes).toOption.map fun own => {
      version := 256 * own.client_version.major + own.client_version.minor, suites := own.cipher_suites
      compression := ⟨(own.compression_methods.map fun one => one.value.toUInt8).toArray⟩,
        extensions := own.extensions.getD [] })
  let versions : Versions := if ← flag r "isDatagram" then .ofDatagrams else {}
  return ofOption (fun own => .arr ((Offered.departures own versions).map fun one =>
    .arr [.str (toString (repr one)), .bool one.isRequired])) offered

/-- A certificate that a client has, by what a request can ask of it. -/
def candidate (r : Json) : Except String Tls13.Candidate := do
  let key ← match ← r.get "kind" Json.str? with
    | "p256" => pure (PeerKey.ecdsa .secp256r1 .empty)
    | "p384" => pure (.ecdsa .secp384r1 .empty)
    | "p521" => pure (.ecdsa .secp521r1 .empty)
    | "ed25519" => pure (.ed25519 .empty)
    | "rsa" => pure (.rsa { n := 2 ^ 2047 + 1, e := 65537 })
    | other => throw s!"no kind of key `{other}`"
  let some links := (← r.getD "links" Json.arr? []).mapM (fun
    | .arr [subject, issuer, signed] => do
      let own : Tls13.CertificateEntry := { variant := .X509 .empty, extensions := [] }
      return ({ entry := own, subject := ← subject.hex?, issuer := ← issuer.hex?, signed := signedWith signed
                isSelfSigned := (match signed with | .str "self" => true | _ => false) } : Tls13.Link)
    | _ => none) | throw "a link has a subject, an issuer and how it is signed"
  let some extensions := (← r.getD "extensions" Json.arr? []).mapM (fun
    | .arr [oid, value] => do return (← oid.hex?, ← value.hex?)
    | _ => none) | throw "an extension has an OID and a value"
  let maySign ← r.getD "maySign" (fun own => own.bool?.map some) none
  let first := links.head?.getD { entry := { variant := .X509 .empty, extensions := [] } }
  return { first, others := links.drop 1, subject := { key, maySign }, extensions }

/-- Whether a certificate answers a request, by the version, and with which scheme. -/
def candidates (r : Json) : Answer := do
  let all ← (← r.get "all" Json.arr?).mapM candidate
  let bytes ← r.get "request" Json.hex?
  let shown (is : List Bool) (scheme : Tls13.Candidate → Option SignatureScheme) : Json :=
    .arr ((all.zip is).map fun (own, is) => .arr [.bool is, ofOption (fun own => ofNat own.value) (scheme own)])
  if (← nat r "version") = 0x0304 then
    let .ok request := Tls13.CertificateRequest.codec.parse bytes | throw "`request` is none"
    let fit := Tls13.candidatesFor request all
    -- Those that fit are some of all, in their order.
    let (is, _) := all.foldl (fun (out, left) own => match left with
      | next :: more => if next.first == own.first && next.subject == own.subject && next.extensions == own.extensions then
          (out ++ [true], more) else (out ++ [false], left)
      | [] => (out ++ [false], left)) ([], fit)
    return shown is (·.scheme? request)
  else
    let .ok request := Tls12.CertificateRequest.codec.parse bytes | throw "`request` is none"
    return shown (all.map (Tls12.isWanted request)) fun own => Tls12.schemeFor request own.subject.key

/-- The tickets, and which one goes out. -/
def tickets (r : Json) : Answer := do
  let now ← nat r "now"
  let name ← bytes? r "name"
  let some all := (← r.get "all" Json.arr?).mapM (fun
    | .arr [.num (.ofNat came), .num (.ofNat lifetime), server] =>
      some (({ kind := .resumption, identity := (toString came).toUTF8, key := .empty, lifetime, serverName := server.bytes?
               signedAt := came } : Tls13.PreShared), came)
    | _ => none) | throw "a ticket has a time, a lifetime and a name"
  let isNamed ← flag r "isNamed" true
  let isAllowed ← flag r "isAllowed"
  let (own, left) := Tls13.takeTicket all now fun own => own.isForServer name isNamed isAllowed
  let failed ← r.getD "failed" (fun own => own.arr?.bind (·.mapM Json.nat?)) []
  let left := Tls13.dropTickets left ((all.filter fun (_, came) => failed.contains came).map (·.1))
  return .obj [("ticket", ofOption (fun (_, age) => ofNat age) own), ("left", .arr (left.map fun (_, came) => ofNat came))]

/-- One direction of DTLS 1.2: the client's keys, or those of the server. -/
def directionOf (r : Json) : Except String Tls12.Direction := do
  let some suite := Tls12.Suite.named (← r.get "suite" Json.str?) | throw "no such suite"
  let (client, server) := suite.keys (← r.get "master" Json.hex?) (← r.get "ofClient" Json.hex?)
    (← r.get "ofServer" Json.hex?)
  return { suite, keys := if ← flag r "isClient" then client else server }

/-- What each record of some datagrams has, one behind the other, with the keys from epoch 1 on. -/
def datagrams (r : Json) : Answer := do
  let direction ← directionOf r
  let some all := (← r.get "datagrams" Json.arr?).mapM Json.hex? | throw "a datagram is in hexadecimal digits"
  let limit ← r.getD "limit" Json.nat? Tls13.largestContent
  let (_, out) := (all.flatMap Dtls12.recordsOf).foldl (fun (own, out) record =>
    let own := if record.epoch = 1 && own.epoch = 0 then { epoch := 1, direction := some direction : Dtls12.Reads } else own
    let (own, read) := own.take record (fun version => version = Dtls12.number || version = 0xfeff) limit
    (own, out ++ [match read with
      | .content type bytes => Json.arr [ofNat type.value, .ofHex bytes]
      | .discarded => .str "discarded"
      | .failed why => .arr [.str "failed", ofNat why.value]])) (({} : Dtls12.Reads), [])
  return .arr out

/-- A record in a datagram, written with the keys of epoch 1, and how much content fits into one of so many bytes. -/
def datagram (r : Json) : Answer := do
  let direction ← directionOf r
  let own : Dtls12.Writes := { epoch := 1, direction := some direction, next := ← r.getD "next" Json.nat? 0 }
  let iv := (← r.getD "iv" (fun own => own.hex?.map some) none).getD (⟨Array.replicate 16 0⟩)
  let written := own.seal ⟨← nat r "type"⟩ (← r.get "bytes" Json.hex?) iv
  return .obj [("bytes", ofOption (fun (_, bytes) => .ofHex bytes) written),
    ("room", ofNat (own.room (← r.getD "datagram" Json.nat? 1200) (← r.getD "limit" Json.nat? Tls13.largestContent))),
    ("isSpent", .bool own.isSpent)]

def ofTls : List (String × (Json → Answer)) := [
  ("advice", advice), ("candidates", candidates), ("tickets", tickets), ("datagrams", datagrams), ("datagram", datagram),
  ("path", fun r => do
    return ofOption named (Tls13.pathProblem? (← schemes r "asked") ((← r.get "signed" Json.arr?).map signedWith))),
  ("pss", fun r => do
    let own := Tls13.pssParameters? (← r.get "bytes" Json.hex?)
    return ofOption (fun (own : SignatureScheme × Nat) => .arr [ofNat own.1.value, ofNat own.2]) own),
  ("timestamps", fun r => do
    let own : Tls13.CertificateEntry := {
      variant := .X509 .empty
      extensions := [⟨.signed_certificate_timestamp, ← r.get "bytes" Json.hex?⟩] }
    return match Tls13.timestampsOf own with
      | .ok all => .arr (all.map .ofHex)
      | .error why => named why),
  ("withStatus", fun r => do
    let own : Tls13.CertificateEntry := { variant := .X509 .empty, extensions := [] }
    return ofOption (fun own => .arr (own.extensions.map fun one =>
      .arr [ofNat one.extension_type.value, .ofHex one.extension_data]))
      (Tls13.withStatus own (← r.get "bytes" Json.hex?))),
  ("exporter", fun r => do
    let some suite := Tls13.Suite.of ⟨← nat r "suite"⟩ | throw "no such suite"
    let context := (← r.getD "context" (fun own => own.hex?.map some) none).getD .empty
    return ofOption .ofHex (Tls13.exporter suite.hash (← r.get "secret" Json.hex?) (← r.get "label" Json.str?) context
      (← nat r "size"))),
  ("serverName", fun r => return ofOption .ofBytes (Http2.serverName? (← bytes r "host"))),
  ("secured", fun r => do
    let own : Http2.Secured := {
      version := ← nat r "version", suite := ← r.get "suite" Json.str?, isCompressed := ← flag r "isCompressedPoint"
      finiteField := ← nat? r "finiteField", curve := ← nat? r "curve" }
    let event ← match r.field? "event" with
      | none => pure none
      | some _ => some <$> oneOf [("renegotiation", Http2.TlsEvent.renegotiation), ("certificateRequest", .certificateRequest),
          ("other", .other)] r "event"
    return .obj [("isGood", .bool own.isGood), ("required", .arr [.str Http2.requiredSuite.1, .str Http2.requiredSuite.2]),
      ("isSpoken", .bool (Http2.isSpoken (← flag r "isSecure" true) (← bytes? r "protocol") (← flag r "isKnown"))),
      ("mayCompress", .bool (Http2.mayCompress (← flag r "isSecure" true) (← flag r "hasSecrets") (← flag r "hasForeign")
        (← flag r "isSourceKnown") (← flag r "hasOwnDictionaries"))),
      ("failure", ofOption named (event.bind (·.failure? (← flag r "hasBegun" true)))),
      ("isAllowed", ofOption .bool (event.map (·.isAllowed)))])]

end Net.Run
