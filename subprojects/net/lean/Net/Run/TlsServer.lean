import Net.Run.Tls
import Net.Tls.ServerConnection
import Net.Tls.Tickets

/-!
# A server of TLS, asked line by line

It is the other end of a connection than `Net.Run.Tls`, and whoever asks carries the bytes to a client and back. `ask` is one of these,
with bytes in hexadecimal digits:

- `serve` says what the server is, and forgets all tickets. `seed`, `versions`, `suites`, `groups` and `protocols` are as for a client.
  `service` has what else a stack chooses, by the names of `Net.Tls13.Service`, and `records` as for a client. `keys` has its
  certificates, each with its `kind`, its `key` and its `secret`, and it can have a `name` of a server, its `issuer`, the number of the
  scheme that it is `signed` with, an OCSP response as `status`, and `extensions`, which stand with it as they are. `wish` asks a client
  for a certificate, by the names of `Net.Tls13.Wish`, and `known` has those that a client may have, each with its `key` and the values of
  its `extensions`. `tickets` says how long a ticket lives, `lifetime`, how many bytes of early data are taken with it, `mostEarly`, what
  `others` extensions it has, whether it goes out with the server's own `Finished`, `isAhead`, and whether it is for once only, `once`. `external` has keys that both
  sides have from elsewhere, each with its `identity`, its `key` and its `suite`. With `cookies` a HelloRetryRequest has a cookie, which
  says all that a server without state needs, and `provesAddress` sends one each time.
- `welcome` begins a connection, at `now`, for a client at some `address`.
- `receive` has `bytes` of the client, `send` bytes for it, `update` changes the keys, and `close` and `end` are as for a client.
- `ticket` sends one more, and `request` asks for a certificate behind the handshake, with this `context`.
- `seen` says of the connection what an application gets to know, and the values of both exporters; with `keeps` it keeps the exporters for
  these labels only.

The answer has the bytes for the client, `out`, the `data` that it has sent, those that came as `early` data, and `events`.
-/

namespace Net.Run

open Protocol (Json)
open Net.Tls

/-- A certificate of the server. -/
structure ServerKey where
  own : Own
  /-- The server that it is for, or any. -/
  name : Option Bytes := none
  issuer : Bytes := .empty
  signed : Tls13.SignedWith := .unknown
  extensions : List Extension := []

/-- A certificate that a client may have: its key, and the extensions in it. -/
structure ClientKey where
  certificate : Bytes
  key : PeerKey
  extensions : List (Bytes × Bytes) := []

/-- What a server was told. -/
structure ToldServer where
  service : Tls13.Service := {}
  records : Tls13.RecordChoices := {}
  protocols : List Bytes := []
  keys : List ServerKey := []
  
  wish : Option Tls13.Wish := none
  known : List ClientKey := []
  lifetime : Nat := 7200
  mostEarly : Nat := 0
  /-- Other extensions of each ticket. -/
  inTickets : List Extension := []
  isAhead : Bool := false
  isOnce : Bool := true
  cookies : Bool := false
  provesAddress : Bool := false
  others : List Extension := []
  exports : String × Option Bytes × Nat := ("", none, 0)

structure Serving where
  told : ToldServer := {}
  seed : Bytes := .empty
  now : Nat := 0
  draws : Nat := 0
  address : Bytes := .empty
  connection : Option Tls13.ServerConnection := none
  tickets : Tls13.Tickets := []
  /-- Those that the connection of now has given. -/
  given : List Tls13.PreShared := []
  replays : Tls13.Replays := {}

/-! ## Requests -/

/-- Pairs of bytes. -/
def pairs (r : Json) (name : String) : Except String (List (Bytes × Bytes)) := do
  let some all := (← r.getD name Json.arr? []).mapM (fun
    | .arr [first, second] => do return (← first.hex?, ← second.hex?)
    | _ => none) | throw s!"`{name}` has pairs of bytes"
  return all

/-- Extensions, each with its number and its value. -/
def extensionsOf (r : Json) (name : String) : Except String (List Extension) := do
  let some all := (← r.getD name Json.arr? []).mapM (fun
    | .arr [.num (.ofNat type), data] => data.hex?.map fun data => (⟨⟨type⟩, data⟩ : Extension)
    | _ => none) | throw s!"`{name}` has extensions"
  return all

def readServerKey (r : Json) : Except String ServerKey := do
  let own ← readOwn r
  let status ← r.getD "status" (fun own => own.hex?.map some) none
  let entry : Tls13.CertificateEntry := { variant := .X509 own.certificate, extensions := ← extensionsOf r "extensions" }
  let some entry := status.elim (some entry) (Tls13.withStatus entry) | throw "`status` is too long"
  return { own, name := ((r.field? "name").bind Json.str?).map String.toUTF8, issuer := ← r.getD "issuer" Json.hex? .empty
           signed := (r.field? "signed").elim .unknown signedWith, extensions := entry.extensions }

/-- What the server asks of a client. -/
def readWish (r : Json) : Except String Tls13.Wish := do
  r.only ["schemes", "certificateSchemes", "authorities", "filters", "others", "isNeeded"]
  let some authorities := (← r.getD "authorities" Json.arr? []).mapM Json.hex? | throw "an authority is a name in DER"
  return {
    schemes := (← numbers r "schemes").map SignatureScheme.mk
    certificateSchemes := ← r.getD "certificateSchemes" (fun own => (own.arr?.bind (·.mapM fun one => one.nat?.map SignatureScheme.mk)).map some) none
    authorities, filters := (← pairs r "filters").map fun (oid, value) => ⟨oid, value⟩
    others := ← extensionsOf r "others", isNeeded := ← flag r "isNeeded" }

/-- What a stack chooses for its server. -/
def readService (r : Json) : Except String Tls13.Service := do
  let own : Tls13.Service := {}
  let more ← r.getD "service" some (.obj [])
  more.only ["takesUnknownNames", "weakSuites", "weakGroups", "prefersOwn", "savesRoundTrip", "pskModes", "checksShares", "takesHighVersion", "needsName", "recordLimit",
    "takesFragmentLength", "tellsUnknownKeys", "isStateless", "mostSkipped", "mostMessage", "tellsGroups", "order", "nonceSize", "tickets"]
  let list (name : String) : Except String (List Nat) := if (more.field? name).isSome then numbers more name else return []
  let modes ← list "pskModes"
  return {
    versions := ← numbers r "versions", suites := (← numbers r "suites").map CipherSuite.mk, groups := (← numbers r "groups").map NamedGroup.mk
    weakSuites := (← list "weakSuites").map CipherSuite.mk, weakGroups := (← list "weakGroups").map NamedGroup.mk
    prefersOwn := ← flag more "prefersOwn" own.prefersOwn, savesRoundTrip := ← flag more "savesRoundTrip" own.savesRoundTrip
    pskModes := if (more.field? "pskModes").isSome then modes.map PskKeyExchangeMode.mk else own.pskModes
    checksShares := ← flag more "checksShares" own.checksShares, takesHighVersion := ← flag more "takesHighVersion" own.takesHighVersion
    needsName := ← flag more "needsName", takesUnknownNames := ← flag more "takesUnknownNames"
    recordLimit := ← more.getD "recordLimit" (fun | .null => some none | own => own.nat?.map some) own.recordLimit
    takesFragmentLength := ← flag more "takesFragmentLength" own.takesFragmentLength, tellsUnknownKeys := ← flag more "tellsUnknownKeys"
    isStateless := ← flag more "isStateless", mostSkipped := ← more.getD "mostSkipped" Json.nat? own.mostSkipped
    mostMessage := ← more.getD "mostMessage" Json.nat? own.mostMessage, tellsGroups := ← flag more "tellsGroups"
    order := (← list "order").map ExtensionType.mk, nonceSize := ← more.getD "nonceSize" Json.nat? own.nonceSize
    tickets := ← more.getD "tickets" Json.nat? own.tickets }

def readToldServer (r : Json) : Except String ToldServer := do
  let some protocols := (← r.getD "protocols" Json.arr? []).mapM Json.str? | throw "a protocol is a string"
  let tickets ← r.getD "tickets" some (.obj [])
  tickets.only ["lifetime", "mostEarly", "isAhead", "once", "others"]
  let exports ← r.getD "exports" some (.obj [])
  return {
    service := ← readService r, records := ← readRecords r, protocols := protocols.map String.toUTF8
    keys := ← (← r.getD "keys" Json.arr? []).mapM readServerKey
    wish := ← (r.field? "wish").mapM readWish
    known := ← (← r.getD "known" Json.arr? []).mapM fun own => return {
      certificate := ← own.get "certificate" Json.hex?, key := ← readKey own, extensions := ← pairs own "extensions" }
    lifetime := ← tickets.getD "lifetime" Json.nat? 7200, mostEarly := ← tickets.getD "mostEarly" Json.nat? 0
    inTickets := ← extensionsOf tickets "others"
    isAhead := ← flag tickets "isAhead", isOnce := ← flag tickets "once" true
    cookies := ← flag r "cookies", provesAddress := ← flag r "provesAddress", others := ← extensionsOf r "others"
    exports := (← exports.getD "label" Json.str? "", (exports.field? "context").bind Json.hex?, ← exports.getD "size" Json.nat? 0) }

/-- Keys that both sides have from elsewhere. -/
def readExternal (r : Json) : Except String Tls13.Tickets := do
  (← r.getD "external" Json.arr? []).mapM fun own => return { key := {
    identity := ← own.get "identity" Json.hex?, key := ← own.get "key" Json.hex?
    suite := ⟨← own.getD "suite" Json.nat? CipherSuite.TLS_AES_128_GCM_SHA256.value⟩, mostEarly := ← own.getD "mostEarly" Json.nat? 0
    protocol := ((own.field? "protocol").bind Json.str?).map String.toUTF8 } }

/-! ## What the server needs to go on -/

/-- Other random bytes than those before. -/
def Serving.draw (own : Serving) : Serving × (String → Nat → Bytes) :=
  ({ own with draws := own.draws + 1 }, fun what => drawn own.seed s!"server {own.draws} {what}")

/-- What is random in the flight of a server. A share gets the first bytes that are good for it. -/
def serverChance (bytes : String → Nat → Bytes) : Tls13.Chance.OfServer :=
  { random := bytes "random" 32
    share := fun group =>
      let all := (List.range 8).map fun i => bytes s!"share {group.value} {i}" (Tls13.randomSize false group)
      (all.find? (Tls13.hasScalar group)).getD .empty }

/-- A certificate of the server as something that it can answer with. -/
def ServerKey.candidate (own : ServerKey) (bytes : String → Nat → Bytes) : Tls13.Candidate :=
  let made := own.own.candidate bytes
  { made with first := { made.first with
      entry := { made.first.entry with extensions := own.extensions }, issuer := own.issuer, signed := own.signed } }

/-- What there is for a ClientHello: the certificates for the name that it has, or those for any name; the keys that the server knows; and
whether its early data are taken, which is remembered. -/
def Serving.stock (own : Serving) (connection : Tls13.ServerConnection) (greeting : Tls13.Greeting) : Serving × Tls13.Stock :=
  let told := own.told
  let (own, bytes) := own.draw
  let named := told.keys.filter fun one => one.name.isSome && one.name == greeting.serverName
  let any := told.keys.filter (·.name.isNone)
  let known := own.tickets.known greeting own.now
  let replays := do
    guard (greeting.hasEarly && told.mostEarly != 0)
    let (0, one) ← known.head? | none
    guard (connection.server.isBound 0 one.key)
    let identity ← greeting.keys.identities.head?
    own.replays.take own.now (← one.expected identity) (← greeting.keys.binders.head?)
  let secret := drawn own.seed "cookies" 32
  ({ own with replays := replays.getD own.replays }, {
    protocols := told.protocols, certificates := ((if named.isEmpty then any else named).map (·.candidate bytes)), usesName := !named.isEmpty
    -- A certificate without a name is for all servers.
    knowsName := greeting.serverName.isNone || !named.isEmpty || !any.isEmpty || told.keys.isEmpty
    known := known.map fun (place, one) => (place, one.key), isFresh := replays.isSome, wish := told.wish, others := told.others
    cookie := if told.cookies then some (Tls13.sealCookie secret own.address) else none, provesAddress := told.provesAddress
    before := if told.service.isStateless then greeting.cookie.bind (Tls13.openCookie? secret own.address) else none })

/-- What is random in a ticket. -/
def ticketChance (bytes : String → Nat → Bytes) (i : Nat) : Bytes × Nat :=
  (bytes s!"ticket {i}" 32, Crypto.toNatBE (bytes s!"age {i}" 4))

/-- The tickets of a connection. -/
def Serving.giveTickets (own : Serving) (connection : Tls13.ServerConnection) : Serving × Tls13.Outcome.OfServer :=
  let (own, bytes) := own.draw
  (own, connection.giveTickets (ticketChance bytes) own.told.lifetime own.told.mostEarly own.told.inTickets)

/-- What is said of a client's certificates: whose key the first one has, if the server was told of it, and whether it is what the filters of the
request want (RFC 9846, 4.3.5). -/
def ToldServer.subjectOf (own : ToldServer) (chain : List Tls13.CertificateEntry) : Except Tls13.Problem Tls13.Subject :=
  let first := chain.head?.bind fun one => match one.variant with | .X509 bytes => some bytes | _ => none
  match own.known.find? fun one => some one.certificate == first with
  | some one => if own.wish.all (·.isMet one.extensions) then .ok { key := one.key } else .error .unsupported
  | none => .error .unknownIssuer

/-! ## Events -/

/-- What comes back for a request. -/
structure SaidByServer extends Said where
  early : Bytes := .empty

def SaidByServer.json (own : SaidByServer) : Json :=
  match own.toSaid.json with
  | .obj all => .obj (all ++ [("early", .ofHex own.early)])
  | other => other

def SaidByServer.with (own : SaidByServer) (change : Said → Said) : SaidByServer := { own with toSaid := change own.toSaid }

/-- The certificates of a chain. -/
def certificatesIn (chain : List Tls13.CertificateEntry) : Json :=
  .arr (chain.filterMap fun one => match one.variant with | .X509 bytes => some (.ofHex bytes) | _ => none)

/-- An event: what is said of it, and what the server is answered. -/
def Serving.take (own : Serving) (said : SaidByServer) (event : Tls13.Event.OfServer) : Serving × SaidByServer × Option Tls13.Outcome.OfServer :=
  match event, own.connection with
  | .data bytes isEarly, _ =>
    (own, if isEarly then { said with early := said.early ++ bytes } else said.with fun said => { said with data := said.data ++ bytes }, none)
  | .handshake (.greeted greeting), some connection =>
    let (own, stock) := own.stock connection greeting
    let (own, bytes) := own.draw
    let outcome := connection.answer stock (serverChance bytes)
    -- A ticket that is used is gone, where each is for once only (RFC 9846, 8.1).
    let used := outcome.1.server.chosen.map (·.2)
    let own := if own.told.isOnce then { own with tickets := used.elim own.tickets (own.tickets.use · own.now) } else own
    let (own, outcome) := if own.told.isAhead then
        let (own, more) := own.giveTickets outcome.1
        (own, Tls13.ServerConnection.andThen outcome fun _ => more)
      else (own, outcome)
    (own, said.with (·.add "greeted" [("name", ofOption .ofBytes greeting.serverName),
      ("protocols", .arr ((greeting.protocols.getD []).map .ofBytes)), ("isSecond", .bool greeting.cookie.isSome)]), some outcome)
  | .handshake (.certificate chain), some connection =>
    (own, said.with (·.add "certificate" [("chain", certificatesIn chain), ("status", .null)]),
      some (connection.certified (own.told.subjectOf chain) own.now))
  | .handshake (.answered context chain), some connection =>
    (own, said.with (·.add "answered" [("context", .ofHex context), ("chain", certificatesIn chain)]),
      if chain.isEmpty then none else some (connection.judge context (own.told.subjectOf chain) own.now))
  | .handshake (.ticket ticket), some connection =>
    ({ own with tickets := { key := ticket, created := own.now, chain := connection.server.chain } :: own.tickets, given := ticket :: own.given },
      said.with (·.add "session"), none)
  | .handshake (.early isTaken), _ => (own, said.with (·.add "earlyData" [("isTaken", .bool isTaken)]), none)
  | .handshake .complete, some connection =>
    let (label, context, size) := own.told.exports
    let server := connection.server
    let said := said.with (·.complete 0x0304 server.suite.value server.protocol server.chosen.isSome (server.export label (context.getD .empty) size))
    -- None went out before where the client was asked for a certificate.
    if server.tickets != 0 then (own, said, none) else let (own, outcome) := own.giveTickets connection; (own, said, some outcome)
  | .ended, _ => (own, said.with (·.add "ended"), none)
  | .canceled, _ => (own, said.with (·.add "canceled"), none)
  | .failed isOurs alert, _ =>
    -- The tickets of a connection that fails go with it.
    ({ own with tickets := own.tickets.forget own.given }, said.with (·.failed isOurs alert), none)
  | .older _, _ => (own, said.with (·.add "older"), none)
  | _, _ => (own, said, none)

/-- A step with all that follows from its events, which is a few steps at most. -/
def Serving.settle : Nat → Serving → SaidByServer → Tls13.Outcome.OfServer → Serving × SaidByServer
  | 0, own, said, _ => (own, said.with (·.add "endless"))
  | fuel + 1, own, said, (connection, bytes, events) =>
    events.foldl (fun (own, said) event => match own.take said event with
      | (own, said, none) => (own, said)
      | (own, said, some outcome) => settle fuel own said outcome)
      ({ own with connection := some connection }, said.with fun said => { said with out := said.out ++ bytes })

/-! ## Answers -/

/-- What an application gets to know of a connection. -/
def aboutServer (own : Tls13.ServerConnection) (label : String) (context : Bytes) (size : Nat) : Json :=
  let server := own.server
  let name (own : Option Bytes) : Json := (own.bind String.fromUTF8?).elim .null .str
  let (theirLimit, ourLimit) := server.limits
  let status := server.greeting.statusRequest?
  .obj [("version", .num 0x0304), ("serverName", name server.greeting.serverName), ("protocol", name server.protocol),
    ("responders", status.elim .null fun (all, _) => .arr (all.map .ofHex)), ("inRequest", status.elim .null fun (_, own) => .ofHex own),
    ("isComplete", .bool (server.stage == .connected)), ("exported", (server.export label context size).elim .null .ofHex),
    ("earlyExported", (server.exportEarly label context size).elim .null .ofHex), ("chain", certificatesIn server.chain),
    ("limits", .arr [.num theirLimit, .num ourLimit]), ("signedAt", .num server.signedAt)]

/-- The answer to a request, and what is kept. -/
def respondServer (own : Serving) (request : Json) : Except String (Json × Serving) := do
  let now ← request.getD "now" Json.nat? own.now
  let own := { own with now }
  let nothing (why : String) : Except String (Json × Serving) := return ((({} : SaidByServer).with (·.add why)).json, own)
  let settled (own : Serving) (outcome : Tls13.Outcome.OfServer) : Except String (Json × Serving) :=
    let (own, said) := own.settle 100 {} outcome
    return (said.json, own)
  let kept (sent : Option (Tls13.ServerConnection × Bytes)) : Except String (Json × Serving) := match sent with
    | some (connection, out) => return ((({} : SaidByServer).with fun said => { said with out }).json, { own with connection := some connection })
    | none => nothing "cannotSend"
  match ← request.get "ask" Json.str?, own.connection with
  | "serve", _ =>
    let own : Serving := {
      told := ← readToldServer request, seed := ← request.get "seed" Json.hex?, now, tickets := ← readExternal request
      replays := { window := ← request.getD "window" Json.nat? 10000, started := now } }
    if own.told.service.isValid then return ((({} : SaidByServer).with (·.add "serves")).json, own) else nothing "noService"
  | "welcome", _ => match Tls13.ServerConnection.start own.told.records own.told.service with
    | some connection => return (({} : SaidByServer).json, { own with connection := some connection, given := [], address := ← request.getD "address" Json.hex? .empty })
    | none => nothing "noService"
  | "receive", some connection => settled own (connection.received (← request.get "bytes" Json.hex?))
  | "send", some connection => kept (connection.send (← request.get "bytes" Json.hex?))
  | "update", some connection => kept (connection.updateKeys (← flag request "asks"))
  | "ticket", some connection =>
    let (own, bytes) := own.draw
    let (identity, ageAdd) := ticketChance bytes 0
    match connection.ticket identity ageAdd own.told.lifetime own.told.mostEarly own.told.inTickets with
    | some outcome => settled own outcome
    | none => nothing "noTicket"
  | "request", some connection => match connection.request (own.told.wish.getD {}) (← request.get "context" Json.hex?) with
    | some outcome => settled own outcome
    | none => nothing "noRequest"
  | "seen", some connection =>
    let exports ← request.getD "exports" some (.obj [])
    let said := aboutServer connection (← exports.getD "label" Json.str? "") (← exports.getD "context" Json.hex? .empty)
      (← exports.getD "size" Json.nat? 32)
    let keeps ← request.getD "keeps" (fun own => (own.arr?.bind (·.mapM Json.str?)).map some) none
    return (said, { own with connection := some (keeps.elim connection fun all => { connection with server := connection.server.keepExporters all }) })
  | "close", some connection => kept (some connection.close)
  | "end", some connection =>
    let (connection, isWhole) := connection.transportEnded
    return ((({} : SaidByServer).with (·.add (if isWhole then "whole" else "cut"))).json, { own with connection := some connection })
  | other, _ => throw s!"nothing to answer to `{other}`"

end Net.Run
