import Net.Run.Tls
import Net.Tls.ServerVersions

/-!
# A server of TLS, asked line by line

It is the other end of a connection than `Net.Run.Tls`, and whoever asks carries the bytes to a client and back. `ask` is one of these,
with bytes in hexadecimal digits:

- `serve` says what the server is, and forgets all tickets. `seed`, `versions`, `suites`, `groups` and `protocols` are as for a client.
  `service` has what else a stack chooses, by the names of `Net.Tls13.Service`, `choices` what it does for TLS 1.2, by those of
  `Net.Tls12.Choices.OfServer`, and `records` as for a client. `keys` has its
  certificates, each with its `kind`, its `key` and its `secret`, and it can have a `name` of a server, its `issuer`, the number of the
  scheme that it is `signed` with, an OCSP response as `status`, and `extensions`, which stand with it as they are. `wish` asks a client
  for a certificate, by the names of `Net.Tls13.Wish`, and `known` has those that a client may have, each with its `key` and the values of
  its `extensions`. `tickets` says how long a ticket lives, `lifetime`, how many bytes of early data are taken with it, `mostEarly`, what
  `others` extensions it has, whether it goes out with the server's own `Finished`, `isAhead`, and whether it is for once only, `once`. With
  `isOlder` TLS 1.2 has tickets too, and with `isKept` sessions that the server keeps by their IDs. `external` has keys that both
  sides have from elsewhere, each with its `identity`, its `key` and its `suite`. With `cookies` a HelloRetryRequest has a cookie, which
  says all that a server without state needs, and `provesAddress` sends one each time.
- `welcome` begins a connection, at `now`, for a client at some `address`.
- `receive` has `bytes` of the client, `send` bytes for it, `update` changes the keys, and `close` and `end` are as for a client.
- `ticket` sends one more, and `request` asks for a certificate behind the handshake, with this `context`. `renew` asks a client of TLS 1.2 for
  another handshake, and `giveUp` ends a connection whose client hasn't followed that. `turn` is as for a client.
  `say` sends a record with a `type` and `bytes` that no server would send by itself, for a look at how a client takes that.
- `ticketKeys` gives the newest keys of the tickets of TLS 1.2, for somebody else who opens one: their `name`, `mac` and `cipher`.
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
  choices : Tls12.Choices.OfServer := {}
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
  /-- Whether TLS 1.2 has tickets, and sessions in the server's cache. -/
  hasOlder : Bool := false
  isKept : Bool := false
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
  connection : Option ServerConnection := none
  /-- The sessions of TLS 1.2, and the keys of its tickets. -/
  sessions : Tls12.Sessions := []
  vault : Tls12.TicketVault := {}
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

/-- What it chooses for TLS 1.2. -/
def readOlder (r : Json) : Except String Tls12.Choices.OfServer := do
  let own : Tls12.Choices.OfServer := {}
  let more ← r.getD "choices" some (.obj [])
  more.only ["takesOldSecret", "resumesOldSecret", "takesOldClient", "renegotiates", "renegotiatesUnbound", "takesOtherCertificate", "signsWithSha1",
    "assumesCurves", "fields", "groupsFirst", "prefersStrong", "hidesVersion", "encryptsFirst", "takesMacFirst", "upgradesMac", "moreBlocks", "takesAbsentParameters"]
  let fields ← if (more.field? "fields").isSome then some <$> numbers more "fields" else pure none
  return {
    takesOldSecret := ← flag more "takesOldSecret" own.takesOldSecret, resumesOldSecret := ← flag more "resumesOldSecret"
    takesOldClient := ← flag more "takesOldClient" own.takesOldClient, renegotiates := ← flag more "renegotiates"
    renegotiatesUnbound := ← flag more "renegotiatesUnbound", takesOtherCertificate := ← flag more "takesOtherCertificate" own.takesOtherCertificate
    signsWithSha1 := ← flag more "signsWithSha1", hidesVersion := ← flag more "hidesVersion", assumesCurves := ← flag more "assumesCurves"
    fields := fields.elim own.fields (·.map NamedGroup.mk), groupsFirst := ← flag more "groupsFirst" own.groupsFirst, prefersStrong := ← flag more "prefersStrong" own.prefersStrong
    encryptsFirst := ← flag more "encryptsFirst" own.encryptsFirst, takesMacFirst := ← flag more "takesMacFirst" own.takesMacFirst
    upgradesMac := ← flag more "upgradesMac", moreBlocks := ← more.getD "moreBlocks" Json.nat? own.moreBlocks
    takesAbsentParameters := ← flag more "takesAbsentParameters" own.takesAbsentParameters }

def readToldServer (r : Json) : Except String ToldServer := do
  let some protocols := (← r.getD "protocols" Json.arr? []).mapM Json.str? | throw "a protocol is a string"
  let tickets ← r.getD "tickets" some (.obj [])
  tickets.only ["lifetime", "mostEarly", "isAhead", "once", "others", "isOlder", "isKept"]
  let exports ← r.getD "exports" some (.obj [])
  return {
    service := ← readService r, choices := ← readOlder r, records := ← readRecords r, protocols := protocols.map String.toUTF8
    keys := ← (← r.getD "keys" Json.arr? []).mapM readServerKey
    wish := ← (r.field? "wish").mapM readWish
    known := ← (← r.getD "known" Json.arr? []).mapM fun own => return {
      certificate := ← own.get "certificate" Json.hex?, key := ← readKey own, extensions := ← pairs own "extensions" }
    lifetime := ← tickets.getD "lifetime" Json.nat? 7200, mostEarly := ← tickets.getD "mostEarly" Json.nat? 0
    inTickets := ← extensionsOf tickets "others"
    isAhead := ← flag tickets "isAhead", isOnce := ← flag tickets "once" true, hasOlder := ← flag tickets "isOlder"
    isKept := ← flag tickets "isKept"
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

/-- What the share of a group is made from: the first bytes that are good for it. -/
def shareFrom (isFromClient : Bool) (bytes : String → Nat → Bytes) (group : NamedGroup) : Bytes :=
  let all := (List.range 8).map fun i => bytes s!"share {group.value} {i}" (Tls13.randomSize isFromClient group)
  (all.find? (Tls13.hasScalar group · isFromClient)).getD .empty

/-- What is random in the flight of a server. -/
def serverChance (bytes : String → Nat → Bytes) : Tls13.Chance.OfServer :=
  { random := bytes "random" 32, share := shareFrom false bytes }

/-- A certificate of the server as something that it can answer with. An RSA key decrypts under a new number each time. -/
def ServerKey.candidate (own : ServerKey) (bytes : String → Nat → Bytes) : Tls13.Candidate :=
  let made := own.own.candidate bytes
  let decrypt (encrypted : Bytes) : Option Bytes := match own.own.key, own.own.secret with
    | .rsa key, .rsa secret => decryptBlinded key secret (bytes "blinding" (Crypto.Rsa.byteLength key.n)) encrypted
    | _, _ => none
  { made with
    decrypt
    first := { made.first with
      entry := { made.first.entry with extensions := own.extensions }, issuer := own.issuer, signed := own.signed } }

/-- The certificates for the name of a ClientHello, or those for any name; whether the name has decided that; and whether there is such a server
at all, where a certificate without a name is for all of them. -/
def ToldServer.keysFor (own : ToldServer) (name : Option Bytes) : List ServerKey × Bool × Bool :=
  let named := own.keys.filter fun one => one.name.isSome && one.name == name
  let any := own.keys.filter (·.name.isNone)
  (if named.isEmpty then any else named, !named.isEmpty, name.isNone || !named.isEmpty || !any.isEmpty || own.keys.isEmpty)

/-- What there is for a ClientHello: the certificates for the name that it has, or those for any name; the keys that the server knows; and
whether its early data are taken, which is remembered. -/
def Serving.stock (own : Serving) (connection : Tls13.ServerConnection) (greeting : Tls13.Greeting) : Serving × Tls13.Stock :=
  let told := own.told
  let (own, bytes) := own.draw
  let (keys, usesName, knowsName) := told.keysFor greeting.serverName
  let known := own.tickets.known greeting own.now
  let replays := do
    guard (greeting.hasEarly && told.mostEarly != 0)
    let (0, one) ← known.head? | none
    guard (connection.server.isBound 0 one.key)
    let identity ← greeting.keys.identities.head?
    own.replays.take own.now (← one.expected identity) (← greeting.keys.binders.head?)
  let secret := drawn own.seed "cookies" 32
  ({ own with replays := replays.getD own.replays }, {
    protocols := told.protocols, certificates := keys.map (·.candidate bytes), usesName, knowsName
    known := known.map fun (place, one) => (place, one.key), isFresh := replays.isSome, wish := told.wish, others := told.others
    cookie := if told.cookies then some (Tls13.sealCookie secret own.address) else none, provesAddress := told.provesAddress
    before := if told.service.isStateless then greeting.cookie.bind (Tls13.openCookie? secret own.address) else none })

/-- The same for a client of TLS 1.2, with what is random in the flight for it. New keys for tickets come when they are due. -/
def Serving.olderStock (own : Serving) (greeting : Tls12.Greeting) : Serving × Tls12.Stock × Tls12.Chance.OfServer :=
  let told := own.told
  let (keys, usesName, knowsName) := told.keysFor greeting.serverName
  let (own, bytes) := own.draw
  let own := if !own.vault.needsKeys own.now then own else
    (Tls12.TicketKeys.of (bytes "keys" 80) own.now).elim own fun keys => { own with vault := own.vault.change keys own.now }
  (own, {
    protocols := told.protocols, certificates := keys.map (·.candidate bytes), usesName, knowsName
    session := greeting.session? own.vault own.sessions own.now, id := if told.isKept then bytes "session" 32 else .empty
    hasTickets := told.hasOlder, others := told.others, now := own.now / 1000
    wish := told.wish.map fun wish => { schemes := wish.schemes, authorities := wish.authorities, isNeeded := wish.isNeeded } },
    { random := bytes "random" 32, share := shareFrom true bytes, secret := bytes "secret" 48 })

/-- What is random in a ticket. -/
def ticketChance (bytes : String → Nat → Bytes) (i : Nat) : Bytes × Nat :=
  (bytes s!"ticket {i}" 32, Crypto.toNatBE (bytes s!"age {i}" 4))

/-- The tickets of a connection. -/
def Serving.giveTickets (own : Serving) (connection : Tls13.ServerConnection) : Serving × Tls13.Outcome.OfServer :=
  let (own, bytes) := own.draw
  (own, connection.giveTickets (ticketChance bytes) own.told.lifetime own.told.mostEarly own.told.inTickets)

/-- What is said of a client's certificates: whose key the first one has, if the server was told of it, and whether it is what the filters of the
request want (RFC 9846, 4.3.5). -/
def ToldServer.subjectOf (own : ToldServer) (chain : List Bytes) : Except Tls13.Problem Tls13.Subject :=
  match own.known.find? fun one => some one.certificate == chain.head? with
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
def certificatesOf (chain : List Tls13.CertificateEntry) : List Bytes :=
  chain.filterMap fun one => match one.variant with | .X509 bytes => some bytes | _ => none

def certificatesIn (chain : List Bytes) : Json := .arr (chain.map .ofHex)

/-- What a client has asked for. -/
def SaidByServer.greeted (own : SaidByServer) (name : Option Bytes) (protocols : Option (List Bytes)) (isSecond : Bool) : SaidByServer :=
  own.with (·.add "greeted" [("name", ofOption .ofBytes name), ("protocols", .arr ((protocols.getD []).map .ofBytes)), ("isSecond", .bool isSecond)])

/-- The client's certificates. -/
def SaidByServer.certificate (own : SaidByServer) (chain : List Bytes) : SaidByServer :=
  own.with (·.add "certificate" [("chain", certificatesIn chain), ("status", .null)])

/-- An event: what is said of it, and what the server is answered. -/
def Serving.takeNew (own : Serving) (said : SaidByServer) (connection : Tls13.ServerConnection) :
    Tls13.Event.OfServer → Serving × SaidByServer × Option Tls13.Outcome.OfServer
  | .data bytes isEarly =>
    (own, if isEarly then { said with early := said.early ++ bytes } else said.with fun said => { said with data := said.data ++ bytes }, none)
  | .handshake (.greeted greeting) =>
    let (own, stock) := own.stock connection greeting
    let (own, bytes) := own.draw
    let outcome := connection.answer stock (serverChance bytes) own.now
    -- A ticket that is used is gone, where each is for once only (RFC 9846, 8.1).
    let used := outcome.1.server.chosen.map (·.2)
    let own := if own.told.isOnce then { own with tickets := used.elim own.tickets (own.tickets.use · own.now) } else own
    let (own, outcome) := if own.told.isAhead then
        let (own, more) := own.giveTickets outcome.1
        (own, Tls13.ServerConnection.andThen outcome fun _ => more)
      else (own, outcome)
    (own, said.greeted greeting.serverName greeting.protocols greeting.cookie.isSome, some outcome)
  | .handshake (.certificate chain) =>
    (own, said.certificate (certificatesOf chain), some (connection.certified (own.told.subjectOf (certificatesOf chain)) own.now))
  | .handshake (.answered context chain) =>
    (own, said.with (·.add "answered" [("context", .ofHex context), ("chain", certificatesIn (certificatesOf chain))]),
      if chain.isEmpty then none else some (connection.judge context (own.told.subjectOf (certificatesOf chain)) own.now))
  | .handshake (.ticket ticket) =>
    ({ own with tickets := { key := ticket, created := own.now, chain := connection.server.chain } :: own.tickets, given := ticket :: own.given },
      said.with (·.add "session"), none)
  | .handshake (.early isTaken) => (own, said.with (·.add "earlyData" [("isTaken", .bool isTaken)]), none)
  | .handshake .complete =>
    let (label, context, size) := own.told.exports
    let server := connection.server
    let said := said.with (·.complete 0x0304 server.suite.value server.protocol server.chosen.isSome (server.export label (context.getD .empty) size))
    -- None went out before where the client was asked for a certificate.
    if server.tickets != 0 then (own, said, none) else let (own, outcome) := own.giveTickets connection; (own, said, some outcome)
  | .ended => (own, said.with (·.add "ended"), none)
  | .canceled => (own, said.with (·.add "canceled"), none)
  | .failed isOurs alert =>
    -- The tickets of a connection that fails go with it.
    ({ own with tickets := own.tickets.forget own.given }, said.with (·.failed isOurs alert), none)
  | _ => (own, said, none)

/-- The same on a connection of TLS 1.2. -/
def Serving.takeOld (own : Serving) (said : SaidByServer) (connection : Tls12.ServerConnection) :
    Tls12.Event.OfServer → Serving × SaidByServer × Option Tls12.Outcome.OfServer
  | .data bytes => (own, said.with fun said => { said with data := said.data ++ bytes }, none)
  | .handshake (.greeted greeting) =>
    let (own, stock, chance) := own.olderStock greeting
    (own, said.greeted greeting.serverName greeting.protocols false, some (connection.answer stock chance))
  | .handshake (.certificate chain) => (own, said.certificate chain, some (connection.certified (own.told.subjectOf chain)))
  | .handshake (.wantsTicket session) =>
    let (own, bytes) := own.draw
    (own, said.with (·.add "session"),
      some (connection.issue ((own.vault.seal (bytes "vector" 16) session).getD .empty) own.told.lifetime))
  | .handshake (.session session) => ({ own with sessions := own.sessions.keep session own.now }, said.with (·.add "session"), none)
  | .handshake .complete =>
    let (label, context, size) := own.told.exports
    let server := connection.server
    (own, said.with (·.complete 0x0303 server.number.value server.protocol server.resumed.isSome (server.export label context size)), none)
  | .refused => (own, said.with (·.add "refused"), none)
  | .warned alert => (own, said.with (·.add "warned" [("alert", .num alert.value)]), none)
  | .ended => (own, said.with (·.add "ended"), none)
  | .forget id => ({ own with sessions := own.sessions.forget id }, said.with (·.add "forget"), none)
  | .failed isOurs alert => (own, said.with (·.failed isOurs alert), none)
  | .handshake _ => (own, said, none)

/-- An event on a connection of either version. -/
def Serving.take (own : Serving) (said : SaidByServer) (event : Event.OfServer) : Serving × SaidByServer × Option Outcome.OfServer :=
  match event, own.connection with
  | .tls13 event, some (.tls13 connection older) =>
    let (own, said, outcome) := own.takeNew said connection event
    (own, said, outcome.map (ServerConnection.follow older))
  | .tls12 event, some (.tls12 connection) =>
    let (own, said, outcome) := own.takeOld said connection event
    (own, said, outcome.map ServerConnection.old)
  | _, _ => (own, said, none)

/-- A step with all that follows from its events, which is a few steps at most. -/
def Serving.settle : Nat → Serving → SaidByServer → Outcome.OfServer → Serving × SaidByServer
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
    ("earlyExported", (server.exportEarly label context size).elim .null .ofHex), ("chain", certificatesIn (certificatesOf server.chain)),
    ("limits", .arr [.num theirLimit, .num ourLimit]), ("signedAt", .num server.signedAt)]

/-- The same of one of TLS 1.2: also whether its secrets are bound to the whole handshake, whether it needs new keys, and whether data can go out. -/
def aboutOlder (own : Tls12.ServerConnection) (label : String) (context : Bytes) (size : Nat) : Json :=
  let server := own.server
  let name (own : Option Bytes) : Json := (own.bind String.fromUTF8?).elim .null .str
  .obj [("version", .num 0x0303), ("serverName", name server.greeting.serverName), ("protocol", name server.protocol),
    ("isComplete", .bool (server.stage == .connected)), ("isExtended", .bool server.isExtended), ("needsKeys", .bool own.needsKeys),
    ("canSend", .bool own.canSend), ("canRenew", .bool own.canRenegotiate),
    ("exported", (server.export label (some context) size).elim .null .ofHex), ("chain", certificatesIn server.chain),
    ("limits", .arr [.num own.theirLimit, .num own.ourLimit])]

/-- The same as `turned`, for a server. -/
def turnedServer (own : Tls12.ServerConnection) : Tls12.ServerConnection :=
  let choices := { own.server.choices with encryptsFirst := !own.isFirst, takesMacFirst := own.isFirst }
  { own with way := none, server := { own.server with choices } }

/-- The answer to a request, and what is kept. -/
def respondServer (own : Serving) (request : Json) : Except String (Json × Serving) := do
  let now ← request.getD "now" Json.nat? own.now
  let own := { own with now }
  let nothing (why : String) : Except String (Json × Serving) := return ((({} : SaidByServer).with (·.add why)).json, own)
  let settled (own : Serving) (outcome : Outcome.OfServer) : Except String (Json × Serving) :=
    let (own, said) := own.settle 100 {} outcome
    return (said.json, own)
  let kept (sent : Option (ServerConnection × Bytes)) : Except String (Json × Serving) := match sent with
    | some (connection, out) => return ((({} : SaidByServer).with fun said => { said with out }).json, { own with connection := some connection })
    | none => nothing "cannotSend"
  match ← request.get "ask" Json.str?, own.connection with
  | "serve", _ =>
    let own : Serving := {
      told := ← readToldServer request, seed := ← request.get "seed" Json.hex?, now, tickets := ← readExternal request
      replays := { window := ← request.getD "window" Json.nat? 10000, started := now } }
    if own.told.service.isValid then return ((({} : SaidByServer).with (·.add "serves")).json, own) else nothing "noService"
  | "welcome", _ =>
    let (own, bytes) := own.draw
    match ServerConnection.start own.told.records own.told.service { choices := own.told.choices, ivs := fun n => bytes s!"vector {n}" 16 } with
    | some connection => return (({} : SaidByServer).json, { own with connection := some connection, given := [], address := ← request.getD "address" Json.hex? .empty })
    | none => nothing "noService"
  | "receive", some connection => settled own (connection.received (← request.get "bytes" Json.hex?))
  | "send", some connection => kept (connection.send (← request.get "bytes" Json.hex?))
  | "update", some (.tls13 connection older) =>
    kept ((connection.updateKeys (← flag request "asks")).map fun (connection, out) => (.tls13 connection older, out))
  | "renew", some (.tls12 connection) => match connection.askAgain with
    | some (connection, out) => kept (some (.tls12 connection, out))
    | none => nothing "noRenewal"
  | "turn", some (.tls12 connection) => kept (some (.tls12 (turnedServer connection), .empty))
  | "say", some connection =>
    let (type, bytes) := (⟨← request.get "type" Json.nat?⟩, ← request.get "bytes" Json.hex?)
    kept (match connection with
      | .tls12 connection => (connection.write type bytes).map fun (channel, out) => (.tls12 { connection with toChannel := channel }, out)
      | .tls13 connection older => (connection.write type bytes).map fun (channel, out) => (.tls13 { connection with toChannel := channel } older, out))
  | "ticketKeys", _ =>
    let some keys := own.vault.keys.head? | nothing "noTicket"
    return (.obj [("name", .ofHex keys.name), ("mac", .ofHex keys.mac), ("cipher", .ofHex keys.cipher)], own)
  | "giveUp", some (.tls12 connection) => settled own (ServerConnection.old connection.giveUp)
  | "ticket", some (.tls13 connection older) =>
    let (own, bytes) := own.draw
    let (identity, ageAdd) := ticketChance bytes 0
    match connection.ticket identity ageAdd own.told.lifetime own.told.mostEarly own.told.inTickets with
    | some outcome => settled own (ServerConnection.follow older outcome)
    | none => nothing "noTicket"
  | "request", some (.tls13 connection older) =>
    match connection.request (own.told.wish.getD {}) (← request.get "context" Json.hex?) with
    | some outcome => settled own (ServerConnection.follow older outcome)
    | none => nothing "noRequest"
  | "seen", some connection =>
    let exports ← request.getD "exports" some (.obj [])
    let (label, context, size) := (← exports.getD "label" Json.str? "", ← exports.getD "context" Json.hex? .empty, ← exports.getD "size" Json.nat? 32)
    match connection with
    | .tls12 connection => return (aboutOlder connection label context size, own)
    | .tls13 connection older =>
      let keeps ← request.getD "keeps" (fun own => (own.arr?.bind (·.mapM Json.str?)).map some) none
      let after := keeps.elim connection fun all => { connection with server := connection.server.keepExporters all }
      return (aboutServer connection label context size, { own with connection := some (.tls13 after older) })
  | "close", some connection => kept (some connection.close)
  | "end", some connection =>
    let (connection, isWhole) := connection.transportEnded
    return ((({} : SaidByServer).with (·.add (if isWhole then "whole" else "cut"))).json, { own with connection := some connection })
  | other, _ => throw s!"nothing to answer to `{other}`"

end Net.Run
