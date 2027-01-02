import Net.Profile.Browsers
import Net.Run.Read
import Net.Tls.Versions
import Protocol.Batch

/-!
# A client of TLS, asked line by line

It is one end of a connection, and whoever asks carries the bytes to a server and back. `ask` is one of these, with bytes in
hexadecimal digits:

- `connect` begins a connection, and forgets the sessions of others without `again`. `seed` has the bytes that all random ones
  come from, and `now` is the time in milliseconds. `versions`, `suites`, `groups`, `shares` and `schemes` are numbers,
  `protocols` strings, and `name` is that of the server. `takesTickets`, `takesStatus`, `startsEarly` and `renegotiates` can be
  true, and `limit` is that of a record. `greases` has the places of values that mean nothing, `suite`, `group`, `version`,
  `scheme`, `mode`, `protocol`, `first` and `last`. With `again` the newest session or ticket goes into it, in TLS 1.2 with an
  ID of its own unless `namesTicket` is false. `choices` has what a stack chooses, by the names of `Net.Tls12.Choices`, where it is none of the
  `profile`, `chromium`, `firefox` or `webkit`, or of the texts, `early`
  in it by those of `Net.Tls12.EarlyRules`, and `records` by those of `Net.Tls13.RecordChoices`, where `padding` is how many
  zeros go behind application data. `keys` has the certificates that the server may have, each with its `kind` and its `key`,
  for nobody checks a certificate here; `own` has that of the client with its `secret`. `exports` says which value of an
  exporter is given at the end of a handshake: its `label`, its `context` if there is one, and its `size`.
- `receive` has `bytes` of the server, and `send` bytes for it. With `early` in a `connect` with `again`, bytes can go out
  behind the ClientHello at once, as far as the ticket lets them, and `retry` begins once more without that.
- `about` says of the connection what an application gets to know: the name of the server, whether its secrets are bound to the
  whole handshake, whether it needs new keys, which schemes the signatures in certificates may have, the value of the early
  exporter, and with `keeps` it keeps the exporters for these labels only.
- `update` changes the keys of the client in TLS 1.3, and with `asks` those of the server too; `renew` begins another handshake
  in TLS 1.2. Behind `turn` the next one takes the other way of the MAC in CBC mode, for a look at how the server takes that.
- `close` ends what the client sends, and `end` says that the transport is over.

The answer has the bytes for the server, `out`, the `data` that it has sent, and `events`. A `connect` with an offer that nobody
may make has the event `noOffer`, and `why` in it says `oldVersion`, `weakSuite` or `oldKey` where it is one of these.
-/

namespace Net.Run

open Protocol (Json)
open Net.Tls

/-- So many bytes that a seed and a name decide: the key stream of ChaCha20 under a key of both. -/
def drawn (seed : Bytes) (name : String) (size : Nat) : Bytes :=
  let key := Crypto.Hash.sha256.digest (seed ++ name.toUTF8)
  let nonce : Bytes := ⟨Array.replicate 12 0⟩
  ((List.range ((size + 63) / 64)).foldl (fun out i => out ++ Crypto.ChaCha20.block key i.toUInt32 nonce) .empty).extract 0 size

/-- So many of them that are not 0. -/
def drawnWithoutZeros (seed : Bytes) (name : String) (size : Nat) : Bytes :=
  ⟨(((drawn seed name (size + size / 8 + 64)).toList.filter (· != 0)).take size).toArray⟩

/-- The key of a certificate of the client, with the secret one. -/
structure Own where
  certificate : Bytes
  key : PeerKey
  secret : OwnKey

/-- What a client was told when it began. -/
structure Told where
  offer : Tls13.Offer := {}
  /-- Where values that mean nothing go (RFC 8701). -/
  greases : List Tls13.Place := []
  takesTickets : Bool := false
  namesTicket : Bool := true
  /-- Whether bytes go out before the server has said anything, in TLS 1.3. -/
  hasEarly : Bool := false
  records : Tls13.RecordChoices := {}
  choices : Tls12.Choices := {}
  renegotiates : Bool := false
  keys : List (Bytes × PeerKey) := []
  own : Option Own := none
  exports : String × Option Bytes × Nat := ("", none, 0)

structure State where
  told : Told := {}
  seed : Bytes := .empty
  now : Nat := 0
  /-- When the connection began. -/
  begun : Nat := 0
  /-- How often random bytes were drawn, so that each time has others. -/
  draws : Nat := 0
  connection : Option Connection := none
  /-- Each with the time when it came. -/
  sessions : List (Tls12.Session × Nat) := []
  tickets : List (Tls13.PreShared × Nat) := []

/-! ## Requests -/

def numbers (r : Json) (name : String) : Except String (List Nat) := do
  let some all := (← r.get name Json.arr?).mapM Json.nat? | throw s!"`{name}` has something that is no number"
  return all

/-- A scheme, or another way of signing. -/
def signedWith : Json → Tls13.SignedWith
  | .num (.ofNat n) => .scheme ⟨n⟩
  | .str "md5" => .md5
  | _ => .unknown

/-- The public key in `key`: a point, the bytes of the key, or the modulus with `exponent`. -/
def readKey (r : Json) : Except String PeerKey := do
  let key ← r.get "key" Json.hex?
  let rsa : Except String Crypto.Rsa.PublicKey := do
    return { n := Crypto.toNatBE key, e := Crypto.toNatBE (← r.get "exponent" Json.hex?) }
  match ← r.get "kind" Json.str? with
  | "p256" => return .ecdsa .secp256r1 key
  | "p384" => return .ecdsa .secp384r1 key
  | "p521" => return .ecdsa .secp521r1 key
  | "ed25519" => return .ed25519 key
  | "rsa" => return .rsa (← rsa)
  | "rsa-pss" => return .rsaPss (← rsa) none
  | "ml-dsa-44" => return .mlDsa .mldsa44 key
  | "ml-dsa-65" => return .mlDsa .mldsa65 key
  | "ml-dsa-87" => return .mlDsa .mldsa87 key
  | other => throw s!"no kind of key `{other}`"

def readOwn (r : Json) : Except String Own := do
  let key ← readKey r
  let secret ← r.get "secret" Json.hex?
  let number := Crypto.toNatBE secret
  let secret ← match key with
    | .ecdsa curve _ => pure (OwnKey.ecdsa curve number)
    | .ed25519 _ => pure (.ed25519 secret)
    | .rsa key | .rsaPss key _ => pure (.rsa (.exponent key.n number))
    | .mlDsa scheme _ => match algorithm? scheme with
      -- The seed that the key was made from (FIPS 204, Algorithm 1).
      | some (.mlDsa parameters) => match Crypto.MlDsa.keyGen parameters secret with
        | some (_, own) => pure (.mlDsa scheme own)
        | none => throw "`secret` is no seed"
      | _ => throw "no such key"
  return { certificate := ← r.get "certificate" Json.hex?, key, secret }

/-- The places of values that mean nothing, by their names. -/
def places : List (String × Tls13.Place) :=
  [("suite", .suite), ("group", .group), ("version", .version), ("scheme", .scheme), ("mode", .mode), ("protocol", .protocol),
    ("first", .first), ("last", .last)]

/-- What the texts say, or a browser's rules by its name. -/
def readProfile (r : Json) : Except String Profile.Browser := do
  let some own := Profile.browser? (← r.getD "profile" Json.str? "") | throw "no such profile"
  return own

/-- What a stack chooses about TLS 1.2: `startsEarly` stands beside it, too. -/
def readChoices (r : Json) (startsEarly : Bool) : Except String Tls12.Choices := do
  let own := (← readProfile r).older
  let r ← r.getD "choices" some (.obj [])
  r.only ["takesOldSecret", "takesOldServer", "early", "leastField", "takesOtherCertificate", "renegotiatesIdentified",
    "encryptsFirst", "takesMacFirst", "upgradesMac", "moreBlocks", "takesAbsentParameters"]
  let early ← r.getD "early" some (.obj [])
  early.only ["exchanges", "leastField", "withCertificate", "needsProtocol"]
  let exchange : Json → Option KeyExchangeAlgorithm := fun name => name.str?.bind
    ([("rsa", .rsa), ("dhe_rsa", .dhe_rsa), ("ec_diffie_hellman", .ec_diffie_hellman)].lookup ·)
  return {
    takesOldSecret := ← r.getD "takesOldSecret" Json.bool? own.takesOldSecret
    takesOldServer := ← r.getD "takesOldServer" Json.bool? own.takesOldServer
    startsEarly, leastField := ← r.getD "leastField" Json.nat? own.leastField
    takesOtherCertificate := ← r.getD "takesOtherCertificate" Json.bool? own.takesOtherCertificate
    renegotiatesIdentified := ← r.getD "renegotiatesIdentified" Json.bool? own.renegotiatesIdentified
    encryptsFirst := ← r.getD "encryptsFirst" Json.bool? own.encryptsFirst
    takesMacFirst := ← r.getD "takesMacFirst" Json.bool? own.takesMacFirst
    upgradesMac := ← r.getD "upgradesMac" Json.bool? own.upgradesMac
    moreBlocks := ← r.getD "moreBlocks" Json.nat? own.moreBlocks
    takesAbsentParameters := ← r.getD "takesAbsentParameters" Json.bool? own.takesAbsentParameters
    early := {
      exchanges := ← early.getD "exchanges" (fun own => own.arr?.bind (·.mapM exchange)) own.early.exchanges
      leastField := ← early.getD "leastField" Json.nat? own.early.leastField
      withCertificate := ← early.getD "withCertificate" Json.bool? own.early.withCertificate
      needsProtocol := ← early.getD "needsProtocol" Json.bool? own.early.needsProtocol } }

/-- What one chooses about records. -/
def readRecords (r : Json) : Except String Tls13.RecordChoices := do
  let own := (← readProfile r).records
  let r ← r.getD "records" some (.obj [])
  r.only ["firstVersion", "padding", "coalesces", "takesLongLimit"]
  let padding ← r.getD "padding" Json.nat? 0
  return { own with
    firstVersion := ← r.getD "firstVersion" Json.nat? own.firstVersion
    padding := fun type size => if type == .application_data then padding else own.padding type size
    coalesces := ← r.getD "coalesces" Json.bool? own.coalesces
    takesLongLimit := ← r.getD "takesLongLimit" Json.bool? own.takesLongLimit }

def readTold (r : Json) : Except String Told := do
  let versions ← numbers r "versions"
  let isNew := versions.contains 0x0304
  let suites := (← numbers r "suites").map CipherSuite.mk
  let limit := (r.field? "limit").bind Json.nat?
  let others : List Extension := (if ← flag r "takesStatus" then [⟨.status_request, ⟨#[1, 0, 0, 0, 0]⟩⟩] else []) ++
    limit.elim [] fun limit => [⟨.record_size_limit, Crypto.ofNatBE 2 limit⟩]
  let some protocols := (← r.get "protocols" Json.arr?).mapM Json.str? | throw "a protocol is a string"
  let exports ← r.get "exports" some
  let some greases := (← r.getD "greases" Json.arr? []).mapM fun place => (Json.str? place).bind (places.lookup ·)
    | throw "no such place for a value that means nothing"
  let shares ← if isNew then numbers r "shares" else pure []
  return {
    offer := {
      versions, suites, others, isCompatible := isNew
      groups := (← numbers r "groups").map NamedGroup.mk
      shares := shares.map NamedGroup.mk
      schemes := (← numbers r "schemes").map SignatureScheme.mk
      serverName := ((r.field? "name").bind Json.str?).map String.toUTF8
      protocols := protocols.map String.toUTF8 }
    greases
    takesTickets := ← flag r "takesTickets"
    namesTicket := ← r.getD "namesTicket" Json.bool? true
    hasEarly := ← flag r "early"
    records := ← readRecords r
    choices := ← readChoices r (← flag r "startsEarly")
    renegotiates := ← flag r "renegotiates"
    keys := ← (← r.get "keys" Json.arr?).mapM fun own => return (← own.get "certificate" Json.hex?, ← readKey own)
    own := ← (r.field? "own").mapM readOwn
    exports := (← exports.get "label" Json.str?, (exports.field? "context").bind Json.hex?, ← exports.get "size" Json.nat?) }

/-! ## What the client needs to go on -/

/-- Other random bytes than those before. -/
def State.draw (own : State) : State × (String → Nat → Bytes) × (String → Nat → Bytes) :=
  let name (what : String) : String := s!"{own.draws} {what}"
  ({ own with draws := own.draws + 1 }, fun what => drawn own.seed (name what), fun what =>
    drawnWithoutZeros own.seed (name what))

/-- What is random in a ClientHello, and in what goes out behind the ServerHello of TLS 1.2. -/
def State.chances (own : State) (session : Bytes) : State × Tls13.Chance × Tls12.Chance × (Nat → Bytes) :=
  let (own, bytes, others) := own.draw
  let share (what : String) (group : NamedGroup) : Bytes := bytes s!"{what} {group.value}" (Tls13.randomSize true group)
  (own, { random := bytes "random" 32, session, share := share "share", later := share "later" },
    { share := share "older", exponent := bytes "exponent", preMaster := bytes "secret" 46, padding := others "padding" },
    fun n => bytes s!"vector {n}" 16)

/-- A candidate with the certificate of the client. -/
def Own.candidate (own : Own) (bytes : String → Nat → Bytes) : Tls13.Candidate :=
  let size (scheme : SignatureScheme) : Nat := match own.key, algorithm? scheme with
    | .ecdsa .secp521r1 _, _ => 65
    | .ecdsa .secp384r1 _, _ => 48
    | _, some (.pss hash) => hash.outputSize
    | _, _ => 32
  { first := { entry := { variant := .X509 own.certificate, extensions := [] } }
    subject := { key := own.key }
    sign := fun scheme message => sign scheme own.secret message (bytes "signature" (size scheme)) }

/-- The tickets of TLS 1.3 for a server of this name, the best one first, with its age, and those that are left. -/
def State.ticket (own : State) : Option (Tls13.PreShared × Nat) × List (Tls13.PreShared × Nat) :=
  -- The newest ones stand in front here, and at the end there.
  let (found, left) := Tls13.takeTicket own.tickets.reverse own.now fun one =>
    one.isForServer own.told.offer.serverName true false
  (found, left.reverse)

/-- A connection from its beginning, with the newest session or ticket if `isAgain`. -/
def State.begin (own : State) (isAgain : Bool) : Option (State × Outcome) := do
  let told := own.told
  let session := if isAgain then (own.sessions.find? fun (one, came) => one.isAlive (own.now - came)).map (·.1) else none
  let (ticket, tickets) := if isAgain then own.ticket else (none, own.tickets)
  let own := { own with tickets }
  let (own, bytes, _) := own.draw
  let (offer, id) ← Tls12.helloFor told.offer told.takesTickets session (bytes "session" 32) told.namesTicket
  -- One that speaks no TLS 1.2 has none of what is only for that.
  let (offer, id) := if told.offer.versions.contains 0x0303 then (offer, id) else (told.offer, bytes "session" 32)
  let offer := offer.greased (told.greases.zip ((bytes "nothing" told.greases.length).toList))
  let (own, first, chance, ivs) := own.chances id
  let older : Older := { choices := told.choices, chance, ivs, session, renegotiates := told.renegotiates }
  -- Early data go with a ticket that lets them, by a suite and a protocol of the offer.
  let hasEarly := told.hasEarly && ticket.any fun (one, _) =>
    0 < one.mostEarly && offer.suites.contains one.suite && one.protocol.all offer.protocols.contains
  return (own, ← Connection.start told.records offer first older ticket.toList hasEarly own.now)

/-- What an application gets to know of a connection (`about`), and the connection with the exporters that it keeps. -/
def aboutConnection (own : Connection) (label : String) (context : Bytes) (size : Nat) (keeps : Option (List String)) :
    Json × Connection :=
  let certificates (offer : Tls13.Offer) : Json := .arr (offer.inCertificates.map fun one => .num one.value)
  let name (own : Option Bytes) : Json := (own.bind String.fromUTF8?).elim .null .str
  match own with
  | .tls13 one older =>
    let client := keeps.elim one.client one.client.keepExporters
    (.obj [("version", .num 0x0304), ("serverName", name client.serverName), ("isExtended", .bool client.isExtended),
      ("earlyExported", (one.client.exportEarly label context size).elim .null .ofHex),
      ("exported", (client.export label context size).elim .null .ofHex), ("certificateSchemes", certificates client.offer),
      ("needsKeys", .bool (one.writes.any fun (_, direction) => direction.suite.mostRecords ≤ direction.sequence))],
      .tls13 { one with client } older)
  | .tls12 one =>
    (.obj [("version", .num 0x0303), ("serverName", name one.client.offer.serverName),
      ("isExtended", .bool one.client.isExtended),
      ("earlyExported", .null), ("exported", (one.client.export label (some context) size).elim .null .ofHex),
      ("certificateSchemes", certificates one.client.offer), ("needsKeys", .bool one.needsKeys)], own)

/-- Another handshake of a connection of TLS 1.2. -/
def State.renew (own : State) (connection : Tls12.Connection) : State × Option Outcome :=
  let (own, bytes, _) := own.draw
  let (own, first, chance, _) := own.chances (bytes "session" 32)
  (own, (connection.renegotiate own.told.offer first chance own.told.takesTickets).map Connection.old)

/-- A connection whose next handshake has the MAC the other way in CBC mode, as if none had been before. Nobody may go back (see RFC 7366, 3.1), and no stack here does: this is for the comparison
with OpenSSL alone, which goes along. -/
def turned (own : Tls12.Connection) : Tls12.Connection :=
  let choices := { own.client.choices with encryptsFirst := !own.isFirst, takesMacFirst := own.isFirst }
  { own with way := none, client := { own.client with choices } }

/-! ## Events -/

/-- What comes back for a request. -/
structure Said where
  out : Bytes := .empty
  data : Bytes := .empty
  events : List Json := []

def Said.json (own : Said) : Json :=
  .obj [("out", .ofHex own.out), ("data", .ofHex own.data), ("events", .arr own.events)]

def Said.add (own : Said) (what : String) (more : List (String × Json) := []) : Said :=
  { own with events := own.events ++ [.obj (("is", .str what) :: more)] }

/-- The end of a handshake: what was agreed, and the value of the exporter. -/
def Said.complete (own : Said) (version suite : Nat) (protocol : Option Bytes) (isResumed : Bool) (exported : Option Bytes) :
    Said :=
  own.add "complete" [("version", .num version), ("suite", .num suite),
    ("protocol", (protocol.bind String.fromUTF8?).elim .null .str), ("isResumed", .bool isResumed),
    ("exported", exported.elim .null .ofHex)]

def Said.failed (own : Said) (isOurs : Bool) (alert : AlertDescription) : Said :=
  own.add "failed" [("isOurs", .bool isOurs), ("alert", .num alert.value)]

/-- What is said of a chain: whose key its first certificate has, if it is one that the client was told of. -/
def Told.subjectOf (own : Told) (first : Option Bytes) : Except Tls13.Problem Tls13.Subject :=
  match first.bind (own.keys.lookup ·) with
  | some key => .ok { key }
  | none => .error .unknownIssuer

/-- An event: what is said of it, and what the client is answered. -/
def State.take (own : State) (said : Said) : Event → State × Said × Option Outcome
  | .tls13 (.data bytes) | .tls12 (.data bytes) => (own, { said with data := said.data ++ bytes }, none)
  | .tls13 (.handshake (.certificate chain)) =>
    let certificates := chain.filterMap fun one => match one.variant with | .X509 bytes => some bytes | _ => none
    let status := (chain.head?.bind fun one => (Tls13.statusOf one).toOption).join
    (own, said.add "certificate" [("chain", .arr (certificates.map .ofHex)), ("status", status.elim .null .ofHex)],
      own.connection.map (·.certified (own.told.subjectOf certificates.head?)))
  | .tls12 (.handshake (.certificate chain status isResumed)) =>
    (own, said.add "certificate" [("chain", .arr (chain.map .ofHex)), ("status", status.elim .null .ofHex)],
      if isResumed then none else own.connection.map (·.certified (own.told.subjectOf chain.head?)))
  | .tls13 (.handshake (.wanted request)) =>
    let (own, bytes, _) := own.draw
    let identity := Tls13.Identity.of request (own.told.own.map (·.candidate bytes))
    (own, said.add "wanted", match own.connection with
      | some (.tls13 connection older) => some (Connection.follow older
        (if connection.client.stage == .connected then connection.answer request identity else connection.identified identity))
      | _ => none)
  | .tls12 (.handshake (.wanted request)) =>
    let (own, bytes, _) := own.draw
    let identity := Tls12.Identity.of request (own.told.own.map (·.candidate bytes))
    (own, said.add "wanted", match own.connection with
      | some (.tls12 connection) => some (Connection.old (connection.identified identity))
      | _ => none)
  | .tls13 (.handshake (.ticket ticket)) => ({ own with tickets := (ticket, own.now) :: own.tickets }, said.add "session", none)
  | .tls12 (.handshake (.session session)) => ({ own with sessions := (session, own.now) :: own.sessions }, said.add "session",
      none)
  | .tls13 (.handshake .complete) =>
    let (label, context, size) := own.told.exports
    (own, match own.connection with
      | some (.tls13 connection _) =>
        let client := connection.client
        said.complete 0x0304 client.suite.value client.protocol client.chosen.isSome
          (client.export label (context.getD .empty) size)
      | _ => said, none)
  | .tls12 (.handshake .complete) =>
    let (label, context, size) := own.told.exports
    (own, match own.connection with
      | some (.tls12 connection) =>
        let client := connection.client
        said.complete 0x0303 client.number.value client.protocol client.resumed.isSome (client.export label context size)
      | _ => said, none)
  | .tls12 (.handshake .falseStart) => (own, said.add "early", none)
  | .tls12 .wantsHandshake =>
    match own.connection with
    | some (.tls12 connection) => let (own, outcome) := own.renew connection; (own, said.add "asked", outcome)
    | _ => (own, said, none)
  | .tls13 (.warned alert) | .tls12 (.warned alert) => (own, said.add "warned" [("alert", .num alert.value)], none)
  | .tls12 (.forget sessions) =>
    ({ own with sessions := own.sessions.filter fun (one, _) => !sessions.contains one }, said.add "forget", none)
  | .tls13 .ended | .tls12 .ended => (own, said.add "ended", none)
  | .tls13 (.failed isOurs alert) =>
    -- The tickets of a connection that fails go with it.
    let failed := (own.tickets.filter fun (_, came) => own.begun ≤ came).map (·.1)
    ({ own with tickets := Tls13.dropTickets own.tickets failed }, said.failed isOurs alert, none)
  | .tls12 (.failed isOurs alert) => (own, said.failed isOurs alert, none)
  | .tls13 _ | .tls12 _ => (own, said, none)

/-- A step with all that follows from its events, which is a few steps at most. -/
def State.settle : Nat → State → Said → Outcome → State × Said
  | 0, own, said, _ => (own, said.add "endless")
  | fuel + 1, own, said, (connection, bytes, events) =>
    events.foldl (fun (own, said) event => match own.take said event with
      | (own, said, none) => (own, said)
      | (own, said, some outcome) => settle fuel own said outcome)
      ({ own with connection := some connection }, { said with out := said.out ++ bytes })

/-! ## Answers -/

/-- The answer to a request, and what is kept. -/
def respond (own : State) (request : Json) : Except String (IO (Json × State)) := do
  let now ← request.getD "now" Json.nat? own.now
  let own := { own with now }
  let nothing (why : String) : Except String (IO (Json × State)) := return pure ((({} : Said).add why).json, own)
  let settled (own : State) (outcome : Outcome) : Except String (IO (Json × State)) :=
    let (own, said) := own.settle 100 {} outcome
    return pure (said.json, own)
  let kept (sent : Option (Connection × Bytes)) : Except String (IO (Json × State)) := match sent with
    | some (connection, out) => return pure (({ out } : Said).json, { own with connection := some connection })
    | none => nothing "cannotSend"
  match ← request.get "ask" Json.str?, own.connection with
  | "connect", _ =>
    let isAgain ← flag request "again"
    let own := { own with
      told := ← readTold request, seed := ← request.get "seed" Json.hex?, draws := 0, begun := now
      sessions := if isAgain then own.sessions else [], tickets := if isAgain then own.tickets else [] }
    match own.begin isAgain, own.told.offer.refusal? with
    | some (own, outcome), _ => settled own outcome
    | none, some why => return pure ((({} : Said).add "noOffer" [("why", named why)]).json, own)
    | none, none => nothing "noOffer"
  | "receive", some connection => settled own (connection.received (← request.get "bytes" Json.hex?))
  | "send", some connection => kept (connection.send (← request.get "bytes" Json.hex?))
  | "retry", some (.tls13 connection older) =>
    -- The same offer without early data, for a server that turned out to be older.
    let (own, first, _) := own.chances connection.client.chance.session
    match connection.client.withoutEarly first own.now with
    | some begun => settled own (Connection.follow older (Tls13.Connection.of connection.choices connection.client.psks begun))
    | none => nothing "noOffer"
  | "about", some connection =>
    let exports ← request.getD "exports" some (.obj [])
    let (said, connection) := aboutConnection connection (← exports.getD "label" Json.str? "")
      ((← exports.getD "context" (fun own => own.hex?.map some) none).getD .empty) (← exports.getD "size" Json.nat? 32)
      (← request.getD "keeps" (fun own => (own.arr?.bind (·.mapM Json.str?)).map some) none)
    return pure (said, { own with connection := some connection })
  | "update", some (.tls13 connection older) =>
    kept ((connection.updateKeys (← flag request "asks")).map fun (own, out) => (.tls13 own older, out))
  | "renew", some (.tls12 connection) => match own.renew connection with
    | (own, some outcome) => settled own outcome
    | _ => nothing "noRenewal"
  | "turn", some (.tls12 connection) => kept (some (.tls12 (turned connection), .empty))
  | "close", some connection => kept (some connection.close)
  | "end", some connection =>
    let (connection, isWhole) := connection.transportEnded
    return pure ((({} : Said).add (if isWhole then "whole" else "cut")).json, { own with connection := some connection })
  | other, _ => throw s!"nothing to answer to `{other}`"

end Net.Run
