import Net.Quic.Endpoint
import Net.Run.Quic
import Net.Run.QuicRecovery
import Net.Run.QuicShown
import Net.Run.TlsServer

/-!
# One end of a connection of QUIC, asked line by line

`ask` is `quic-connection`, and whoever asks carries the datagrams to the other end and back. Times are microseconds, `now`, and each answer has the datagrams that go `out` now, each with its `path`, its `bytes` and its `mark`, the `events`, and the `deadline` at which `expire` has to be asked for. `do` is one of these:

- `client` begins a connection. What TLS needs is as for `connect` in `Net.Run.Tls`, with `seed` for all random bytes. `speaks` has the versions of QUIC, the best one first, and `version` the one to begin with, where somebody knows what the server speaks; `parameters` are the bytes of our transport parameters, without what the connection knows itself; `destination` and `source` are the first connection IDs, and `address` is where the server is. `choices` are those of `Net.Quic.ConnectionChoices` and what is in it, by their names.
  With `again` it goes on with the newest ticket and token of this server, and with `early` it sends data at once. `isAfterNegotiation` says that it begins again for the version that `ended` has said.
- `server` says what a server is, as `serve` in `Net.Run.TlsServer`, with `speaks`, `parameters`, `source` and `choices`; with `retries` it wants to see each address first. It begins with the first datagram that comes.
- `receive` has the `bytes` of a datagram from an `address`, on a `path`, 0 when nothing is said, with a `mark`, `none`, `ect0`, `ect1` or `ce`. One for no connection can have an answer too: a Retry packet, a Version Negotiation packet, or a stateless reset.
- `expire` says only that it is `now`.
- A client or a server that `shows` says with each answer what is in the datagrams that came and go out, as `shown` (`Net.Run.QuicShown`).
- `open` opens a stream, for one direction when it `isOneWay`; `write` has the `bytes` for the stream `id`, and whether that `isEnd`; `read` reads at most `most` bytes; `abort` and `stop` give up sending or reading with a `code`.
- `datagram` sends `bytes` that may be lost, with an `urgency` and until a time if there is one, `until`; `ping` asks whether the peer is there; `renew` takes new keys; `change` takes another connection ID.
- `close` ends the connection with a `code`, of an application with `isApplications`, and a `reason`.
- `move` tries a `path`, which `isPreferred` when its address is the one of `preferred`, and goes there with `isGoal`; `preferred` gives that address, for IPv6 with `isIPv6`, and for a server on this machine with `isLocal`; `tooLarge` has an ICMP message, the `size` and what it has `quoted`, and `tooNarrow` says that not even 1,200 bytes go over a `path`.
- `flow` gives the label of an IPv6 flow for a `path` between a `here` and a `there`; `mayConnect` asks whether a client may go to an `address`, which another one has named with `wasElsewhere`.
- `about` shows the version, the protocol, the cipher suite, whether the connection goes on with a ticket, the path in use, how large datagrams are, and how much is on its way.
-/

namespace Net.Run

open Protocol (Json)
open Net.Tls Net.Quic

/-- One end, and what lasts from one connection to the next. -/
structure QuicEnd where
  connection : Option Quic.Connection := none
  /-- What it was told: a client or a server. -/
  told : Told := {}
  serving : Option ToldServer := none
  retries : Bool := false
  parameters : Parameters := {}
  choices : ConnectionChoices := {}
  source : Bytes := .empty
  address : Bytes := .empty
  places : Places := {}
  seed : Bytes := .empty
  draws : Nat := 0
  now : Nat := 0
  /-- The tokens and tickets of a client, and for a server the tickets that it gave. -/
  memory : Memory := {}
  /-- Whether each datagram is shown, and what there is to show. -/
  shows : Bool := false
  shown : List Json := []

/-- Other random bytes than those before. -/
def QuicEnd.draw (own : QuicEnd) : QuicEnd × (String → Nat → Bytes) :=
  ({ own with draws := own.draws + 1 }, fun what => drawn own.seed s!"quic {own.draws} {what}")

def quicVersion (number : Nat) : Except String Version :=
  match Version.of? number with
  | some version => return version
  | none => throw s!"no version {number}"

/-- What an endpoint chooses, by the names of the fields, wherever they stand. -/
def connectionChoices (r : Json) : Except String ConnectionChoices := do
  let own : ConnectionChoices := { versions := ← (← r.getD "speaks" (fun own => own.arr?.bind (·.mapM Json.nat?)) [1]).mapM quicVersion }
  let r ← r.getD "choices" some (.obj [])
  r.only ["mostBuffered", "dropsLate", "hidesAlerts", "updateAfter", "every", "mostRanges", "alarms", "most", "mostDatagram", "mostProbes", "spins", "trustedFor", "refusesWrongResponses",
    "initialRtt", "mostStored", "confirmsByAck", "keepsAlive", "skipsOneIn", "mostUseless", "hurries", "greasesBit", "mostDatagrams"]
  let number (name : String) (other : Nat) : Except String Nat := r.getD name Json.nat? other
  let (handshake, acks, paths) := (own.handshake, own.acks, own.paths)
  return { own with
    handshake := { mostBuffered := ← number "mostBuffered" handshake.mostBuffered, dropsLate := ← flag r "dropsLate", hidesAlerts := ← flag r "hidesAlerts", keys := { updateAfter := ← number "updateAfter" handshake.keys.updateAfter } }
    acks := { every := ← number "every" acks.every, mostRanges := ← number "mostRanges" acks.mostRanges, alarms := ← number "alarms" acks.alarms }
    ids := { most := ← number "most" own.ids.most }
    paths := { mostDatagram := ← number "mostDatagram" paths.mostDatagram, mostProbes := ← number "mostProbes" paths.mostProbes, spins := ← flag r "spins" paths.spins, trustedFor := ← number "trustedFor" paths.trustedFor, refusesWrongResponses := ← flag r "refusesWrongResponses" }
    recovery := { initialRtt := ← number "initialRtt" own.recovery.initialRtt }
    mostStored := ← number "mostStored" own.mostStored, confirmsByAck := ← flag r "confirmsByAck" own.confirmsByAck, keepsAlive := ← nat? r "keepsAlive", skipsOneIn := ← number "skipsOneIn" own.skipsOneIn
    mostUseless := ← number "mostUseless" own.mostUseless, hurries := ← flag r "hurries" own.hurries, greasesBit := ← flag r "greasesBit" own.greasesBit, mostDatagrams := ← number "mostDatagrams" own.mostDatagrams }

/-- The same line for who reads what TLS needs, where `choices` are those of TLS 1.2, which nobody has here. -/
def withoutChoices : Json → Json
  | .obj fields => .obj (fields.filter (·.1 ≠ "choices"))
  | other => other

/-! ## Events -/

def endingIn : Ending → List (String × Json)
  | .ours code isApplications reason => [("code", ofNat code), ("isApplications", .bool isApplications), ("reason", .ofBytes reason), ("isOurs", .bool true)]
  | .theirs code isApplications reason => [("code", ofNat code), ("isApplications", .bool isApplications), ("reason", .ofBytes reason), ("isOurs", .bool false)]
  | .otherVersion version => [("version", ofNat version.number)]
  | .idle => [("why", .str "idle")]
  | .reset => [("why", .str "reset")]
  | .noPath => [("why", .str "noPath")]
  | .noVersion => [("why", .str "noVersion")]
  | .spent => [("why", .str "spent")]

def eventIn : ConnectionEvent → Option Json
  | .handshake (.accepted protocol _) => some (.obj [("is", .str "accepted"), ("protocol", ofOption .ofBytes protocol)])
  | .handshake (.early isTaken) => some (.obj [("is", .str "early"), ("isTaken", .bool isTaken)])
  | .handshake .complete => some (.obj [("is", .str "complete")])
  | .handshake (.ticket _) => some (.obj [("is", .str "ticket")])
  | .handshake _ | .parameters _ => none
  | .confirmed => some (.obj [("is", .str "confirmed")])
  | .stream own => some (eventOf own)
  | .datagram data => some (.obj [("is", .str "datagram"), ("bytes", .ofHex data)])
  | .datagramEnded id isThere => some (.obj [("is", .str "datagramEnded"), ("id", ofNat id), ("isThere", .bool isThere)])
  | .token token => some (.obj [("is", .str "token"), ("bytes", .ofHex token)])
  | .path id isThere => some (.obj [("is", .str "path"), ("path", ofNat id), ("isThere", .bool isThere)])
  | .moved path => some (.obj [("is", .str "moved"), ("path", ofNat path)])
  | .ended why => some (.obj (("is", .str "ended") :: endingIn why))

/-- What a server has for a client whose connection begins with this version: its certificates for that name, and the tickets that it gave. -/
def QuicEnd.stock (own : QuicEnd) (told : ToldServer) (version : Version) (greeting : Tls13.Greeting) : QuicEnd × Tls13.Stock × Tls13.Chance.OfServer :=
  let (own, bytes) := own.draw
  let (keys, usesName, knowsName) := told.keysFor greeting.serverName
  let known := (greeting.keys.identities.zipIdx).filterMap fun (one, place) => (own.memory.tickets.find? fun known => known.ticket.identity == one.identity && known.isFor version own.now).map fun known => (place, known.ticket)
  (own, { protocols := told.protocols, certificates := keys.map (·.candidate bytes), usesName, knowsName, known, isFresh := told.mostEarly ≠ 0, wish := told.wish }, serverChance bytes)

/-- A token of a server, by which it knows an address again: "For this design to work, the token MUST be covered by integrity protection against modification or falsification by clients. Without integrity protection, malicious clients could generate or guess values for tokens that would be accepted by the server" (RFC 9000, 8.1.4). Its first byte says which kind it is: "A token sent in a NEW_TOKEN frame or a Retry packet MUST be constructed in a way that allows the server to identify how it was provided to a client" (RFC 9000, 8.1.1). One of a Retry packet, 0, has the first ID of the client, and one of a NEW_TOKEN frame, 1, the time and the version (see RFC 9369, 5). -/
def QuicEnd.token (own : QuicEnd) (kind : UInt8) (what : Bytes) : Bytes :=
  let front := ⟨#[kind]⟩ ++ what
  front ++ (Crypto.hmac Crypto.Hash.sha256 (drawn own.seed "tokens" 32) (own.address ++ front)).extract 0 16

/-- What a token says, when it is one of ours for this address, by its kind. -/
def QuicEnd.saidBy (own : QuicEnd) (token : Bytes) : Option (UInt8 × Bytes) := do
  let kind ← token[0]?
  let what := token.extract 1 (token.size - 16)
  guard (17 ≤ token.size && own.token kind what == token)
  return (kind, what)

/-- Do what follows from an event: say of certificates what they are, answer a client, and keep what is for the next connection. -/
def QuicEnd.take (own : QuicEnd) (connection : Quic.Connection) : ConnectionEvent → QuicEnd × Option (Quic.Connection × List ConnectionEvent)
  | .handshake (.greeted greeting) => match own.serving with
    | some told => let (own, stock, chance) := own.stock told connection.handshake.original greeting; (own, some (connection.answer stock chance own.now))
    | none => (own, none)
  | .handshake (.certificate chain) =>
    let chain := certificatesOf chain
    (own, some (connection.certified (own.serving.elim (own.told.subjectOf chain.head?) (·.subjectOf chain)) own.now))
  | .handshake (.wanted request) =>
    let (own, bytes) := own.draw
    (own, some (connection.identified (Tls13.Identity.of request (own.told.own.map (·.candidate bytes))) own.now))
  | .handshake (.ticket ticket) => ({ own with memory := own.memory.keepTicket { ticket, version := connection.handshake.version.number, came := own.now, parameters := connection.theirParameters.getD {} } }, none)
  | .handshake .complete => match own.serving with
    | some told =>
      let (own, bytes) := own.draw
      let (identity, ageAdd) := ticketChance bytes 0
      let connection := connection.giveToken (own.token 1 (Crypto.ofNatBE 8 own.now ++ Crypto.ofNatBE 4 connection.handshake.version.number))
      (own, some (if told.service.tickets = 0 then (connection, []) else connection.giveTicket identity ageAdd told.lifetime (told.mostEarly ≠ 0) own.now))
    | none => (own, none)
  | .token token =>
    let servers := own.told.offer.serverName.toList
    let greases := (connection.theirParameters.getD {}).grease_quic_bit
    ({ own with memory := own.memory.keep { token, servers, address := own.address, version := connection.handshake.version.number, came := own.now, greases } }, none)
  | _ => (own, none)

/-- A step with all that follows from its events, which is a few steps at most. -/
def QuicEnd.settle : Nat → QuicEnd → List ConnectionEvent → Quic.Connection × List ConnectionEvent → QuicEnd × List ConnectionEvent
  | 0, own, said, (connection, events) => ({ own with connection := some connection }, said ++ events)
  | fuel + 1, own, said, (connection, events) =>
    events.foldl (init := ({ own with connection := some connection }, said)) fun (own, said) event =>
      match own.take (own.connection.getD connection) event with
      | (own, none) => (own, said ++ [event])
      | (own, some step) => settle fuel own (said ++ [event]) step

/-! ## Answers -/

def markName (own : Codepoint) : String := ((codepoints.find? (·.2 == own)).map (·.1)).getD "none"

def datagramIn (path : Nat) (bytes : Bytes) (mark : Codepoint) : Json :=
  .obj [("path", ofNat path), ("bytes", .ofHex bytes), ("mark", .str (markName mark))]

/-- A datagram that came or goes out, when somebody wants to see it. -/
def QuicEnd.see (own : QuicEnd) (way : String) (packets : Unit → List String) : QuicEnd :=
  if own.shows then { own with shown := own.shown ++ [.arr (.str way :: (packets ()).map .str)] } else own

/-- All that has to go out now, and more connection IDs for the peer before. The tokens of their resets come from one key (`resetToken`). -/
def QuicEnd.flush : Nat → QuicEnd → List Json → QuicEnd × List Json
  | 0, own, out => (own, out)
  | fuel + 1, own, out => match own.connection with
    | none => (own, out)
    | some connection =>
      let (own, bytes) := own.draw
      let more := (List.range connection.missingIds).foldl (init := (connection, own.places)) fun (connection, places) i =>
        let id := bytes s!"id {i}" own.source.size
        match (resetToken (drawn own.seed "resets" 32) id).bind (connection.issueId id), places.add id own.address 0 with
        | some connection, some places => (connection, places)
        | _, _ => (connection, places)
      let own := { own with places := more.2 }
      match more.1.next (bytes "next" 11) own.now with
      | none => ({ own with connection := some more.1.rest }, out)
      | some (datagram, connection) => flush fuel ({ own with connection := some connection }.see "out" fun _ => wentOut more.1 connection datagram) (out ++ [datagramIn datagram.path datagram.bytes datagram.codepoint])

/-- The answer to a line: what goes out, what happened, and when to come back. Which datagrams are for the connection follows from what it has become. -/
def QuicEnd.said (own : QuicEnd) (events : List ConnectionEvent) (more : List (String × Json) := []) : Json × QuicEnd :=
  let own := { own with places := own.connection.elim own.places (own.places.follow 0) }
  let (own, out) := own.flush 200 []
  let deadline := own.connection.bind (·.deadline)
  let shown := if own.shows then [("shown", .arr own.shown)] else []
  (.obj ([("out", .arr out), ("events", .arr (events.filterMap eventIn)), ("deadline", ofOption ofNat deadline)] ++ shown ++ more), { own with shown := [] })

/-- A step of the connection, with all that follows. -/
def QuicEnd.stepped (own : QuicEnd) (step : Quic.Connection × List ConnectionEvent) (more : List (String × Json) := []) : Json × QuicEnd :=
  let (own, events) := own.settle 50 [] step
  own.said events more

/-- A client begins, with what it keeps of its server. `offers` and `allows` are what an application over QUIC adds to both. -/
def QuicEnd.connect (own : QuicEnd) (r : Json) (offers : Tls13.Offer → Tls13.Offer := id) (allows : Parameters → Parameters := id) : Except String (Json × QuicEnd) := do
  let (isAgain, hasEarly) := (← flag r "again", ← flag r "early")
  let (told, choices) := (← readTold (withoutChoices r), ← connectionChoices r)
  let (destination, source) := (← digits r "destination", ← digits r "source")
  let address := (← digits? r "address").getD .empty
  let version ← quicVersion ((← nat? r "version").getD (Version.firstOf choices.versions).number)
  let told := { told with offer := offers told.offer }
  let parameters := allows (← parametersFrom r "parameters" false)
  let some places := ({ idSize := source.size } : Places).add source address 0 | throw "`source` is no connection ID"
  let own := { own with
    told, serving := none, choices, parameters, source, address, places, seed := ← digits r "seed", draws := 0, shows := ← flag r "shows", shown := []
    memory := if isAgain then own.memory else {} }
  let (own, bytes) := own.draw
  let (offer, random) := (told.offer.greased (told.greases.zip ((bytes "nothing" told.greases.length).toList)), bytes "random" 33)
  let share (what : String) (group : NamedGroup) : Bytes := bytes s!"{what} {group.value}" (Tls13.randomSize true group)
  let chance : Tls13.Chance := { random := random.extract 0 32, session := .empty, share := share "share", later := share "later" }
  let (ticket, memory) := own.memory.takeTicket told.offer.serverName version own.now
  let (token, memory) := memory.take (told.offer.serverName.getD .empty) address version own.now
  let before : Quic.Connection.Before := {
    psks := (ticket.map fun one => (one.ticket, one.age own.now)).toList, hasEarly := hasEarly && ticket.any (·.ticket.mostEarly = 0xffffffff)
    parameters := ticket.map (·.parameters), token := (token.map (·.1)).getD .empty, canGrease := token.any (·.2), hasReacted := ← flag r "isAfterNegotiation" }
  let own := { own with memory }
  match Quic.Connection.client choices offer parameters destination source version chance random[32]! before [] own.now with
  | some step => return own.stepped step
  | none => return (.obj [("error", .str "noOffer")], { own with connection := none })

/-- A server with the first datagram of a client: a Retry packet, a Version Negotiation packet, or a connection. A token of ours says that the address is known, for a day when it is one of a NEW_TOKEN frame; with one of a Retry packet it says what the first ID was. "If the token is invalid, then the server SHOULD proceed as if the client did not have a validated address, including potentially sending a Retry packet" (RFC 9000, 8.1.3). -/
def QuicEnd.accept (own : QuicEnd) (told : ToldServer) (datagram : Bytes) (path : Nat) (mark : Codepoint) : Json × QuicEnd :=
  let nothing (out : List Json) : Json × QuicEnd := (.obj [("out", .arr out), ("events", .arr []), ("deadline", .null)], own)
  let (own', bytes) := own.draw
  match negotiationFor own.choices.versions [Version.reserved (Crypto.toNatBE (bytes "reserved" 4))] (bytes "unused" 1)[0]! datagram with
  | some answer => nothing [datagramIn path answer .notEct]
  | none => match Outer.split datagram own.places.idSize with
    | .sealed packet :: _ =>
      let said := own.saidBy packet.token
      let original := said.bind fun (kind, id) => if kind = 0 then some id else none
      let isValid := original.isSome || said.any fun (kind, what) => kind = 1 && own.now ≤ Crypto.toNatBE (what.extract 0 8) + 86400 * 1000000 && packet.version.any (·.number = Crypto.toNatBE (what.extract 8 12))
      if packet.kind ≠ .initial || datagram.size < leastDatagram then nothing ((statelessReset (drawn own.seed "resets" 32) datagram (bytes "reset" 30) own.places.idSize).toList.map (datagramIn path · .notEct))
      else if own.retries && !isValid then
        let version := packet.version.getD .one
        nothing ((retryBytes version packet.destination packet.source (bytes "retry" 8) (own.token 0 packet.destination)).toList.map (datagramIn path · .notEct))
      else
        let own := own'
        let parameters := { own.parameters with stateless_reset_token := resetToken (drawn own.seed "resets" 32) own.source }
        match Quic.Connection.server own.choices told.service parameters packet own.source (bytes "spin" 1)[0]! original isValid own.now with
        | none => nothing []
        | some connection =>
          let places := ((own.places.add own.source own.address 0).getD own.places)
          ({ own with places := { places with ids := (packet.destination, 0) :: places.ids } }.see "in" fun _ => cameIn connection datagram).stepped ((if path = 0 then connection else connection.addPath path 1).receive datagram path mark own.now)
    | _ => nothing []

/-- The answer to a question about one end of a connection, and what is there behind it. -/
def askQuicConnection (own : QuicEnd) (r : Json) : Except String (Json × QuicEnd) := do
  let own := { own with now := ← r.getD "now" Json.nat? own.now }
  let what ← r.get "do" Json.str?
  match what, own.connection with
  | "client", _ => own.connect r
  | "server", _ =>
    let (told, source) := (← readToldServer (withoutChoices r), ← digits r "source")
    return (.null, { own with
      connection := none, serving := some told, retries := ← flag r "retries", choices := ← connectionChoices r, parameters := ← parametersFrom r "parameters" true, source, places := { idSize := source.size }
      seed := ← digits r "seed", draws := 0, memory := if ← flag r "again" then own.memory else {}, shows := ← flag r "shows", shown := [] })
  | "receive", connection =>
    let (datagram, path, mark) := (← digits r "bytes", (← nat? r "path").getD 0, ← if (r.field? "mark").isSome then oneOf codepoints r "mark" else pure .notEct)
    let own := { own with address := (← digits? r "address").getD own.address }
    match connection, own.serving with
    | none, some told => return own.accept told datagram path mark
    | none, none => return (.null, own)
    | some connection, serving =>
      if (own.places.find datagram own.address).isNone && !connection.isReset datagram path false then return own.said []
      let (own, bytes) := own.draw
      let connection := if serving.isSome then connection.addPath path (bytes "spin" 1)[0]! else connection
      return (own.see "in" fun _ => cameIn connection datagram).stepped (connection.receive datagram path mark own.now)
  | "flow", some connection =>
    let (here, there) := (← digits r "here", ← digits r "there")
    return (ofNat (flowLabel (drawn own.seed "flows" 32) here there ((connection.theirs.on (← nat r "path")).getD .empty)), own)
  | "mayConnect", _ => return (.bool (mayConnect (← digits r "address") (← flag r "wasElsewhere")), own)
  | "expire", some connection => return own.stepped (connection.expire own.now)
  | "open", some connection =>
    let (id, connection) := connection.openStream (← flag r "isOneWay")
    return own.stepped (connection, []) [("id", ofOption ofNat id)]
  | "write", some connection => return own.stepped (connection.write (← nat r "id") (← digits r "bytes") (← flag r "isEnd"), [])
  | "read", some connection =>
    let ((bytes, isEnd), connection) := connection.read (← nat r "id") (← nat r "most")
    return own.stepped (connection, []) [("bytes", .ofHex bytes), ("isEnd", .bool isEnd)]
  | "abort", some connection => return own.stepped (connection.resetStream (← nat r "id") (← nat r "code"), [])
  | "stop", some connection => return own.stepped (connection.stopStream (← nat r "id") (← nat r "code"), [])
  | "datagram", some connection => match connection.sendDatagram (← digits r "bytes") ((← nat? r "urgency").getD 3) (← nat? r "until") with
    | some (id, connection) => return own.stepped (connection, []) [("id", ofNat id)]
    | none => return own.said [] [("id", .null), ("room", ofOption ofNat connection.datagramRoom)]
  | "ping", some connection => return own.stepped (connection.ping, [])
  | "renew", some connection => return own.stepped (connection.renewKeys, [])
  | "change", some connection => return own.stepped (connection.changeId, [])
  | "close", some connection => return own.stepped (connection.close (← nat r "code") (← flag r "isApplications") ((← bytes? r "reason").getD .empty) own.now)
  | "move", some connection =>
    let (own, bytes) := own.draw
    match connection.tryPath (← nat r "path") (← flag r "isPreferred") (← flag r "isGoal") (bytes "spin" 1)[0]! own.now with
    | some connection => return own.stepped (connection, [])
    | none => return (.obj [("error", .str "mayNotMove")], own)
  | "preferred", some connection =>
    return (ofOption (fun (address, port) => .obj [("address", .ofHex address), ("port", ofNat port)]) (connection.preferredAddress (← flag r "isIPv6") (← flag r "isLocal")), own)
  | "tooLarge", some connection => return own.stepped (connection.tooLarge ((← nat? r "path").getD 0) (← nat r "size") (← digits r "quoted"), [])
  | "tooNarrow", some connection => return own.stepped (connection.tooNarrow ((← nat? r "path").getD 0) own.now)
  | "about", some connection =>
    let phases := connection.handshake.application.map fun own => (own.writePhase, own.readPhase)
    let (protocol, suite, isResumed) := match connection.handshake.engine with
      | .client tls => (tls.protocol, tls.suite, tls.chosen.isSome)
      | .server tls => (tls.protocol, tls.suite, tls.chosen.isSome)
    return (.obj [("version", ofNat connection.handshake.version.number), ("protocol", ofOption .ofBytes protocol), ("suite", ofNat suite.value), ("isResumed", .bool isResumed), ("path", ofNat connection.paths.active), ("size", ofNat connection.paths.now.sizes.size), ("isComplete", .bool connection.handshake.isComplete),
      ("isConfirmed", .bool connection.isConfirmed), ("onTheWay", ofNat connection.recovery.congestion.bytes_in_flight), ("window", ofNat connection.recovery.congestion.congestion_window), ("rtt", ofNat connection.recovery.rtt.smoothed_rtt),
      ("phases", ofOption (fun (write, read) => .arr [ofNat write, ofNat read]) phases)], own)
  | other, _ => throw s!"nothing to do for `{other}`"

end Net.Run
