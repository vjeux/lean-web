import Net.Test.Tls12Rules
import Net.Test.TlsServerRules
import Net.Tls.ServerVersions

/-!
# A client and a server of TLS 1.2 with each other

The client of `Net.Tls.Versions` and the server of `Net.Tls.ServerVersions`: whole connections in each kind of exchange, sessions by ID and by ticket,
certificates of the client, and other handshakes on the same connection.
-/

namespace Net.Test.Tls12Server

open Compression (hex)
open Crypto
open Net.Tls12
open Net.Tls13 (Offer Subject Problem Candidate SignedWith extension?)
open Net.Test.Tls12Rules (first clientRandom serverRandom body)

/-! ## Both ends -/

/-- The keys of the server: on P-256 with the private number 7, for Ed25519, and for RSA with the two primes of `Crypto.Test.Rsa`. -/
def seed : Bytes := ⟨Array.replicate 32 9⟩
def onCurve : Tls.PeerKey × Tls.OwnKey := (Tls12Rules.serverPoint, Tls12Rules.serverKey)
def onEdwards : Tls.PeerKey × Tls.OwnKey := (.ed25519 ((Ed25519.publicKey seed).getD .empty), .ed25519 seed)
def rsaKey : Rsa.PublicKey × Rsa.PrivateKey :=
  match Rsa.ofPrimes (2 ^ 255 - 19) (2 ^ 252 + 27742317777372353535851937790883648493) 65537 with
  | some (key, _, own) => (key, own)
  | none => ({ n := 0, e := 0 }, .exponent 0 0)
def ofRsa : Tls.PeerKey × Tls.OwnKey := (.rsa rsaKey.1, .rsa rsaKey.2)

/-- A certificate with such a key, which an authority has signed in some way. -/
def candidate (name : String) (keys : Tls.PeerKey × Tls.OwnKey) (signed : SignedWith := .scheme .ecdsa_secp256r1_sha256) : Candidate :=
  { first := { entry := { variant := .X509 name.toUTF8, extensions := [] }, subject := name.toUTF8, issuer := "an authority".toUTF8, signed }
    subject := { key := keys.1 }
    sign := fun scheme message => Tls.sign scheme keys.2 message .empty
    decrypt := Tls.decryptBlinded rsaKey.1 rsaKey.2 (body 64) }

def onPoint : Candidate := candidate "point" onCurve
def withRsa : Candidate := candidate "rsa" ofRsa

/-- What is random at the client, and at the server. The vectors of records are others for each. -/
def chance : Chance := Tls12Rules.chance
def serverChance : Chance.OfServer :=
  { random := serverRandom, share := fun group => ⟨Array.replicate (Tls13.randomSize true group) 4⟩, secret := ⟨Array.replicate 48 0x55⟩ }
def ivs (n : Nat) : Bytes := ofNatBE 16 (1000 + n)

/-- A server that has something of each kind, in its own order. -/
def service : Tls13.Service := {
  versions := [0x0303], groups := [.x25519, .secp256r1, .ffdhe2048, .ffdhe3072], keySizes := (256, 16384)
  suites := [.TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, .TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, .TLS_DHE_RSA_WITH_AES_256_GCM_SHA384,
    .TLS_RSA_WITH_AES_128_GCM_SHA256, .TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA384, .TLS_RSA_WITH_AES_128_CBC_SHA] }

/-- A client that has all that, in another order. The signatures of its schemes fit into the small RSA key. -/
def offer : Offer := { Tls12Rules.offer with
  suites := [.TLS_DHE_RSA_WITH_AES_256_GCM_SHA384, .TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256, .TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
    .TLS_RSA_WITH_AES_128_CBC_SHA, .TLS_RSA_WITH_AES_128_GCM_SHA256, .TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA384]
  groups := [.secp256r1, .x25519, .ffdhe3072, .ffdhe2048], keySizes := (256, 16384)
  schemes := [.rsa_pkcs1_sha256, .ed25519, .ecdsa_secp256r1_sha256] }

/-- What the server has where a test says nothing else. -/
def stock : Stock :=
  { certificates := [onPoint, withRsa], protocols := ["h2".toUTF8, "http/1.1".toUTF8], id := body 32, now := 5 }

/-- Both ends of a connection, with the bytes that are on their way, and what each has said. -/
structure Both where
  client : Tls.Connection
  server : Tls.ServerConnection
  toServer : Bytes := .empty
  toClient : Bytes := .empty
  ours : List Tls.Event := []
  theirs : List Tls.Event.OfServer := []

def Both.withClient (now : Both) (step : Tls.Outcome) : Both :=
  { now with client := step.1, toServer := now.toServer ++ step.2.1, ours := now.ours ++ step.2.2 }

def Both.withServer (now : Both) (step : Tls.Outcome.OfServer) : Both :=
  { now with server := step.1, toClient := now.toClient ++ step.2.1, theirs := now.theirs ++ step.2.2 }

/-- How the two answer what the other one's machine asks for. -/
structure Ways where
  stock : Greeting → Stock := fun _ => Tls12Server.stock
  /-- The client's certificate, and what the server says of it. -/
  own : Option Candidate := none
  judges : Except Problem Subject := .ok { key := onCurve.1 }
  /-- The ticket for a session. -/
  ticket : Kept → Bytes × Nat := fun _ => (.empty, 0)
  /-- Whether the client does another handshake that is asked for. -/
  follows : Bool := true

/-- What whoever runs the server does for its events, from the one at `seen` on. -/
def Both.serve (ways : Ways) : Nat → Nat → Both → Both
  | 0, _, now => now
  | fuel + 1, seen, now => match now.theirs[seen]? with
    | none => now
    | some event => Both.serve ways fuel (seen + 1) (match event, now.server with
      | .tls12 (.handshake (.greeted greeting)), .tls12 own => now.withServer (Tls.ServerConnection.old (own.answer (ways.stock greeting) serverChance))
      | .tls12 (.handshake (.certificate _)), _ => now.withServer (now.server.certified ways.judges 5000)
      | .tls12 (.handshake (.wantsTicket session)), .tls12 own =>
        let (ticket, lifetime) := ways.ticket session
        now.withServer (Tls.ServerConnection.old (own.issue ticket lifetime))
      | _, _ => now)

/-- The key of a certificate by its name. -/
def keyOf (chain : List Bytes) : Tls.PeerKey :=
  (([onPoint, withRsa, candidate "edwards" onEdwards].find? fun one =>
    some one.first.subject == chain.head?).map (·.subject.key)).getD onCurve.1

/-- And for those of the client. -/
def Both.ask (ways : Ways) : Nat → Nat → Both → Both
  | 0, _, now => now
  | fuel + 1, seen, now => match now.ours[seen]? with
    | none => now
    | some event => Both.ask ways fuel (seen + 1) (match event, now.client with
      | .tls12 (.handshake (.certificate chain _ false)), _ => now.withClient (now.client.certified (.ok { key := keyOf chain }))
      | .tls12 (.handshake (.wanted request)), .tls12 own => now.withClient (Tls.Connection.old (own.identified (Identity.of request ways.own)))
      | .tls12 .wantsHandshake, .tls12 own =>
        if ways.follows then ((own.renegotiate own.client.offer first chance).map (now.withClient ∘ Tls.Connection.old)).getD now else now
      | _, _ => now)

/-- One way there and back. -/
def Both.turn (ways : Ways) (now : Both) : Both :=
  let (bytes, old) := (now.toServer, now.theirs.length)
  let now := ({ now with toServer := .empty }.withServer (now.server.received bytes)).serve ways 20 old
  let (bytes, old) := (now.toClient, now.ours.length)
  ({ now with toClient := .empty }.withClient (now.client.received bytes)).ask ways 20 old

def Both.turns (now : Both) (ways : Ways := {}) (n : Nat := 4) : Both :=
  (List.range n).foldl (fun now _ => now.turn ways) now

/-- A client with this offer and a server of this service, as far as `turns` ways there and back. -/
def meet (offer : Offer := offer) (service : Tls13.Service := service) (ways : Ways := {}) (choices : Choices.OfServer := {})
    (session : Option Session := none) (takesTickets : Bool := true) (renegotiates : Bool := false) (turns : Nat := 4) (ours : Choices := {}) :
    Option Both := do
  let (offer, id) ← helloFor offer takesTickets session first.session
  let (client, bytes, events) ← Tls.Connection.start {} offer { first with session := id } { choices := ours, chance, ivs, session, renegotiates }
  let server ← Tls.ServerConnection.start {} service { choices, ivs }
  return ({ client, server, toServer := bytes, ours := events } : Both).turns ways turns

/-- What both ends say in short. -/
def short : Tls.Event → Option String
  | .tls12 (.data bytes) => some s!"data {(String.fromUTF8? bytes).getD "?"}"
  | .tls12 (.handshake (.accepted protocol _)) => some s!"accepted {(protocol.bind String.fromUTF8?).getD "nothing"}"
  | .tls12 (.handshake (.certificate chain _ isResumed)) => some s!"certificate {chain.length}{if isResumed then " of before" else ""}"
  | .tls12 (.handshake .complete) => some "complete"
  | .tls12 (.handshake (.session session)) => some (if session.ticket.isSome then "ticket" else "session")
  | .tls12 (.handshake (.wanted _)) => some "wanted"
  | .tls12 .wantsHandshake => some "asked"
  | .tls12 (.warned alert) => some s!"warned {alert.value}"
  | .tls12 (.forget _) => some "forget"
  | .tls12 .ended => some "ended"
  | .tls12 (.failed isOurs why) | .tls13 (.failed isOurs why) => some s!"failed {if isOurs then "ours" else "theirs"} {why.value}"
  | .tls13 (.older _) | .tls12 (.handshake _) => none
  | .tls13 _ => some "TLS 1.3"

def shortOfServer : Tls.Event.OfServer → Option String
  | .tls12 (.data bytes) => some s!"data {(String.fromUTF8? bytes).getD "?"}"
  | .tls12 (.handshake (.greeted _)) => some "greeted"
  | .tls12 (.handshake (.accepted isResumed protocol _)) =>
    some s!"accepted {(protocol.bind String.fromUTF8?).getD "nothing"}{if isResumed then " again" else ""}"
  | .tls12 (.handshake (.certificate chain)) => some s!"certificate {chain.length}"
  | .tls12 (.handshake (.wantsTicket _)) => some "ticket"
  | .tls12 (.handshake (.session _)) => some "session"
  | .tls12 (.handshake .complete) => some "complete"
  | .tls12 .refused => some "refused"
  | .tls12 (.warned alert) => some s!"warned {alert.value}"
  | .tls12 (.forget _) => some "forget"
  | .tls12 .ended => some "ended"
  | .tls12 (.failed isOurs why) | .tls13 (.failed isOurs why) => some s!"failed {if isOurs then "ours" else "theirs"} {why.value}"
  | .tls13 (.older _) | .tls12 (.handshake _) => none
  | .tls13 _ => some "TLS 1.3"

def shown (own : Option Both) (before : Nat × Nat := (0, 0)) : List String × List String :=
  own.elim (["none"], []) fun own => ((own.ours.drop before.1).filterMap short, (own.theirs.drop before.2).filterMap shortOfServer)

/-- The two machines of a connection of TLS 1.2. -/
def Both.older (own : Both) : Option (Connection × ServerConnection) :=
  match own.client, own.server with
  | .tls12 client, .tls12 server => some (client, server)
  | _, _ => none

/-- Whether both ends have the same secrets and the same view of the connection. -/
def agree (own : Option Both) : Bool :=
  ((own.bind (·.older)).map fun (client, server) =>
    let (client, server) := (client.client, server.server)
    let value := client.export "EXPORTER-a" (some "b".toUTF8) 32
    value.isSome && value == server.export "EXPORTER-a" (some "b".toUTF8) 32 && client.number == server.number &&
      client.protocol == server.protocol && client.binding == { server.binding with chain := client.chain } &&
      client.messages == server.messages) == some true

/-- The suite of a connection. -/
def suiteOf (own : Option Both) : Option Tls.CipherSuite :=
  (own.bind (·.older)).map (·.2.server.number)

/-- spec 069 FR10: a client and a server of TLS 1.2 with each other in each suite of the server and with each key (RFC 5246, 7.3; RFC 8422, 2; RFC 7919,
4), with the protocol and the suite that the server prefers, a session for the next time, data both ways, and the end (RFC 5246, 7.2.1). -/
def whole_connections : Bool :=
  let well := (["accepted h2", "certificate 1", "complete", "session"], ["greeted", "accepted h2", "complete", "session"])
  let isWell (own : Option Both) : Bool := shown own == well && agree own
  isWell (meet) && suiteOf meet == some .TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256 &&
    -- In the client's order the group goes first (RFC 7919, 6.1), and then the suite.
    suiteOf (meet offer { service with prefersOwn := false }) == some .TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256 &&
  service.suites.all (fun suite => let own := meet { offer with suites := [suite] }; isWell own && suiteOf own == some suite) &&
  -- A key for Ed25519 with a suite of ECDSA, and a client that reads each byte by itself.
  isWell (meet offer service { stock := fun _ => { stock with certificates := [candidate "edwards" onEdwards] } }) &&
  (do let own ← meet
      let (client, out) ← own.client.send "ping".toUTF8
      let (server, back) ← own.server.send "pong".toUTF8
      let (client, last) := client.close
      let before := (own.ours.length, own.theirs.length)
      return shown (some (Both.turns { own with client, server, toServer := out ++ last, toClient := back })) before) ==
    some (["data pong", "ended"], ["data ping", "ended"])

#guard whole_connections

/-- spec 069 FR10: one server for both versions (RFC 9846, 4.2.3 and 4.3.1; RFC 5246, E.1): a client that has both gets TLS 1.3, and one that has only TLS
1.2 gets that, with the last eight bytes of the random value that say that the server has more; a server without TLS 1.3 says no such thing,
and has the 32 bytes as they are. A client that is told so, and has both, ends the connection. -/
def versions_of_a_server : Bool :=
  let both : Tls13.Service := { service with versions := [0x0304, 0x0303], suites := .TLS_AES_128_GCM_SHA256 :: service.suites }
  let new : Offer := { offer with versions := [0x0304, 0x0303], suites := .TLS_AES_128_GCM_SHA256 :: offer.suites, shares := [.x25519], isCompatible := true }
  let random (own : Option Both) : Option Bytes := (own.bind (·.older)).map (·.1.client.serverRandom)
  (meet new both (turns := 1)).any (fun own => own.server matches .tls13 ..) &&
    random (meet offer both) == some (serverRandom.extract 0 24 ++ "DOWNGRD\x01".toUTF8) && agree (meet offer both) &&
    random meet == some serverRandom && agree (meet new) &&
  -- Somebody on the way has taken TLS 1.3 out of the ClientHello.
  (do let (offer, id) ← helloFor new true none first.session
      let (client, _, _) ← Tls.Connection.start {} offer { first with session := id } { chance, ivs }
      let own ← meet { new with versions := [0x0303], suites := new.suites.drop 1, shares := [], isCompatible := false } both (turns := 0)
      let now := Both.turns { own with client } {} 1
      return (shown (some now)).1) == some ["failed ours 47"]

#guard versions_of_a_server

/-! ## Sessions -/

/-- The keys of the tickets here, and another set of them. -/
def vault : TicketVault := { keys := ((TicketKeys.of (body 80) 0).toList) }
def others : TicketKeys := (TicketKeys.of (⟨Array.replicate 80 1⟩) 0).getD { name := .empty, cipher := .empty, mac := .empty }

/-- A server that gives tickets, and knows its own; and one that keeps its sessions. -/
def withTickets (now : Nat := 6000) (vault : TicketVault := vault) : Ways :=
  { stock := fun greeting => { stock with session := greeting.session? vault [] now, hasTickets := true }
    ticket := fun session => ((vault.seal (body 16) session).getD .empty, 300) }
def withCache (sessions : Sessions) (now : Nat := 6000) : Ways :=
  { stock := fun greeting => { stock with session := greeting.session? {} sessions now, id := ⟨Array.replicate 32 0xee⟩ } }

/-- The session at the end of a connection, as each side has it. -/
def sessionsOf (own : Option Both) : Option (Session × Option Kept) := do
  let own ← own
  let ours ← own.ours.findSome? fun | .tls12 (.handshake (.session one)) => some one | _ => none
  return (ours, own.theirs.findSome? fun | .tls12 (.handshake (.session one)) | .tls12 (.handshake (.wantsTicket one)) => some one | _ => none)

/-- spec 069 FR10: a session goes on by its ID, and by a ticket (RFC 5246, 7.3 and 7.4.1.3; RFC 5077, 3.3 and 3.4), with the same master secret, other keys, no
certificate, a protocol of its own (RFC 7301, 3.1), and a new ticket; the server says the ID of the ClientHello, with a ticket also one that
the client has made up or that is empty. It does not go on for another name (RFC 6066, 3), without its suite, when its time is over, for an ID
or a ticket of nobody, and not by an ID beside a ticket; then there is a full handshake, and with the ID of another session. -/
def sessions_of_a_server : Bool :=
  let again := (["accepted h2", "certificate 1 of before", "complete", "session"], ["greeted", "accepted h2 again", "complete"])
  let anew := (["accepted h2", "certificate 1", "complete", "session"], ["greeted", "accepted h2", "complete", "session"])
  (do let (ours, theirs) ← sessionsOf meet
      let kept ← theirs
      let sessions : Sessions := Sessions.keep [] kept 6000
      let run (ways : Ways) (offer : Offer := offer) (service : Tls13.Service := service) (session : Session := ours) :=
        meet offer service ways {} (some session) false
      let own := run (withCache sessions)
      let (client, server) ← own.bind (·.older)
      guard (shown own == again && agree own && client.client.id == ours.id && server.server.master == kept.master && kept.id == body 32)
      -- Its name, its suite, its time, and an ID that nobody has.
      let isAnew (own : Option Both) : Bool := shown own == anew && agree own && (own.bind (·.older)).any (·.1.client.id != ours.id)
      guard (isAnew (run (withCache sessions 86406000)) && !isAnew (run (withCache sessions 86404000)))
      guard (isAnew (run (withCache [{ kept with extensions := kept.extensions.filter (·.extension_type != .server_name) }])))
      guard (isAnew (run (withCache sessions) offer { service with suites := service.suites.drop 1 }))
      guard (isAnew (run (withCache sessions) offer service { ours with id := body 31 }) && isAnew (run (withCache (Sessions.forget sessions kept.id))))
      -- A suite that the client has not got again is no suite for it, and a session that somebody else has changed is none either.
      let protocol := run { stock := fun greeting => { (withCache sessions).stock greeting with protocols := ["http/1.1".toUTF8] } }
      return (shown protocol).2 == ["greeted", "accepted http/1.1 again", "complete"]) == some true &&
  (do let renewed := (["accepted h2", "certificate 1 of before", "complete", "ticket"], ["greeted", "accepted h2 again", "ticket", "complete"])
      let given := (["accepted h2", "certificate 1", "complete", "ticket"], ["greeted", "accepted h2", "ticket", "complete"])
      let own := meet (ways := withTickets)
      let (ours, _) ← sessionsOf own
      let run (ways : Ways) (session : Session := ours) := meet offer service ways {} (some session)
      guard (shown own == given && agree own && ours.lifetime == 300 && ours.id.isEmpty)
      guard (shown (run withTickets) == renewed && agree (run withTickets))
      guard (((run withTickets).bind (·.older)).any fun (client, _) => client.client.id == first.session && client.client.master == ours.master)
      -- A ticket of other keys, one that is changed, and one whose time is over.
      guard (shown (run (withTickets 6000 { keys := [others] })) == given && shown (run (withTickets 90006000)) == given)
      let last ← (ours.ticket.map (·.size - 1))
      guard (shown (run withTickets { ours with ticket := ours.ticket.map fun own => own.set! last (own[last]?.getD 0 + 1) }) == given)
      -- A server that knows the ticket and gives no other one.
      let quiet : Ways := { withTickets with stock := fun greeting => { withTickets.stock greeting with hasTickets := false } }
      guard ((shown (run quiet)).2 == ["greeted", "accepted h2 again", "complete"] && agree (run quiet))
      -- An announced ticket that is none (RFC 5077, 3.3), and none for a client that takes none.
      let empty := meet (ways := { withTickets with ticket := fun _ => (.empty, 0) })
      guard (agree empty && (shown empty).1 == ["accepted h2", "certificate 1", "complete"])
      return shown (meet (ways := withTickets) (takesTickets := false)) ==
        (["accepted h2", "certificate 1", "complete", "session"], ["greeted", "accepted h2", "complete", "session"])) == some true

#guard sessions_of_a_server

/-- spec 069 FR10: what is in a ticket (RFC 5077, 4): its structure, its state under AES in CBC mode, and its MAC under the name, the vector and the
length; it opens under the keys that have sealed it only, and with no other bit; the keys come and go by the time (RFC 5077, 5.5). -/
def tickets_of_a_server : Bool :=
  let session : Kept := {
    state := { protocol_version := version, cipher_suite := .TLS_RSA_WITH_AES_128_CBC_SHA, compression_method := .null, master_secret := body 48
               client_identity := identityOf ["a client".toUTF8], timestamp := 5 }
    extensions := [Tls12Rules.ext .extended_master_secret, Tls12Rules.ext .max_fragment_length (hex "01")] }
  (do let keys ← vault.keys.head?
      let bytes ← keys.seal (body 16) session
      let parts ← (ticket.codec.parse bytes).toOption
      guard (parts.key_name == body 16 && parts.iv == body 16 && parts.encrypted_state.size % 16 == 0)
      guard (parts.mac == hmac .sha256 ((body 80).extract 48 80) (bytes.extract 0 (bytes.size - 32)))
      -- Under 256 bits, as strong as any suite (RFC 9325, 3.4).
      guard (((Aes.withKey ((body 80).extract 16 48)).bind (Cbc.decryptPadded · (Block.read (body 16) 0) parts.encrypted_state)).any fun inside => inside.extract 5 53 == body 48)
      guard (keys.open? bytes == some session && (others.open? bytes).isNone && (keys.seal (body 15) session).isNone)
      guard ((List.range bytes.size).all fun i => (keys.open? (bytes.set! i ((bytes[i]?.getD 0) ^^^ 1))).isNone)
      guard (session.fragment == some 512 && session.chain == ["a client".toUTF8] && session.isExtended && session.serverName.isNone)
      -- Before its time, in it, and behind it.
      guard (!session.isAlive 4999 && session.isAlive 5000 && session.isAlive 86405999 && !session.isAlive 86406000)
      let day := 86400000
      guard (!vault.needsKeys 43199999 && vault.needsKeys 43200000 && ({} : TicketVault).needsKeys 0)
      let next := vault.change { others with made := day } day
      guard ((next.open? bytes 6000) == some session && (next.seal (body 16) session).bind others.open? == some session)
      guard ((next.change { others with made := 2 * day } (2 * day)).keys.length == 2 && (TicketKeys.of (body 79) 0).isNone && (TicketKeys.of (body 64) 0).isNone)
      return (next.open? bytes (2 * day)).isNone) == some true

#guard tickets_of_a_server

/-- spec 069 FR10: the older master secret at a server (RFC 7627, 5.2 and 5.3): a client that does not have the extended one is taken or not, as the stack
chooses; its session is not kept, so that it cannot go on, if the stack has not chosen that too; a session with the older one does not go on
for a client that has the newer one, and the other way round the handshake ends. -/
def older_secrets_at_a_server : Bool :=
  let without : Tls12.ClientHello → Tls12.ClientHello := TlsServer.drop .extended_master_secret
  let old (choices : Choices.OfServer := {}) (session : Option Kept := none) (change := without) : Except Nat (Bool × Nat × Bool) := do
    let some (_, hello) := Tls12Rules.begun offer | .error 1000
    let some hello := (Tls13.helloOf .records hello).toOption | .error 1001
    let step : Step.OfServer := do
      let (own, _) ← ({ service, choices } : Server).receive (TlsServer.message (change hello))
      own.answer { stock with session } serverChance
    match step with
    | .error why => .error why.value
    | .ok (own, _) => .ok (own.resumed.isSome, own.id.size, own.isExtended)
  let isOk (own : Except Nat (Bool × Nat × Bool)) (value : Bool × Nat × Bool) : Bool := match own with | .ok own => own == value | _ => false
  let fails (own : Except Nat (Bool × Nat × Bool)) (why : Nat) : Bool := match own with | .error own => own == why | _ => false
  (do let (_, theirs) ← sessionsOf meet
      let kept ← theirs
      let older := { kept with extensions := kept.extensions.filter (·.extension_type != .extended_master_secret) }
      return isOk (old) (false, 0, false) && fails (old { takesOldSecret := false }) 40 && isOk (old { resumesOldSecret := true }) (false, 32, false) &&
        isOk (old {} (some kept) id) (true, 0, true) && fails (old {} (some kept)) 40 && isOk (old {} (some older) id) (false, 32, true) &&
        fails (old {} (some older)) 40 && isOk (old { resumesOldSecret := true } (some older)) (true, 0, false)) == some true

#guard older_secrets_at_a_server

end Net.Test.Tls12Server
