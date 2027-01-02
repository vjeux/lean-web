import Compression.Bytes
import Net.Test.TlsRules
import Net.Tls.ServerConnection
import Net.Tls.Tickets

/-!
# A client and a server of TLS 1.3 with each other

The client of `Net.Tls.Connection` and the server of `Net.Tls.ServerConnection`: whole connections, tickets, early data, certificates of
the client, and requests for them behind the handshake.
-/

namespace Net.Test.TlsServer

open Compression (hex)
open Net.Tls13 hiding Step

/-! ## Both ends -/

/-- A key of ECDSA on P-256, whose private number is 7, and a certificate that stands for it. -/
def p256 : Tls.PeerKey :=
  .ecdsa .secp256r1 (((Crypto.Curves.P256.publicKey 7).map (·.encode false)).getD .empty)

/-- A certificate with that key, which an authority `issuer` has signed in some way. -/
def candidate (name : String := "one") (issuer : String := "an authority") (signed : SignedWith := .scheme .ecdsa_secp256r1_sha256)
    (key : Tls.PeerKey := p256) : Candidate :=
  { first := { entry := { variant := .X509 name.toUTF8, extensions := [] }, subject := name.toUTF8, issuer := issuer.toUTF8, signed }
    subject := { key }
    sign := fun scheme message => Tls.sign scheme (.ecdsa .secp256r1 7) message .empty }

/-- The random bytes of a server. -/
def chance : Chance.OfServer :=
  { random := ⟨Array.replicate 32 3⟩, share := fun group => ⟨Array.replicate (randomSize false group) 4⟩ }

/-- What a server has where a test says nothing else. -/
def stock : Stock := { certificates := [candidate], protocols := ["h2".toUTF8, "http/1.1".toUTF8] }

/-- Both ends of a connection, with the bytes that are on their way, and what each has said. -/
structure Both where
  client : Connection
  server : ServerConnection
  toServer : Bytes := .empty
  toClient : Bytes := .empty
  ours : List Event := []
  theirs : List Event.OfServer := []

def Both.withClient (now : Both) (step : Outcome) : Both :=
  { now with client := step.1, toServer := now.toServer ++ step.2.1, ours := now.ours ++ step.2.2 }

def Both.withServer (now : Both) (step : Outcome.OfServer) : Both :=
  { now with server := step.1, toClient := now.toClient ++ step.2.1, theirs := now.theirs ++ step.2.2 }

/-- How the two answer what the other one's machine asks for. -/
structure Ways where
  stock : Greeting → Stock := fun _ => TlsServer.stock
  /-- The client's certificate. -/
  own : Option Candidate := none
  /-- What the server says of it. -/
  judges : Except Problem Subject := .ok { key := p256 }
  now : Nat := 5000

/-- One way there and back. -/
def Both.turn (ways : Ways) (now : Both) : Both :=
  let (bytes, now) := (now.toServer, { now with toServer := .empty })
  let old := now.theirs.length
  let now := now.withServer (now.server.received bytes)
  let now := (now.theirs.drop old).foldl (fun now event => match event with
    | .handshake (.greeted greeting) => now.withServer (now.server.answer (ways.stock greeting) chance ways.now)
    | .handshake (.certificate _) => now.withServer (now.server.certified ways.judges ways.now)
    | .handshake (.answered context (_ :: _)) => now.withServer (now.server.judge context ways.judges ways.now)
    | _ => now) now
  let (bytes, now) := (now.toClient, { now with toClient := .empty })
  let old := now.ours.length
  let now := now.withClient (now.client.received bytes)
  (now.ours.drop old).foldl (fun now event => match event with
    | .handshake (.certificate _) => now.withClient (now.client.certified (.ok { key := p256 }))
    | .handshake (.wanted request) =>
      let identity := Identity.of request ways.own
      now.withClient (if now.client.client.stage == .connected then now.client.answer request identity
        else now.client.identified identity)
    | _ => now) now

/-- A client with this offer and a server of this service, as far as `turns` ways there and back. -/
def meet (offer : Offer := {}) (service : Service := {}) (ways : Ways := {}) (psks : List (PreShared × Nat) := [])
    (early : Option Bytes := none) (turns : Nat := 5) : Option Both := do
  let (client, bytes, events) ← Connection.start {} offer Net.Test.TlsRules.chance psks early.isSome ways.now
  let server ← ServerConnection.start {} service
  let now : Both := { client, server, toServer := bytes, ours := events }
  let now ← match early with
    | none => some now
    | some bytes => (now.client.send bytes).map fun (own, out) => { now with client := own, toServer := now.toServer ++ out }
  return (List.range turns).foldl (fun now _ => now.turn ways) now

/-- What both ends say in short. -/
def short : Event → Option String
  | .data bytes => some s!"data {(String.fromUTF8? bytes).getD "?"}"
  | .handshake .complete => some "complete"
  | .handshake (.accepted protocol _) => some s!"accepted {((protocol.bind String.fromUTF8?).getD "nothing")}"
  | .handshake (.early isTaken) => some s!"early {isTaken}"
  | .handshake (.ticket _) => some "ticket"
  | .handshake (.wanted _) => some "wanted"
  | .handshake (.groups own) => some s!"groups {own.length}"
  | .handshake _ => none
  | .ended => some "ended"
  | .canceled => some "canceled"
  | .warned why => some s!"warned {why.value}"
  | .failed isOurs why => some s!"failed {isOurs} {why.value}"
  | .older _ => some "older"

def shortOfServer : Event.OfServer → Option String
  | .data bytes isEarly => some s!"{if isEarly then "early " else ""}data {(String.fromUTF8? bytes).getD "?"}"
  | .handshake .complete => some "complete"
  | .handshake (.early isTaken) => some s!"early {isTaken}"
  | .handshake (.certificate all) => some s!"certificate {all.length}"
  | .handshake (.answered _ all) => some s!"answered {all.length}"
  | .handshake (.ticket _) => some "ticket"
  | .handshake (.greeted _) => some "greeted"
  | .handshake _ => none
  | .ended => some "ended"
  | .canceled => some "canceled"
  | .failed isOurs why => some s!"failed {isOurs} {why.value}"
  | .older _ => some "older"

def shown (own : Option Both) : List String × List String :=
  own.elim (["none"], []) fun own => (own.ours.filterMap short, own.theirs.filterMap shortOfServer)

/-- Whether both ends have the same secrets and the same view of the connection. -/
def agree (own : Option Both) : Bool :=
  own.any fun own =>
    let value := own.client.client.export "EXPORTER-a" "b".toUTF8 32
    value.isSome && value == own.server.server.export "EXPORTER-a" "b".toUTF8 32 && own.client.client.suite == own.server.server.suite &&
      own.client.client.protocol == own.server.server.protocol && own.client.client.resumption == own.server.server.resumption

/-- An offer with a name and two protocols. -/
def offer : Offer := { protocols := ["http/1.1".toUTF8, "h2".toUTF8], serverName := some "a.test".toUTF8 }

/-- spec 069 FR10: a client and a server of TLS 1.3 with each other: each suite and each group, both with a share at once and with a
HelloRetryRequest; the protocol that the server prefers; data both ways, and the end. -/
def whole_connections : Bool :=
  let well := (["accepted h2", "complete"], ["greeted", "complete"])
  let isWell (own : Option Both) : Bool := shown own == well && agree own
  isWell (meet offer) &&
  [Tls.CipherSuite.TLS_AES_128_GCM_SHA256, .TLS_AES_256_GCM_SHA384, .TLS_CHACHA20_POLY1305_SHA256, .TLS_AES_128_CCM_SHA256, .TLS_AES_128_CCM_8_SHA256].all (fun suite =>
    let own := meet { offer with suites := [suite] } { suites := [suite] }
    isWell own && own.any (·.client.client.suite == suite)) &&
  -- The server prefers a group for which the client has sent no share.
  (let own := meet offer { groups := [.secp384r1, .x25519], savesRoundTrip := false }
   shown own == (["accepted h2", "complete"], ["greeted", "greeted", "complete"]) && agree own &&
     own.any (·.client.client.retried == some (.TLS_AES_128_GCM_SHA256, some .secp384r1))) &&
  -- It takes the share that is there, and says that it has a better group (4.3.7).
  (let own := meet offer { groups := [.secp384r1, .x25519] }
   shown own == (["accepted h2", "complete", "groups 2"], ["greeted", "complete"]) && agree own) &&
  (let own := meet { offer with shares := [] }
   shown own == (["accepted h2", "complete"], ["greeted", "greeted", "complete"]) && agree own) &&
  -- A cookie, which comes back.
  (let own := meet offer {} { stock := fun _ => { stock with cookie := some fun _ _ _ => "why".toUTF8, provesAddress := true } }
   shown own == (["accepted h2", "complete"], ["greeted", "greeted", "complete"]) && agree own) &&
  -- Exporters for the labels that are known, and none for others then (F.1.4).
  (do let own ← meet offer
      let value := own.server.server.export "EXPORTER-a" "b".toUTF8 32
      let kept := own.server.server.keepExporters ["EXPORTER-a"]
      return value.isSome && kept.export "EXPORTER-a" "b".toUTF8 32 == value && (kept.export "EXPORTER-b" .empty 32).isNone &&
        kept.application.exporter.isEmpty) == some true &&
  -- Data both ways, and both ends.
  (do let own ← meet offer
      let (client, out) ← own.client.send "ping".toUTF8
      let (server, back) ← own.server.send "pong".toUTF8
      let (client, last) := client.close
      return shown (some ({ own with client, server, toServer := out ++ last, toClient := back }.turn {}))) ==
    some (["accepted h2", "complete", "data pong"], ["greeted", "complete", "data ping", "ended"])

#guard whole_connections

/-! ## Tickets and early data -/

/-- A connection at whose end the server has given this ticket, with the key that each side has for it. -/
def withTicket (mostEarly : Nat := 0) (lifetime : Nat := 3600) : Option (PreShared × PreShared × Both) := do
  let own ← meet offer
  let own := (own.withServer (← own.server.ticket "a ticket".toUTF8 77 lifetime mostEarly)).turn {}
  let ours ← own.ours.findSome? fun | .handshake (.ticket one) => some one | _ => none
  let theirs ← own.theirs.findSome? fun | .handshake (.ticket one) => some one | _ => none
  return (ours, theirs, own)

/-- The server knows this key, and says whether early data are fresh. -/
def knowing (key : PreShared) (isFresh : Bool := true) : Ways :=
  let tickets : Tickets := [{ key }]
  { stock := fun greeting => { stock with known := (tickets.known greeting 5).map fun (place, one) => (place, one.key), isFresh } }

/-- spec 069 FR10: a ticket of the server resumes a connection with the same key on both sides (4.7.1), without a certificate, in either
mode (4.3.9); each ticket has another key; the server's own list of tickets gives one once (8.1), and none that is too old; and no
ticket goes out to a client that can do nothing with it, or for longer than 7 days. -/
def tickets_of_a_server : Bool :=
  (do let (ours, theirs, own) ← withTicket
      guard (ours.identity == theirs.identity && ours.key == theirs.key && ours.key.size == 32 && ours.lifetime == 3600)
      let (next, _) ← own.server.server.ticket "another".toUTF8 78 (2 ^ 40)
      let second ← (← next.ticket "third".toUTF8 79 5).2.findSome? fun | .ticket one => some one | _ => none
      guard (second.key != theirs.key && second.lifetime == 5)
      let again := meet offer {} (knowing theirs) [(ours, 5)]
      guard (shown again == (["accepted h2", "complete"], ["greeted", "complete"]) && agree again)
      let first ← again.bind fun own => own.server.server.chosen.map (·.1)
      -- Without an exchange of keys, which the server prefers here.
      let alone := meet { offer with pskModes := [.psk_ke, .psk_dhe_ke] } { pskModes := [.psk_ke] } (knowing theirs) [(ours, 5)]
      guard (agree alone && (alone.map (·.client.client.chosen.isSome)) == some true)
      -- A key that nobody knows any more: a handshake with a certificate.
      let none_ := meet offer {} {} [(ours, 5)]
      return first == 0 && agree none_ && (none_.map (·.client.client.chosen.isNone)) == some true) == some true &&
  (do let (_, theirs, _) ← withTicket (lifetime := 10)
      let all : Tickets := [{ key := theirs, created := 1000 }, { key := { theirs with kind := .external, identity := "out".toUTF8 } }]
      let greeting : Greeting := { keys := { identities := [⟨"nobody".toUTF8, 0⟩, ⟨theirs.identity, 77⟩, ⟨"out".toUTF8, 0⟩], binders := [] } }
      let places (now : Nat) := (all.known greeting now).map (·.1)
      return places 1000 == [1, 2] && places 11000 == [1, 2] && places 11001 == [2] &&
        ((all.use theirs 2000).known greeting 2000).map (·.1) == [2] && ((all.use theirs 2000).length == 1) &&
        ({ key := theirs, created := 1000 } : Known).expected ⟨theirs.identity, 77 + 500⟩ == some 1500 &&
        (({ key := { theirs with kind := .external } } : Known).expected ⟨theirs.identity, 77⟩).isNone &&
        ({ key := { theirs with ageAdd := 2 ^ 32 - 1 }, created := 0 } : Known).ageIn ⟨theirs.identity, 4⟩ == 5) == some true &&
  (do let own ← meet { offer with pskModes := [] }
      return (own.server.ticket "a".toUTF8 1 5).isNone) == some true &&
  -- A ticket that goes out with the server's own Finished, before that of the client is there, has the same key (4.7.1).
  (do let now ← meet offer {} {} [] none 0
      let now := now.withServer (now.server.received now.toServer)
      let now := now.withServer (now.server.answer stock chance 0)
      guard (now.server.server.stage == .finished)
      let early := (now.withServer (← now.server.ticket "early".toUTF8 5 100)).theirs.findSome? fun | .handshake (.ticket one) => some one | _ => none
      -- Nobody knows the rest of the transcript where a certificate of the client can come.
      let asked ← meet offer {} {} [] none 0
      let asked := asked.withServer (asked.server.received asked.toServer)
      let asked := asked.withServer (asked.server.answer { stock with wish := some {} } chance 0)
      let (_, late, _) ← withTicket
      return (early.map (·.key)) == some late.key && (asked.server.ticket "early".toUTF8 5 100).isNone) == some true &&
  -- As many for a connection as the server says, each with another identity, and with values that mean nothing (RFC 8701, 4.1).
  (do let now ← meet offer { tickets := 3 }
      let now := now.withServer (now.server.giveTickets (fun i => (hex "aa" ++ ⟨#[i.toUInt8]⟩, i)) 100 0 [⟨⟨0x3a3a⟩, hex "0102"⟩])
      let now := now.turn {}
      let tickets := now.ours.filterMap fun | .handshake (.ticket one) => some one.identity | _ => none
      return tickets == [hex "aa00", hex "aa01", hex "aa02"]) == some true &&
  (do let own ← meet offer
      return (own.server.ticket "a".toUTF8 1 0).isNone && (own.server.ticket .empty 1 5).isNone &&
        (own.server.server.ticket "a".toUTF8 1 (2 ^ 40)).any fun (_, all) => all.any fun | .ticket one => one.lifetime == 604800 | _ => false) ==
    some true

#guard tickets_of_a_server

/-- spec 069 FR10: a server takes its own ticket back whenever its clock began, and the keys that go from one connection to the next count from the handshake in which they began, or from the client's signature there, for 7 days and no longer (RFC 9846, 4.7.1). -/
def tickets_by_the_clock : Bool :=
  let gives (ways : Ways) (offer : Offer := offer) (psks : List (PreShared × Nat) := []) : Option PreShared := do
    let own ← meet offer {} ways psks
    let (_, _, events) ← own.server.ticket "a ticket".toUTF8 77 604800
    events.findSome? fun | .handshake (.ticket one) => some one | _ => none
  let week := 604800000
  let isKnown (key : PreShared) (created now : Nat) : Bool := !(Tickets.known [{ key, created }] { keys := { identities := [⟨key.identity, 77⟩], binders := [] } } now).isEmpty
  [0, 1798761600000].all fun began =>
    (do let first ← gives { now := began }
        -- The client has signed too, a second later.
        let signed ← gives { stock := fun _ => { stock with wish := some {} }, own := some candidate, now := began + 1000 }
        -- The next connection gives one that is no younger.
        let second ← gives { knowing first with now := began + week - 1000 } offer [(first, week - 1000)]
        return first.signedAt == began && signed.signedAt == began + 1000 && second.signedAt == began && isKnown first began (began + 1000) &&
          isKnown second (began + week - 1000) (began + week) && !isKnown second (began + week - 1000) (began + week + 1)) == some true

#guard tickets_by_the_clock

/-- spec 069 FR10: early data (4.3.10, 8): taken with the first key, its suite and its protocol, as many bytes as the ticket says; passed
over where somebody says that they are not fresh, where the protocol is another one, and behind a HelloRetryRequest, and the connection
goes on in each case. -/
def early_data_at_a_server : Bool :=
  let said (stock : Stock → Stock) (service : Service := {}) (size : Nat := 4) (mostEarly : Nat := 100) := do
    let (ours, theirs, _) ← withTicket 100
    let ways := knowing { theirs with mostEarly }
    let own := meet offer service { ways with stock := fun greeting => stock (ways.stock greeting) } [(ours, 5)] (some ⟨Array.replicate size 97⟩)
    return (shown own, agree own)
  said id == some ((["accepted h2", "early true", "complete"], ["greeted", "early true", "early data aaaa", "complete"]), true) &&
  said ({ · with isFresh := false }) ==
    some ((["accepted h2", "early false", "complete"], ["greeted", "early false", "complete"]), true) &&
  said ({ · with protocols := ["http/1.1".toUTF8] }) ==
    some ((["accepted http/1.1", "early false", "complete"], ["greeted", "early false", "complete"]), true) &&
  said ({ · with cookie := some fun _ _ _ => "why".toUTF8, provesAddress := true }) ==
    some ((["early false", "accepted h2", "complete"], ["greeted", "early false", "greeted", "complete"]), true) &&
  said id { groups := [.secp384r1] } ==
    some ((["early false", "accepted h2", "complete"], ["greeted", "early false", "greeted", "complete"]), true) &&
  -- More than the ticket lets (4.7.1), and more than the server passes over. The client is through with its flight when it hears that.
  said id {} 100 99 ==
      some ((["accepted h2", "early true", "complete", "failed false 10"], ["greeted", "early true", "failed true 10"]), false) &&
    said ({ · with isFresh := false }) { mostSkipped := 50 } 100 ==
      some ((["accepted h2", "early false", "complete", "failed false 20"], ["greeted", "early false", "failed true 20"]), false) &&
  -- The window of 8.2 and 8.3: near the time that was expected, once, and not right behind the start.
  (let own : Replays := { started := 0 }
   (own.take 50000 45000 (hex "01")).isSome && (own.take 50000 39999 (hex "01")).isNone && (own.take 50000 60001 (hex "01")).isNone &&
     (own.take 19999 19999 (hex "01")).isNone && (own.take 20000 20000 (hex "01")).isSome &&
     ((own.take 50000 50000 (hex "01")).bind (·.take 50001 50001 (hex "01"))).isNone &&
     ((own.take 50000 50000 (hex "01")).bind (·.take 50001 50001 (hex "02"))).isSome &&
     -- A cookie says what it was made from, and only to who has made it, for the same address.
     (let cookie := sealCookie (hex "07") (hex "7f000001") (hex "0102") .TLS_AES_128_GCM_SHA256 (some .x25519)
      openCookie? (hex "07") (hex "7f000001") cookie == some (hex "0102", .TLS_AES_128_GCM_SHA256, some .x25519) &&
        (openCookie? (hex "08") (hex "7f000001") cookie).isNone && (openCookie? (hex "07") (hex "7f000002") cookie).isNone &&
        (openCookie? (hex "07") (hex "7f000001") (cookie.set! 1 2)).isNone && (openCookie? (hex "07") (hex "7f000001") .empty).isNone) &&
     -- What is out of the window is forgotten.
     ((own.take 50000 50000 (hex "01")).bind (·.take 60001 60001 (hex "02"))).map (·.seen.length) == some 1)

#guard early_data_at_a_server

/-! ## Certificates of a client -/

/-- spec 069 FR10: a client that is asked for a certificate (4.4.2, 4.5.1): it has one, whose key the server is told; it has none, and
the server goes on or wants one; the server takes it for none, and ends; and its signature is under another key. -/
def certificates_of_a_client : Bool :=
  let said (wish : Wish) (own : Option Candidate) (judges : Except Problem Subject := .ok { key := p256 }) :=
    shown (meet {} {} { stock := fun _ => { stock with wish := some wish }, own, judges })
  let well := (["wanted", "accepted nothing", "complete"], ["greeted", "certificate 1", "complete"])
  let sorted (own : List String × List String) := (own.1.mergeSort, own.2)
  let fails (own : List String × List String) := (own.1.getLast?, own.2.getLast?)
  sorted (said {} (some candidate)) == sorted well &&
    -- Schemes and extensions that mean nothing (RFC 8701, 4.1), and a client that answers with one of them.
    sorted (said { schemes := [⟨0x0a0a⟩, .ecdsa_secp256r1_sha256], certificateSchemes := some [⟨0x1a1a⟩, .ecdsa_secp256r1_sha256], others := [⟨⟨0x2a2a⟩, hex "00"⟩] }
      (some candidate)) == sorted well &&
    (match checkCertificate { others := [⟨⟨0x2a2a⟩, .empty⟩] } .empty { certificate_request_context := .empty, certificate_list :=
        [{ variant := .X509 "one".toUTF8, extensions := [⟨⟨0x2a2a⟩, .empty⟩] }] } with | .error why => why == .unsupported_extension | .ok _ => false) &&
    (match checkClientSignature { schemes := [⟨0x0a0a⟩] } p256 .empty { algorithm := ⟨0x0a0a⟩, signature := .empty } with
      | .error why => why == .illegal_parameter | .ok _ => false) &&
    sorted (said {} none) == sorted (well.1, ["greeted", "complete"]) &&
  fails (said { isNeeded := true } none) == (some "failed false 116", some "failed true 116") &&
    fails (said {} (some candidate) (.error .unknownIssuer)) == (some "failed false 48", some "failed true 48") &&
    fails (said {} (some candidate) (.ok { key := p256, maySign := some false })) == (some "failed false 43", some "failed true 43") &&
    fails (said {} (some candidate)
      (.ok { key := .ecdsa .secp256r1 (((Crypto.Curves.P256.publicKey 8).map (·.encode false)).getD .empty) })) ==
      (some "failed false 51", some "failed true 51") &&
  -- What a request can have: names, filters once each, and never `anyExtendedKeyUsage` (4.3.4, 4.3.5).
  (({ authorities := ["an authority".toUTF8], filters := [⟨keyUsage, hex "0302 0780"⟩] } : Wish).request? .empty).any (fun own =>
    own.extensions.map (·.extension_type) == [.signature_algorithms, .certificate_authorities, .oid_filters]) &&
    ([{}, { filters := [⟨extendedKeyUsage, hex "300a 0608 2b06 0105 0507 0302"⟩] }, { filters := [⟨keyUsage, .empty⟩, ⟨extendedKeyUsage, .empty⟩] },
      { schemes := [.ecdsa_secp256r1_sha256, .ecdsa_sha1], certificateSchemes := some [.rsa_pkcs1_sha256, .rsa_pkcs1_sha1] }] : List Wish).all (·.isValid) &&
    ([{ schemes := [] }, { filters := [⟨keyUsage, .empty⟩, ⟨keyUsage, .empty⟩] }, { filters := [⟨extendedKeyUsage, hex "3006 0604 551d 2500"⟩] }] : List Wish).all (!·.isValid) &&
    -- Schemes that nobody may ask for (4.3.3): with MD5, with SHA-224, with DSA, and SHA-1 before others.
    [[⟨0x0101⟩], [⟨0x0302⟩, .ecdsa_secp256r1_sha256], [.ecdsa_secp256r1_sha256, ⟨0x0402⟩], [.ecdsa_sha1, .ecdsa_secp256r1_sha256]].all (fun schemes =>
      !({ schemes } : Wish).isValid && !({ certificateSchemes := some schemes } : Wish).isValid &&
        fails (said { schemes } (some candidate)) == (some "failed false 80", some "failed true 80")) &&
  (let wish : Wish := { filters := [⟨keyUsage, hex "0302 0780"⟩] }
   wish.isMet [(keyUsage, hex "0302 05a0")] && !wish.isMet [(keyUsage, hex "0302 0520")] && !wish.isMet [] && ({} : Wish).isMet [])

#guard certificates_of_a_client

/-- spec 069 FR10: requests behind the handshake (4.7.2): only for a client that takes them, each with a context of its own; the answers
come in any order, with a certificate or none, and with data between them; a wrong signature ends the connection, and so does an answer
to nothing. -/
def requests_behind_the_handshake : Bool :=
  let takes : Offer := { takesLaterRequests := true }
  let asked (offer : Offer) (own : Option Candidate) (contexts : List String) (ways : Ways := {}) : Option (List String × List String) := do
    let ways := { ways with own }
    let now ← meet offer {} ways
    let now := { now with ours := [], theirs := [] }
    let now ← contexts.foldlM (fun now context => do return now.withServer (← now.server.request {} context.toUTF8)) now
    return shown (some ((now.turn ways).turn ways))
  asked takes (some candidate) ["a"] == some (["wanted"], ["answered 1"]) && asked takes none ["a"] == some (["wanted"], ["answered 0"]) &&
    asked takes (some candidate) ["a", "b"] == some (["wanted", "wanted"], ["answered 1", "answered 1"]) &&
  asked {} none ["a"] == none && asked takes none ["a", "a"] == none && asked takes none [""] == none &&
  -- A request with a scheme that nobody may ask for (4.3.3) does not go out.
  (do let now ← meet takes {} {}
      return (now.server.request { schemes := [.ecdsa_secp256r1_sha256, ⟨0x0402⟩] } "a".toUTF8).isNone && (now.server.request {} "a".toUTF8).isSome) == some true &&
  asked takes (some candidate) ["a"] { judges := .error .expired } == some (["wanted", "failed false 45"], ["answered 1", "failed true 45"]) &&
  -- A `Certificate` that nobody has asked for.
  (do let now ← meet takes
      let message ← writeMessage .certificate (.certificate { certificate_request_context := "a".toUTF8, certificate_list := [] })
      let (channel, out) ← now.client.write .handshake message
      let now := { now with client := { now.client with toChannel := channel }, toServer := out, ours := [], theirs := [] }
      return shown (some (now.turn {}))) == some (["failed false 10"], ["failed true 10"])

#guard requests_behind_the_handshake

/-- spec 069 FR10: a server whose keys are nearly spent changes them before a ticket or data (5.5), and the client follows; the tickets of a
connection that failed are dropped (6), and others stay. -/
def ends_of_keys_at_a_server : Bool :=
  (do let now ← meet offer
      let (level, direction) ← now.server.writes
      let near (left : Nat) : Both := { now with
        server := { now.server with writes := some (level, { direction with sequence := direction.suite.mostRecords - left }) } }
      let keys (now : Both) : Option Nat := now.server.writes.map (·.2.updates)
      -- One record is left, for the `KeyUpdate`.
      let (own, _, _) ← (near 1).server.ticket "a".toUTF8 1 5
      let (kept, _, _) ← (near 2).server.ticket "a".toUTF8 1 5
      let (data, _) ← (near 1).server.send "a".toUTF8
      return keys { now with server := own } == some 1 && keys { now with server := kept } == some 0 && keys { now with server := data } == some 1 &&
        -- The client reads what comes behind the change.
        (do let now := now.withServer (← now.server.ticket "a".toUTF8 1 5)
            let (server, more) ← now.server.updateKeys false
            let (server, last) ← server.send "b".toUTF8
            return shown (some ({ now with server, toClient := now.toClient ++ more ++ last, ours := [], theirs := [] }.turn {}))) ==
          some (["ticket", "data b"], [])) == some true &&
  (let one : PreShared := { identity := "a".toUTF8, key := .empty }
   let other : PreShared := { identity := "b".toUTF8, key := .empty }
   (Tickets.forget [{ key := one }, { key := other }] [one]).map (·.key.identity) == ["b".toUTF8])

#guard ends_of_keys_at_a_server

end Net.Test.TlsServer
