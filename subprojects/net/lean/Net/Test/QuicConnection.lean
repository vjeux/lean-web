import Net.Quic.Connection
import Net.Test.TlsServer

/-!
# A client and a server of QUIC with each other

Whole connections of `Net.Quic.Connection`, a client and a server with a network between them that has a delay, and whose datagrams a test may drop, double, swap or change.
-/

namespace Net.Test.QuicConnection

open Net.Quic

open Compression (hex)

/-! ## Both ends and the network -/

/-- Numbers that look random, each from the one before. -/
def step (state : Nat) : Nat :=
  (state * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- So many bytes from a state, and the state behind them. -/
def bytesFrom : (count : Nat) → (state : Nat) → Bytes × Nat
  | 0, state => (.empty, state)
  | count + 1, state =>
    let (rest, state') := bytesFrom count (step state)
    (rest.push (state / 2 ^ 40).toUInt8, state')

/-- The IDs of the client's first packet. -/
def toServer : Bytes := "first ID".toUTF8
def toClient : Bytes := "client".toUTF8

/-- A datagram on its way: when it comes, whether it goes to the server, and from which path. -/
structure Flying where
  at' : Nat
  toServer : Bool
  path : Nat
  bytes : Bytes
  codepoint : Codepoint

/-- Both ends, what is on its way, and what each has said. -/
structure World where
  client : Connection
  server : Option Connection := none
  flying : List Flying := []
  now : Nat := 0
  random : Nat := 7
  ours : List ConnectionEvent := []
  theirs : List ConnectionEvent := []
  /-- How many datagrams each has sent. -/
  sent : Nat × Nat := (0, 0)
  /-- What both have read of each stream. -/
  read : List (Bool × Nat × Bytes) := []

/-- What a test says of both, and of the network. -/
structure Ways where
  /-- How long a datagram takes. -/
  delay : Nat := 10000
  /-- What becomes of a datagram: by its number, whether it goes to the server, and its bytes: those that come, each with more delay. -/
  network : Nat → Bool → Bytes → List (Nat × Bytes) := fun _ _ bytes => [(0, bytes)]
  choices : ConnectionChoices := {}
  parameters : Parameters := {}
  service : Tls13.Service := {}
  stock : Tls13.Greeting → Tls13.Stock := fun _ => { TlsServer.stock with protocols := ["h3".toUTF8] }
  /-- What the client says of the certificates. -/
  judges : Except Tls13.Problem Tls13.Subject := .ok { key := TlsServer.p256 }
  /-- The client's certificate, for a server that asks for one. -/
  own : Option Tls13.Candidate := none
  /-- What the server does with its streams: the answer to all that came on one that is at its end. -/
  answers : Bytes → Bytes := id
  /-- A token that the server takes, with the first ID of the client then. -/
  original : Option Bytes := none
  /-- Whether the path of the client gets another number for the server from here on, without the client knowing it. -/
  rebinds : Option Nat := none

/-- What an endpoint allows where a test says nothing else. -/
def usual : Parameters :=
  { initial_max_data := 100000, initial_max_stream_data_bidi_local := 30000, initial_max_stream_data_bidi_remote := 30000, initial_max_stream_data_uni := 30000, initial_max_streams_bidi := 10, initial_max_streams_uni := 10
    max_idle_timeout := 30000, max_datagram_frame_size := 65535, active_connection_id_limit := 4, grease_quic_bit := true }

def World.put (own : World) (isServer : Bool) (step : Connection × List ConnectionEvent) : World :=
  if isServer then { own with server := some step.1, theirs := own.theirs ++ step.2 } else { own with client := step.1, ours := own.ours ++ step.2 }

def World.of (own : World) (isServer : Bool) : Option Connection :=
  if isServer then own.server else some own.client

/-- What each does about its own events: it says what the other machine waits for, reads what there is, and the server answers what it has read. -/
def World.react (ways : Ways) (own : World) (isServer : Bool) (events : List ConnectionEvent) (fuel : Nat := 20) : World :=
  match fuel with
  | 0 => own
  | fuel + 1 => events.foldl (init := own) fun own event =>
    let said (step : Connection × List ConnectionEvent) : World := (own.put isServer step).react ways isServer step.2 fuel
    match own.of isServer, event with
    | some one, .handshake (.greeted greeting) => said (one.answer (ways.stock greeting) TlsServer.chance own.now)
    | some one, .handshake (.certificate _) => said (one.certified ways.judges own.now)
    | some one, .handshake (.wanted request) => said (one.identified (Tls13.Identity.of request ways.own) own.now)
    | some one, .stream (.readable id) =>
      let ((bytes, isLast), one) := one.read id 1000000
      let before := ((own.read.find? fun (is, other, _) => is == isServer && other = id).map (·.2.2)).getD .empty
      let all := before ++ bytes
      let one := if isServer && isLast && id % 4 = 0 then one.write id (ways.answers all) true else one
      { own.put isServer (one, []) with read := (isServer, id, all) :: own.read.filter fun (is, other, _) => !(is == isServer && other = id) }
    | _, _ => own

/-- Send all that an endpoint has to send now. -/
def World.flush (ways : Ways) (isServer : Bool) : (fuel : Nat) → World → World
  | 0, own => own
  | fuel + 1, own =>
    let (random, state) := bytesFrom 11 own.random
    let own := { own with random := state }
    match (own.of isServer).bind (·.next random own.now) with
    | none => match own.of isServer with | some one => own.put isServer (one.rest, []) | none => own
    | some (datagram, one) =>
      let count := if isServer then own.sent.2 else own.sent.1
      let path := if isServer then (if ways.rebinds.isSome then 0 else datagram.path) else ways.rebinds.getD datagram.path
      let flying := (ways.network count (!isServer) datagram.bytes).map fun (more, bytes) => { at' := own.now + ways.delay + more, toServer := !isServer, path, bytes, codepoint := datagram.codepoint }
      let own := own.put isServer (one, [])
      flush ways isServer fuel { own with flying := own.flying ++ flying, sent := if isServer then (own.sent.1, own.sent.2 + 1) else (own.sent.1 + 1, own.sent.2) }

/-- Give both as many connection IDs as they want. -/
def World.issue (own : World) (isServer : Bool) : World :=
  match own.of isServer with
  | none => own
  | some one =>
    (List.range one.missingIds).foldl (init := own) fun own _ =>
      let (id, state) := bytesFrom (if isServer then 8 else toClient.size) own.random
      let (token, state) := bytesFrom 16 state
      match (own.of isServer).bind (·.issueId id token) with
      | some one => { own.put isServer (one, []) with random := state }
      | none => own

/-- A datagram comes, and a server begins with the first one. -/
def World.deliver (ways : Ways) (own : World) (one : Flying) : World :=
  let own := { own with now := one.at' }
  let own := if !one.toServer || own.server.isSome then own
    else match Outer.split one.bytes 8 with
      | .sealed packet :: _ => if packet.kind = .initial then { own with server := Connection.server ways.choices ways.service (if ways.parameters = {} then usual else ways.parameters) packet "server--".toUTF8 1 ways.original ways.original.isSome own.now } else own
      | _ => own
  match own.of one.toServer with
  | none => own
  | some receiver =>
    let receiver := if one.toServer then receiver.addPath one.path 1 else receiver
    let (receiver, events) := receiver.receive one.bytes one.path one.codepoint own.now
    ((own.put one.toServer (receiver, events)).react ways one.toServer events).issue one.toServer

/-- The next thing that happens up to a time: a datagram comes, or somebody's time is over. -/
def World.turn (ways : Ways) (until' : Nat) (own : World) : Option World :=
  let own := (own.flush ways false 60).flush ways true 60
  let first := own.flying.foldl (init := none) fun (best : Option Flying) one => if best.any (·.at' ≤ one.at') then best else some one
  let times := [(false, own.client.deadline), (true, own.server.bind (·.deadline))].filterMap fun (is, time) => time.map (is, ·)
  let next := times.foldl (init := none) fun (best : Option (Bool × Nat)) one => if best.any (·.2 ≤ one.2) then best else some one
  let arrive (one : Flying) : Option World :=
    if until' < one.at' then none
    else
      let rest := own.flying.eraseP fun other => other.at' = one.at' && other.toServer == one.toServer && other.bytes == one.bytes
      some ({ own with flying := rest }.deliver ways one)
  let wake (isServer : Bool) (time : Nat) : Option World :=
    if until' < time then none
    else
      let own := { own with now := max own.now time }
      (own.of isServer).map fun one => let (one, events) := one.expire own.now; (own.put isServer (one, events)).react ways isServer events
  match first, next with
  | some one, some (isServer, time) => if one.at' ≤ time then arrive one else wake isServer time
  | some one, none => arrive one
  | none, some (isServer, time) => wake isServer time
  | none, none => none

/-- All that happens up to a time. -/
def World.run (ways : Ways) (until' : Nat) (own : World) (turns : Nat := 3000) : World :=
  match turns with
  | 0 => own
  | turns + 1 => match own.turn ways until' with
    | some own => run ways until' own turns
    | none => { own with now := max own.now until' }

/-- An offer with HTTP/3 as its protocol. -/
def offer : Tls13.Offer := { protocols := ["h3".toUTF8], serverName := some "a.test".toUTF8 }

/-- A client at the beginning. -/
def begin (ways : Ways := {}) (before : Connection.Before := {}) (version : Version := .one) (offer : Tls13.Offer := offer) : Option World := do
  let (client, events) ← Connection.client ways.choices offer (if ways.parameters = {} then usual else ways.parameters) toServer toClient version TlsRules.chance 1 before
  return { client, ours := events }

/-- What was said in short. -/
def short : ConnectionEvent → Option String
  | .handshake .complete => some "complete"
  | .handshake (.early isTaken) => some s!"early {isTaken}"
  | .handshake (.ticket _) => some "ticket"
  | .confirmed => some "confirmed"
  | .datagram data => some s!"datagram {(String.fromUTF8? data).getD "?"}"
  | .datagramEnded id isThere => some s!"datagram {id} {isThere}"
  | .path id isThere => some s!"path {id} {isThere}"
  | .moved path => some s!"moved {path}"
  | .token _ => some "token"
  | .ended why => some s!"ended {match why with | .idle => "idle" | .ours code is _ => s!"ours {code} {is}" | .theirs code is _ => s!"theirs {code} {is}" | .reset => "reset" | .noPath => "no path" | .noVersion => "no version" | .otherVersion version => s!"version {version.number}" | .spent => "spent"}"
  | _ => none

def World.shown (own : World) : List String × List String :=
  (own.ours.filterMap short, own.theirs.filterMap short)

/-- Write all of this to a new stream of the client, and end it. -/
def World.ask (own : World) (data : Bytes) (isOneWay : Bool := false) : World :=
  let (id, client) := own.client.openStream isOneWay
  { own with client := client.write (id.getD 99) data true }

/-- What an end has read of a stream. -/
def World.got (own : World) (isServer : Bool) (id : Nat) : Option Bytes :=
  (own.read.find? fun (is, other, _) => is == isServer && other = id).map (·.2.2)

/-- So many bytes that are all different in their places. -/
def data (count : Nat) (first : Nat := 0) : Bytes :=
  ⟨(Array.range count).map fun n => (first + n + n / 251).toUInt8⟩

/-- spec 069 FR9: a client and a server of QUIC: after one round trip the handshake is complete at both ends, a question has its answer, and when nobody says anything for 30 seconds the connection is gone at both (RFC 9000, 7, 7.2 and 10.1). -/
def whole_connection : Bool :=
  (begin.map fun own =>
    let first := own.run {} 20000
    let asked := (own.run {} 100000).ask "a question".toUTF8
    let own := asked.run {} 400000
    let gone := own.run {} 40000000
    first.client.handshake.isComplete && own.shown == (["complete", "confirmed"], ["complete", "confirmed"]) && own.got true 0 == some "a question".toUTF8 && own.got false 0 == some "a question".toUTF8 &&
      own.client.streams.all.isEmpty && (own.server.any (·.streams.all.isEmpty)) && own.client.paths.now.sizes.size == 1452 && gone.shown == (["complete", "confirmed", "ended idle"], ["complete", "confirmed", "ended idle"])).getD false

#guard whole_connection

end Net.Test.QuicConnection
