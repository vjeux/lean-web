import Net.Http.Http3Connection
import Net.Test.Http3
import Net.Test.QuicConnections

/-!
# HTTP/3 over QUIC, whole connections

The client of `Net.Http3.Client` with the server of `Net.Quic.Connection` at the other end of a network, which writes what a server of HTTP/3 would: its settings, and an answer to each request that has ended. What HTTP/3 itself does with each frame is in `Net.Test.Http3`.
-/

namespace Net.Test.Http3Connections

open Net.Http Net.Http3 Net.Quic
open Net.Test.QuicConnection (Ways usual toServer toClient bytesFrom)
open Net.Test.Http3 (headers data settings text)

/-- Both ends, what each datagram is that is on its way, with its time and its direction, and what the client was told. -/
structure World where
  client : Client
  server : Option Quic.Connection := none
  flying : List (Nat × Bool × Bytes) := []
  now : Nat := 0
  random : Nat := 7
  said : List Said := []
  /-- What the server has read of each stream. -/
  read : List (Nat × Bytes) := []
  hasBegun : Bool := false

/-- How the server of a test answers: with its settings, and with these frames for a request on a stream with this number. -/
structure Serving where
  ways : Ways := {}
  settings : Bytes := Http3.settings []
  answer : Nat → Bytes := fun _ => headers [(":status", "200")] ++ data "hi"
  /-- What it says on its control stream when the first request has come. -/
  later : Bytes := .empty

def World.say (own : World) (step : Client × List Said) : World := { own with client := step.1, said := own.said ++ step.2 }

/-- What the client waits for, and what the server does with its streams. -/
def World.clientHears (serving : Serving) (own : World) (said : List Said) : (fuel : Nat) → World
  | 0 => own
  | fuel + 1 => said.foldl (init := own) fun own one => match one with
    | .quic (.handshake (.certificate _)) =>
      let (quic, events) := own.client.quic.certified serving.ways.judges own.now
      let (client, said) := { own.client with quic }.hearAll (fun _ => true) (fun _ => false) events own.now
      (own.say (client, said)).clientHears serving said fuel
    | _ => own

def World.serverHears (serving : Serving) (own : World) (events : List ConnectionEvent) : (fuel : Nat) → World
  | 0 => own
  | fuel + 1 => events.foldl (init := own) fun own event => match own.server, event with
    | some one, .handshake (.greeted greeting) =>
      let (one, events) := one.answer (serving.ways.stock greeting) TlsServer.chance own.now
      { own with server := some one }.serverHears serving events fuel
    | some one, .stream (.readable id) =>
      let ((bytes, isLast), one) := one.read id 1000000
      let all := ((own.read.find? (·.1 = id)).map (·.2)).getD .empty ++ bytes
      let own := { own with read := (id, all) :: own.read.filter (·.1 != id) }
      -- Its control stream begins with the first thing that it reads.
      let (one, own) := if own.hasBegun then (one, own) else
        match one.openStream true with
        | (some control, one) => (one.write control serving.settings, { own with hasBegun := true })
        | (none, one) => (one, own)
      let one := if isLast && id % 4 = 0 then
          (if serving.later.size = 0 then one else one.write 3 serving.later).write id (serving.answer id) true
        else one
      { own with server := some one }
    | _, _ => own

/-- All that an end has to send now. -/
def World.flush (isServer : Bool) : (fuel : Nat) → World → World
  | 0, own => own
  | fuel + 1, own =>
    let (random, state) := bytesFrom 11 own.random
    let own := { own with random := state }
    if isServer then match own.server.bind (·.next random own.now) with
      | none => { own with server := own.server.map (·.rest) }
      | some (datagram, one) => World.flush isServer fuel { own with server := some one, flying := own.flying ++ [(own.now + 10000, false, datagram.bytes)] }
    else match own.client.next random own.now with
      | none => { own with client := { own.client with quic := own.client.quic.rest } }
      | some (datagram, client) => World.flush isServer fuel { own with client, flying := own.flying ++ [(own.now + 10000, true, datagram.bytes)] }

def World.deliver (serving : Serving) (own : World) (at' : Nat) (isToServer : Bool) (bytes : Bytes) : World :=
  let own := { own with now := at' }
  if !isToServer then
    let step := own.client.receive (fun _ => true) bytes 0 .notEct own.now
    (own.say step).clientHears serving step.2 9
  else
    let server := own.server.orElse fun _ => match Outer.split bytes 8 with
      | .sealed packet :: _ => if packet.kind = .initial then Connection.server serving.ways.choices serving.ways.service usual packet "server-1".toUTF8 1 none false own.now else none
      | _ => none
    match server with
    | none => own
    | some one =>
      let (one, events) := one.receive bytes 0 .notEct own.now
      { own with server := some one }.serverHears serving events 9

/-- What happens up to a time: datagrams in their order, and the clocks of both ends. -/
def World.run (serving : Serving) (until' : Nat) : (turns : Nat := 400) → World → World
  | 0, own => own
  | turns + 1, own =>
    let own := (own.flush false 40).flush true 40
    let first := own.flying.head?.map (·.1)
    let clocks := [own.client.quic.deadline, own.server.bind (·.deadline)].filterMap id
    let clock := clocks.foldl (fun (best : Option Nat) one => if best.any (· ≤ one) then best else some one) none
    match own.flying with
    | (at', isToServer, bytes) :: rest =>
      if at' ≤ until' && clock.all (at' ≤ ·) then World.run serving until' turns ({ own with flying := rest }.deliver serving at' isToServer bytes)
      else wake serving until' turns own clock first
    | [] => wake serving until' turns own clock first
where
  wake (serving : Serving) (until' turns : Nat) (own : World) (clock first : Option Nat) : World := match clock with
    | none => own
    | some time =>
      if until' < time || first.any (· < time) then { own with now := max own.now until' }
      else
        let own := { own with now := max own.now time }
        let step := own.client.expire (fun _ => true) own.now
        let own := own.say step
        match own.server with
        | some one => if one.deadline.any (· ≤ own.now) then
              let (one, events) := one.expire own.now
              World.run serving until' turns ({ own with server := some one }.serverHears serving events 9)
            else World.run serving until' turns own
        | none => World.run serving until' turns own

def origin : Origin := { scheme := "https".toUTF8, host := "a.test".toUTF8, port := 443 }

def begin (choices : Choices := {}) (before : Connection.Before := {}) (remembered : Option Settings := none) : Option World := do
  let (quic, events) ← Quic.Connection.client {} (offerFor {} origin) (parametersFor usual choices) toServer toClient .one TlsRules.chance 1 before
  let (client, said) := Client.begin choices quic events remembered
  return { client, said }

/-- A request for a path, and its stream; none when it cannot go now. -/
def World.ask (own : World) (path : String) (method : String := "GET") (content : Option String := none) : Option (Nat × World) := do
  let head ← Http2.Head.of method.toUTF8 (Uri.parse ("https://a.test" ++ path).toUTF8) false []
  let (id, client, said) ← own.client.request head content.isSome own.now
  let own := own.say (client, said)
  match content with
  | none => return (id, own)
  | some content => return (id, own.say (← own.client.send id content.toUTF8 true own.now))

/-- What the server has read of a stream. -/
def World.of (own : World) (id : Nat) : Bytes := ((own.read.find? fun (one : Nat × Bytes) => one.1 = id).map (·.2)).getD .empty

/-- How the client's QUIC ended, with the code and whether that is the application's. -/
def World.endings (own : World) : List (Nat × Bool) := own.said.filterMap fun
  | .quic (.ended (.ours code isApplications _)) => some (code, isApplications)
  | _ => none

/-- What the client was told of HTTP, in the words of `Net.Test.Http3`. -/
def World.told (own : World) : List String :=
  let events := own.said.filterMap fun | .http event => some event | _ => none
  Http3.words (own.client.http, [], events)

/-- spec 069 FR9: a whole connection: the client opens its control stream and QPACK's two, each with the bytes that a server has to see first (RFC 9114, 3.2 and 6.2.1), sends two requests on streams 0 and 4 (RFC 9114, 6.1), one of them with content, and gets both answers; both ends have agreed on `h3`, and the
server has room for what the client opens. -/
def requests_over_quic : Bool := (do
  let own := (← begin).run {} 100000
  let (one, own) ← own.ask "/a"
  let (two, own) ← own.ask "/b" "POST" (some "hello")
  let own := own.run {} 400000
  let server ← own.server
  let first (id n : Nat) : List UInt8 := ((own.of id).extract 0 n).toList
  let protocol := match own.client.quic.handshake.engine with | .client tls => tls.protocol | .server _ => none
  return one = 0 && two = 4 && protocol == some protocolId && server.streams.theirs.initial_max_streams_uni ≥ 3 && server.streams.theirs.initial_max_stream_data_uni ≥ 1024 &&
    first 2 2 == [0, 4] && first 6 9 == [2] && first 10 1 == [3] && own.told == ["settings", "final 0 200", "content 0 hi", "done 0", "final 4 200", "content 4 hi", "done 4"] &&
    own.client.http.streams.isEmpty && !own.client.isSpent own.now 1000000).getD false

#guard requests_over_quic

/-- spec 069 FR9: what a client of HTTP/3 allows the server, whatever its profile says (RFC 9114, 6.2): three one-way streams and no fewer, 1,024 bytes on each, and one stream more for each push; what a profile allows besides stays; and datagrams of QUIC when it takes those of HTTP. -/
def room_for_the_server : Bool :=
  let of (own : Parameters) (choices : Choices := {}) : Nat × Nat × Nat := let own := parametersFor own choices; (own.initial_max_streams_uni, own.initial_max_stream_data_uni, own.max_datagram_frame_size)
  of {} == (3, 1024, 0) && of { initial_max_streams_uni := 2, initial_max_stream_data_uni := 1023 } == (3, 1024, 0) && of { initial_max_streams_uni := 103, initial_max_stream_data_uni := 6291456 } == (103, 6291456, 0) &&
  of {} { mostPushes := 2 } == (5, 1024, 0) && of {} { settings := { takesDatagrams := true } } == (3, 1024, 65535) && (parametersFor {} {}).initial_max_data ≥ 3 * 1024

#guard room_for_the_server

/-- spec 069 FR9: when the server goes away the requests that it will not handle can go to another connection, the others get their answers, no new one begins, and then the connection ends with H3_NO_ERROR (RFC 9114, 5.2). -/
def server_that_goes_away : Bool := (do
  let serving : Serving := { later := write (.goaway { stream_id_push_id := 4 }), answer := fun id => if id = 0 then headers [(":status", "200")] else .empty }
  let own := (← begin).run serving 100000
  let (_, own) ← own.ask "/a"
  let (_, own) ← own.ask "/b"
  let own := own.run serving 400000
  let done := own.client.http.isDone && own.client.isSpent own.now 0 && (own.ask "/c").isNone
  let (client, _) := own.client.close own.now
  let own := { own with client }.run serving 600000
  let ended := own.server.any fun (one : Quic.Connection) => one.phase ≠ Phase.running
  return done && ended && own.told == ["settings", "leaving 4", "reset 4 267 again", "leaving 4", "final 0 200", "done 0"]).getD false

#guard server_that_goes_away

/-- spec 069 FR9: an error of HTTP/3 ends QUIC with its code (RFC 9114, 5.3 and 8): here a second `SETTINGS`. -/
def errors_over_quic : Bool := (do
  let serving : Serving := { settings := settings [] ++ write (.settings { setting := [] }) }
  let own := (← begin).run serving 300000
  return own.endings == [(ErrorCode.H3_FRAME_UNEXPECTED, true)] && own.client.http.isClosed && own.told == ["settings", "failed 261"]).getD false

#guard errors_over_quic

/-- spec 069 FR9: early data (RFC 9114, 7.2.4.2 and 10.9): with a ticket a request without content goes out before the server has said a word, and one with content, or with a method that is not safe, waits; a server that takes none of it has seen no request, so each can go again on the same connection, by the settings that count then. Its answer may come before the settings, which nobody waits for (RFC 9114, A.3). -/
def requests_in_early_data : Bool := (do
  let (ticket, parameters, _) ← QuicConnections.withTicket
  let before : Connection.Before := { psks := [(ticket, 1)], hasEarly := true, parameters := some parameters }
  let begun ← begin {} before (some { maxFieldSection := some 5000 })
  let (id, own) ← begun.ask "/a"
  let waits := (begun.ask "/a" "POST" (some "hello")).isNone && (begun.ask "/a" "GET" (some "hello")).isNone && (begun.ask "/a" "POST").isNone && own.client.early == [0]
  let taken := own.run { ways := QuicConnections.knows ticket true, settings := settings [(6, 5000)] } 300000
  let refused := own.run { ways := QuicConnections.knows ticket false } 300000
  let (again, more) ← refused.ask "/a"
  let more := more.run { ways := QuicConnections.knows ticket false } 600000
  return id = 0 && waits && taken.told == ["final 0 200", "content 0 hi", "done 0", "settings"] && refused.told == ["reset 0 267 again", "settings"] && again = 0 && more.told.drop 2 == ["final 0 200", "content 0 hi", "done 0"]).getD false

#guard requests_in_early_data

/-- spec 069 FR9: for which address a client tries HTTP/3, and what it does when that gives no connection (RFC 9114, 3.1, 3.1.1 and 3.1.2). -/
def ways_to_http3 : Bool :=
  let service (protocol : String) : AltSvc.Way := { origin, service := some { protocol := protocol.toUTF8, host := "b.test".toUTF8, port := 8443 } }
  let plain : AltSvc.Way := { origin }
  let http : Origin := { origin with scheme := "http".toUTF8, port := 80 }
  Try.next [service "h3", plain] origin false [] false == .http3 (service "h3") && Try.next [service "h3", plain] origin false [service "h3"] false == .tcp && Try.next [service "h3", plain] origin false [service "h3"] true == .none &&
  Try.next [service "h2", plain] origin false [] false == .tcp && Try.next [plain] origin true [] false == .http3 plain && Try.next [{ origin := http }] http true [] false == .tcp && mayTry origin && !mayTry http &&
  (offerFor {} origin).serverName == some "a.test".toUTF8 && (offerFor {} { origin with host := "1.2.3.4".toUTF8 }).serverName.isNone && (offerFor { protocols := ["h2".toUTF8] } origin).protocols == ["h3".toUTF8, "h2".toUTF8]

#guard ways_to_http3

end Net.Test.Http3Connections
