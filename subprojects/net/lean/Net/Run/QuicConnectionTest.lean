import Net.Run.QuicConnection
import Net.Test.TlsServer

/-!
# What the program says of a connection of QUIC

Two of them with each other: a client and a server of `Net.Run.QuicConnection`, asked by lines, with their datagrams carried from one to the other.
-/

namespace Net.Run.QuicConnectionTest

open Protocol (Json)
open Net.Quic

private def text (name value : String) : String × Json := (name, .str value)

private def number (name : String) (value : Int) : String × Json := (name, .num value)

private def bytes (name : String) (value : Bytes) : String × Json := (name, .ofHex value)

private def yes (name : String) : String × Json := (name, .bool true)

private def numbers (name : String) (all : List Nat) : String × Json := (name, .arr (all.map ofNat))

/-- Both ends, what each has said, and the time. -/
structure Both where
  client : QuicEnd := {}
  server : QuicEnd := {}
  ours : List Json := []
  theirs : List Json := []
  now : Nat := 1000000

/-- Ask one of them, `isServer` says which one, and the datagrams that it sends then. -/
def Both.say (own : Both) (isServer : Bool) (fields : List (String × Json)) : List Json × Both :=
  let own := { own with now := own.now + 1000 }
  match askQuicConnection (if isServer then own.server else own.client) (.obj (fields ++ [number "now" own.now])) with
  | .error why => ([], { own with ours := own.ours ++ [.str why] })
  | .ok (answer, after) =>
    (((answer.field? "out").bind (·.arr?)).getD [], if isServer then { own with server := after, theirs := own.theirs ++ [answer] } else { own with client := after, ours := own.ours ++ [answer] })

/-- Carry datagrams to one of them, and what it answers to the other one, until nobody has any. -/
def Both.carry (fuel : Nat) (toServer : Bool) (own : Both) (datagrams : List Json) : Both :=
  match fuel with
  | 0 => own
  | fuel + 1 => datagrams.foldl (init := own) fun own datagram =>
    let (out, own) := own.say toServer ([text "do" "receive", bytes "address" "there".toUTF8] ++ ["path", "bytes", "mark"].filterMap fun name => (datagram.field? name).map (name, ·))
    own.carry fuel (!toServer) out

/-- Both at once. -/
def Both.ask (own : Both) (isServer : Bool) (fields : List (String × Json)) : Both :=
  let (out, own) := own.say isServer fields
  own.carry 60 (!isServer) out

/-- What one end has said of its connection. -/
def eventsIn (said : List Json) : List Json :=
  said.flatMap fun one => ((one.field? "events").bind (·.arr?)).getD []

/-- The names of its events. -/
def namesIn (said : List Json) : List String :=
  (eventsIn said).filterMap fun event => match event with
    | .arr (.str name :: _) => some name
    | own => (own.field? "is").bind (·.str?)

/-- The transport parameters of both. -/
private def parameters : String × Json :=
  let own : Parameters := {
    initial_max_data := 100000, initial_max_stream_data_bidi_local := 30000, initial_max_stream_data_bidi_remote := 30000, initial_max_streams_bidi := 10, max_idle_timeout := 30000, max_datagram_frame_size := 65535
    active_connection_id_limit := 4, grease_quic_bit := true }
  bytes "parameters" (own.write.getD .empty)

private def point : Bytes := match Net.Test.TlsServer.p256 with | .ecdsa _ point => point | _ => .empty

private def key : List (String × Json) := [bytes "certificate" "one".toUTF8, text "kind" "p256", bytes "key" point]

/-- What a client says when it begins. -/
private def begins : List (String × Json) := [
  text "do" "client", text "seed" "01", numbers "versions" [0x0304], numbers "suites" [0x1301], numbers "groups" [0x001d], numbers "shares" [0x001d], numbers "schemes" [0x0403], ("protocols", .arr [.str "h3"]), text "name" "a.test",
  ("keys", .arr [.obj key]), ("exports", .obj [text "label" "", number "size" 0]), parameters, bytes "destination" "first ID".toUTF8, bytes "source" "client".toUTF8, bytes "address" "there".toUTF8]

/-- And what a server is. -/
private def serves : List (String × Json) := [
  text "do" "server", text "seed" "02", numbers "versions" [0x0304], numbers "suites" [0x1301], numbers "groups" [0x001d], ("protocols", .arr [.str "h3"]), ("keys", .arr [.obj (key ++ [text "secret" "07"])]),
  ("tickets", .obj [number "mostEarly" 1]), parameters, bytes "source" "serving.".toUTF8]

/-- A connection at its beginning, when all has been said, with more about both. -/
private def connected (more server : List (String × Json) := []) (own : Both := {}) : Both :=
  let begun := match askQuicConnection own.server (.obj (server ++ serves)) with | .ok (_, begun) => begun | _ => {}
  { own with server := begun }.ask false (more ++ begins)

/-- The last answer that has something by this name. -/
private def last (said : List Json) (name : String) : Option Json :=
  said.reverse.findSome? (·.field? name)

/-- spec 069 FR9, FR21: a client and a server of QUIC by their lines: the handshake with a ticket and a token, a question on a stream with its answer, a datagram that may be lost, new keys on both sides, and the end, which both hear (RFC 9000, 7; RFC 9000, 10.2; RFC 9001, 6; RFC 9221, 5). -/
def answers_about_connections : Bool :=
  let own := connected
  let asked := (own.ask false [text "do" "open"]).ask false [text "do" "write", number "id" 0, text "bytes" "6869", yes "isEnd"]
  let read := asked.ask true [text "do" "read", number "id" 0, number "most" 10]
  let answered := (read.ask true [text "do" "write", number "id" 0, text "bytes" "796f", yes "isEnd"]).ask false [text "do" "read", number "id" 0, number "most" 10]
  let more := (answered.ask false [text "do" "datagram", text "bytes" "ff"]).ask false [text "do" "renew"]
  let pinged := (more.ask false [text "do" "ping"]).ask false [text "do" "about"]
  let ended := pinged.ask false [text "do" "close", number "code" 7, yes "isApplications", text "reason" "done"]
  namesIn own.ours == ["accepted", "complete", "openable", "confirmed", "ticket", "token"] && namesIn own.theirs == ["openable", "accepted", "complete", "ticket", "confirmed"] &&
    last asked.ours "id" == some (ofNat 0) && last read.theirs "bytes" == some (.str "6869") && last read.theirs "isEnd" == some (.bool true) && last answered.ours "bytes" == some (.str "796f") &&
    (eventsIn more.theirs).contains (.obj [text "is" "datagram", text "bytes" "ff"]) && last pinged.ours "phases" == some (.arr [ofNat 1, ofNat 1]) && last pinged.ours "version" == some (ofNat 1) &&
    (eventsIn ended.ours).getLast? == some (.obj [text "is" "ended", number "code" 7, yes "isApplications", text "reason" "done", yes "isOurs"]) &&
    (eventsIn ended.theirs).getLast? == some (.obj [text "is" "ended", number "code" 7, yes "isApplications", text "reason" "done", ("isOurs", .bool false)])

#guard answers_about_connections

/-- The kinds of packets in a datagram. -/
private def kindsIn (datagram : Json) : List PacketKind :=
  (((datagram.field? "bytes").bind (·.hex?)).elim [] (Outer.split · 8)).filterMap fun | .sealed packet => some packet.kind | _ => none

/-- spec 069 FR9, FR21: a server that wants to see the address first sends a Retry packet, and takes the client that comes back with its token (RFC 9000, 8.1.2), and one that has the token of an earlier connection at once (RFC 9000, 8.1.3); one that speaks only version 2 says so, and the client begins again with that (RFC 9368, 2.1); a server that speaks both changes the version without a round trip (RFC 9369, 4.1); and a server that knows nothing of a connection answers its packets with a stateless reset, which ends it (RFC 9000, 10.3). -/
def answers_to_first_datagrams : Bool :=
  let retried := connected [] [yes "retries"]
  let known := connected [yes "again"] [yes "retries", yes "again"] { connected with ours := [], theirs := [] }
  let both := [numbers "speaks" [1, 0x6b3343cf]]
  
  let other := connected both [numbers "speaks" [0x6b3343cf]]
  let again := connected [numbers "speaks" [0x6b3343cf, 1], number "version" 0x6b3343cf, yes "isAfterNegotiation"] [numbers "speaks" [0x6b3343cf]] { other with ours := [], theirs := [] }
  let changed := (connected both [numbers "speaks" [0x6b3343cf, 1]]).ask false [text "do" "about"]
  -- The server comes back without any connection.
  let begun := connected
  let forgotten := ({ begun with server := (match askQuicConnection {} (.obj serves) with | .ok (_, own) => own | _ => {}) }).ask false [text "do" "ping"]
  namesIn retried.ours == ["accepted", "complete", "openable", "confirmed", "ticket", "token"] && retried.client.connection.any (·.retrySource.isSome) &&
    namesIn known.ours == ["accepted", "complete", "openable", "confirmed", "ticket", "token"] && known.client.connection.any (fun own => own.retrySource.isNone && !own.token.isEmpty) &&
    (eventsIn other.ours) == [.obj [text "is" "ended", number "version" 0x6b3343cf]] && namesIn again.ours == ["accepted", "complete", "openable", "confirmed", "ticket", "token"] && last changed.ours "version" == some (ofNat 0x6b3343cf) &&
    (eventsIn forgotten.ours).getLast? == some (.obj [text "is" "ended", text "why" "reset"])

#guard answers_to_first_datagrams

/-- The packets that an end sent, in their order, each by its kind and what it carries of some frames. -/
private def sentBy (said : List Json) (frames : List String) : List String :=
  (said.flatMap fun one => ((one.field? "shown").bind (·.arr?)).getD []).flatMap fun line => match line.arr?.map (·.filterMap Json.str?) with
    | some ("out" :: packets) => packets.map fun own => " ".intercalate ((own.splitOn " ").headD "" :: frames.filter fun frame => 1 < (own.splitOn frame).length)
    | _ => []

/-- spec 069 FR9, FR21: the handshake as RFC 9000 draws it in Figure 4, with a question in 0-RTT: the client's Initial packet with CRYPTO frames and the question behind it, the server's Initial and Handshake packets with CRYPTO frames,
the client's Handshake packet with CRYPTO frames, and HANDSHAKE_DONE in a 1-RTT packet of the server (RFC 9000, 7). -/
def handshake_of_rfc9000 : Bool :=
  let before := connected
  let (hello, own) := ({ before with ours := [], theirs := [], server := { before.server with connection := none } } : Both).say false ([yes "again", yes "early", yes "shows"] ++ begins)
  let (_, own) := own.say false [text "do" "open"]
  let (question, own) := own.say false [text "do" "write", number "id" 0, text "bytes" "6869", yes "isEnd"]
  let own := (own.carry 60 true hello).carry 60 true question
  let frames := ["CRYPTO", "STREAM", "HANDSHAKE_DONE"]
  (sentBy own.ours frames).take 5 == ["Initial CRYPTO", "0-RTT STREAM", "Initial", "Handshake CRYPTO", "1-RTT"] && (sentBy own.ours frames).drop 5 == ["1-RTT", "1-RTT"]

#guard handshake_of_rfc9000

/-- The kind and the connection IDs of each packet that an end sent, where those of the other end have `size` bytes. -/
private def idsIn (said : List Json) (size : Nat) : List (Option PacketKind × Bytes × Bytes) :=
  (said.flatMap fun one => ((one.field? "out").bind (·.arr?)).getD []).flatMap fun datagram =>
    (((datagram.field? "bytes").bind (·.hex?)).elim [] (Outer.split · size)).filterMap fun
      | .sealed packet => some (some packet.kind, packet.destination, packet.source)
      | .retry _ packet => some (none, packet.destination_connection_id, packet.source_connection_id)
      | _ => none

/-- spec 069 FR9, FR21: the connection IDs of a handshake as RFC 9000 draws them in Figure 7, and in Figure 8 with a Retry packet: the client goes on with the ID that the server has chosen, first that of the Retry packet and then that of the first Initial packet, and
the server always with the client's (RFC 9000, 7.3). -/
def ids_of_rfc9000 : Bool :=
  let (s1, s3, c1) := ("first ID".toUTF8, "serving.".toUTF8, "client".toUTF8)
  let own := connected
  let retried := connected [] [yes "retries"]
  let s2 := ((idsIn retried.theirs 6).head?.map (·.2.2)).getD .empty
  let fromClient : List (Option PacketKind × Bytes × Bytes) := [(some .initial, s3, c1), (some .handshake, s3, c1), (some .oneRtt, s3, .empty)]
  let fromServer : List (Option PacketKind × Bytes × Bytes) := [(some .initial, c1, s3), (some .handshake, c1, s3), (some .oneRtt, c1, .empty)]
  (idsIn own.ours 8).take 4 == (some .initial, s1, c1) :: fromClient && (idsIn own.theirs 6).take 3 == fromServer &&
    s2.size == 8 && ![s1, s3].contains s2 &&
    (idsIn retried.ours 8).take 5 == (some .initial, s1, c1) :: (some .initial, s2, c1) :: fromClient && (idsIn retried.theirs 6).take 4 == (none, c1, s2) :: fromServer

#guard ids_of_rfc9000

/-- spec 069 FR9, FR21: an ID that the client has retired is for nobody any more at the server, and all of them are for nobody once the connection is over, which is some time behind its end (RFC 9000, 5.1.1 and 10.2); none of them is given again, for its token comes from the same key (RFC 9000, 10.3.2). -/
def answers_about_ids_that_are_gone : Bool :=
  let (first, chosen) := ("serving.".toUTF8, "first ID".toUTF8)
  let ids (own : Both) : List Bytes := own.server.places.ids.map (·.1)
  let own := connected
  let changed := own.ask false [text "do" "change"]
  let ended := changed.ask true [text "do" "close", number "code" 0]
  let over := ({ ended with now := ended.now + 10000000 }.say true [text "do" "expire"]).2
  (ids own).contains first && (ids own).contains chosen && own.server.places.gone == [] &&
    !(ids changed).contains first && (ids changed).contains chosen && changed.server.places.gone == [first] && (ids changed).length == (ids own).length &&
    ids ended == ids changed && ids over == [] && ended.server.connection.any (·.phase != .over) && over.server.connection.any (·.phase == .over) &&
    (ids changed).all over.server.places.gone.contains && (over.server.places.add first "there".toUTF8 1).isNone &&
    -- Those of another connection stay, whatever becomes of this one.
    [changed, over].all fun own => own.server.connection.any fun connection => (own.server.places.add "others 8".toUTF8 "there".toUTF8 1).any fun both => (both.follow 0 connection).ids.contains ("others 8".toUTF8, 1)

#guard answers_about_ids_that_are_gone

/-- spec 069 FR9, FR21: the next connection goes on with the ticket, its question goes out with the first datagram, and the server has it before its handshake is complete (RFC 9001, 4.6). -/
def answers_about_early_data : Bool :=
  let before := connected
  let own := { before with ours := [], theirs := [], server := { before.server with connection := none } }
  let (hello, own) := own.say false ([yes "again", yes "early"] ++ begins)
  let (_, own) := own.say false [text "do" "open"]
  let (question, own) := own.say false [text "do" "write", number "id" 0, text "bytes" "6869", yes "isEnd"]
  let whole := (own.carry 60 true hello).carry 60 true question
  hello.map kindsIn == [[.initial]] && question.map kindsIn == [[.zeroRtt]] && namesIn whole.ours == ["accepted", "early", "complete", "confirmed", "ticket", "token", "finished"] && (eventsIn whole.ours).contains (.obj [text "is" "early", yes "isTaken"]) &&
    namesIn whole.theirs == ["openable", "accepted", "early", "complete", "ticket", "confirmed", "opened", "readable"]

#guard answers_about_early_data

/-- spec 069 FR9, FR21: a ticket and a token are for the version of their connection only: a client that begins with the other one sends neither, and a server that gets them all the same takes none of both (RFC 9369, 5). The ClientHello says the age of a ticket in milliseconds (RFC 9846, 4.3.11.1). -/
def answers_about_versions_of_tickets : Bool :=
  let speaks (version : Nat) : List (String × Json) := [numbers "speaks" [version, if version = 1 then 0x6b3343cf else 1], number "version" version, yes "again"]
  let before := connected (speaks 1) (speaks 1)
  let before := { before with ours := [], theirs := [], now := 5000000 }
  let isResumed (own : Both) : Bool := own.client.connection.any fun own => match own.handshake.engine with | .client tls => tls.chosen.isSome | _ => false
  let isKnown (own : Both) : Bool := own.client.connection.any (!·.token.isEmpty)
  let (same, other) := (connected (speaks 1) (speaks 1) before, connected (speaks 0x6b3343cf) (speaks 0x6b3343cf) before)
  -- The same with a ticket and a token that the client has under the wrong version.
  let lies := { before with client := { before.client with memory := { before.client.memory with tickets := before.client.memory.tickets.map ({ · with version := 0x6b3343cf }), tokens := before.client.memory.tokens.map ({ · with version := 0x6b3343cf }) } } }
  let refused := connected (speaks 0x6b3343cf) (yes "retries" :: speaks 0x6b3343cf) lies
  let ages := before.client.memory.tickets.map fun one => one.ticket.obfuscatedAge (one.age 5001000)
  let sent := match same.client.connection.map (·.handshake.engine) with | some (.client tls) => tls.psks.map fun (ticket, age) => ticket.obfuscatedAge age | _ => []
  before.client.memory.tickets.length == 1 && isResumed same && isKnown same && sent == ages && ages.all (· ≠ 0) && !isResumed other && !isKnown other && !isResumed refused && refused.client.connection.any (·.retrySource.isSome)

#guard answers_about_versions_of_tickets

/-- spec 069 FR9, FR21: a client goes on with its ticket whenever the clocks began, and for 7 days at most behind the handshake in which its keys began (RFC 9846, 4.7.1). -/
def answers_about_tickets_by_the_clock : Bool :=
  [1000000, 1798761600000000].all fun began =>
    let before := connected (own := { now := began })
    let isResumed (later : Nat) : Bool := (connected [yes "again"] [yes "again"] { before with now := began + later }).client.connection.any fun own => match own.handshake.engine with | .client tls => tls.chosen.isSome | _ => false
    before.client.memory.tickets.length == 1 && isResumed 1000000 && !isResumed (605000 * 1000000)

#guard answers_about_tickets_by_the_clock

/-- spec 069 FR9, FR21: a client goes over another path, and its server follows; before the handshake is done it may not (RFC 9000, 9). -/
def answers_about_paths : Bool :=
  let own := connected
  let moved := ((own.ask false [text "do" "move", number "path" 1, yes "isGoal"]).ask false [text "do" "ping"]).ask false [text "do" "about"]
  let tooEarly := (({} : Both).ask false begins).ask false [text "do" "move", number "path" 1]
  (namesIn moved.ours).contains "moved" && (namesIn moved.theirs).contains "moved" && last moved.ours "path" == some (ofNat 1) && last tooEarly.ours "error" == some (.str "mayNotMove")

#guard answers_about_paths

/-- spec 069 FR9, FR21: both ends can be told what an endpoint may choose, each by its name; a name that nobody knows is refused (RFC 9000, 17.4, 13.2 and 21.4). -/
def answers_about_choices : Bool :=
  let choices (all : List (String × Json)) : List (String × Json) := [("choices", .obj all)]
  let own := let few := choices [number "every" 1, number "skipsOneIn" 0, ("spins", .bool false), ("hurries", .bool false), number "most" 2]; connected few few
  let asked := (own.ask false [text "do" "about"]).ask true [text "do" "about"]
  let refused (fields : List (String × Json)) : Bool := (askQuicConnection {} (.obj (choices [number "odd" 1] ++ fields))) matches .error _
  own.client.connection.any (fun own => own.choices.acks.every == 1 && own.choices.skipsOneIn == 0 && !own.choices.paths.spins && !own.choices.hurries && own.theirs.all.length == 2) &&
    own.server.connection.any (fun own => own.choices.acks.every == 1 && !own.choices.paths.spins) && last asked.ours "protocol" == some (.str "h3") && last asked.ours "suite" == last asked.theirs "suite" &&
    last asked.theirs "isResumed" == some (.bool false) && refused begins && refused serves

#guard answers_about_choices

/-- spec 069 FR9, FR21: an end that `shows` says what is in each datagram, as the text has it, and one that doesn't says nothing of it. -/
def answers_that_show_datagrams : Bool :=
  let shown (said : List Json) : List (List String) := (said.flatMap fun one => ((one.field? "shown").bind (·.arr?)).getD []).filterMap fun one => (one.arr?).map (·.filterMap Json.str?)
  let own := (connected [yes "shows"] [yes "shows"]).ask false [text "do" "close", number "code" 7, yes "isApplications"]
  let (ours, theirs) := (shown own.ours, shown own.theirs)
  let begins (lines : List (List String)) (place : Nat) (way : String) (packets : List String) : Bool :=
    lines[place]?.any fun line => line.head? == some way && line.length = packets.length + 1 && ((line.drop 1).zip packets).all fun (packet, start) => start.isPrefixOf packet
  begins ours 0 "out" ["Initial 0: CRYPTO 0+"] && begins theirs 0 "in" ["Initial 0: CRYPTO 0+"] && begins theirs 1 "out" ["Initial 0: ACK 0 after 0, CRYPTO 0+90", "Handshake 0: CRYPTO 0+"] &&
    begins ours 1 "in" ["Initial 0: ACK 0 after 0, CRYPTO 0+90", "Handshake of "] && ours.getLast? == some ["out", "1-RTT 3: CONNECTION_CLOSE 7 of the application"] && theirs.getLast? == some ["in", "1-RTT 3: CONNECTION_CLOSE 7 of the application"] &&
    (shown (connected).ours).isEmpty

#guard answers_that_show_datagrams

end Net.Run.QuicConnectionTest
