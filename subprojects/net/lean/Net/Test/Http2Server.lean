import Net.Http.Http2Server
import Net.Test.Http2

/-!
# Tests of HTTP/2's server

The client of this library and the server speak with each other, and a client that breaks the rules gets what its section says.
-/

namespace Net.Test.Http2Server

open Net.Http Net.Http2 Net.Test.Http2

/-- A server behind the beginning of a client, whose settings these are. -/
def served (theirs : List Setting := []) (choices : Choices := {}) (ours : List Setting := []) (serving : Serving := {}) : Server :=
  let own := ((Server.start choices ours serving).map (·.1)).get!
  (own.received (preface ++ bytes [.settings { setting := theirs }, .settings { ack_flag := true, setting := [] }])).1.1

/-- What a server does with frames: the server behind them, what goes out, and the events. -/
def got (own : Server) (frames : List Frame) : Server × List Frame × List String :=
  let ((own, out, events), _) := own.received (bytes frames)
  (own, out, events.map short)

/-- What goes out, in short: errors of the connection as 1000 and their code with the last stream, those of a stream with its number, and heads
with 9000 and their stream. -/
def codes (frames : List Frame) : List (Nat × Nat) :=
  frames.filterMap fun
    | .goaway frame => some (1000 + frame.error_code, frame.last_stream_id)
    | .rst_stream frame => some (frame.stream_identifier, frame.error_code)
    | .headers frame => some (9000, frame.stream_identifier)
    | _ => none

def answered (own : Server) (frames : List Frame) : List (Nat × Nat) := codes (got own frames).2.1

/-- A request as a frame. -/
def get (id : Nat := 1) (isEnd : Bool := true) (more : List (String × String) := []) (method : String := "GET") : Frame :=
  head ([(":method", method), (":scheme", "https"), (":authority", "example.org"), (":path", "/a")] ++ more) isEnd id

/-- spec 069 FR8: what a server says when it ends a connection (RFC 9113, 6.8), with a last stream of the client that it still takes; and how it
skips streams of its own (RFC 9113, 5.1.1). -/
def ends_that_a_server_says : Bool :=
  let own := (got served [get 1, get 3]).1
  let said (step : Option (Server × List Frame)) : Option (Nat × Nat × Nat × Bool) := step.bind fun (own, frames) => match frames with
    | [.goaway frame] => some (frame.last_stream_id, frame.error_code, frame.additional_debug_data.size, own.own.isClosed)
    | _ => none
  said (own.tellEnd 0) == some (3, 0, 0, false) && said (own.tellEnd 11 "why".toUTF8 (some (2 ^ 31 - 1))) == some (2 ^ 31 - 1, 11, 3, true) &&
    said (own.tellEnd 0 .empty (some 1)) == some (3, 0, 0, false) && (own.tellEnd 0 .empty (some 4)).isNone &&
  said (own.announceEnd.bind fun (own, _) => own.tellEnd 0 .empty (some 5)) == some (5, 0, 0, false) &&
  ((own.tellEnd 0 .empty (some 5)).map fun (own, _) => (got own [get 5, get 7]).2.2) == some ["GET /a", "done"] &&
  (own.skipTo 3).isNone && (own.skipTo 0).isNone && ((own.skipTo 8).map (·.own.lastPromised)) == some 6 &&
    ((own.skipTo 8).bind (·.skipTo 6)).isNone

#guard ends_that_a_server_says

/-- spec 069 FR8: a server can choose too that an error of a stream ends the connection (RFC 9113, 5.4.1): a request too many, of which nobody has
heard, and one that is wrong. -/
def errors_of_streams_can_end_a_server : Bool :=
  let strict (ours : List Setting) := served [] { endsForStreams := true } ours
  let one := strict [{ identifier := SettingId.MAX_CONCURRENT_STREAMS, value := 1 }]
  answered one [get 1 false, get 3] == [(1007, 3)] && (got one [get 1 false, get 3]).2.2 == ["GET /a", "failed 7"] &&
    answered (strict []) [get 1 false [("A", "b")]] == [(1001, 1)]

#guard errors_of_streams_can_end_a_server

/-- A response of the server, with its fields written plainly. -/
def respond (own : Server) (id status : Nat) (isEnd : Bool) (fields : List (String × String) := []) : Option (Server × List Frame) :=
  own.respond id status (fields.map fun (name, value) => field name value) isEnd (plain ((":status", toString status) :: fields))

/-- spec 069 FR2, FR8: a client and a server of this library with each other: the request of RFC 9113, 8.8.3 with its content, answered as 8.8.5
shows, with an interim response before the final one, content, and a trailer; then both end the connection. -/
def client_and_server : Bool :=
  let run : Option (List String × List String × Bool) := do
    let (server, first) ← Server.start {} Server.settings
    let (client, hello) ← Connection.start {} []
    let ((client, out, _), _) := client.received (fun _ => true) first
    let (client, id, asking) ← asked client "POST" "https://example.org/resource" [("Content-Length", "123")] true
    let (client, data) ← client.sendData id ⟨Array.replicate 123 0x78⟩ true
    let ((server, answer, events), rest) := server.received (hello ++ bytes (out ++ asking ++ data))
    let (server, a) ← respond server id 100 false [("extension-field", "bar")]
    let (server, b) ← respond server id 200 false [("content-type", "image/jpeg"), ("trailer", "Foo")]
    let (server, c) ← server.sendData id ⟨Array.replicate 123 0x79⟩ false
    let (server, d) ← server.sendTrailers id { trailers := ["Foo"] } [field "Foo" "bar"] (plain [("foo", "bar")])
    let ((client, _, seen), _) := client.received (fun _ => true) (bytes (answer ++ a ++ b ++ c ++ d))
    let (server, _) := server.leave
    return (events.map short, seen.map short, rest.isEmpty && server.isDone && !client.isClosed &&
      client.streams.all (·.state = .closed))
  run == some (["room", "settings", "acknowledged", "POST /resource", "content 123", "done"],
    ["acknowledged", "100 1", "200 content-type, trailer", "content 123", "trailers foo", "done"], true)

#guard client_and_server

/-- spec 069 FR1, FR8: how a connection begins (RFC 9113, 3.4 and 6.5.2): the first frame of a server is its `SETTINGS`, which never says that it
takes pushes; the 24 bytes of a client can come one by one, a wrong one among them is an error at once, and behind them comes a `SETTINGS`. -/
def beginning_of_a_server : Bool :=
  let push (value : Nat) : List Setting := [{ identifier := SettingId.ENABLE_PUSH, value }]
  let own := ((Server.start {} []).map (·.1)).get!
  let all := preface ++ bytes [.settings { setting := push 1 }, get]
  let slowly := all.toList.foldl (fun (now : Server × List Event × Bytes) b =>
    let ((own, _, events), rest) := now.1.received (now.2.2.push b)
    (own, now.2.1 ++ events, rest)) (own, [], .empty)
  let wrong (text : String) : List (Nat × Nat) := codes (own.received text.toUTF8).1.2.1
  (Server.start {} []).map (·.2) == some ⟨#[0, 0, 0, 4, 0, 0, 0, 0, 0]⟩ &&
    (Server.start {} (push 1)).isNone && (Server.start {} (push 0)).isSome &&
  slowly.2.1.map short == ["room", "settings", "GET /a", "done"] && slowly.1.own.peer.enablePush &&
    slowly.1 == (own.received all).1.1 &&
  wrong "GET / HTTP/1.1\r\n\r\n" == [(1001, 0)] && wrong "PRI *" == [] && wrong "PRX" == [(1001, 0)] &&
  codes (own.received (preface ++ bytes [get])).1.2.1 == [(1001, 0)] &&
    answered served [.settings { setting := push 2 }] == [(1001, 0)] &&
  -- What a client says of the extended `CONNECT` has no impact (RFC 8441, 3).
  answered served ([1, 0, 2].map fun value => .settings { setting := [{ identifier := SettingId.ENABLE_CONNECT_PROTOCOL, value }] }) == [] &&
  (served.changeSettings (push 1)).isNone && (served.changeSettings (push 0)).isSome

#guard beginning_of_a_server

/-- spec 069 FR1, FR8: what a server answers to a request that is wrong: 400 with the error of the stream (RFC 9113, 8.1.1 and 8.2.1), 431 for a
head that is too large (RFC 9113, 10.5.1), and nothing but the error for what comes behind the head. When the request is over, so is the stream
with the answer. -/
def wrong_requests : Bool :=
  let own := served
  let fields (own : Server) (frames : List Frame) : Option (List (String × String) × Bool) :=
    shown ((got own frames).2.1.filter fun | .headers _ => true | _ => false)
  let small := served [] {} [{ identifier := SettingId.MAX_HEADER_LIST_SIZE, value := 200 }]
  let part : Frame := .headers { stream_identifier := 1, field_block_fragment := block [(":method", "GET")], end_stream_flag := true }
  -- An upper-case name, no `:path`, a length that is none, a field of a connection, and two sites.
  [get 1 false [("A", "b")], head [(":method", "GET"), (":scheme", "https"), (":authority", "a")], get 1 false [("content-length", "x")],
    get 1 false [("connection", "close")], get 1 false [("host", "example.com")],
    get 1 false [("host", "example.org:80")], get 1 false [("host", "example.org:x")], get 1 false [("host", "u@example.org")]].all (fun frame =>
      answered own [frame] == [(9000, 1), (1, 1)] && fields own [frame] == some ([(":status", "400")], true) &&
        (got own [frame]).2.2 == []) &&
  -- Behind an answer that ended the stream too, data are an error of a stream that is closed (6.1).
  answered own [get 1 true [("A", "b")]] == [(9000, 1)] && answered own [get 1 true [("A", "b")], data 1] == [(9000, 1), (1, 5)] &&
    answered own [get 1 false [("A", "b")], data 1] == [(9000, 1), (1, 1)] &&
    answered own [part, .continuation { stream_identifier := 1, field_block_fragment := .empty, end_headers_flag := true }] == [(9000, 1)] &&
  answered small [get 1 false [("a", String.ofList (List.replicate 200 'x'))]] == [(9000, 1), (1, 0)] &&
    fields small [get 1 false [("a", String.ofList (List.replicate 200 'x'))]] == some ([(":status", "431")], true) &&
  -- The same site in other words, and one that no length counts for.
  [("host", "EXAMPLE.org"), ("host", "example.org:443"), ("host", "ex%61mple.org")].all (fun one =>
    (got own [get 1 true [one]]).2.2 == ["GET /a", "done"]) &&
  -- Content that is not as long as its field says, and trailers with a pseudo-header field or without an end.
  answered own [get 1 false [("content-length", "3")] "POST", data 2 true] == [(1, 1)] &&
    answered own [get 1 false [("content-length", "3")] "POST", data 4] == [(1, 1)] &&
    answered own [get 1 true [("content-length", "3")] "POST"] == [(9000, 1)] &&
    answered own [get 1 false, head [(":path", "/")] true] == [(1, 1)] && answered own [get 1 false, head [("a", "b")]] == [(1, 1)] &&
    (got own [get 1 false [] "POST", data 2, head [("a", "b")] true]).2.2 == ["POST /a", "content 2", "trailers a", "done"]

#guard wrong_requests

/-- spec 069 FR1, FR8: what a client must not do (RFC 9113, 5.1.1, 5.1.2, 6.6 and 8.4): open an even stream or one below the last, promise
anything, or have more streams than it may, where the one too many can be sent again and its fields count for the table. -/
def clients_that_break_rules : Bool :=
  let own := served
  let one := served [] {} [{ identifier := SettingId.MAX_CONCURRENT_STREAMS, value := 1 }]
  let kept : Frame := .headers {
    stream_identifier := 3, end_headers_flag := true
    field_block_fragment := Hpack.encode [.literal .incremental (.literal { bytes := "a".toUTF8 }) { bytes := "b".toUTF8 }] }
  let (full, out, events) := got one [get 1 false, kept]
  answered own [get 2] == [(1001, 0)] && answered own [get 5, get 3] == [(1001, 5)] && answered own [get 1, get 1] == [(1, 5)] &&
    answered own [data 1] == [(1001, 0)] && answered own [get 1 false, promise 1 2] == [(1001, 1)] &&
  codes out == [(3, 7)] && events == ["GET /a"] && full.own.decoder.entries.length = 1 && !full.own.isClosed &&
    -- With room for one again, the next one is taken.
    (got (got full [data 0 true]).1 [get 5]).2.2 == [] &&
    ((respond (got full [data 0 true]).1 1 204 true).map fun (own, _) => (got own [get 5]).2.2) == some ["GET /a", "done"]

#guard clients_that_break_rules

/-- spec 069 FR8: a server takes a request also when its client has sent as many frames that bring nothing as it may (RFC 9113, 10.5), and one
such frame more ends the connection. -/
def limits_of_a_server : Bool :=
  let ping : Frame := .ping { opaque_data := ⟨Array.replicate 8 0⟩ }
  let update : Frame := .priority_update { stream_identifier := 0, prioritized_stream_id := 3, priority_field_value := .empty }
  -- The first `SETTINGS` of the client is one of them.
  let (own, _, _) := got (served [] { mostIdle := 3 }) [ping, ping]
  (got own [get, get 3]).2.2 == ["GET /a", "done", "GET /a", "done"] &&
    [ping, update, .rst_stream { stream_identifier := 1, error_code := 8 }].all fun frame => answered own [get, frame] == [(1011, 1)]

#guard limits_of_a_server

/-- spec 069 FR8, FR22: what a server chooses where the texts leave it open (RFC 9113, 5.1.2, 8.1.1 and 10.5.1; RFC 9218, 7), each by itself. -/
def choices_of_a_server : Bool :=
  let one : List Setting := [{ identifier := SettingId.MAX_CONCURRENT_STREAMS, value := 1 }]
  let small : List Setting := [{ identifier := SettingId.MAX_HEADER_LIST_SIZE, value := 200 }]
  let update : Frame := .priority_update { stream_identifier := 0, prioritized_stream_id := 1, priority_field_value := "u=".toUTF8 }
  let long := get 1 false [("a", String.ofList (List.replicate 200 'x'))]
  let silent (ours : List Setting) : Server := served [] {} ours { answersFaults := false }
  let strict (ours : List Setting) : Server := served [] { mostFields := some 200 } ours { answersFaults := false }
  answered (silent []) [get 1 false [("A", "b")]] == [(1, 1)] && answered (silent []) [get 1 true [("A", "b")]] == [(1, 1)] &&
    answered (silent small) [long] == [(1, 8)] && (got (silent small) [long]).2.2 == [] &&
    -- A limit that nobody was told, and one below what was told (RFC 9113, 6.5.2).
    answered (strict []) [long] == [(1, 8)] && answered (silent []) [long] == [] && answered (strict []) [get 1 false] == [] &&
    answered (strict [{ identifier := SettingId.MAX_HEADER_LIST_SIZE, value := 1000 }]) [long] == [(1, 8)] &&
    -- The list of `get 1 false` has 178 bytes as it is counted there, and one that is just as large as the limit is none too many.
    (let limited (n : Nat) : Server := served [] { mostFields := some n } [] { answersFaults := false }
     answered (limited 178) [get 1 false] == [] && answered (limited 177) [get 1 false] == [(1, 8)]) &&
  answered (served [] {} one) [get 1 false, get 3] == [(3, 7)] &&
    answered (served [] {} one { letsRetry := false }) [get 1 false, get 3] == [(3, 1)] &&
  answered served [update] == [(1001, 0)] && answered (served [] {} [] { endsForPriorities := false }) [update] == []

#guard choices_of_a_server

/-- spec 069 FR8: what a server may answer (RFC 9113, 8.1 and 8.1.1; RFC 9110, 8.6 and 15.3.6): interim responses that do not end the stream and
one final response, also before the request is whole; no content for 204, 205, 304 and `HEAD`, no length where there can be none, no 101, no field of
a connection, and nothing on a stream that is over. -/
def responses_of_a_server : Bool :=
  let own := (got served [get 1 false, get 3 true [] "HEAD"]).1
  let isSent (id status : Nat) (isEnd : Bool) (fields : List (String × String) := []) : Bool := (respond own id status isEnd fields).isSome
  isSent 1 103 false && !isSent 1 103 true && !isSent 1 101 false && !isSent 1 99 false && !isSent 5 200 true &&
    isSent 1 200 false && isSent 1 200 true && [204, 205, 304].all (fun status => !isSent 1 status false && isSent 1 status true) &&
    !isSent 3 200 false && isSent 3 200 true [("content-length", "5")] && !isSent 1 204 true [("content-length", "0")] &&
      isSent 1 304 true [("content-length", "5")] && !isSent 1 103 false [("content-length", "5")] &&
    !isSent 1 200 true [("location", "a"), ("location", "b")] && isSent 1 200 true [("set-cookie", "a=b"), ("set-cookie", "c=d")] &&
    isSent 1 599 true && !isSent 1 600 true && !isSent 1 999 true &&
  -- Two final ones, content before the head, and content behind the end.
  ((respond own 1 200 false).bind fun (own, _) => respond own 1 200 false).isNone &&
    (own.sendData 1 "a".toUTF8 false).isNone && (own.sendTrailers 1 { trailers := ["a"] } [field "a" "b"] (plain [("a", "b")])).isNone &&
    ((respond own 1 200 true).bind fun (own, _) => own.sendData 1 "a".toUTF8 false).isNone &&
  -- `Connection` stays away, as it does from a request.
  (((own.respond 1 200 [field "Connection" "close", field "A" "b"] true (plain [(":status", "200"), ("a", "b")])).bind fun (_, frames) =>
    shown frames) == some ([(":status", "200"), ("a", "b")], true)) &&
  -- The rest of a request is not wanted (8.1), and a stream that somebody has got is not refused any more (8.7).
  (own.abort 1 7).isNone && ((own.abort 1 8).map fun (_, frames) => codes frames) == some [(1, 8)] &&
    ((respond own 1 200 true).bind fun (own, _) => (own.abort 1 0).map fun (_, frames) => codes frames) == some [(1, 0)] &&
  -- What a client has reset nobody answers.
  (got own [.rst_stream { stream_identifier := 1, error_code := 8 }]).2.2 == ["reset 1 8 false"] &&
    (respond (got own [.rst_stream { stream_identifier := 1, error_code := 8 }]).1 1 200 true).isNone

#guard responses_of_a_server

/-- spec 069 FR8: tunnels at a server (RFC 9113, 8.5; RFC 8441, 3 and 4): one to a host, and one to a service only when the server has said that it
takes them; behind its answer only data go both ways. -/
def tunnels_of_a_server : Bool :=
  let connect := head [(":method", "CONNECT"), (":authority", "a.test:80")]
  let extended := head [(":method", "CONNECT"), (":protocol", "websocket"), (":scheme", "https"), (":authority", "a.test"), (":path", "/chat")]
  let takes := served [] {} [{ identifier := SettingId.ENABLE_CONNECT_PROTOCOL, value := 1 }]
  let tunnel (own : Server) (frame : Frame) : Option Tunnel :=
    ((own.received (bytes [frame])).1.2.2.findSome? fun
      | .part _ (.request head) => some head
      | _ => none).bind (·.tunnel?)
  let with_ (host : String) : Frame := head [(":method", "CONNECT"), (":authority", "a.test:80"), ("host", host)]
  ["a.test", "a.test:80", "A.test"].all (fun host => (tunnel served (with_ host)).isSome) &&
    ["b.test", "a.test:81"].all (fun host => answered served [with_ host] == [(9000, 1), (1, 1)]) &&
  tunnel served connect == some (.host "a.test:80".toUTF8) && tunnel takes extended == some (.service "websocket".toUTF8) &&
    tunnel served get == none && answered served [extended] == [(9000, 1), (1, 1)] &&
  ((respond (got served [connect]).1 1 200 false).any fun (own, _) =>
    let (own, out, events) := got own [data 5, data 0 true]
    out == [] && events == ["content 5", "done"] && (own.sendData 1 "ab".toUTF8 false).isSome && (own.closeTunnel 1).isSome &&
      (own.sendTrailers 1 { trailers := ["a"] } [field "a" "b"] (plain [("a", "b")])).isNone) &&
  answered (got served [connect]).1 [head [("a", "b")] true] == [(1, 1)] &&
    (respond (got served [connect]).1 1 200 false [("content-length", "5")]).isNone

#guard tunnels_of_a_server

/-- spec 069 FR8: requests that a server makes (RFC 9113, 6.6, 8.4, 8.4.1 and 8.4.2): only for a client that takes them, on a stream of its own that
is open, safe and cacheable ones; their streams are 2, 4 and so on, and only so many of them are active as the client allows. A client of this
library takes them. -/
def pushes_of_a_server : Bool :=
  let make (own : Server) (on : Nat) (method : String := "GET") (isMine : Bool := true) : Option (Server × Nat × List Frame) := do
    let head ← Head.of method.toUTF8 (Uri.parse "https://example.org/b.css".toUTF8) false []
    own.promise (fun _ => isMine) on head (plain (head.fields.map fun own => (String.fromUTF8! own.name, String.fromUTF8! own.value)))
  let open' := (got served [get 1 false]).1
  let none' := (got (served [{ identifier := SettingId.ENABLE_PUSH, value := 0 }]) [get 1 false]).1
  let one := (got (served [{ identifier := SettingId.MAX_CONCURRENT_STREAMS, value := 1 }]) [get 1 false]).1
  let numbers := (make open' 1).bind fun (own, a, _) => (make own 1).map fun (_, b, _) => (a, b)
  let whole : Option (List String) := do
    let (server, id, promised) ← make (got served [get]).1 1
    let (server, a) ← respond server id 200 false
    let (_, b) ← server.sendData id "abc".toUTF8 true
    let client := open_ (begun [] { takesPushes := true })
    return ((client.received (fun _ => true) (bytes (promised ++ a ++ b))).1.2.2).map short
  numbers == some (2, 4) && whole == some ["promised 2 on 1 /b.css", "200 ", "content 3", "done"] &&
    (make none' 1).isNone && (make open' 1 "POST").isNone && (make open' 1 "PUT").isNone && (make open' 1 "GET" false).isNone &&
      (make open' 3).isNone && (make open' 2).isNone &&
    ((respond open' 1 200 true).bind fun (own, _) => make own 1).isNone &&
    (make (got open' [.goaway { last_stream_id := 0, error_code := 0, additional_debug_data := .empty }]).1 1).isNone &&
  (((make one 1).bind fun (own, _, _) => make own 1).bind fun (own, _, _) => respond own 2 200 false).any (fun (own, _) =>
    (respond own 4 200 false).isNone && ((own.sendData 2 .empty true).bind fun (own, _) => respond own 4 200 false).isSome) &&
  -- A promise in several frames, for a client that takes no larger ones.
  (Server.promiseFrames 1 2 10 ⟨Array.replicate 20 1⟩).map (fun
    | .push_promise frame => (frame.field_block_fragment.size, frame.end_headers_flag)
    | .continuation frame => (frame.field_block_fragment.size, frame.end_headers_flag)
    | _ => (0, false)) == [(6, false), (10, false), (4, true)]

#guard pushes_of_a_server

/-- spec 069 FR8: the end of a connection (RFC 9113, 6.8): in two steps for a server, with 2^31-1 first and then the last stream that it has
taken; what comes behind that is passed over, but for the windows and the table; and pushed streams that a client has not looked at are gone. -/
def ends_of_a_server : Bool :=
  let own := (got served [get 1 false]).1
  let last (out : List Frame) : List Nat := out.filterMap fun | .goaway frame => some frame.last_stream_id | _ => none
  let settled := own.announceEnd.map fun (own, out) =>
    let isDone := (served.announceEnd.map (·.1.isDone)).getD true || !served.leave.1.isDone
    let (own, _, events) := got own [get 3 false]
    let (own, more) := own.leave
    let (own, silent, others) := got own [get 5, data 7 false 5, data 3 true 1]
    (last out ++ last more, events, silent.length, others, own.own.receiveWindow, own.own.isClosed || isDone, own.announceEnd.isNone)
  settled == some ([2 ^ 31 - 1, 3], ["GET /a"], 0, ["unread 7", "content 3", "done"], 65525, false, true) &&
  -- An error behind the end names no more than was said.
  answered own.leave.1 [get 3, .ping { opaque_data := ⟨Array.replicate 8 0⟩ }, get 2] == [(1001, 1)] &&
  (do
    let head ← Head.of "GET".toUTF8 (Uri.parse "https://example.org/b".toUTF8) false []
    let (own, _, _) ← own.promise (fun _ => true) 1 head (plain (head.fields.map fun own =>
      (String.fromUTF8! own.name, String.fromUTF8! own.value)))
    -- Our own end says nothing of the streams that we have opened.
    let (left, _) := own.leave
    let more := (got left [.window_update { stream_identifier := 2, window_size_increment := 5 }]).1
    let gone := got own [.goaway { last_stream_id := 0, error_code := 0, additional_debug_data := .empty }]
    -- A client sends nothing on them (5.1).
    let isError := [data 1 true 2, Http2.head [("a", "b")] true 2].all fun frame => answered left [frame] == [(1001, 1)]
    return isError && (more.own.stream? 2).any (·.sendWindow = 65540) && gone.2.2 == ["reset 2 7 true", "leaving 0"] &&
      (gone.1.own.stream? 1).any (·.state = .open)) == some true

#guard ends_of_a_server

/-- spec 069 FR8: what a client says of priorities (RFC 9218, 4, 7 and 7.1): the last frame counts before the field, also one that came before its
stream; none for stream 0, for a pushed stream that nobody promised, for more streams than may be there, or with a value that is none. -/
def priorities_at_a_server : Bool :=
  let update (id : Nat) (value : String) : Frame :=
    .priority_update { stream_identifier := 0, prioritized_stream_id := id, priority_field_value := value.toUTF8 }
  let of (frames : List Frame) (id : Nat) : Option Priority :=
    let ((own, _, events), _) := served.received (bytes frames)
    events.findSome? fun
      | .part other (.request head) => if other = id then some (own.priorityOf id head) else none
      | _ => none
  let one := served [] {} [{ identifier := SettingId.MAX_CONCURRENT_STREAMS, value := 1 }]
  of [get] 1 == some {} && of [get 1 true [("priority", "u=1, i")]] 1 == some { urgency := 1, isIncremental := true } &&
    of [update 1 "u=7", update 1 "u=0", get 1 true [("priority", "u=1")]] 1 == some { urgency := 0 } &&
    of [get 1 true [("priority", "u=1")], update 1 ""] 1 == some {} && of [get 1 true [("priority", "u=")]] 1 == some {} &&
  (got served [get, update 1 "u=5"]).2.2 == ["GET /a", "done", "prioritized 1 u=5"] &&
  answered served [update 0 ""] == [(1001, 0)] && answered served [update 2 ""] == [(1001, 0)] && answered served [update 1 "u="] == [(1001, 0)] &&
    answered one [update 1 "", update 1 "u=1"] == [] && answered one [update 1 "", update 3 ""] == [(1001, 0)] &&
      answered one [get 1 false, update 3 ""] == [(1001, 1)] &&
  -- On a stream that is over it says nothing.
  (got served [get 3, update 1 "u=1"]).2.2 == ["GET /a", "done"]

#guard priorities_at_a_server

/-- spec 069 FR8: the windows of a server are kept as a client's are (RFC 9113, 6.9.1 and 6.9.2): content waits for room, and a new first window of
the client changes them. -/
def windows_of_a_server : Bool :=
  let own := (got (served [{ identifier := SettingId.INITIAL_WINDOW_SIZE, value := 10 }]) [get]).1
  (respond own 1 200 false).any fun (own, _) => (own.sendData 1 "0123456789".toUTF8 false).any fun (own, _) =>
    own.room 1 = 0 && (own.sendData 1 "x".toUTF8 true).isNone && (own.sendData 1 .empty true).isSome &&
      ((got own [.settings { setting := [{ identifier := SettingId.INITIAL_WINDOW_SIZE, value := 12 }] }]).1.room 1 = 2) &&
      ((got own [.window_update { stream_identifier := 1, window_size_increment := 3 }]).1.room 1 = 3) &&
      answered own [.window_update { stream_identifier := 1, window_size_increment := 0 }] == [(1, 1)]

#guard windows_of_a_server

/-- spec 069 FR8, FR10: a server of HTTP/2 asks for no certificate behind the handshake, and nobody begins another one (RFC 9113, 9.2.1 and 9.2.3). -/
def handshakes_below_a_server : Bool :=
  !TlsEvent.renegotiation.isAllowed && !TlsEvent.certificateRequest.isAllowed && TlsEvent.other.isAllowed

#guard handshakes_below_a_server

end Net.Test.Http2Server
