import Compression.Bytes
import Net.Http.Cache
import Net.Http.Http2Connection
import Net.Profile.Node

/-!
# Tests of HTTP/2

The messages that RFC 9113, 8.8, RFC 8441, 5.1 and RFC 9218, 4 show, as frames on a connection; and one connection from its
first byte to its last one, with a peer that sends bytes.
-/

namespace Net.Test.Http2

open Net.Http Net.Http2

/-- Fields that are written plainly, each as a literal that no table keeps. -/
def plain (fields : List (String × String)) : List Hpack.Representation :=
  fields.map fun (name, value) => .literal .without (.literal { bytes := name.toUTF8 }) { bytes := value.toUTF8 }

/-- A field block of a peer. -/
def block (fields : List (String × String)) : Bytes :=
  Hpack.encode (plain fields)

/-- The bytes of frames. -/
def bytes (frames : List Frame) : Bytes :=
  join .empty (frames.map fun frame => ((Frame.codec.write frame).toOption).getD .empty)

/-- A connection behind its beginning, with these settings of the peer. -/
def begun (settings : List Setting := []) (choices : Choices := {}) (ours : List Setting := []) : Connection :=
  match Connection.start choices ours with
  | none => {}
  | some (own, _) => ((own.received (fun _ =>
      true) (bytes [.settings { setting := settings }, .settings { ack_flag := true, setting := [] }])).1).1

/-- The connection behind a request for an address, with the number of its stream and its frames. -/
def asked (own : Connection) (method uri : String) (headers : List (String × String)) (hasContent : Bool :=
  false) (protocol : Option String := none) :
    Option (Connection × Nat × List Frame) := do
  let head ← Head.of method.toUTF8 (Uri.parse uri.toUTF8) false (headers.map fun (name, value) =>
    field name value) (protocol.map String.toUTF8)
  own.request head hasContent (plain ((splitCookies head.fields).map fun own =>
    (String.fromUTF8! own.name, String.fromUTF8! own.value)))

/-- The fields that the frames of a request have, as text, and whether their stream ends there. -/
def shown (frames : List Frame) : Option (List (String × String) × Bool) :=
  let fragment := join .empty (frames.map fun
    | .headers frame => frame.field_block_fragment
    | .continuation frame => frame.field_block_fragment
    | _ => .empty)
  match frames, Hpack.decode {} 4096 {} fragment with
  | .headers first :: _, .ok (_, fields) =>
      some (fields.map fun own => (String.fromUTF8! own.name, String.fromUTF8! own.value), first.end_stream_flag)
  | _, _ => none

/-- spec 069 FR2, FR8: the requests that RFC 9113 shows in 8.8.1 and 8.8.3, with the same fields but for `host`, which
`:authority` says. -/
def requests_of_rfc9113 : Bool :=
  let own := begun
  let get := (asked own "GET" "https://example.org/resource" [("Accept", "image/jpeg")]).bind fun (_, _, frames) => shown frames
  let post := (asked own "POST" "https://example.org/resource" [("Content-Type", "image/jpeg"),
    ("Content-Length", "123")] true).bind fun (_, _, frames) => shown frames
  get == some ([(":method", "GET"), (":scheme", "https"), (":authority", "example.org"), (":path", "/resource"),
    ("accept", "image/jpeg")], true) &&
  post == some ([(":method", "POST"), (":scheme", "https"), (":authority", "example.org"), (":path", "/resource"),
    ("content-type", "image/jpeg"), ("content-length", "123")], false)

#guard requests_of_rfc9113

/-- spec 069 FR2, FR8: `Cookie` in one line and in three, as RFC 9113, 8.2.3 shows. -/
def cookies_of_rfc9113 : Bool :=
  let one := [field "cookie" "a=b; c=d; e=f"]
  let three := [field "cookie" "a=b", field "cookie" "c=d", field "cookie" "e=f"]
  splitCookies one == three && joinCookies three == one

#guard cookies_of_rfc9113

/-- What the events on a stream say, in short. -/
def short : Event → String
  | .part _ (.request head) => s!"{String.fromUTF8! head.method} {String.fromUTF8! (head.path.getD .empty)}"
  | .part _ (.interim status fields) => s!"{status} {fields.length}"
  | .part _ (.final status fields) => s!"{status} {", ".intercalate (fields.map fun own => String.fromUTF8! own.name)}"
  | .part _ (.content bytes) => s!"content {bytes.size}"
  | .part _ (.trailers fields) => s!"trailers {", ".intercalate (fields.map fun own => String.fromUTF8! own.name)}"
  | .done _ => "done"
  | .reset id code canRetry => s!"reset {id} {code} {canRetry}"
  | .promised id on head => s!"promised {id} on {on} {String.fromUTF8! (head.path.getD .empty)}"
  | .failed code => s!"failed {code}"
  | .leaving code last debug => s!"leaving {code}" ++ (if last = 2 ^ 31 - 1 || last = 0 then "" else s!" up to {last}") ++
      if debug.size = 0 then "" else s!": {String.fromUTF8! debug}"
  | .prioritized id priority => s!"prioritized {id} {String.fromUTF8! priority.write}"
  | .pong _ => "pong"
  | .ping data => s!"ping {String.fromUTF8! data}"
  | .sensitive id names => s!"sensitive on {id}: {", ".intercalate (names.map String.fromUTF8!)}"
  | .room => "room"
  | .settings => "settings"
  | .acknowledged => "acknowledged"
  | .unread _ size => s!"unread {size}"
  | .extension (.alternatives (.stream id) value) => s!"alternatives of {id}: {String.fromUTF8! value}"
  | .extension (.alternatives (.origin own) value) => s!"alternatives of {String.fromUTF8! own.ascii}: {String.fromUTF8! value}"
  | .extension (.origins all) => s!"origins {", ".intercalate (all.map (String.fromUTF8! ·.ascii))}"

/-- What a client sees when these frames come behind a request, and what it answers. -/
def seen (own : Connection) (method : String) (frames : List Frame) (hasContent : Bool := false) : List String × List Frame :=
  match asked own method "https://example.org/resource" [] hasContent with
  | none => (["none"], [])
  | some (own, _, _) =>
    let ((_, answers, events), _) := own.received (fun head => head.authority == some "example.org".toUTF8) (bytes frames)
    (events.map short, answers)

/-- The head of a response as a frame. -/
def head (fields : List (String × String)) (isEnd : Bool := false) (id : Nat := 1) : Frame :=
  .headers { stream_identifier := id, field_block_fragment := block fields, end_stream_flag := isEnd, end_headers_flag := true }

/-- Data as a frame. -/
def data (size : Nat) (isEnd : Bool := false) (id : Nat := 1) : Frame :=
  .data { stream_identifier := id, data := ⟨Array.replicate size 0x78⟩, end_stream_flag := isEnd }

/-- spec 069 FR2, FR8: the responses that RFC 9113 shows in 8.8.2, 8.8.4 and 8.8.5: one without content, one with 123 bytes, and
one with an interim response before it and a trailer behind it. -/
def responses_of_rfc9113 : Bool :=
  (seen begun "GET" [head [(":status", "304"), ("etag", "\"xyzzy\""),
    ("expires", "Thu, 23 Jan ...")] true]).1 == ["304 etag, expires", "done"] &&
  (seen begun "GET" [head [(":status", "200"), ("content-type", "image/jpeg"), ("content-length", "123")], data 123 true]).1 ==
    ["200 content-type, content-length", "content 123", "done"] &&
  (seen begun "POST" [head [(":status", "100"), ("extension-field", "bar")],
    head [(":status", "200"), ("content-type", "image/jpeg"), ("trailer", "Foo")], data 123,
    head [("foo", "bar")] true] true).1 == ["100 1", "200 content-type, trailer", "content 123", "trailers foo", "done"]

#guard responses_of_rfc9113

/-- spec 069 FR8: what a tunnel asks for (RFC 9113, 8.5): a host and its port, and no scheme or path; and the name of a protocol
is a token (RFC 8441, 4). A host that is a literal of an unknown version of IP is no name for `server_name` (RFC 9113, 9.2). -/
def tunnels_of_rfc9113 : Bool :=
  let isGood (fields : List (String × String)) : Bool :=
    (Head.parse true (fields.map fun (name, value) => { name := name.toUTF8, value := value.toUTF8 })).isOk
  let to (authority : String) (more : List (String × String) := []) : Bool :=
    isGood ([(":method", "CONNECT"), (":authority", authority)] ++ more)
  let extended (protocol : String) : Bool := isGood [(":method", "CONNECT"), (":protocol", protocol), (":scheme", "https"),
    (":authority", "a.test"), (":path", "/")]
  to "a.test:80" && to "[::1]:443" && to "a.test:65535" &&
    ["a.test", "a.test:", ":80", "", "a b/..", "a@b.test:80", "a.test:0", "a.test:65536"].all (!to ·) &&
    !to "a.test:80" [(":scheme", "https")] && !isGood [(":method", "CONNECT")] &&
  extended "websocket" && !extended "" && !extended "a b" &&
  serverName? "a.test".toUTF8 == some "a.test".toUTF8 && ["[v7.a]", "[::1]", "127.0.0.1"].all fun host =>
    (serverName? host.toUTF8).isNone

#guard tunnels_of_rfc9113

/-- spec 069 FR2, FR8: the WebSocket that RFC 8441 shows in 5.1: asked for with an extended `CONNECT` once the server allows
that, answered with 200, then data in both directions until each side ends its own. -/
def websocket_of_rfc8441 : Bool :=
  let headers := [("Sec-WebSocket-Protocol", "chat, superchat"), ("Sec-WebSocket-Extensions", "permessage-deflate"),
    ("Sec-WebSocket-Version", "13"), ("Origin", "http://www.example.com")]
  let uri := "https://server.example.com/chat"
  let own := begun [{ identifier := SettingId.ENABLE_CONNECT_PROTOCOL, value := 1 }]
  match asked own "CONNECT" uri headers true (some "websocket"),
    webSocket (Uri.parse "wss://server.example.com/chat".toUTF8) (headers.map fun (name, value) => field name value) with
  | some (own, id, frames), some head =>
    let ((own, _, events), _) := own.received (fun _ =>
      true) (bytes [Http2.head [(":status", "200"), ("sec-websocket-protocol", "chat")], data 14, data 0 true])
    shown frames == some ([(":method", "CONNECT"), (":scheme", "https"), (":authority", "server.example.com"),
      (":path", "/chat"), (":protocol", "websocket"),
      ("sec-websocket-protocol", "chat, superchat"), ("sec-websocket-extensions", "permessage-deflate"),
        ("sec-websocket-version", "13"), ("origin", "http://www.example.com")], false) &&
    head.fields == (shown frames).elim [] (fun (all, _) => all.map fun (name, value) =>
      { name := name.toUTF8, value := value.toUTF8 }) &&
    events.map short == ["200 sec-websocket-protocol", "content 14", "done"] && (own.closeTunnel id).isSome &&
    -- Without the setting nobody may ask so.
    (asked begun "CONNECT" uri headers true (some "websocket")).isNone
  | _, _ => false

#guard websocket_of_rfc8441

/-- spec 069 FR2, FR8: the priorities that RFC 9218 shows in 4.1, 4.2 and 8, and what is no value of a parameter (RFC 9218,
4). -/
def priorities_of_rfc9218 : Bool :=
  let read (own : String) := Priority.parse [own.toUTF8]
  read "u=0" == some { urgency := 0 } && read "u=5, i" == some { urgency := 5, isIncremental := true } &&
    read "u=1" == some { urgency := 1 } &&
  read "" == some {} && read "u=8, i=1, x" == some {} && read "u=" == none &&
  ({ urgency := 5, isIncremental := true } : Priority).write == "u=5, i".toUTF8 && ({} : Priority).write == .empty

#guard priorities_of_rfc9218

/-- spec 069 FR1, FR8: what a client answers to a peer that breaks the rules, each with the error that its section names. -/
def faults_of_a_peer : Bool :=
  let code (frames : List Frame) (own : Connection := begun) : Option Nat := (seen own "GET" frames).2.findSome? fun
    | .goaway frame => some (1000 + frame.error_code)
    | .rst_stream frame => some frame.error_code
    | _ => none
  let ok := head [(":status", "200")]
  let get := [(":method", "GET"), (":scheme", "https"), (":authority", "example.org"), (":path", "/a")]
  let promise (id : Nat) (fields : List (String × String)) : Frame :=
    .push_promise { stream_identifier := 1, promised_stream_id := id, field_block_fragment := block fields, end_headers_flag :=
                    true }
  -- The first frame is no SETTINGS (3.4).
  code [ok] { choices := {}, sent := [{}] } == some 1001 &&
  -- Data before the head (8.1), or on a stream that nobody opened (5.1), or behind the end (6.1).
  code [data 1] == some 1 && code [data 1 false 3] == some 1001 && code [ok, data 1 true, data 1] == some 5 &&
  -- More than the content has, and less (8.1.1).
  code [head [(":status", "200"), ("content-length", "1")], data 2] == some 1 &&
    code [head [(":status", "200"), ("content-length", "3")], data 2 true] == some 1 &&
  -- No `:status`, one too late, one too many, a name with a capital, a field of a connection, and 101 (8.2, 8.3, 8.6).
  code [head [("a", "b")]] == some 1 && code [head [("a", "b"), (":status", "200")]] == some 1 &&
    code [head [(":status", "200"), (":status", "200")]] == some 1 &&
  code [head [(":status", "200"), ("A", "b")]] == some 1 &&
    code [head [(":status", "200"), ("connection", "close")]] == some 1 && code [head [(":status", "101")]] == some 1 &&
  -- An interim response that ends the stream, and trailers that do not (8.1).
  code [head [(":status", "103")] true] == some 1 && code [ok, head [("a", "b")]] == some 1 &&
  -- A block that does not decode (4.3), and another frame in the middle of one (6.2).
  code [.headers { stream_identifier := 1, field_block_fragment := ⟨#[0x80]⟩, end_headers_flag := true }] == some 1009 &&
  code [.headers { stream_identifier := 1, field_block_fragment := .empty },
    .ping { opaque_data := ⟨Array.replicate 8 0⟩ }] == some 1001 &&
  -- Settings that are not allowed (6.5.2), windows that get too large (6.9.1), and an acknowledgment of nothing.
  code [.settings { setting := [{ identifier := 2, value := 1 }] }] == some 1001 &&
    code [.settings { setting := [{ identifier := 4, value := 2 ^ 31 }] }] == some 1003 &&
  code [.window_update { stream_identifier := 0, window_size_increment := 2 ^ 31 - 1 }] == some 1003 &&
    code [.window_update { stream_identifier := 1, window_size_increment := 0 }] == some 1 &&
  code [.settings { ack_flag := true, setting := [] }] == some 1001 &&
  -- More data than there is room for (6.9.1).
  code (ok :: List.replicate 4 (data 16384)) == some 1003 &&
  -- Pushes: refused when nobody wants them, an error when they are switched off, and wrong when the server has no authority for
  -- them (8.4).
  code [promise 2 get] == some 8 &&
    code [promise 2 get] (begun [] {} [{ identifier := SettingId.ENABLE_PUSH, value := 0 }]) == some 1001 &&
    code [promise 3 get] == some 1001 &&
  code [promise 2 [(":method", "GET"), (":scheme", "https"), (":authority", "example.com"),
    (":path", "/a")]] (begun [] { takesPushes := true }) == some 1 &&
  -- A server sends no PRIORITY_UPDATE (RFC 9218, 7.1), and unknown frames say nothing (5.5).
  code [.priority_update { stream_identifier := 0, prioritized_stream_id := 1, priority_field_value := .empty }] == some 1001 &&
    code [.unknown { type := 0xfa, flags := 0, stream_identifier := 1, frame_payload := .empty }] == none

#guard faults_of_a_peer

/-- spec 069 FR8: a connection that a client opens, uses and leaves: a push, a stream that ends early, the windows, a `GOAWAY`
with a request that can be asked again. -/
def connection_from_start_to_end : Bool :=
  let get := [(":method", "GET"), (":scheme", "https"), (":authority", "example.org"), (":path", "/a.css")]
  let own := begun [{ identifier := SettingId.INITIAL_WINDOW_SIZE, value := 10 }] { takesPushes := true }
  let pushed := seen own "GET" [.push_promise { stream_identifier := 1, promised_stream_id := 2, field_block_fragment :=
                                                block get, end_headers_flag := true },
    head [(":status", "200")] false 2, data 5 true 2, head [(":status", "200")], data 1 true]
  let left := seen own "GET" [.goaway { last_stream_id := 0, error_code := 0, additional_debug_data := .empty }]
  let sent := do
    let (own, id, _) ← asked own "POST" "https://example.org/" [] true
    let (own, _) ← own.sendData id "0123456789".toUTF8 false
    let isFull := own.room id = 0 && (own.sendData id "x".toUTF8 false).isNone
    let ((own, _, _), _) := own.received (fun _ =>
      true) (bytes [.window_update { stream_identifier := id, window_size_increment := 1 }])
    let (own, _) ← own.sendData id "x".toUTF8 true
    return isFull && (own.stream? id).any (·.state = .halfClosedLocal) && own.sendWindow = 65524
  pushed.1 == ["promised 2 on 1 /a.css", "200 ", "content 5", "done", "200 ", "content 1", "done"] &&
    left.1 == ["reset 1 7 true", "leaving 0"] && sent == some true

#guard connection_from_start_to_end

/-! ## Frames in wrong places, windows, tables and limits -/

/-- A frame by its nine bytes, with a payload of as many zeros. -/
def raw (length type flags id : Nat) : Bytes :=
  ⟨#[(length / 65536).toUInt8, (length / 256).toUInt8, length.toUInt8, type.toUInt8, flags.toUInt8, (id / 16777216).toUInt8,
    (id / 65536).toUInt8, (id / 256).toUInt8, id.toUInt8] ++ Array.replicate length 0⟩

/-- What goes out when these bytes come: errors of the connection as 1000 and their code, with the last stream behind it, and
those of a stream with its number and their code. -/
def answered (own : Connection) (bytes : Bytes) : List (Nat × Nat) :=
  (own.received (fun _ => true) bytes).1.2.1.filterMap fun
    | .goaway frame => some (1000 + frame.error_code, frame.last_stream_id)
    | .rst_stream frame => some (frame.stream_identifier, frame.error_code)
    | _ => none

/-- A connection with a request on stream 1. -/
def open_ (own : Connection := begun) (hasContent : Bool := false) (method : String := "GET") : Connection :=
  ((asked own method "https://example.org/resource" [] hasContent).map (·.1)).getD {}

/-- The connection behind these frames. -/
def behind (own : Connection) (frames : List Frame) : Connection :=
  (own.received (fun _ => true) (bytes frames)).1.1

/-- A promise of the server on a stream. -/
def promise (on id : Nat) : Frame :=
  .push_promise { stream_identifier := on, promised_stream_id := id, field_block_fragment :=
                  block [(":method", "GET"), (":scheme", "https"), (":authority", "example.org"), (":path", "/a")],
                    end_headers_flag := true }

/-- spec 069 FR8: fields that a peer never puts into a table are told in front of the message that has them (RFC 7541, 6.2.3), and an encoder
with the same names writes them so, whatever its table has; `authorization` and `cookie` are two of them when nobody says any. -/
def fields_that_are_never_indexed : Bool :=
  let never (name value : String) : Hpack.Representation := .literal .never (.literal { bytes := name.toUTF8 }) { bytes := value.toUTF8 }
  let told (own : Connection) (frames : List Frame) : List String := (own.received (fun _ => true) (bytes frames)).1.2.2.map short
  let all (id : Nat) (fields : List Hpack.Representation) (isEnd : Bool := false) : Frame :=
    .headers { stream_identifier := id, field_block_fragment := Hpack.encode fields, end_stream_flag := isEnd, end_headers_flag := true }
  let own := ((asked (begun [] { takesPushes := true }) "GET" "https://example.org/" []).map (·.1)).getD {}
  let get := plain [(":method", "GET"), (":scheme", "https"), (":authority", "example.org"), (":path", "/a")]
  let promise : Frame := .push_promise { stream_identifier := 1, promised_stream_id := 2, end_headers_flag := true
                                         field_block_fragment := Hpack.encode (get ++ [never "x" "5"]) }
  told own [promise, all 1 ([.indexed 8, never "a" "1"] ++ plain [("b", "2")] ++ [never "a" "3"]), all 1 [never "t" "4"] true] ==
    ["sensitive on 2: x", "promised 2 on 1 /a", "sensitive on 1: a, a", "200 a, b, a", "sensitive on 1: t", "trailers t", "done"] &&
  -- Nobody hears of a message that is dropped, or that is wrong.
  told (own.cancel 1).1 [all 1 [.indexed 8, never "a" "1"]] == [] && told own [all 1 [never "a" "1"]] == ["reset 1 1 false"] &&
  (let text (own : String) : Hpack.Literal := { bytes := own.toUTF8, isHuffman := true }
   let table : Hpack.Table := { entries := [field "b" "2", field "cookie" "c"] }
   ({ sensitive := ["b".toUTF8] } : Hpack.Encoder).pickAll table [field "b" "2", field "cookie" "c", field ":method" "GET", field "d" "e"] ==
     [.literal .never (.index 62) (text "2"), .indexed 63, .indexed 2, .literal .incremental (.literal (text "d")) (text "e")] &&
   ({ indexing := .without, isHuffman := false } : Hpack.Encoder).pickAll table [field "b" "3", field "cookie" "c"] ==
     [.literal .without (.index 62) { bytes := "3".toUTF8 }, .literal .never (.index 32) { bytes := "c".toUTF8 }]) &&
  -- What an encoder picks goes out, behind the sizes that it owes too.
  (let small := begun [{ identifier := SettingId.HEADER_TABLE_SIZE, value := 40 }]
   ((Head.of "GET".toUTF8 (Uri.parse "https://example.org/a".toUTF8) false [field "authorization" "x", field "x" "y"]).bind fun head =>
     small.request head false (small.pick {} (splitCookies head.fields))).isSome)

#guard fields_that_are_never_indexed

/-- spec 069 FR8: what a program says when it ends a connection (RFC 9113, 6.8): a code, data for who looks for a fault, and a last stream of the
peer, which goes out no lower than one that was taken and never grows; and how it skips streams of its own (RFC 9113, 5.1.1). -/
def ends_that_a_program_says : Bool :=
  let said (step : Option (Connection × List Frame)) : Option (Nat × Nat × Nat × Bool) := step.bind fun (own, frames) => match frames with
    | [.goaway frame] => some (frame.last_stream_id, frame.error_code, frame.additional_debug_data.size, own.isClosed)
    | _ => none
  let own := begun [] { takesPushes := true }
  let pushed := behind (open_ own) [promise 1 2, promise 1 4]
  let zeros (size : Nat) : Bytes := ⟨Array.replicate size 0⟩
  said (own.tellEnd 0) == some (0, 0, 0, false) && said (own.tellEnd 2 "why".toUTF8) == some (0, 2, 3, true) &&
    said (own.tellEnd 0 (zeros 16376)) == some (0, 0, 16376, false) && (own.tellEnd 0 (zeros 16377)).isNone && (own.tellEnd (2 ^ 32)).isNone &&
  said (pushed.tellEnd 0) == some (4, 0, 0, false) && said (pushed.tellEnd 0 .empty (some 6)) == some (6, 0, 0, false) &&
    said (pushed.tellEnd 0 .empty (some 2)) == some (4, 0, 0, false) &&
    (pushed.tellEnd 0 .empty (some 5)).isNone && (pushed.tellEnd 0 .empty (some (2 ^ 31))).isNone &&
  said ((pushed.tellEnd 0 .empty (some (2 ^ 31 - 2))).bind fun (own, _) => own.tellEnd 0) == some (4, 0, 0, false) &&
    said ((pushed.tellEnd 0).bind fun (own, _) => own.tellEnd 2 .empty (some 8)) == some (4, 2, 0, true) &&
  ((own.tellEnd 2).bind fun (own, _) => own.tellEnd 0).isNone &&
  -- Who has said so can still send requests, and takes the promises up to its last stream; those above it nobody hears of.
  ((own.tellEnd 0).bind fun (own, _) => asked own "GET" "https://example.org/" []).isSome &&
  (((open_ own).tellEnd 0 .empty (some 2)).map fun (own, _) =>
    (own.received (fun _ => true) (bytes [promise 1 2, promise 1 4, head [(":status", "200")] true 4, head [(":status", "204")] true 2])).1.2.2.map short) ==
      some ["promised 2 on 1 /a", "204 ", "done"] &&
  -- What comes of it at the other end, and a `PING` with its answer.
  (seen own "GET" [.goaway { last_stream_id := 1, error_code := 0, additional_debug_data := "why".toUTF8 }]).1 == ["leaving 0 up to 1: why"] &&
    (seen own "GET" [.ping { opaque_data := "12345678".toUTF8 }]) ==
      (["ping 12345678"], [.ping { ack_flag := true, opaque_data := "12345678".toUTF8 }]) &&
  (let next (id : Nat) : Option (Nat × State) := do
     let skipped ← own.skipTo id
     let (own, id, _) ← asked skipped "GET" "https://example.org/" []
     return (id, (own.stateOf 3).1)
   next 7 == some (7, .closed) && next 1 == some (1, .idle) && next 6 == none && next (2 ^ 31 + 1) == none &&
     ((open_ own).skipTo 1).isNone && ((open_ own).skipTo 3).isSome)

#guard ends_that_a_program_says

/-- spec 069 FR8: whoever asked hears of the settings of the peer, and of those of its own that count now (RFC 9113, 6.5.3). -/
def settings_that_are_told : Bool :=
  let own := ((Connection.start {} []).map (·.1)).getD {}
  let setting : Frame := .settings { setting := [{ identifier := SettingId.MAX_FRAME_SIZE, value := 20000 }] }
  let told (frames : List Frame) : List String := (own.received (fun _ => true) (bytes frames)).1.2.2.map short
  told [setting, .settings { ack_flag := true, setting := [] }] == ["room", "settings", "acknowledged"] &&
    -- None are told that are wrong, and no acknowledgment of nothing.
    told [.settings { setting := [{ identifier := SettingId.MAX_FRAME_SIZE, value := 1 }] }] == ["failed 1"] &&
    told [setting, .settings { ack_flag := true, setting := [] }, .settings { ack_flag := true, setting := [] }] ==
      ["room", "settings", "acknowledged", "failed 1"]

#guard settings_that_are_told

/-- spec 069 FR8: who chooses so ends the connection for an error of a stream, whichever it is (RFC 9113, 5.4.1): a head that is none, a message
that ends too early, with a head or with data, content that is too long, an increment of 0, a window that gets too large, more data than there is
room for, a promise that is wrong, one too many, and a pushed response too many. What a client does not want is no error and ends its stream. -/
def errors_of_streams_can_end_the_connection : Bool :=
  let ok := (":status", "200")
  let all : List (Choices × List Setting × List Frame × Nat × Nat) := [
    ({}, [], [head [("a", "b")]], 0x1, 0), ({}, [], [head [ok, ("content-length", "3")] true], 0x1, 0),
    ({}, [], [head [ok, ("content-length", "3")], data 1 true], 0x1, 0), ({}, [], [head [ok, ("content-length", "3")], data 4], 0x1, 0),
    ({}, [], [.window_update { stream_identifier := 1, window_size_increment := 0 }], 0x1, 0),
    ({}, [], [.window_update { stream_identifier := 1, window_size_increment := 2 ^ 31 - 1 }], 0x3, 0),
    ({}, [{ identifier := SettingId.INITIAL_WINDOW_SIZE, value := 10 }], [head [ok], data 11], 0x3, 0),
    ({ takesPushes := true }, [], [.push_promise { stream_identifier := 1, promised_stream_id := 2, field_block_fragment := block [ok], end_headers_flag := true }], 0x1, 2),
    ({ takesPushes := true, mostReserved := 0 }, [], [promise 1 2], 0xb, 2),
    ({ takesPushes := true }, [{ identifier := SettingId.MAX_CONCURRENT_STREAMS, value := 0 }], [promise 1 2, head [ok] false 2], 0x7, 2)]
  all.all (fun (choices, ours, frames, code, last) =>
    answered (open_ (begun [] { choices with endsForStreams := true } ours)) (bytes frames) == [(1000 + code, last)] &&
    answered (open_ (begun [] choices ours)) (bytes frames) == [(if last = 0 then 1 else last, code)]) &&
  answered (open_ (begun [] { endsForStreams := true })) (bytes [promise 1 2]) == [(2, 8)]

#guard errors_of_streams_can_end_the_connection

/-- spec 069 FR8: a head with padding (RFC 9113, 6.2 and 6.6): at most 255 bytes, in a frame that the peer takes, and read as the same head. -/
def heads_with_padding : Bool :=
  let size (frames : List Frame) : Nat := (bytes frames).size
  let whole (padding : Nat) : Bool := match asked begun "GET" "https://example.org/" [("a", "b")] with
    | some (_, _, frames) => match padHead 16384 padding frames with
      | some padded => size padded = size frames + 1 + padding && shown padded == shown frames &&
          ((readFrame 16384 (bytes padded)).map fun (frame, _) => match frame with
            | .ok (.headers head) => head.padding.size
            | _ => 0) == some padding
      | none => false
    | none => false
  let frame : Frame := .push_promise { stream_identifier := 1, promised_stream_id := 2, field_block_fragment := ⟨Array.replicate 100 0⟩ }
  [0, 1, 255].all whole && !whole 256 && (padHead 105 0 [frame]).isSome && (padHead 105 1 [frame]).isNone && (padHead 106 1 [frame]).isSome &&
    (padHead 16384 1 [data 1]).isNone

#guard heads_with_padding

/-- spec 069 FR1, FR8: frames that are wrong by their first nine bytes (RFC 9113, 4.2 and 6): the place comes before the size, a
fixed size before the largest one, and neither a RST_STREAM nor an idle stream gets a RST_STREAM. -/
def beginnings_of_wrong_frames : Bool :=
  let own := open_
  -- A RST_STREAM that is too long (5.4.2, 6.4), and WINDOW_UPDATE and PING too (6.9, 6.7).
  answered own (raw 20000 3 0 1) == [(1006, 0)] && answered own (raw 20000 8 0 1) == [(1006, 0)] &&
    answered own (raw 20000 6 0 0) == [(1006, 0)] &&
  -- PING, GOAWAY and PRIORITY_UPDATE on a stream, whatever their size is (6.7, 6.8; RFC 9218, 7.1).
  [6, 7, 16].all (fun type => answered own (raw 20000 type 0 1) == [(1001, 0)] &&
    answered own (raw 8 type 0 1) == [(1001, 0)]) &&
  -- An idle stream has no error of its own (6.4): too much data, and a PRIORITY of four bytes.
  answered own (raw 20000 0 0 7) == [(1006, 0)] && answered own (raw 4 2 0 7) == [(1006, 0)] &&
    answered own (raw 4 2 0 1) == [(1, 6)] && answered own (raw 20000 0 0 1) == [(1, 6)] &&
  -- Too small for what has to be there (4.2): HEADERS with a priority, and a PUSH_PROMISE with padding.
  answered own (raw 3 1 0x24 1) == [(1006, 0)] && answered own (raw 4 5 0x0c 1) == [(1006, 0)] &&
    answered own (raw 5 1 0x2c 1) == [(1006, 0)] &&
  -- What a server of HTTP/1.1 says is no preface (3.4), and in the middle of a block nothing else comes (6.10).
  (let (((own, frames, _), _)) := ({ choices := {}, sent := [{}] } : Connection).received (fun _ =>
     true) "HTTP/1.1 400 Bad Request\r\n\r\n".toUTF8
   own.isClosed && frames.length = 1 && frames.all fun | .goaway frame => frame.error_code = 1 | _ => false) &&
  answered (behind own [.headers { stream_identifier := 1, field_block_fragment := .empty }]) (raw 20000 9 4 1) == [(1006,
    0)] &&
    answered (behind own [.headers { stream_identifier := 1, field_block_fragment := .empty }]) (raw 20000 0 0 1) == [(1001, 0)]

#guard beginnings_of_wrong_frames

/-- spec 069 FR8: eleven rules that no other test here held, each with the frame that breaks it, as a client answers it. h2spec holds seven of them too; the two about the length of SETTINGS and the two about CONTINUATION it doesn't (RFC 9113, 4.1, 6.1, 6.3, 6.5, 6.5.2, 6.7, 6.9, 6.9.2 and 6.10). -/
def rules_that_one_frame_breaks : Bool :=
  let own := open_
  let begins (fragment : Bytes) : Connection := behind own [.headers { stream_identifier := 1, field_block_fragment := fragment }]
  let settings (id value : Nat) : Bytes := bytes [.settings { setting := [{ identifier := id, value }] }]
  let answers (own : Connection) (bytes : Bytes) : List Frame := (own.received (fun _ => true) bytes).1.2.1
  -- The bit beside the number of a stream is ignored: a reset of stream 1 is one, and a PING with it is for the whole connection.
  (let now := own.received (fun _ => true) (raw 4 3 0 (2 ^ 31 + 1)); !now.1.1.isClosed && now.1.2.2.map short == ["reset 1 0 false"]) &&
  answers own (raw 8 6 0 (2 ^ 31)) == answers own (raw 8 6 0 0) &&
  -- Padding that is as long as the payload, and longer.
  [2, 1].all (fun length => answered own (⟨#[0, 0, length, 0, 8, 0, 0, 0, 1, length] ++ Array.replicate (length.toNat - 1) 0⟩) == [(1001, 0)]) &&
  -- A PRIORITY for the whole connection.
  answered own (raw 5 2 0 0) == [(1001, 0)] &&
  -- SETTINGS whose length is no multiple of 6, and an acknowledgment with something in it.
  answered own (raw 7 4 0 0) == [(1006, 0)] && answered own (raw 6 4 1 0) == [(1006, 0)] &&
  -- A largest frame that is larger than any can be, and a first window too, without a stream that would get it.
  answered begun (settings 5 (2 ^ 24)) == [(1001, 0)] && answered begun (settings 5 (2 ^ 24 - 1)) == [] &&
  answered begun (settings 4 (2 ^ 31)) == [(1003, 0)] && answered begun (settings 4 (2 ^ 31 - 1)) == [] &&
  -- A PING that is an answer gets none, and the other one the same eight bytes.
  answers own (raw 8 6 1 0) == [] && answers own (raw 8 6 0 0) == [.ping { ack_flag := true, opaque_data := ⟨Array.replicate 8 0⟩ }] &&
  -- No more room for the whole connection.
  answered own (raw 4 8 0 0) == [(1001, 0)] &&
  -- A piece of a block where none has begun, and one of another stream.
  answered own (raw 0 9 4 1) == [(1001, 0)] && answered (begins .empty) (raw 0 9 4 3) == [(1001, 0)]

#guard rules_that_one_frame_breaks

/-- spec 069 FR8: a frame that is refused counts all the same for the window of the connection (RFC 9113, 6.9), its room can be
given back, and what still comes of it is no frame: the same in one piece and byte by byte. -/
def rest_of_a_refused_frame : Bool :=
  let more := bytes [.ping { opaque_data := ⟨Array.replicate 8 7⟩ }]
  let all := raw 20000 0 0 1 ++ more
  let own := open_
  let ((once, frames, events), rest) := own.received (fun _ => true) all
  let slowly := all.toList.foldl (fun (now : Connection × List Frame × List Event × Bytes) b =>
    let ((own, frames, events), rest) := now.1.received (fun _ => true) (now.2.2.2.push b)
    (own, now.2.1 ++ frames, now.2.2.1 ++ events, rest)) (own, [], [], .empty)
  own.receiveWindow - once.receiveWindow = 20000 && events.contains (.unread none 20000) && rest.isEmpty &&
    frames.contains (.ping { ack_flag := true, opaque_data := ⟨Array.replicate 8 7⟩ }) &&
    once == slowly.1 && slowly.2.1.length = frames.length && slowly.2.2.1 == events

#guard rest_of_a_refused_frame

/-- spec 069 FR8: data that nobody can have still count and are given back: beyond the window of a stream, and behind its end
(RFC 9113, 6.9 and 6.9.1). -/
def data_that_nobody_gets : Bool :=
  let ok := head [(":status", "200")]
  let small := open_ (begun [] {} [{ identifier := SettingId.INITIAL_WINDOW_SIZE, value := 10 }])
  let size : Event → Nat
    | .unread none size => size
    | .part _ (.content bytes) => bytes.size
    | _ => 0
  let gives (own : Connection) (frames : List Frame) : Bool :=
    let ((now, _, events), _) := own.received (fun _ => true) (bytes frames)
    let given := (events.map size).sum
    !now.isClosed && own.receiveWindow - now.receiveWindow = given && given != 0
  gives small [ok, data 11] && gives open_ [ok, data 5 true, data 7] && gives open_ [data 3] &&
    gives ((behind open_ [ok]).cancel 1).1 [data 9]

#guard data_that_nobody_gets

/-- spec 069 FR8: the tables of HPACK stay the same on both sides (RFC 9113, 4.3 and 4.3.1): a block on a stream that takes no
more is decoded all the same, also in two frames, and behind a smaller maximum every block begins with a new size. -/
def tables_of_both_sides : Bool :=
  let kept (name value : String) : Bytes :=
    Hpack.encode [.literal .incremental (.literal { bytes := name.toUTF8 }) { bytes := value.toUTF8 }]
  let half := behind (open_ begun true "POST") [head [(":status", "200")] true]
  let one := behind half [.headers { stream_identifier := 1, field_block_fragment := kept "x-a" "1", end_headers_flag := true }]
  let two := (half.received (fun _ => true) (bytes [.headers { stream_identifier := 1, field_block_fragment := kept "x-a" "1" },
    .continuation { stream_identifier := 1, field_block_fragment := kept "x-b" "2", end_headers_flag := true }])).1
  let small := (begun.changeSettings [{ identifier := SettingId.HEADER_TABLE_SIZE, value := 100 }]).map fun (own, _) =>
    behind (open_ own) [.settings { ack_flag := true, setting := [] }]
  one.decoder.entries.length = 1 && !one.isClosed && two.1.decoder.entries.length = 2 && !two.1.isClosed &&
    two.2.1 == [.rst_stream { stream_identifier := 1, error_code := ErrorCode.STREAM_CLOSED }] &&
  small.any fun own =>
    answered own (bytes [head [(":status", "200")]]) == [(1009, 0)] &&
      answered own (bytes [.headers { stream_identifier := 1, end_headers_flag := true, field_block_fragment :=
                                      Hpack.encode (.resize 100 :: plain [(":status", "200")]) }]) == [] &&
      answered own (bytes [.headers { stream_identifier := 1, end_headers_flag := true, field_block_fragment :=
                                      Hpack.encode (.resize 101 :: plain [(":status", "200")]) }]) == [(1009, 0)]

#guard tables_of_both_sides

/-- spec 069 FR8: nothing goes out on a stream that is over (RFC 9113, 5.1 and 6.4): one that the peer has reset, one that ended
in order, and one that nobody has opened. -/
def streams_that_are_over : Bool :=
  let reset := behind open_ [.rst_stream { stream_identifier := 1, error_code := 8 }]
  let ended := behind open_ [head [(":status", "200")] true]
  (reset.cancel 1).2 == [] && (ended.cancel 1).2 == [] && (open_.cancel 3).2 == [] && (open_.cancel 1).2.length = 1 &&
    ((open_.cancel 1).1.cancel 1).2 == [] && (reset.breakTunnel 1 true).2 == [] &&
  -- Data behind a reset of the peer end the connection, and behind a whole response only the stream.
  answered reset (bytes [data 1]) == [(1005, 0)] && answered ended (bytes [data 1]) == [(1, 5)] &&
    answered (behind ended [.rst_stream { stream_identifier := 1, error_code := 0 }]) (bytes [data 1]) == [(1005, 0)] &&
  -- A number that was passed over has no stream, and gets one RST_STREAM, not one for each frame (5.4.2).
  answered (open_ (begun [] { takesPushes := true })) (bytes [promise 1 4, data 1 false 2, data 1 false 2]) == [(2, 5)]

#guard streams_that_are_over

/-- spec 069 FR8: promises (RFC 9113, 6.6, 8.4.1 and 8.5): only on a stream that we have opened, not on a pushed one and not on
a tunnel, where it is an error of the stream; one behind our reset is reserved like others, "even when the PUSH_PROMISE frame is
received on a closed stream" (RFC 9113, 5.1). And what a GOAWAY names never grows (RFC 9113, 6.8). -/
def promises_in_other_places : Bool :=
  let own := open_ (begun [] { takesPushes := true })
  let pushed := behind own [promise 1 2, head [(":status", "200")] false 2]
  let tunnel := behind (open_ (begun [] { takesPushes := true }) true "CONNECT") [head [(":status", "200")]]
  let left := pushed.leave.1
  let gone := (own.cancel 1).1
  answered pushed (bytes [promise 2 4]) == [(1001, 2)] && answered pushed (bytes [promise 1 4]) == [] &&
    (tunnel.stream? 1).any (·.inbound.isTunnel) && answered tunnel (bytes [promise 1 2]) == [(2, 8), (1, 1)] &&
    answered gone (bytes [promise 1 2]) == [] && ((behind gone [promise 1 2]).stream? 2).any (·.state = .reservedRemote) &&
  answered left (bytes [promise 1 4, data 1 false 5]) == [(1001, 2)] &&
    (own.leave.1.received (fun _ => true) (bytes [promise 1 2, data 1 false 5])).1.2.1.all fun
      | .goaway frame => frame.last_stream_id = 0
      | _ => true

#guard promises_in_other_places

/-- spec 069 FR8: limits (RFC 9113, 5.1.2, 6.9.1 and 10.5; RFC 9218, 7.1): with one stream allowed a priority goes only to the
one that opens next, small rooms wait until they are worth a frame while a peer that has read all is never stuck, and frames
without use are forgotten with time. -/
def limits_of_a_connection : Bool :=
  let ones := begun [{ identifier := SettingId.MAX_CONCURRENT_STREAMS, value := 1 },
    { identifier := SettingId.NO_RFC7540_PRIORITIES, value := 1 }]
  let full := open_ ones
  let given (own : Connection) (id : Option Nat) (size : Nat) : Option (Connection × List Nat) :=
    (own.giveRoom id size).map fun (own, frames) =>
      (own, frames.filterMap fun | .window_update frame => some frame.window_size_increment | _ => none)
  let ping : Frame := .ping { opaque_data := ⟨Array.replicate 8 0⟩ }
  let nervous := begun [] { mostIdle := 3 }
  (ones.prioritize 1 {}).isSome && (ones.prioritize 3 {}).isNone && (full.prioritize 3 {}).isNone &&
    (full.prioritize 1 {}).isSome &&
    (asked full "GET" "https://example.org/b" []).isNone &&
  (given begun none 1).any (fun (own, sent) => sent == [] && own.owed = 1 && (given own none 16383).any fun (own, sent) =>
    sent == [16384] && own.owed = 0 && own.receiveWindow = 65535 + 16384) &&
  -- A window of 10: the peer has sent all of it, and when half is read it gets room.
  (let own := behind (open_ (begun [] {} [{ identifier := SettingId.INITIAL_WINDOW_SIZE, value := 10 }])) [head [(":status",
    "200")],
     data 10]
   (given own (some 1) 4).any fun (own, sent) => sent == [] && (given own (some 1) 1).any fun (_, sent) => sent == [5]) &&
  -- A window that got negative by a setting of ours: the room that it lacks is more than one frame can give (6.9).
  (let own := behind (open_ ((begun.changeSettings [{ identifier := SettingId.INITIAL_WINDOW_SIZE, value :=
                                                      0 }]).elim {} (·.1)))
     [head [(":status", "200")], data 16000, data 16000, data 16000, data 12000, .settings { ack_flag := true, setting := [] }]
   (own.stream? 1).any (·.receiveWindow = -60000) && (own.giveRoom (some 1) (2 ^ 31 - 1 + 60000)).isNone &&
     (given own (some 1) (2 ^ 31 - 1)).any fun (own, sent) => sent == [2 ^ 31 - 1] && (own.giveRoom (some 1) 60000).isSome) &&
  -- Nobody but a server promises anything (8.4.1).
  State.canSend true .open (promise 1 2) == false && State.canSend false .open (promise 1 2) &&
  (behind nervous [ping, ping]).isClosed == false && (behind nervous [ping, ping, ping]).isClosed &&
    !(behind ((behind nervous [ping, ping]).calm 2) [ping]).isClosed

#guard limits_of_a_connection

/-- spec 069 FR8: acknowledging SETTINGS must not push a stream receive window past `largestWindow` (RFC 9113, 6.9.2). -/
def acknowledgment_overflows_receive_window : Bool :=
  let stream : Stream := {
    id := 1
    state := .open
    sendWindow := 65535
    receiveWindow := largestWindow
    receiveSize := largestWindow
    inbound := (default : Inbound) }
  let own : Connection := { sent := [{ initialWindowSize := 65536 }], streams := [stream], lastOwn := 1 }
  let (conn, _, evts) := own.takeAcknowledgment
  conn.isClosed && evts = [.failed ErrorCode.FLOW_CONTROL_ERROR]

#guard acknowledgment_overflows_receive_window

/-- spec 069 FR8: neither new settings of ours nor more room lead to that error (RFC 9113, 6.9.2): with a larger window on its
way a stream gets only so much room that both fit, and a stream with more room than usual gets no larger window. Both can be
done up to the last byte. -/
def windows_stay_in_their_limits : Bool :=
  let stream : Stream := {
    id := 1, state := .open, sendWindow := 65535, receiveWindow := 65535, receiveSize := 65535, inbound := (default : Inbound) }
  let own : Connection := { streams := [stream], lastOwn := 1 }
  let window (value : Nat) : List Setting := [{ identifier := SettingId.INITIAL_WINDOW_SIZE, value }]
  let largest := 2 ^ 31 - 1
  let settled (own : Connection) : Option Int := do
    let (own, _, _) := own.takeAcknowledgment
    guard !own.isClosed
    (own.streams.head?).map (·.receiveWindow)
  -- First the setting, and then room.
  (do
    let (own, _) ← own.changeSettings (window (largest - 100000))
    let (own, _) ← own.giveRoom (some 1) 100000
    settled own) == some (largest : Int) &&
    (do let (own, _) ← own.changeSettings (window (largest - 100000)); own.giveRoom (some 1) 100001).isNone &&
  -- First room, and then the setting.
  (do
    let (own, _) ← own.giveRoom (some 1) 100000
    let (own, _) ← own.changeSettings (window (largest - 100000))
    settled own) == some (largest : Int) &&
    (do let (own, _) ← own.giveRoom (some 1) 100000; own.changeSettings (window (largest - 99999))).isNone &&
  -- Room that waits for more counts like room that went out, so that what is read later can always be given back.
  (do let (own, _) ← own.giveRoom (some 1) 10; own.changeSettings (window largest)).isNone &&
    (do let (own, _) ← own.giveRoom (some 1) 10; own.changeSettings (window (largest - 10))).isSome &&
  -- A closed stream has no window any more, and a smaller setting takes nothing away from what can be given.
  ({ own with streams := [{ stream with state := .closed, receiveWindow := largest }] }.changeSettings
      (window largest)).isSome &&
    (do let (own, _) ← own.changeSettings (window 0); own.giveRoom (some 1) (largest - 65535)).isSome

#guard windows_stay_in_their_limits

/-- spec 069 FR8: what a client sends (RFC 9113, 3.4, 6.7, 8.2, 8.2.1, 8.2.2 and 8.3.1; RFC 8441, 4; RFC 9218, 2.1.1): the 24
bytes before everything else, an answer to a PING before others, names in lower case without those of a connection, no name or
value that is none, `*` for an `OPTIONS` without a path, `:protocol` only with `CONNECT`, and no old priority for a server that
ignores it. -/
def messages_that_go_out : Bool :=
  let fields (own : List (String × String)) : Fields := own.map fun (name, value) => field name value
  let start := (Connection.start {} [{ identifier := SettingId.ENABLE_PUSH, value := 0 }]).map (·.2)
  let uri := Uri.parse "https://example.org/a".toUTF8
  let whole : Head := { method := "GET".toUTF8, scheme := some "https".toUTF8, authority := some "example.org".toUTF8, path :=
                        some "/a".toUTF8 }
  let with_ (name value : String) : Bool := { whole with headers := fields [(name, value)] }.isValid
  let trailing := open_ begun true "POST"
  let sent (known : List String) (all : List (String × String)) : Option (List (String × String)) := do
    let own ← trailers? { trailers := known } [] (fields all)
    let shown := own.map fun own => (String.fromUTF8! own.name, String.fromUTF8! own.value)
    let (_, frames) ← trailing.sendTrailers 1 { trailers := known } (fields all) (plain shown)
    (shownFields frames)
  let old := some (false, 0, 15)
  let hasOld (own : Connection) : Option Bool := do
    let (_, _, frames) ← own.request whole false (plain ((splitCookies whole.fields).map fun own =>
      (String.fromUTF8! own.name, String.fromUTF8! own.value))) requestNames old
    return frames.any fun | .headers frame => frame.stream_dependency.isSome | _ => false
  start == some ("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8 ++ ⟨#[0, 0, 6, 4, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]⟩) &&
  (begun.received (fun _ => true) (bytes [.settings { setting := [] },
    .ping { opaque_data := ⟨Array.replicate 8 1⟩ }])).1.2.1 ==
    [.ping { ack_flag := true, opaque_data := ⟨Array.replicate 8 1⟩ }, .settings { ack_flag := true, setting := [] }] &&
  sent ["Foo"] [("Foo", "1"), ("Connection", "close"), ("Keep-Alive", "x")] == some [("foo", "1")] &&
    sent [] [("Foo", "1")] == none && sent ["Foo"] [("Foo", "a\nb")] == none &&
      sent ["Foo"] [("Foo", "1"), ("foo", "2")] == none &&
  whole.isValid && with_ "a" "b" && !with_ "a b" "c" && !with_ "a" "b\r\nc: d" && !with_ "A" "b" && !with_ "a:b" "c" &&
    !with_ "a" " b" && !with_ "a" "b\x00" && !with_ "connection" "close" && !with_ "te" "gzip" && with_ "te" "trailers" &&
    !{ whole with path := some "/a b".toUTF8 }.isValid && !{ whole with authority := some "a b".toUTF8 }.isValid &&
    !{ whole with scheme := some "ht tp".toUTF8 }.isValid && !{ whole with authority := none }.isValid &&
    !{ whole with headers := fields [("range", "a"), ("range", "b")] }.isValid &&
    { whole with headers := fields [("cookie", "a=b"), ("cookie", "c=d"), ("accept", "a/b"), ("accept", "c/d")] }.isValid &&
  ((Head.of "OPTIONS".toUTF8 (Uri.parse "https://example.org".toUTF8) false []).bind (·.path)) == some "*".toUTF8 &&
    ((Head.of "OPTIONS".toUTF8 (Uri.parse "https://example.org/".toUTF8) false []).bind (·.path)) == some "/".toUTF8 &&
    ((Head.of "GET".toUTF8 (Uri.parse "https://example.org".toUTF8) false []).bind (·.path)) == some "/".toUTF8 &&
  (Head.of "GET".toUTF8 uri false [] (some "websocket".toUTF8)).isNone &&
    (Head.of "CONNECT".toUTF8 uri false [] (some "websocket".toUTF8)).isSome &&
  hasOld begun == some true && hasOld (begun [{ identifier := SettingId.NO_RFC7540_PRIORITIES, value := 1 }]) == some false &&
    hasOld (begun [] {} [{ identifier := SettingId.NO_RFC7540_PRIORITIES, value := 1 }]) == some false
where
  shownFields (frames : List Frame) : Option (List (String × String)) := (shown frames).map (·.1)

#guard messages_that_go_out

/-- spec 069 FR6, FR8: a pushed response with `no-cache` answers while its stream is open, whatever its age is, and is asked
about behind that (RFC 9113, 8.4); one that no cache may keep is not stored. -/
def pushed_responses_in_a_cache : Bool :=
  let request : CacheRequest := { method := "GET".toUTF8, uri := Uri.parse "https://example.org/a".toUTF8, headers := [] }
  let made (control : String) : Response :=
    { status := 200, version := { major := 2 }, headers := [field "Cache-Control" control, field "ETag" "\"x\""], content :=
      "hello".toUTF8 }
  let start : Time := 784111777
  match storePushed {} request (made "no-cache") start with
  | none => false
  | some own =>
    (lookPushed [own] request (start + 100000)).any (fun response => response.status = 200 &&
      response.content == "hello".toUTF8) &&
      (match look {} [own] request (start + 1) with | .revalidate _ => true | _ => false) &&
      (lookPushed [own] { request with method := "POST".toUTF8 } start).isNone &&
        (storePushed {} request (made "no-store") start).isNone

#guard pushed_responses_in_a_cache

/-- spec 069 FR8, FR22: what Node's client does otherwise, by its profile, each beside the reference: `tests/profiles/rfc9113/`
has the same as whole connections, and what Node itself does. -/
def departures_of_node : Bool :=
  let codes (departs : Departures) (frames : List Frame) : List Nat :=
    match asked begun "GET" "https://example.org/a" [] with
    | some (own, _, _) =>
      let (_, out) := frames.foldl (fun ((stack : Stack), out) frame =>
        let (stack, more, _) := stack.receive (fun _ => true) (.ok frame); (stack, out ++ more)) ({ own, departs }, [])
      out.filterMap fun
        | .goaway frame => some (1000 + frame.error_code)
        | .rst_stream frame => some frame.error_code
        | _ => none
    | none => [9999]
  let both (frames : List Frame) (text theirs : List Nat) (leeway : Leeway := {}) : Bool := codes {} frames == text &&
    codes Node.departures2 frames == theirs && codes { toLeeway := leeway } frames == if leeway = {} then text else theirs
  let ok := head [(":status", "200")]
  -- What the texts leave open can be had without the others and without what goes against them.
  both [data 1] [1] [1001] { endsForOrder := true } && both [ok, data 1 true, data 1] [5] [] { dropsBehindEnd := true } &&
    both [ok, data 1 true, ok] [1005] [] { dropsBehindEnd := true } &&
    both [.window_update { stream_identifier := 1, window_size_increment := 2 ^ 31 - 1 }] [3] [1003] { endsForWindows := true } &&
    both [.ping { ack_flag := true, opaque_data := "12345678".toUTF8 }] [] [1002] { endsForPongs := true } &&
    both [.goaway { last_stream_id := 1, error_code := 11, additional_debug_data := .empty }] [] [1000] { endsWithPeer := true } &&
    both [.goaway { last_stream_id := 2, error_code := 0, additional_debug_data := .empty }] [] [1001] { checksLast := true } &&
    both [head [(":status", "200"), ("content-length", "1")], data 2] [1] [1002] { endsForLength := true } &&
    both [head [(":status", "103")], data 0] [1] [] &&
    both [head [(":status", "200"), ("te", "trailers")]] [1] [] && both [head [(":status", "200"), ("a b", "c")]] [1] [] &&
    both [head [(":status", "103"), ("content-length", "1")]] [] [1] { checksLengths := true } &&
  -- As many as nghttp2 and Node take, and one more.
  let settings (n : Nat) : List Frame := [.settings { setting := List.replicate n { identifier := 0xaa, value := 1 } }]
  let fields (n : Nat) : List Frame := [head ((":status", "200") :: List.replicate n ("a", "b"))]
  let next (isLast : Bool) : Frame :=
    .continuation { stream_identifier := 1, field_block_fragment := .empty, end_headers_flag := isLast }
  let frames (n : Nat) : List Frame := .headers { stream_identifier := 1, field_block_fragment := block [(":status", "200")] } ::
    (List.replicate n (next false) ++ [next true])
  both (settings 32) [] [] && both (settings 33) [] [1011] { mostSettings := some 32 } &&
    both (fields 127) [] [] && both (fields 128) [] [11] { mostFields := some 128 } &&
    both (frames 7) [] [] && both (frames 8) [] [1002] { mostContinuations := some 8 } &&
  -- They are counted before anybody looks at their stream, also in the first frame.
  let onStream (own : Connection) (departs : Departures) (n : Nat) : List Nat :=
    let start : FrameStart := { length := 6 * n, type := 0x04, flags := 0, id := 3 }
    let (_, out, _) := ({ own, departs } : Stack).receive (fun _ => true) (.error (.connection ErrorCode.PROTOCOL_ERROR, start))
    out.filterMap fun
      | .goaway frame => some frame.error_code
      | _ => none
  [begun, { begun with theirs := none }].all (fun own => onStream own {} 33 == [1] && onStream own Node.departures2 32 == [1] &&
    onStream own Node.departures2 33 == [11] && onStream own { mostSettings := some 32 } 33 == [11]) &&
  -- A length in trailers behind one in the head is wrong at once. One alone is only looked at when there are not too many fields.
  let trailers (n : Nat) : Frame := head (("content-length", "5") :: List.replicate n ("a", "b")) true
  both [head [(":status", "200"), ("content-length", "0")], trailers 128] [] [1] { checksLengths := true, mostFields := some 128 } &&
    both [ok, trailers 128] [] [11] { checksLengths := true, mostFields := some 128 } &&
    both [ok, trailers 127] [] [1] { checksLengths := true, mostFields := some 128 } &&
  -- The path of a promise, for a scheme of the web and for another one.
  let promise (scheme path : String) : Frame := .push_promise {
    stream_identifier := 1, promised_stream_id := 2, end_headers_flag := true
    field_block_fragment := block [(":method", "GET"), (":scheme", scheme), (":authority", "example.org"), (":path", path)] }
  let checks : Leeway := { checksEveryScheme := true }
  -- Behind our GOAWAY it drops them, but for one on a stream that no client opens.
  let behind (departs : Departures) (id : Nat) : List Nat := (asked begun "GET" "https://example.org/a" []).elim [9999] fun (own, _, _) =>
    let frame : Frame := .push_promise { stream_identifier := id, promised_stream_id := 2, end_headers_flag := true, field_block_fragment := block [(":method", "POST")] }
    (({ own := ((own.tellEnd 0 .empty (some 100)).map (·.1)).getD own, departs } : Stack).receive (fun _ => true) (.ok frame)).2.1.filterMap fun
      | .goaway frame => some (1000 + frame.error_code)
      | .rst_stream frame => some frame.error_code
      | _ => none
  behind Node.departures2 1 == [] && behind {} 1 != [] && behind Node.departures2 6 == [1001] && behind {} 6 == [1001] &&
  codes {} [promise "x" "b c"] == [8] && codes { toLeeway := checks } [promise "x" "b c"] == [1] &&
    codes { toLeeway := checks } [promise "https" "/a\"b"] == [1] && codes Node.departures2 [promise "x" "b c"] == [1] &&
    codes Node.departures2 [promise "https" "/a\"b"] != [1]

#guard departures_of_node

/-- spec 069 FR1, FR8: what the comparison with nghttp2 has found: a head that ends a message which may not end there is told to
nobody (RFC 9113, 8.1.1), a CONTINUATION without a block is an error PROTOCOL_ERROR of the connection on every stream (RFC 9113,
6.10), and what stands in the pseudo-fields of a promise has the form of its grammar (RFC 9113, 8.3). -/
def faults_that_nghttp2_has_shown : Bool :=
  let told (frames : List Frame) : List String × List Frame := let (own, out) := seen begun "GET" frames; (own, out)
  let codes (frames : List Frame) : List Nat := (told frames).2.filterMap fun
    | .goaway frame => some (1000 + frame.error_code)
    | .rst_stream frame => some frame.error_code
    | _ => none
  let ok := head [(":status", "200")] true
  let short := head [(":status", "200"), ("content-length", "5")] true
  codes [short] == [1] && !(told [short]).1.any (·.startsWith "200") && (told [ok]).1.any (·.startsWith "200") &&
  codes [ok, .continuation { stream_identifier := 1, field_block_fragment := .empty, end_headers_flag := true }] == [1001] &&
  let isGood (scheme host path : String) (method : String := "GET") : Bool := (Head.parse true
    ([(":method", method), (":scheme", scheme), (":authority", host), (":path", path)].map fun (name, value) =>
      field name value)).isOk
  isGood "https" "a.test" "/a?b" && isGood "http" "[::1]:80" "/" && isGood "http" "a" "*" "OPTIONS" &&
    [("x y", "a", "/"), ("1", "a", "/"), ("http", "", "/"), ("http", "a b", "/"), ("http", "u@a", "/"), ("http", "a", ""),
      ("http", "a", "b"), ("http", "a", "/a b"), ("http", "a", "*")].all (fun (scheme, host, path) =>
        !isGood scheme host path) &&
    isGood "x" "a b" "b c"

#guard faults_that_nghttp2_has_shown

end Net.Test.Http2
