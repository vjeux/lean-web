import Net.Http.Http3

/-!
# Tests of HTTP/3

A connection step by step, for what no page shows: the settings of both ends, server push, which no browser takes, datagrams, tunnels, the end of a connection, and the limits. What Chromium and Firefox do with the sentences that a page can show is in `spec-data/rfc9114/2022-06/examples.txt`.
-/

namespace Net.Test.Http3

open Net.Http Net.Http3

def text (own : Bytes) : String := (String.fromUTF8? own).getD "?"

def hex (own : Bytes) : String := String.ofList (own.toList.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

/-- A field section of literals alone. -/
def block (fields : List (String × String)) : Bytes :=
  ⟨((Qpack.Prefix.write 0 {}) ++ fields.flatMap fun (name, value) => (Qpack.Line.literal false name.toUTF8 false value.toUTF8 false).write).toArray⟩

/-- A frame as the server writes it. -/
def frame (own : Frame) : Bytes := (Frame.codec.write own).toOption.getD .empty

def headers (fields : List (String × String)) : Bytes := write (.headers { encoded_field_section := block fields })

def data (own : String) : Bytes := write (.data { data := own.toUTF8 })

def settings (all : List (Nat × Nat)) : Bytes := ⟨#[0]⟩ ++ write (.settings { setting := all.map fun (id, value) => { identifier := .of id, value := .of value } })

/-- What a step says: acts and events, each in a word. -/
def words (own : Outcome) : List String :=
  own.2.1.map (fun
    | .open' use _ => s!"open {if use == .encoder then "encoder" else if use == .decoder then "decoder" else "control"}"
    | .send stream bytes isEnd => s!"send {stream} {hex bytes}{if isEnd then " end" else ""}"
    | .reset stream code => s!"reset {stream} {code}"
    | .stop stream code => s!"stop {stream} {code}"
    | .datagram bytes => s!"datagram {hex bytes}"
    | .close code => s!"close {code}") ++
  own.2.2.map fun
    | .part id (.content bytes) => s!"content {id} {text bytes}"
    | .part id (.final status _) => s!"final {id} {status}"
    | .part id (.interim status _) => s!"interim {id} {status}"
    | .part id (.trailers fields) => s!"trailers {id} {fields.length}"
    | .part id (.request _) => s!"request {id}"
    | .done id => s!"done {id}"
    | .reset id code canRetry => s!"reset {id} {code}{if canRetry then " again" else ""}"
    | .stopped id code => s!"stopped {id} {code}"
    | .promised push on request => s!"promised {push} on {on} {text (request.path.getD .empty)}"
    | .pushed push stream => s!"pushed {push} {stream}"
    | .withdrawn push => s!"withdrawn {push}"
    | .leaving from' => s!"leaving {from'}"
    | .settings => "settings"
    | .origins all => s!"origins {all.length}"
    | .datagram id bytes => s!"datagram {id} {text bytes}"
    | .failed code => s!"failed {code}"
    | .sensitive id names => s!"sensitive {id} {names.length}"

/-- Steps one after the other, with all that they say. -/
def run (own : Connection) (steps : List (Connection → Outcome)) : Connection × List String :=
  steps.foldl (fun (own, said) step => let next := step own; (next.1, said ++ words next)) (own, [])

def came (id : Nat) (bytes : Bytes) (isEnd := false) (isAuthoritative : Bool := true) (own : Connection) : Outcome := own.received (fun _ => isAuthoritative) id bytes isEnd

/-- A connection whose own streams have their numbers. -/
def connected (choices : Choices := {}) (before : Option Settings := none) : Connection :=
  (((Connection.start choices before).1.opened .control 2).1.opened .encoder 6).1.opened .decoder 10 |>.1

/-- The same, with a request for `/` under way on stream 0. -/
def begun (choices : Choices := {}) (before : Option Settings := none) : Connection :=
  let own := connected choices before
  match Http2.Head.of "GET".toUTF8 (Uri.parse "https://a.example/".toUTF8) false [] with
  | some head => ((own.request 0 head false).map (·.1)).getD own
  | none => own

/-- spec 069 FR9: the first bytes of a connection: the control stream with our settings, those of QPACK, the largest list of fields, and one that is reserved (RFC 9114, 6.2.1 and 7.2.4), with the largest push ID when pushes are taken. -/
def first_bytes_of_http3 : Bool :=
  let of (choices : Choices) : List String := (Connection.start choices).2.map fun | .open' _ bytes => hex bytes | _ => "?"
  let plain : Qpack.Choices := { indexes := false }
  of { settings := {}, grease := none } == ["000400", "02"] && of { qpack := plain, settings := { qpack := { capacity := 100, blocked := 5 }, takesDatagrams := true }, grease := some (1, 7) } == ["00040a01406407053301404007", "03"] &&
  of { settings := {}, grease := none, mostPushes := 3, qpack := plain } == ["0004000d0102"] &&
  -- What QPACK says before its stream has a number goes out when it has one.
  (let own := (Connection.start {}).1; words ({ own with forDecoder := "a".toUTF8 }.opened .encoder 6 |> fun (own, acts) => (own, acts, [])) == ["send 6 61"])

#guard first_bytes_of_http3

/-- spec 069 FR9: settings as they are read, those that are an error, and which ones a client can go on with behind 0-RTT (RFC 9114, 7.2.4, 7.2.4.1 and 7.2.4.2; RFC 9297, 2.1.1). -/
def settings_of_http3 : Bool :=
  let of (all : List (Nat × Nat)) : Option Settings := (Settings.of (all.map fun (id, value) => { identifier := .of id, value := .of value })).toOption
  of [] == some {} && of [(1, 100), (6, 1000), (7, 3), (8, 1), (0x33, 1), (0x21, 9)] == some { maxFieldSection := some 1000, qpack := { capacity := 100, blocked := 3 }, takesProtocols := true, takesDatagrams := true } &&
  [[(6, 1), (6, 1)], [(2, 0)], [(3, 0)], [(4, 0)], [(5, 0)], [(8, 2)], [(0x33, 2)]].all (fun all => (of all).isNone) && of [(0, 1), (9, 1)] == some {} &&
  ({ maxFieldSection := some 5 } : Settings).isCompatible {} && ({ maxFieldSection := some 5 } : Settings).isCompatible { maxFieldSection := some 5 } && !({ maxFieldSection := some 5 } : Settings).isCompatible { maxFieldSection := some 4 } &&
  !({} : Settings).isCompatible { maxFieldSection := some 4 } && !({ takesDatagrams := true } : Settings).isCompatible {} && !({ takesProtocols := true } : Settings).isCompatible {} && !({ qpack := { blocked := 2 } } : Settings).isCompatible {} &&
  (run (begun {} (some { takesDatagrams := true })) [came 3 (settings [])]).2 == ["close 265", "reset 0 265", "failed 265"] && (run (begun {} (some { takesDatagrams := true })) [came 3 (settings [(0x33, 1)])]).2 == ["settings"]

#guard settings_of_http3

/-- spec 069 FR9: a push (RFC 9114, 4.6, 6.2.2 and 7.2.5): promised on a request, and then its response on a stream of its own, in either order; promised twice only as the same; and each ID once. -/
def pushes_of_http3 : Bool :=
  let own := (run (begun { mostPushes := 2 }) [came 3 (settings [])]).1
  let request (path : String) : List (String × String) := [(":method", "GET"), (":scheme", "https"), (":authority", "a.example"), (":path", path)]
  let promise (id : Nat) (path : String := "/p") : Bytes := frame (.push_promise { push_id := .of id, encoded_field_section := block (request path) })
  let stream (id : Nat) : Bytes := ⟨#[1, id.toUInt8]⟩ ++ headers [(":status", "200")] ++ data "hi"
  (run own [came 0 (promise 0), came 7 (stream 0) true]).2 == ["promised 0 on 0 /p", "pushed 0 7", "final 7 200", "content 7 hi", "done 7"] &&
  (run own [came 7 (stream 0) true, came 0 (promise 0)]).2 == ["final 7 200", "content 7 hi", "done 7", "promised 0 on 0 /p", "pushed 0 7"] &&
  (run own [came 0 (promise 0 ++ promise 0)]).2 == ["promised 0 on 0 /p", "promised 0 on 0 /p"] && (run own [came 0 (promise 0 ++ promise 0 "/q")]).2 == ["close 257", "promised 0 on 0 /p", "reset 0 257", "failed 257"] &&
  (run own [came 0 (promise 2)]).2 == ["close 264", "reset 0 264", "failed 264"] && (run own [came 7 (stream 2)]).2 == ["close 264", "reset 0 264", "failed 264"] &&
  (run own [came 7 (stream 0), came 11 (stream 0)]).2.drop 2 == ["close 264", "reset 0 264", "reset 7 264", "failed 264"] &&
  -- Nobody may push what the server has no word for, and the client says so; nor what is not safe.
  (run own [came 0 (promise 0) false false]).2 == ["send 2 030100"] && (run own [came 0 (frame (.push_promise { push_id := 1, encoded_field_section := block ((":method", "POST") :: (request "/p").drop 1) }))]).2 == ["send 2 030101"] &&
  (run own [came 0 (promise 0), (·.cancelPush 0), came 7 (stream 0)]).2 == ["promised 0 on 0 /p", "send 2 030100", "stop 7 268"] && (run own [came 3 (write (.cancel_push { push_id := 1 }))]).2 == ["withdrawn 1"] &&
  words ((own.allowPushes 2).1, (own.allowPushes 2).2, []) == ["send 2 0d0103"] &&
  -- Behind our own `GOAWAY` no push is taken, whether its promise comes first or its stream; and one whose promise never comes is given up.
  (run own [(·.leave), came 0 (promise 1)]).2 == ["send 2 070100", "send 2 030101"] && (run own [(·.leave), came 7 (stream 1)]).2 == ["send 2 070100", "stop 7 268"] &&
  (run own [came 7 (stream 0), (·.dropUnpromised fun _ => false)]).2 == ["final 7 200", "content 7 hi"] && (run own [came 7 (stream 0), (·.dropUnpromised fun _ => true)]).2.drop 2 == ["stop 7 268", "send 10 47"] &&
  write (.push_promise { push_id := 1, encoded_field_section := .empty }) == .empty

#guard pushes_of_http3

/-- spec 069 FR9: the end of a connection (RFC 9114, 5.2 and 5.3): what the server does not handle is asked again elsewhere, also what is not idempotent; the client's own `GOAWAY`; and when everything is done. -/
def ends_of_http3 : Bool :=
  let own := (run (begun) [came 3 (settings [])]).1
  let gone := run own [came 3 (write (.goaway { stream_id_push_id := 0 }))]
  let after := run own [came 3 (write (.goaway { stream_id_push_id := 4 })), came 0 (headers [(":status", "204")]) true]
  gone.2 == ["leaving 0", "reset 0 267 again"] && after.2 == ["leaving 4", "final 0 204", "done 0"] && after.1.isDone &&
  !own.isDone && words own.leave == ["send 2 070100"] && own.leave.1.ending == some 0 && (words (own.close.1, own.close.2.1, own.close.2.2)) == ["close 256", "reset 0 256"] &&
  (match Http2.Head.of "GET".toUTF8 (Uri.parse "https://a.example/".toUTF8) false [] with | some head => gone.1.canOpen head || (after.1.request 4 head false).isSome | none => true) == false

#guard ends_of_http3

/-- spec 069 FR9: what the server may do to a request (RFC 9114, 4.1 and 4.1.1): one that it refused can go again; to one that it wants no more of its answer can come all the same. -/
def resets_of_http3 : Bool :=
  let own := (run (begun) [came 3 (settings [])]).1
  (run own [(·.resetBy 0 0x10b)]).2 == ["send 10 40", "reset 0 267 again"] && (run own [(·.resetBy 0 0x10c)]).2 == ["send 10 40", "reset 0 268"] &&
  (run own [came 0 (headers [(":status", "200")]), (·.resetBy 0 0x100)]).2 == ["final 0 200", "send 10 40", "reset 0 256"] &&
  (run own [(·.resetBy 3 0x100)]).2 == ["close 260", "reset 0 260", "failed 260"] && (run own [(·.stoppedBy 2 0x100)]).2 == ["close 260", "reset 0 260", "failed 260"] && (run own [(·.resetBy 7 0x100), came 7 (data "x")]).2 == []

#guard resets_of_http3

/-- spec 069 FR9: datagrams of HTTP (RFC 9297, 2.1): both ends have to take them; the number of a stream is divided by four; one that is too short or whose number is too large is an error, and one for a stream that is not there says nothing. -/
def datagrams_of_http3 : Bool :=
  let takes : Choices := { settings := { takesDatagrams := true } }
  let connect (choices : Choices) (theirs : List (Nat × Nat)) : Option Connection := do
    let own := (run (connected choices) [came 3 (settings theirs)]).1
    let head : Http2.Head ← Http2.Head.of "CONNECT".toUTF8 (Uri.parse "https://a.example/".toUTF8) false [] (some "webtransport".toUTF8)
    (own.request 4 head true).map (·.1)
  match connect takes [(8, 1), (0x33, 1)] with
  | none => false
  | some own =>
  ((own.datagram 4 "hi".toUTF8).map fun | .datagram bytes => hex bytes | _ => "?") == some "016869" && (own.datagram 0 "hi".toUTF8).isNone && ((connect takes [(8, 1)]).bind (·.datagram 4 "hi".toUTF8)).isNone && (connect takes []).isNone &&
  words (own.onDatagram ⟨#[1, 0x68, 0x69]⟩) == ["datagram 4 hi"] && words (own.onDatagram ⟨#[9, 0x68]⟩) == [] && (words (own.onDatagram ⟨#[]⟩)).contains "close 51" && (words (own.onDatagram ⟨#[0x40]⟩)).contains "close 51" &&
  (words (own.onDatagram ⟨#[0xd0, 0, 0, 0, 0, 0, 0, 0]⟩)).contains "close 51" && words (own.onDatagram ⟨#[1]⟩ (fun _ => false)) == ["reset 4 51", "stop 4 51", "reset 4 51"] &&
  ((connect {} [(8, 1)]).map fun own => (words (own.onDatagram ⟨#[1]⟩)).contains "close 51") == some true

#guard datagrams_of_http3

/-- spec 069 FR9: a tunnel (RFC 9114, 4.4): only the method and the authority go out, the stream stays open, what goes through it is in `DATA` frames, no other frame may come, and a connection that breaks breaks the stream. -/
def tunnels_of_http3 : Bool :=
  let own := (run (connected) [came 3 (settings [])]).1
  let head : Http2.Head := { method := "CONNECT".toUTF8, authority := some "b.example:443".toUTF8 }
  match own.request 0 head false with
  | none => false
  | some (own, acts) =>
    (acts.all fun | .send 0 _ isEnd => !isEnd | _ => true) && (own.sendData 0 "ab".toUTF8 false).map (fun (own, acts) => words (own, acts, [])) == some ["send 0 00026162"] &&
    (run own [came 0 (headers [(":status", "200")] ++ data "cd")]).2 == ["final 0 200", "content 0 cd"] && ((run own [came 0 (headers [(":status", "200")] ++ headers [("x-a", "1")])]).2.contains "close 261") &&
    words (own.breakTunnel 0 false) == ["reset 0 271", "stop 0 271", "send 10 40"] && words (own.breakTunnel 0 true) == ["reset 0 268", "stop 0 268", "send 10 40"] && (own.sendData 0 .empty true).map (fun (own, acts) => words (own, acts, [])) == some ["send 0  end"] &&
    (own.request 4 { head with authority := some "b.example".toUTF8 } false).isNone

#guard tunnels_of_http3

/-- spec 069 FR9, FR14: a WebSocket on a stream (RFC 9220, 3): only a server that has said that it takes the extended `CONNECT` gets one, its frames go in `DATA` both ways, the end of the stream is the end of TCP's connection, and a break is H3_REQUEST_CANCELLED. -/
def web_sockets_of_http3 : Bool :=
  let of (theirs : List (Nat × Nat)) : Option (Connection × List Act) := do
    let own := (run connected [came 3 (settings theirs)]).1
    let head ← Http2.Head.of "CONNECT".toUTF8 (Uri.parse "https://a.example/chat".toUTF8) false [field "sec-websocket-version" "13"] (some "websocket".toUTF8)
    own.request 0 head false
  (of []).isNone && (of [(8, 0)]).isNone && (of [(8, 1)]).any fun (own, acts) =>
    acts.all (fun | .send 0 _ isEnd => !isEnd | _ => true) &&
    (run own [came 0 (headers [(":status", "200")] ++ data "ab"), came 0 (data "c") true]).2 == ["final 0 200", "content 0 ab", "content 0 c", "done 0"] &&
    (run own [came 0 (headers [(":status", "200")]), (·.resetBy 0 ErrorCode.H3_REQUEST_CANCELLED)]).2.contains "reset 0 268" && words (own.breakTunnel 0 true) == ["reset 0 268", "stop 0 268", "send 10 40"]

#guard web_sockets_of_http3

/-- spec 069 FR9: what a client may not send (RFC 9114, 4.1 and 4.2): a second request on a stream, and fields of a connection, which are left out; trailers end a request; and one that is larger than the server takes goes out, and whoever asks can know that (RFC 9114, 4.2.2). -/
def requests_of_http3 : Bool :=
  let own := (run (connected) [came 3 (settings [(6, 200)])]).1
  let head (fields : Fields) : Option Http2.Head := Http2.Head.of "POST".toUTF8 (Uri.parse "https://a.example/b?c".toUTF8) false fields
  let can (own : Connection) (id : Nat) (fields : Fields) : Bool := ((head fields).bind fun head => own.request id head true).isSome
  can own 0 [] && can own 0 [field "x-a" ("".pushn 'a' 200)] && ((head []).map own.isTooLarge) == some false && ((head [field "x-a" ("".pushn 'a' 200)]).map own.isTooLarge) == some true && !can own 1 [] && !can (((head []).bind fun head => (own.request 0 head true).map (·.1)).getD own) 0 [] &&
  (head [field "Connection" "close", field "X-A" "1"]).map (fun own => own.headers.map fun one => text one.name) == some ["x-a"] &&
  (((head []).bind fun head => own.request 0 head true).bind fun (own, _) => (own.sendTrailers 0 { trailers := ["x-t"] } [field "x-t" "1"]).map fun (own, acts) => (acts.length, (own.stream? 0).any Stream.isSending, (own.sendData 0 .empty true).isSome)) == some (1, false, false) &&
  (((head []).bind fun head => own.request 0 head true).bind fun (own, _) => own.sendTrailers 0 {} [field "x-t" "1"]).isNone

#guard requests_of_http3

/-- spec 069 FR9: how long content has to be (RFC 9114, 4.1.2): no longer than its field says, and shorter where the stream ends. -/
def lengths_of_http3 : Bool :=
  let of (length : String) (bytes : Bytes) : List String := (run begun [came 3 (settings []), came 0 (headers [(":status", "200"), ("content-length", length)] ++ bytes) true]).2.drop 1
  of "2" (data "hi") == ["final 0 200", "content 0 hi", "done 0"] && of "3" (data "hi") == ["final 0 200", "content 0 hi", "done 0"] && of "1" .empty == ["final 0 200", "done 0"] &&
  of "1" (data "hi") == ["stop 0 270", "send 10 40", "final 0 200", "reset 0 270"] && (of "x" .empty).contains "reset 0 270"

#guard lengths_of_http3

/-- spec 069 FR9: values of fields (RFC 9114, 10.3): NUL, CR and LF make a response malformed, blanks at the ends go, and other characters stay; a name has to be a token in small letters. -/
def values_of_http3 : Bool :=
  let of (name value : String) : Option (List (String × String)) := (begun.received (fun _ => true) 0 (headers [(":status", "200"), (name, value)]) false).2.2.findSome? fun
    | .part _ (.final _ fields) => some (fields.map fun one => (text one.name, text one.value))
    | _ => none
  of "x-a" " a\x01b\t" == some [("x-a", "a\x01b")] && ["a\x00b", "a\rb", "a\nb"].all (fun own => (of "x-a" own).isNone) && ["X-a", "x a", "x(", "", "x\xe9", "connection", "upgrade"].all (fun own => (of own "1").isNone) &&
  of "te" "trailers" == some [] && (of "te" "gzip").isNone

#guard values_of_http3

/-- spec 069 FR9: limits (RFC 9114, 4.2.2, 7.1 and 10.5): a list of fields that is larger than we take ends its request, a frame that is too long the connection, and so does too much that brings nothing; and no frame waits for its end but for what has to be read whole. -/
def limits_of_http3 : Bool :=
  let small := begun { settings := { maxFieldSection := some 60 }, mostFrame := 100, mostIdle := 3 }
  (run small [came 0 (headers [(":status", "200"), ("x-a", "1")])]).2 == ["stop 0 268", "reset 0 268"] && ((run small [came 0 ⟨#[1, 0x40, 200]⟩]).2.contains "close 263") &&
  ((run small [came 7 ⟨#[0x21]⟩, came 11 ⟨#[0x21]⟩, came 15 ⟨#[0x21]⟩, came 19 ⟨#[0x21]⟩]).2.contains "close 263") &&
  (run (begun) [came 0 (headers [(":status", "200")]), came 0 ⟨#[0, 0x7f, 0xff, 0x61]⟩, came 0 ⟨#[0x62]⟩]).2 == ["final 0 200", "content 0 a", "content 0 b"]

#guard limits_of_http3

end Net.Test.Http3
