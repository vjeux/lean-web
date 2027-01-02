import Net.Gen.Examples.Rfc6455
import Net.WebSocket.Connection

/-!
# Tests of WebSocket

The frames and the handshake that RFC 6455 shows, its rules at their limits, the messages of RFC 7692, and a client from its first byte to
its last one. What browsers do of the same is in `spec-data/rfc6455/2011-12/examples.txt`.
-/

namespace Net.Test.WebSocket

open Net.Http Net.WebSocket

def text (own : Bytes) : String := (String.fromUTF8? own).getD "?"

def hex (own : Bytes) : List Nat := own.toList.map (·.toNat)

def bytes (own : List Nat) : Bytes := ⟨(own.map Nat.toUInt8).toArray⟩

def hello : Bytes := "Hello".toUTF8

def key : Bytes := bytes [0x37, 0xfa, 0x21, 0x3d]

/-- spec 069 FR2, FR14: the frames of RFC 6455, 5.7, written and read: a text with a mask and without one, a text in two parts, a Ping with its Pong, and the
two longer forms of a length. [RFC 6455: 5.7/1 to 14] -/
def frames_of_rfc6455 : Bool :=
  let writes (own : Frame) (out : List Nat) : Bool := own.write?.map hex == some out && Frame.read (bytes out) == .frame own .empty
  let long (size : Nat) (head : List Nat) : Bool :=
    let own : Frame := { opcode := 2, payload := ⟨Array.replicate size 7⟩ }
    own.write?.map (fun own => hex (own.extract 0 head.length)) == some head && own.write?.map (·.size) == some (size + head.length)
  writes { opcode := 1, payload := hello } [0x81, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f] &&
  writes { opcode := 1, payload := hello, mask := some key } [0x81, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58] &&
  writes { opcode := 1, payload := "Hel".toUTF8, isFinal := false } [0x01, 0x03, 0x48, 0x65, 0x6c] &&
  writes { opcode := 0, payload := "lo".toUTF8 } [0x80, 0x02, 0x6c, 0x6f] &&
  writes { opcode := 9, payload := hello } [0x89, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f] &&
  writes { opcode := 10, payload := hello, mask := some key } [0x8a, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58] &&
  long 256 [0x82, 0x7e, 0x01, 0x00] && long 65536 [0x82, 0x7f, 0, 0, 0, 0, 0, 1, 0, 0]

#guard frames_of_rfc6455

/-- spec 069 FR2, FR14: a length is read in its shortest form only, and with its first bit unset (RFC 6455, 5.2); a head is read before its payload is there. -/
def lengths_of_frames : Bool :=
  let read (own : List Nat) : String := match Frame.read (bytes own) with
    | .more none => "more"
    | .more (some head) => s!"more of {head.length}"
    | .wrong => "wrong"
    | .frame own rest => s!"{own.payload.size} and {rest.size}"
  read [0x81] == "more" && read [0x81, 5] == "more of 5" && read [0x81, 1, 97, 98] == "1 and 1" && read [0x81, 0] == "0 and 0" &&
  read [0x81, 126, 0] == "more" && read [0x81, 126, 0, 125] == "wrong" && read [0x81, 126, 0, 126] == "more of 126" &&
  read [0x81, 127, 0, 0, 0, 0, 0, 0, 255, 255] == "wrong" && read [0x81, 127, 0, 0, 0, 0, 0, 1, 0, 0] == "more of 65536" &&
  read [0x81, 127, 128, 0, 0, 0, 0, 1, 0, 0] == "wrong" && read [0x81, 127, 127, 255, 255, 255, 255, 255, 255, 255] == "more of 9223372036854775807" &&
  ({ opcode := 16 } : Frame).write?.isNone && ({ opcode := 1, mask := some (bytes [1, 2, 3]) } : Frame).write?.isNone

#guard lengths_of_frames

def chat (uri : String := "ws://server.example.com/chat") (protocols : List String := ["chat", "superchat"]) : Option Offer := do
  let address ← Address.of? (Uri.parse uri.toUTF8)
  return { address, nonce := "the sample nonce".toUTF8, origin := some "http://example.com".toUTF8, protocols := protocols.map String.toUTF8 }

/-- spec 069 FR14: the handshake that RFC 6455 shows (1.2, 1.3), whose nonce says what it is; and the key of 4.1, as erratum 3150 has it. [RFC 6455: 4.1/47, 60] -/
def handshake_of_rfc6455 : Bool :=
  let asked := (chat.bind Offer.request).map fun own => text own.write
  let lines := ["GET /chat HTTP/1.1", "Host: server.example.com", "Upgrade: websocket", "Connection: Upgrade",
    "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==", "Origin: http://example.com", "Sec-WebSocket-Version: 13", "Sec-WebSocket-Protocol: chat, superchat",
    "Sec-WebSocket-Extensions: permessage-deflate; client_max_window_bits"]
  asked == some (String.join (lines.map (· ++ "\r\n")) ++ "\r\n") &&
  text (acceptFor "dGhlIHNhbXBsZSBub25jZQ==".toUTF8) == "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=" &&
  (chat.map fun own => text { own with nonce := bytes ((List.range 16).map (· + 1)) }.key) == some "AQIDBAUGBwgJCgsMDQ4PEA=="

#guard handshake_of_rfc6455

/-- spec 069 FR14: what an address of WebSocket means (RFC 6455, 3), and which ones are none. -/
def addresses_of_rfc6455 : Bool :=
  let of (uri : String) : Option (String × Nat × String × Bool × String) := (Address.of? (Uri.parse uri.toUTF8)).map fun own =>
    (text own.host, own.port, text own.resource, own.isSecure, text own.write)
  of "ws://example.com/chat" == some ("example.com", 80, "/chat", false, "ws://example.com/chat") &&
  of "WSS://Example.COM" == some ("example.com", 443, "/", true, "wss://example.com/") &&
  of "wss://example.com:80?a=%23" == some ("example.com", 80, "/?a=%23", true, "wss://example.com:80/?a=%23") &&
  of "ws://[::1]:8080/a?" == some ("[::1]", 8080, "/a?", false, "ws://[::1]:8080/a?") &&
  ["http://example.com/", "ws:///a", "ws://example.com/#", "ws://example.com/a#b", "ws://example.com:65536/", "ws:a", "//example.com/", "ws://a b/"].all
    fun uri => (of uri).isNone

#guard addresses_of_rfc6455

/-- spec 069 FR14: a connection goes through a proxy as a tunnel, and only one at a time is made to the same machine and port (RFC 6455, 4.1). -/
def ways_of_rfc6455 : Bool :=
  let origin (own : String) : Option Origin := (Uri.parse own.toUTF8).origin?
  let route (uri proxy : String) := (Address.of? (Uri.parse uri.toUTF8)).bind (·.route (origin proxy))
  let (here, there) := (Peer.address (bytes [127, 0, 0, 1]) 80, Peer.address (bytes [127, 0, 0, 1]) 81)
  route "ws://a.test/b" "http://proxy.test" == (do return .tunnel (← origin "http://proxy.test") (← origin "http://a.test")) &&
  route "wss://a.test/b" "" == (do return .direct (← origin "https://a.test")) &&
  (route "wss://a.test/b" "http://proxy.test").map (·.serverNames.map (·.map text)) == some [some "a.test"] &&
  ({ https := origin "http://s.test", http := origin "http://h.test" } : Proxies).choose == origin "http://s.test" &&
  mayConnect 2 [there] here && !mayConnect 2 [here] here && mayConnect 2 [.name "a".toUTF8 80, here] (.name "b".toUTF8 80) &&
  !mayConnect 2 [.name "a".toUTF8 80, .name "c".toUTF8 80] (.name "b".toUTF8 80)

#guard ways_of_rfc6455

/-- spec 069 FR14: a client may not ask with a key of another size, with a subprotocol twice, empty or no token, or with a field of its own that the handshake
has (RFC 6455, 4.1). -/
def offers_of_rfc6455 : Bool :=
  let may (change : Offer → Offer) (protocols : List String := []) : Bool := ((chat (protocols := protocols)).bind fun own => (change own).request).isSome
  may id ["a", "A"] && !may id ["a", "a"] && !may id [""] && !may id ["a b"] && !may ({ · with nonce := hello }) &&
  may ({ · with others := [field "Cookie" "a=b"] }) && !may ({ · with others := [field "sec-websocket-key" "a"] }) &&
  !may ({ · with deflates := [{ serverWindowBits := some 7 }] }) && may ({ · with deflates := [{ serverWindowBits := some 8 }, {}] })

#guard offers_of_rfc6455

/-- The answer of a server that takes the connection. -/
def accepted (more : List (String × String) := []) : Bytes :=
  let lines := ["HTTP/1.1 101 Switching Protocols", "Upgrade: websocket", "Connection: Upgrade", "Sec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo="]
  let more := more.map fun ((name, value) : String × String) => s!"{name}: {value}"
  (String.join ((lines ++ more).map (· ++ "\r\n")) ++ "\r\n").toUTF8

def shown : Event → String
  | .opened own => s!"open {text (own.protocol.getD .empty)}"
  | .refused _ => "refused"
  | .message true data => s!"text {text data}"
  | .message false data => s!"binary {hex data}"
  | .pong data => s!"pong {text data}"
  | .failed why => s!"fail {why.number}"
  | .closed code reason isClean => s!"close {code} {text reason} {isClean}"

/-- A frame that goes out. -/
def sent (own : Frame) : String :=
  s!"{if own.rsv1 then "compressed " else ""}{own.opcode}{if own.isFinal then "" else "+"} {if own.opcode = 8 then toString (hex own.payload) else text own.payload}"

/-- What a client does of it when its server says `all` piece by piece, and ends the connection then if it `ends`. -/
def talk (all : List Bytes) (ends : Bool := false) (choices : Choices := {}) (change : Offer → Offer := id) : List String × List String × State :=
  match chat.bind fun own => Client.start (change own) choices with
  | none => ([], [], .closed)
  | some (client, _) =>
    let (client, events, frames) := all.foldl (fun (client, events, frames) piece =>
      let step := client.receive piece
      (step.own, events ++ step.events, frames ++ step.frames)) (client, [], [])
    let last := if ends then client.ended else { own := client }
    ((events ++ last.events).map shown, (frames ++ last.frames).map sent, last.own.state)

/-- spec 069 FR14: a whole connection, in one piece and byte by byte: a text in two parts with a Ping between them, and a Close that is answered with the same. -/
def connection_of_rfc6455 : Bool :=
  let said := accepted [("Sec-WebSocket-Protocol", "chat")] ++ bytes [1, 3] ++ "Hel".toUTF8 ++ bytes [0x89, 1, 97, 0x80, 2] ++ "lo".toUTF8 ++
    bytes [0x88, 5, 3, 232] ++ "bye".toUTF8 ++ bytes [0x81, 1, 97]
  let whole := talk [said] true
  whole == (["open chat", "text Hello", "close 1000 bye true"], ["10 a", "8 [3, 232, 98, 121, 101]"], .closed) &&
    talk (said.toList.map fun own => ⟨#[own]⟩) true == whole && (talk [said]).2.2 == .closing

#guard connection_of_rfc6455

/-- spec 069 FR14: what a server may not say, each behind an accepted handshake, with the code that the client closes with (RFC 6455, 5.1, 5.2, 5.4, 5.5 and 8.1): a mask, bits and
opcodes that nobody knows, control frames that are long or in parts, messages that don't begin or end, a Close with one byte, with a code that is never sent or with a reason that
is no UTF-8, and a text that is none. Nothing behind it is heard. -/
def mistakes_of_rfc6455 : Bool :=
  let with_ (own : List Nat) : List String × List String × State := talk [accepted ++ bytes (own ++ [0x81, 1, 97])]
  let fails (own : List Nat) (code : Nat := 1002) : Bool :=
    with_ own == (["open ", s!"fail {code}", "close 1006  false"], [s!"8 {[code / 256, code % 256]}"], .closed)
  [[0x81, 0x80, 0, 0, 0, 0], [0xc1, 0], [0xa1, 0], [0x91, 0], [0x83, 0], [0x8b, 0], [0x89, 126, 0, 126], [9, 0], [0x80, 0], [1, 1, 97, 0x81, 1, 98], [0x88, 1, 3],
    [0x88, 2, 3, 237], [0x88, 2, 3, 238], [0x88, 2, 3, 247], [0x88, 3, 3, 232, 255], [0x81, 126, 0, 1, 97]].all (fails ·) &&
  fails [0x81, 1, 255] 1007 && fails [1, 1, 0xc3, 0x80, 1, 0x61] 1007 && (with_ [0x82, 1, 255]).1 == ["open ", "binary [255]", "text a"] &&
  talk [accepted ++ bytes [0x82, 3]] false { mostMessage := 2 } == (["open ", "fail 1009", "close 1006  false"], ["8 [3, 241]"], .closed) &&
  talk [accepted ++ bytes [2, 2, 1, 2, 0x80, 1]] false { mostMessage := 2 } == (["open ", "fail 1009", "close 1006  false"], ["8 [3, 241]"], .closed)

#guard mistakes_of_rfc6455

/-- spec 069 FR14: answers that make no connection: another status, `Upgrade` or `Connection` that say something else, another `Sec-WebSocket-Accept`, and a subprotocol or an extension
that nobody asked for (RFC 6455, 4.1). Nothing is sent then. A client without "permessage-deflate" that needs it closes with 1010. -/
def answers_of_rfc6455 : Bool :=
  let refuses (own : Bytes) : Bool := talk [own] == (["refused", "close 1006  false"], [], .closed)
  refuses "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n".toUTF8 && refuses "HTTP/1.1 101 \r\nUpgrade: h2c\r\nConnection: Upgrade\r\n\r\n".toUTF8 &&
  [("Sec-WebSocket-Protocol", "other"), ("Sec-WebSocket-Protocol", "chat, superchat"), ("Sec-WebSocket-Extensions", "foo"), ("Upgrade", "websocket"),
    ("Sec-WebSocket-Extensions", "permessage-deflate, permessage-deflate"), ("Sec-WebSocket-Extensions", "permessage-deflate; a"),
    ("Sec-WebSocket-Accept", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")].all (fun one => refuses (accepted [one])) &&
  talk [accepted [("Set-Cookie", "a=b"), ("Sec-WebSocket-Extensions", "permessage-deflate; client_max_window_bits=\"9\"")]] == (["open "], [], .isOpen) &&
  talk [accepted] true {} ({ · with needsDeflate := true }) ==
    (["open ", "close 1006  false"], [s!"8 {[3, 242] ++ hex "permessage-deflate".toUTF8}"], .closed)

#guard answers_of_rfc6455

/-- A connection, and the client behind some steps of it. -/
def opened (choices : Choices := {}) (deflate : Option (Compression.Deflate.Agreement × Compression.Deflate.Agreement) := none) : Connection :=
  { choices, deflate }

/-- spec 069 FR14: what goes out (RFC 6455, 5.4 to 6.1): a message in one frame or in parts of a size, a text only where it is UTF-8, nothing behind a Close, and a Close only with a code
that may be sent and in 125 bytes. -/
def messages_that_go_out : Bool :=
  let send (own : Connection) (data : Bytes) (isText := true) : Option (List String) := (own.send isText data).map (·.frames.map sent)
  let close (code : Nat) (reason : Bytes := .empty) : Option (List String) := (opened.close (some { code, reason })).map (·.frames.map sent)
  let after := (opened.close).map (·.own)
  send opened hello == some ["1 Hello"] && send opened .empty == some ["1 "] && send opened hello false == some ["2 Hello"] &&
  send (opened { mostInFrame := some 2 }) hello == some ["1+ He", "0+ ll", "0 o"] && send (opened { mostInFrame := some 5 }) hello == some ["1 Hello"] &&
  (send opened (bytes [255])).isNone && (send opened (bytes [255]) false).isSome &&
  (after.bind fun own => own.send true hello).isNone && (after.bind fun own => own.close).isNone && (after.map (·.state)) == some .closing &&
  close 1000 "a".toUTF8 == some ["8 [3, 232, 97]"] && (opened.close).map (·.frames.map sent) == some ["8 []"] &&
  [999, 1004, 1005, 1006, 1012, 1015, 2999, 5000].all (fun code => (close code).isNone) && [1000, 1011, 3000, 4999].all (fun code => (close code).isSome) &&
  (close 1000 ⟨Array.replicate 123 97⟩).isSome && (close 1000 ⟨Array.replicate 124 97⟩).isNone && (close 1000 (bytes [255])).isNone &&
  ((opened.signal false hello).map (·.frames.map sent)) == some ["9 Hello"] && (opened.signal true ⟨Array.replicate 126 97⟩).isNone

#guard messages_that_go_out

/-- spec 069 FR14: how a connection ends (RFC 6455, 5.5.1, 7.1 and 7.4.1): with the code and the reason of the server's Close, with 1005 where it says none, with 1006 where there was none; a Ping behind a
Close of ours is answered, and one behind the server's is not; and a client whose patience is over ends it. -/
def ends_of_rfc6455 : Bool :=
  let run (own : Connection) (all : List Nat) : Step := own.receive (bytes all)
  let close (own : Connection) := ((own.close (some { code := 1000 })).map (·.own)).getD own
  let end_ (own : Connection) : List String := own.ended.events.map shown
  end_ (run opened [0x88, 2, 3, 233]).own == ["close 1001  true"] && end_ (run opened [0x88, 0]).own == ["close 1005  true"] &&
  end_ opened == ["close 1006  false"] && end_ (close opened) == ["close 1006  false"] && end_ (run (close opened) [0x88, 2, 3, 232]).own == ["close 1000  true"] &&
  (run (close opened) [0x88, 2, 3, 232]).frames.isEmpty && ((run (close opened) [0x89, 1, 97]).frames.map sent) == ["10 a"] &&
  (run opened [0x88, 0, 0x89, 0]).frames.length == 1 && !opened.expired.ends && (close opened).expired.ends &&
  ((run (opened { answersEveryPing := false }) [0x89, 1, 97, 0x89, 1, 98]).frames.map sent) == ["10 b"] &&
  ((run opened [0x89, 1, 97, 0x89, 1, 98]).frames.map sent) == ["10 a", "10 b"] && ((run opened [0x8a, 1, 97]).events.map shown) == ["pong a"]

#guard ends_of_rfc6455

/-- spec 069 FR14: the messages that RFC 7692 shows (7.2.3): in one frame, in parts with the bit at the first one alone, with what the one before had in the window, without compression, and with a last
block; an uncompressed one between them; and the bit where it may not stand. -/
def compressed_messages_of_rfc7692 : Bool :=
  let both := some (({} : Compression.Deflate.Agreement), ({} : Compression.Deflate.Agreement))
  let run (all : List Nat) : List String := ((opened {} both).receive (bytes all)).events.map shown
  let first := [0xc1, 7, 0xf2, 0x48, 0xcd, 0xc9, 0xc9, 0x07, 0x00]
  run first == ["text Hello"] && run [0x41, 3, 0xf2, 0x48, 0xcd, 0x80, 4, 0xc9, 0xc9, 0x07, 0x00] == ["text Hello"] &&
  run (first ++ [0xc1, 5, 0xf2, 0x00, 0x11, 0x00, 0x00]) == ["text Hello", "text Hello"] &&
  run (first ++ [0x81, 1, 97, 0xc1, 5, 0xf2, 0x00, 0x11, 0x00, 0x00]) == ["text Hello", "text a", "text Hello"] &&
  run [0xc1, 0x0b, 0x00, 0x05, 0x00, 0xfa, 0xff, 0x48, 0x65, 0x6c, 0x6c, 0x6f, 0x00] == ["text Hello"] &&
  run [0xc1, 8, 0xf3, 0x48, 0xcd, 0xc9, 0xc9, 0x07, 0x00, 0x00] == ["text Hello"] &&
  run [0x41, 1, 0xf2, 0xc0, 0] == ["fail 1002", "close 1006  false"] && run [0xc9, 0] == ["fail 1002", "close 1006  false"] &&
  run [0xc1, 1, 0xff] == ["fail 1007", "close 1006  false"]

#guard compressed_messages_of_rfc7692

/-- spec 069 FR14: what the client compresses is read again as what it was, with the bit at the first frame alone, also in parts; a client that does not want to sends it as it is. -/
def messages_that_go_out_compressed : Bool :=
  let both := some (({} : Compression.Deflate.Agreement), ({} : Compression.Deflate.Agreement))
  let goes (choices : Choices) (data : Bytes) : Option (List Frame) := ((opened choices both).send true data).map (·.frames)
  let reads (frames : List Frame) : List String := ((opened {} both).receive (frames.foldl (fun all own => all ++ (own.write?).getD .empty) .empty)).events.map shown
  let long := String.join (List.replicate 20 "Hello ")
  (goes {} long.toUTF8).map reads == some [s!"text {long}"] && (goes { mostInFrame := some 3 } long.toUTF8).map reads == some [s!"text {long}"] &&
  (goes { mostInFrame := some 3 } long.toUTF8).map (fun all => (all.map (·.rsv1)).take 2) == some [true, false] &&
  (goes { compresses := false } hello).map (·.map sent) == some ["1 Hello"]

#guard messages_that_go_out_compressed

/-- spec 069 FR14: the lists of `Sec-WebSocket-Extensions` that RFC 6455 and RFC 7692 show, and others that are none. [RFC 6455: 9.1/3 to 5; RFC 7692: 5.2/2 to 11] -/
def extensions_of_rfc6455 : Bool :=
  let of (lines : List String) : Option (List (String × List (String × Option String))) := match extensionsOf (lines.map (field "Sec-WebSocket-Extensions")) with
    | some (.ok all) => some (all.map fun own => (text own.name, own.parameters.map fun (name, value) => (text name, value.map text)))
    | _ => none
  let two := some [("foo", []), ("bar", [("baz", some "2")])]
  Net.Examples.Rfc6455.extensions.all (fun own => of [own] == two) && of ["foo", "bar; baz=2"] == two &&
  of ["permessage-foo; x=10"] == some [("permessage-foo", [("x", some "10")])] && of ["permessage-foo; x=\"10\""] == of ["permessage-foo; x=10"] &&
  of ["permessage-foo; use_y, permessage-foo"] == some [("permessage-foo", [("use_y", none)]), ("permessage-foo", [])] &&
  of ["permessage-foo; x=\"1 0\""] == none && of ["a b"] == none && of ["a;"] == none && of ["a; =b"] == none &&
  versionsOf [field "Sec-WebSocket-Version" "13", field "Sec-WebSocket-Version" "8, 7"] == [13, 8, 7] && versionsOf [field "Sec-WebSocket-Version" "256"] == []

#guard extensions_of_rfc6455

/-- spec 069 FR14: on a stream of HTTP/2 the request is the one that RFC 8441 shows (5.1), and a connection comes of a status from 200 to 299, whose server says nothing of a key. -/
def streams_of_rfc8441 : Bool :=
  let fields := (chat "wss://server.example.com/chat" |>.bind Offer.head).map fun own => own.fields.map fun own => (text own.name, text own.value)
  let answers (status : Nat) (all : Fields := []) : Option Bool := chat.map fun own => (own.answered status all true).toOption.isSome
  fields == some [(":method", "CONNECT"), (":scheme", "https"), (":authority", "server.example.com"), (":path", "/chat"), (":protocol", "websocket"),
    ("origin", "http://example.com"), ("sec-websocket-version", "13"), ("sec-websocket-protocol", "chat, superchat"),
    ("sec-websocket-extensions", "permessage-deflate; client_max_window_bits")] &&
  answers 200 == some true && answers 299 == some true && answers 101 == some false && answers 300 == some false && answers 404 == some false &&
  answers 200 [field "sec-websocket-protocol" "chat"] == some true && answers 200 [field "sec-websocket-protocol" "other"] == some false

#guard streams_of_rfc8441

/-- spec 069 FR14: a client waits a little before it comes again, and longer each time, but not for ever (RFC 6455, 7.2.3). -/
def waits_of_rfc6455 : Bool :=
  let all := (List.range 12).map fun failures => (delayBefore failures 0, delayBefore failures (2 ^ 40 - 1))
  all.head? == some (0, 0) && all.all (fun (least, some_) => least ≤ 60000 && some_ ≤ 60000) && delayBefore 1 5000 == 5000 && delayBefore 1 5001 == 0 &&
  delayBefore 2 0 == 5000 && delayBefore 3 0 == 10000 && delayBefore 9 0 == 30000

#guard waits_of_rfc6455

/-- spec 069 FR14: what goes out is masked, each frame with its own key (RFC 6455, 5.3), and there is no frame without one. -/
def masks_of_rfc6455 : Bool :=
  let frames := framesOf (some 3) true false hello
  let out := Frame.writeAll [key, bytes [1, 2, 3, 4]] frames
  let first := out.map Frame.read
  (first matches some (.frame { mask := some _, .. } _)) && (Frame.writeAll [key] frames).isNone && (Frame.writeAll [key, hello] frames).isNone &&
  hex (masked key hello) == [0x7f, 0x9f, 0x4d, 0x51, 0x58] && masked key (masked key hello) == hello

#guard masks_of_rfc6455

end Net.Test.WebSocket
