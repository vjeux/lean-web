# Network protocols

The network below Fetch: the bytes that a browser sends, and how it reads what comes back. HTTP/1.1, 2 and 3, QUIC, TLS, DNS, WebSocket, the transports of WebRTC, and cookies.

**What is here so far:** the messages of TLS and DTLS, 1.2 and 1.3, with those of the RFCs that add to them, Encrypted Client Hello and Certificate Transparency among them; and the packets and frames of QUIC, HTTP/2 and HTTP/3, with the streams and capsules of WebTransport; and the packets of SCTP that carry the data channels of WebRTC. The grammars of what is written as text: the fields of HTTP, addresses, the description of a session for WebRTC. And all of HTTP but version 3, as a client has it: requests and responses, HTTP/1.1, HTTP/2 with HPACK, structured fields, and the cache; and what a server of HTTP/1.1 reads, and a server of HTTP/2. And a client of TLS, 1.3 and 1.2, with its records, and a server of both. And QUIC, versions 1 and 2, from its handshake to its last packet. And of the DNS the names, with the order in which a client asks the servers of a service. All of it is made from the RFCs' own definitions when you build. Nothing connects to anything yet.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Net`. Each block below is a whole file, and `-- …` has what a command prints.

**Each message is a type, and has a `codec`** that writes its values as bytes and reads them. The names are those of the RFCs:

```lean
import Compression.Bytes
import Net.Gen.Tls.Tls13
open Net Net.Tls

open Compression (hex)

-- the key that a client offers for a key exchange (RFC 9846, 4.3.8)
def share : Tls13.KeyShareEntry := { group := .x25519, key_exchange := hex "9370 b2c9" }

#eval Tls13.KeyShareEntry.codec.write share
-- Except.ok hex "001d 0004 9370 b2c9"

#eval Tls13.KeyShareEntry.codec.parse (hex "001d 0004 9370 b2c9")
-- Except.ok { group := .x25519, key_exchange := hex "9370 b2c9" }

-- a message with everything around it: 32 bytes of hash, and certificates that are X.509's
def message := hex "0800 000e 000c 0010 0008 0006 0568 7474 7031"
#eval (Tls13.Handshake.codec 32 .X509).parse message
-- Except.ok { msg_type := .encrypted_extensions,
--   variant := Net.Tls13.Handshake.Variant.encrypted_extensions
--                { extensions := [{ extension_type := .application_layer_protocol_negotiation,
--                                   extension_data := hex "0006 0568 7474 7031" }] } }
```

`Net.Tls` has what the versions of TLS share, first of all their codes; `Net.Tls12`, `Net.Tls13`, `Net.Dtls12` and `Net.Dtls13` have the messages of a version, `Net.Ech` those of Encrypted Client Hello, and `Net.Ct` and `Net.Ct2` those of Certificate Transparency. What a message needs to know from elsewhere, such as the length of a hash, is an argument.

**Packets and frames are the same:** `Net.Quic`, `Net.Http2` and `Net.Http3` have them, each with one type `Frame` for all of its frames, and `Net.Http` has capsules. What always has the same value, or follows from the rest, is not in the type:

```lean
import Compression.Bytes
import Net.Gen.Packets.Http2
import Net.Gen.Packets.Quic
open Net

open Compression (hex)

-- two settings that a client sends in HTTP/2 (RFC 9113, 6.5)
#eval Http2.Frame.codec.parse (hex "00000c 04 00 00000000 0002 00000000 0004 00600000")
-- Except.ok (Net.Http2.Frame.settings
--   { unused_flags := 0,
--     ack_flag := false,
--     reserved := false,
--     setting := [{ identifier := 2, value := 0 }, { identifier := 4, value := 6291456 }] })

-- how much more a stream may send, in as few bytes as QUIC needs for the numbers (RFC 9000, 19.10)
def more : Quic.Frame := .max_stream_data { stream_id := 4, maximum_stream_data := 1048576 }
#eval Quic.PacketPayload.codec.write { frame := [.ping {}, more] }
-- Except.ok hex "0111 0480 1000 00"

-- the last frame of a packet can go to its end without saying how long it is (RFC 9000, 19.8)
#eval Quic.PacketPayload.codec.parse (hex "01 0804 6869")
-- Except.ok { frame := [Net.Quic.Frame.ping {  },
--             Net.Quic.Frame.stream
--               { fin := false, stream_id := 4, offset := none, stream_data := hex "6869", length := none }] }
```

**What is written as text has a grammar.** Each rule of an RFC is a value with its name, `field-name` as `field_name`: `Net.Grammar.Http` has those of HTTP's fields, `Net.Grammar.Uri` those of addresses, `Net.Grammar.Sdp` those of a session. `find` gives the rules that are in some text, and `accepts` says whether a rule gives it:

```lean
import Net.Gen.Grammar.Http
import Net.Grammar.Find
open Net Net.Grammar

/-- The texts of a rule in a text that another one gives. -/
def found (whole rule : Abnf) (text : String) : Option (List String) := do
  let texts ← Found.texts text.toUTF8 rule (← whole.find text.toUTF8)
  return texts.map String.fromUTF8!

-- the address of a server (RFC 3986, 3.2.2)
#eval found Uri.URI Uri.host "https://[2001:db8::7]:8443/a?b"
-- some ["[2001:db8::7]"]

-- the type of what a server sends (RFC 9110, 8.3.1), and one without a subtype
#eval found Http.media_type Http.parameter "text/html; charset=utf-8;q=1"
-- some ["charset=utf-8", "q=1"]
#eval found Http.media_type Http.parameter "text; charset=utf-8"
-- none

-- who reads a list passes over its empty elements, and who writes one has none (RFC 9110, 5.6.1)
#eval (Http.list .recipient 1 Http.token).accepts "gzip, , br".toUTF8
-- true
#eval (Http.list .sender 1 Http.token).accepts "gzip, , br".toUTF8
-- false
```

**What is wrong has a name and a place,** when bytes are read and when they are written: the fields that it is in, and for bytes the one with which it begins.

```lean
import Compression.Bytes
import Net.Gen.Tls.Tls13
open Net Net.Tls

open Compression (hex)

-- the bytes end in the middle of the key
#eval Tls13.KeyShareEntry.codec.parse (hex "001d 0004 9370 b2")
-- Except.error { wrong := Net.Wrong.short, path := ["key_exchange"], pos := some 4 }

-- a byte more than the message has
#eval Tls13.KeyUpdate.codec.parse (hex "0000")
-- Except.error { wrong := Net.Wrong.excess, path := [], pos := some 1 }

-- a key without bytes is none: `opaque key_exchange<1..2^16-1>`
#eval Tls13.KeyShareEntry.codec.write { group := .x25519, key_exchange := .empty }
-- Except.error { wrong := Net.Wrong.length, path := ["key_exchange"], pos := none }

-- what others send can have another version where the RFC has a fixed one, so `received` reads that too
def record := hex "17 0301 0002 0102"
#eval Tls13.TLSCiphertext.codec.parse record
-- Except.error { wrong := Net.Wrong.value, path := ["legacy_record_version"], pos := some 1 }
#eval Tls13.TLSCiphertext.received.parse record
-- Except.ok { opaque_type := .application_data, legacy_record_version := 769, encrypted_record := hex "0102" }
```

**In a proof of your own:** a codec brings the proof that what it writes is read back, and that it reads nothing else. That holds for every message, so a proof about one needs a line:

```lean
import Net.Gen.Tls.Tls13
open Net

-- Two messages that are written as the same bytes are the same message.
example (n : Nat) (type : Tls.CertificateType) {a b : Tls13.Handshake} {bytes : Bytes}
    (ha : (Tls13.Handshake.codec n type).write a = .ok bytes) (hb : (Tls13.Handshake.codec n type).write b = .ok bytes) : a = b :=
  Codec.write_injective _ ha hb
```

And what is found by a grammar is what the grammar gives, no more and no less:

```lean
import Net.Gen.Grammar.Uri
import Net.Grammar.Find
open Net Net.Grammar

example (text : Bytes) : (Uri.URI.find text).isSome = true ↔ ∃ found, Uri.URI.Gives text 0 [] 0 text.size found :=
  Abnf.find_isSome
```

**HTTP is functions of values.** A connection is a value too: each step takes what came, and gives the next connection with what there is to know. Nothing in it waits, or looks at a clock:

```lean
import Net.Http.Http1
open Net Net.Http

/-- What a client asks for, as the bytes of HTTP/1.1. -/
def request (uri : String) : Option String := do
  let uri := Uri.parse uri.toUTF8
  let target ← targetFor "GET".toUTF8 uri false false
  String.fromUTF8? (Http1.Asked.write { method := "GET".toUTF8, target, host := hostOf uri, fields := [field "Accept" "*/*"] })

#eval request "http://example.org/a?b#c"
-- some "GET /a?b HTTP/1.1\x0d\nHost: example.org\x0d\nAccept: */*\x0d\n\x0d\n"

/-- What comes back, in two pieces. -/
def answers : List Http1.Event :=
  let sent := ({} : Http1.Connection).sent
    { method := "GET".toUTF8, target := .origin "/a?b".toUTF8 none, host := .empty, fields := [] }
  let (own, first) := sent.received
    "HTTP/1.1 200 OK\r\nCache-Control: max-age=60\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhe".toUTF8
  first ++ (own.received "llo\r\n0\r\n\r\n".toUTF8).2

#eval answers.filterMap fun
  | .response own => some (own.status, String.fromUTF8? own.content)
  | _ => none
-- [(200, some "hello")]
```

`Net.Http` has what all versions share: addresses, the fields and what they say, redirects, authentication, conditions, ranges, and the cache (`look` says what to do with a request, `take` what a response does to what is stored). `Net.AltSvc` has where else an origin can be reached, by its field `Alt-Svc` and by HTTP/2's frame, and `OriginSet` for which origins a connection is. `Net.Http1` and `Net.Http2` have a connection each, `Net.Hpack` the compression of fields, and `Net.Structured` the fields that are lists, dictionaries or items:

```lean
import Compression.Bytes
import Net.Http.Hpack
open Net Net.Http

-- a header block that RFC 7541 shows (C.4.1): the size of the table behind it, and the fields that it has
#eval (Hpack.decode {} 4096 {} (Compression.hex "8286 8441 8cf1 e3c2 e5f2 3a6b a0ab 90f4 ff")).toOption.map
  fun (table, fields) => (table.size, fields.map fun (own : Field) => String.fromUTF8! (own.name ++ "=".toUTF8 ++ own.value))
-- some (57, [":method=GET", ":scheme=http", ":path=/", ":authority=www.example.com"])
```

**A server reads messages one after the other,** and so does whoever keeps the books of its own requests. `Net.Http1.Parser` takes bytes and tells what is in them, one thing at a time: that a message begins, its head, pieces of its content, its trailers, its end. Behind each head it waits until you say what follows, for only who has asked knows whether a response has content, and only a server whether it goes on with another protocol. A server that does not read the content of a request says so there, and then nothing behind it is taken for another request, which is proved for all bytes that can come. Everything that it tells has the reader behind it and the bytes that are left, so you can stop anywhere and go on from there:

```lean
import Net.Http.Http1Messages
open Net Net.Http Net.Http1

/-- A piece of a message, in short. -/
def shown : Piece → String
  | .head { start := .request method target, .. } => s!"{String.fromUTF8! method} {String.fromUTF8! target}"
  | .content bytes => String.fromUTF8! bytes
  | .failed why => s!"answered with {why.status}"
  | other => ((toString (repr other)).splitOn ".").getLast!

/-- A server with the bytes that have come. -/
def first := ({ isServer := true } : Parser).read
  "POST /a HTTP/1.1\r\nHost: example.org\r\nContent-Length: 2\r\n\r\nhiFOO".toUTF8.toList

-- it stops behind the head, and has not read the content yet
#eval (first.2.1.map (shown ·.piece), first.2.2.length)
-- (["begins", "POST /a"], 5)

-- until somebody says what follows; then it reads on
#eval ((first.1.answer {}).read first.2.2).2.1.map (shown ·.piece)
-- ["hi", "ends true", "begins"]

-- a method that this server does not have
#eval (({ isServer := true, served := { methods := some ["GET".toUTF8] } } : Parser).read "FOO / HTTP/1.1\r\n".toUTF8.toList).2.1.map (shown ·.piece)
-- ["begins", "answered with 501"]
```

What can be wrong is an `Error`, and `Error.status` is what a server answers to it. An error has the bytes of the line that is wrong left, as far as they are of the last call, and behind it the reader says the same for ever:

| `Error` | What is wrong | Status |
|---|---|---|
| `statusLine` | the first line, or a method that is no token | 400 |
| `method` | a method that this server does not have (`methods`) | 501 |
| `target`, `longTarget` | what stands behind the method; or it is too long (`mostTarget`) | 400, 414 |
| `version`, `major` | what stands there is no version of HTTP; or this server does not speak it (`majors`) | 400, 505 |
| `host` | no `Host`, several, or one that is no host | 400 |
| `field`, `space`, `bareCr` | a name, a value or a folded line; white space before the first field; a CR alone | 400 |
| `tooLong` | a line, a head or trailers that are too long | 400 |
| `length` | a length that is none, or stands beside a transfer coding | 400 |
| `coding`, `unknownCoding` | codings that do not say where the content ends; or one that nobody knows | 400, 501 |
| `chunk`, `extension`, `chunkEnd` | the size of a chunk; what stands behind that, or too much of it in one request (`mostExtensions`); the end of a chunk | 400 |
| `late`, `cut` | bytes behind the last response of a connection, where a server only passes over those behind the last request; the end of the connection in the middle of a message | 400 |

**A server of HTTP/2** is `Net.Http2.Server`. `received` takes the bytes of a client and gives the server behind them, the frames that have to go out at once, and what the client said: a request comes as `Part.request`, with its content and its trailers behind it. `respond`, `sendData` and `sendTrailers` answer it, `promise` pushes, and `announceEnd` and `leave` end the connection. A request that is wrong gets its 400 or 431 by itself, and you never see it. How the fields are written is up to you, as in a client:

```lean
import Net.Http.Http2Server
open Net Net.Http Net.Http2

/-- What a client sends first, and a request for `/a` on stream 1. -/
def fromClient : Option Bytes := do
  let (own, first) ← Connection.start {} []
  let head ← Head.of "GET".toUTF8 (Uri.parse "https://example.org/a".toUTF8) false []
  let picked := head.fields.map fun one => .literal .without (.literal { bytes := one.name }) { bytes := one.value }
  let (_, _, frames) ← own.request head false picked
  return first ++ (← writeFrames frames)

/-- What the server gets to know, and whether the stream is over behind its answer, a 204. -/
def answered : Option (List String × Bool) := do
  let (server, _) ← Server.start {} Server.settings
  let ((server, _, events), _) := server.received (← fromClient)
  let asked := events.filterMap fun
    | .part id (.request head) => some s!"{id}: {String.fromUTF8! head.method} {String.fromUTF8! (head.path.getD .empty)}"
    | _ => none
  -- `:status: 204` stands at 9 in the table that everybody has
  let (server, _) ← server.respond 1 204 [] true [.indexed 9]
  return (asked, (server.own.stream? 1).any (·.state = .closed))

#eval answered
-- some (["1: GET /a"], true)
```

**A connection of TLS 1.3** is a value too. It gives the bytes to send, and takes those that came, together with what somebody found out about the server's certificates. Every random byte comes from you:

```lean
import Net.Tls.Connection
open Net Net.Tls13

-- as many bytes as a client needs, all the same: a real one takes other ones for each connection
def chance : Chance :=
  { random := ⟨Array.replicate 32 1⟩, session := ⟨Array.replicate 32 2⟩
    share := fun group => ⟨Array.replicate (randomSize true group) 3⟩ }

def offer : Offer := { serverName := some "example.org".toUTF8, protocols := ["h2".toUTF8, "http/1.1".toUTF8] }

-- the record with the ClientHello, and nothing to say yet
#eval (Connection.start {} offer chance).map fun (_, bytes, events) => (bytes.size, bytes.extract 0 6, events.length)
-- some (215, hex "1603 0100 d201", 0)
```

What comes from the server goes into `received`. It gives the client's answers and its events: the certificates, for which it waits until you say `certified`, the protocol, data, tickets, and the end. `send` and `close` are for the application.

`Net.Tls.Connection.start` begins one for TLS 1.3 and 1.2, and goes on with what the server picks.

**The server** works the same way. `received` gives away what the client has said, and waits until `answer` has what there is for it: certificates, protocols, and the keys that it knows. This is the one of TLS 1.3:

```lean
import Net.Tls.Connection
import Net.Tls.ServerConnection
open Net Net.Tls13

/-- A key that both ends have, so that nobody needs a certificate. -/
def key : PreShared := { identity := "us".toUTF8, key := ⟨Array.replicate 32 9⟩ }

def ours : Chance :=
  { random := ⟨Array.replicate 32 1⟩, session := ⟨Array.replicate 32 2⟩
    share := fun group => ⟨Array.replicate (randomSize true group) 3⟩ }

def theirs : Chance.OfServer :=
  { random := ⟨Array.replicate 32 4⟩, share := fun group => ⟨Array.replicate (randomSize false group) 5⟩ }

/-- What the client gets to know, and how many bytes went there and back for it. -/
def talk : Option (List String × Nat × Nat) := do
  let (client, hello, _) ← Connection.start {} { protocols := ["h2".toUTF8] } ours [(key, 0)]
  let server ← ServerConnection.start {} {}
  let (server, _, _) := server.received hello
  let (server, flight, _) := server.answer { protocols := ["h2".toUTF8], known := [(0, key)] } theirs 0
  let (_, data) ← server.send "hello".toUTF8
  let (_, _, events) := client.received (flight ++ data)
  let said := events.filterMap fun
    | .handshake (.accepted protocol _) => protocol.map String.fromUTF8!
    | .data bytes => some (String.fromUTF8! bytes)
    | _ => none
  return (said, hello.size, flight.size + data.size)

#eval talk
-- some (["h2", "hello"], 235, 4283)
```

`Service` says what a server speaks and what it does where the text leaves it a choice. `Net.Tls.Tickets` keeps its tickets, and says whether early data have come before.

`Net.Tls.ServerConnection.start` begins a server of both versions, and goes on as that of TLS 1.2 when a ClientHello asks for that one. There a suite goes with a certificate, a scheme and a group, and the server chooses all four together. Here the client has RSA for everything, so it gets the one suite for that, though the server would rather have the other:

```lean
import Net.Tls.ServerVersions
open Net Net.Tls12

/-- What a client wants: two suites, two schemes of signatures, and a curve. -/
def greeting : Greeting :=
  { suites := [.TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256]
    schemes := some [.rsa_pss_rsae_sha256, .rsa_pkcs1_sha256], groups := some [.x25519] }

/-- A certificate of the server with its key; one to look at, which signs nothing. -/
def certificate (name : String) (key : Tls.PeerKey) : Tls13.Candidate :=
  { first := { entry := { variant := .X509 name.toUTF8, extensions := [] }, subject := name.toUTF8, issuer := .empty, signed := .scheme .rsa_pkcs1_sha256 }
    subject := { key }, sign := fun _ _ => none }

/-- The suite, the scheme and the group that the server takes, and the certificate. -/
def chosen : Option (String × Nat × Nat × Nat) :=
  match greeting.choose { suites := greeting.suites } {} [certificate "a curve" (.ecdsa .secp256r1 .empty), certificate "RSA" (.rsa { n := 2 ^ 2047 + 1, e := 3 })] with
  | .ok own => own.ephemeral.map fun (scheme, group) =>
    (String.fromUTF8! own.certificate.first.subject, own.number.value, scheme.value, group.value)
  | .error _ => none

#eval chosen
-- some ("RSA", 49199, 2052, 29)
```

`Net.Tls12.Sessions` keeps the sessions of such a server by their IDs, `Net.Tls12.TicketVault` seals them as tickets, and `Net.Tls12.Choices.OfServer` has what it does where a text leaves that open.

**Streams of QUIC** are a value as well, all of a connection together. `Net.Quic.Streams` takes the frames of the peer, one by one, and gives the next frame that has to go out. It sees no packets: whoever sends them says later which frames were acknowledged or lost, and what was lost goes out again in new frames. Here a client may send 3 bytes of a stream and then more:

```lean
import Net.Quic.Streams
open Net.Quic

/-- What both sides allow: a stream, and 3 bytes on it. -/
def limits : Parameters :=
  { initial_max_data := 9, initial_max_stream_data_bidi_remote := 3, initial_max_streams_bidi := 1 }

/-- The next frame, as its name, the place of its data and the data, and the streams behind it. -/
def next (own : Streams) : Option (String × Nat × List UInt8) × Streams :=
  match own.take 100 with
  | some (.stream frame, _, own) => (some ("STREAM", (frame.offset.map (·.value)).getD 0, frame.stream_data.toList), own)
  | some (.stream_data_blocked frame, _, own) => (some ("STREAM_DATA_BLOCKED", frame.maximum_stream_data.value, []), own)
  | _ => (none, own)

def frames : List (Option (String × Nat × List UInt8)) :=
  let (_, own) := (Streams.start false limits limits).openNew false
  let (first, own) := next (own.onSending 0 fun one => (one.write ⟨#[1, 2, 3, 4, 5]⟩).finish)
  let (second, own) := next own
  -- the peer takes 8 bytes now, and the packet with the first frame was lost
  match own.receive (.max_stream_data { stream_id := 0, maximum_stream_data := 8 }) with
  | some (.ok (own, _)) =>
    let (third, own) := next (own.lost (.stream 0 0 3 false))
    [first, second, third, (next own).1]
  | _ => []

#eval frames
-- [some ("STREAM", 0, [1, 2, 3]),
--  some ("STREAM_DATA_BLOCKED", 3, []),
--  some ("STREAM", 0, [1, 2, 3]),
--  some ("STREAM", 3, [4, 5])]
```

`openNew` and `onSending` are for who sends, `read` and `stopReading` for who receives, and `raise` lets limits grow with what was read. That a reader gets the bytes that were written, in their order and each once, is proved for every order in which the pieces come.

**Which packets were lost**, and how many may be on their way, `Net.Quic.Recovery` says (RFC 9002). It is told what was sent, acknowledged and when, and gives the time at which it wants to be called again. What a packet carried is yours. Here 5 packets go out, of which the last one comes:

```lean
import Net.Quic.Recovery
open Net.Quic

/-- Five packets with a letter each, one millisecond apart, and what is known behind an acknowledgment of the last one. Times are microseconds. -/
def fivePackets : Recovery.Found String × Recovery String :=
  let sent := (["a", "b", "c", "d", "e"].zipIdx.foldl (init := Recovery.start) fun own (letter, number) =>
    own.sent .application
      { packet_number := number, ack_eliciting := true, in_flight := true, sent_bytes := 1200, time_sent := 1000 * number, carried := letter })
  sent.acknowledge .application 4 (· = 4) 0 none 50000 50000

#eval fivePackets.1.lost.map (·.carried)
-- ["b", "a"]

-- two are on their way, and the next of them is lost at this time if nothing comes
#eval (fivePackets.2.congestion.bytes_in_flight, fivePackets.2.congestion.congestion_window, fivePackets.2.loss_detection_timer)
-- (2400, 13200, some 53750)
```

That the controller counts just the bytes of the packets that are on their way is proved for whatever comes.

**Packets of QUIC** are protected by `Net.Quic.PacketKeys`. `seal` takes a header with the packet's number, the whole number and the frames, and `unmask` and `unseal` take them apart again. The keys of the first packets come from a connection ID, all others from TLS:

```lean
import Net.Quic.Protection
open Net Net.Quic

/-- A packet with a short header, number 5, that only has a PING frame and two bytes of padding. -/
def header : Header := { first := 0x40, middle := "to you".toUTF8, number := ⟨#[5]⟩ }

/-- Sealed by a client and opened by its server: whether nothing of the number is seen, and the number and the frames. -/
def sent : Option (Bool × List UInt8 × List UInt8) := do
  let (client, _) ← initialKeys "an ID of 16 bytes".toUTF8
  let packet ← client.seal header 5 ⟨#[1, 0, 0]⟩
  let seen ← client.unmask packet 7
  return (packet[7]! != 5, seen.number.toList, (← client.unseal seen 5 packet).toList)

#eval sent
-- some (true, [5], [1, 0, 0])
```

That what is sealed opens to the same header and the same frames is proved for all keys and packets. `Net.Quic.KeyPhases` changes the keys of a long connection, `Net.Quic.Arrived` says which packets came and when to acknowledge them, and `Net.Quic.OwnIds` and `Net.Quic.TheirIds` keep the connection IDs of both ends.

**A connection of QUIC** puts all of this together. `Net.Quic.Connection.client` begins one, `next` gives the next datagram that has to go out, `receive` takes one that came, and `deadline` says when to call `expire`. The socket, the time and every random byte are yours. Here a client and a server with a key that both have speak with each other:

```lean
import Net.Quic.Connection
open Net Net.Quic

/-- A key that both ends have, so that nobody needs a certificate. -/
def key : Tls13.PreShared := { identity := "us".toUTF8, key := ⟨Array.replicate 32 9⟩ }

def ours : Tls13.Chance :=
  { random := ⟨Array.replicate 32 1⟩, session := .empty, share := fun group => ⟨Array.replicate (Tls13.randomSize true group) 3⟩ }

def theirs : Tls13.Chance.OfServer :=
  { random := ⟨Array.replicate 32 4⟩, share := fun group => ⟨Array.replicate (Tls13.randomSize false group) 5⟩ }

/-- What each end allows the other one: a stream, and 1,000 bytes on it. -/
def limits : Parameters :=
  { initial_max_data := 1000, initial_max_stream_data_bidi_remote := 1000, initial_max_streams_bidi := 1 }

/-- All datagrams that an end has to send at this time. Each takes 11 random bytes, which are 0 here. -/
def sent (now : Nat) : (most : Nat) → Connection → List Bytes × Connection
  | 0, own => ([], own)
  | most + 1, own => match own.next ⟨Array.replicate 11 0⟩ now with
    | some (datagram, own) => let (rest, own) := sent now most own; (datagram.bytes :: rest, own)
    | none => ([], own)

/-- Both ends, once all datagrams of the first one have come to the other. -/
def carry (now : Nat) (one other : Connection) : Connection × Connection :=
  let (datagrams, one) := sent now 9 one
  (one, datagrams.foldl (fun own datagram => (own.receive datagram 0 .notEct now).1) other)

/-- How large the client's first datagram is, whether its handshake is complete, and what the server reads. Times are microseconds. -/
def talk : Option (Nat × Bool × String) := do
  let protocols := ["h3".toUTF8]
  let (client, _) ← Connection.client {} { protocols } limits "to there".toUTF8 "to us".toUTF8 .one ours 0 { psks := [(key, 0)] }
  let ([hello], client) := sent 0 9 client | none
  let .sealed first :: _ := Outer.split hello 8 | none
  let server ← Connection.server {} {} limits first "to them".toUTF8 0 (now := 20000)
  let (server, _) := (server.receive hello 0 .notEct 20000).1.answer { protocols, known := [(0, key)] } theirs 20000
  let (server, client) := carry 40000 server client
  let (some id, client) := client.openStream false | none
  let (_, server) := carry 60000 (client.write id "hello".toUTF8 true) server
  return (hello.size, client.handshake.isComplete, String.fromUTF8! (server.read id 100).1.1)

#eval talk
-- some (1200, true, "hello")
```

It speaks versions 1 and 2, goes on with tickets and early data, moves to other paths, and sends datagrams that may be lost. `receive`, `expire` and what is said of certificates give events: what the server has, which streams have data, and how it ended. `Net.Quic.ConnectionChoices` has what an endpoint does where the texts leave it open, and `Net.Quic.Endpoint` what stands beside the connections of a socket: whose a datagram is, tokens, and stateless resets.

**Names of domains** are lists of labels, each of them bytes, and `Name.read?` and `Name.write` have them as text. Which servers a domain has for a service, its `SRV` records say, each with a priority and a weight. `Reply.locate?` puts them in the order in which a client asks them; what is random comes from you, as everywhere:

```lean
import Net.Dns.Srv
open Net Net.Dns

def name (own : String) : Name := (Name.read? own.toUTF8).getD root

/-- A server of `_a._tcp.example.org`, as the answer has it. -/
def server (priority weight port : Nat) (target : String) : Record :=
  { name := name "_a._tcp.example.org", type := Type.service
    data := ((Srv.codec.write { priority, weight, port, target := name target }).toOption).getD .empty }

def answer : Reply := { answers := [server 1 0 80 "spare.test", server 0 1 80 "small.test", server 0 9 81 "large.test"] }

-- the largest number each time: from 0 to 10 for the first of the two with priority 0
def most (sum : Nat) (state : Unit) : Nat × Unit := (sum, state)

/-- The servers of the answer, one after the other, each with its port. -/
def servers : List (String × Nat) := match answer.locate? most () (name "_a._tcp.example.org") with
  | some (.servers all, _) => all.map fun (one, _) => (String.fromUTF8! one.target.write, one.port)
  | _ => []

#eval servers
-- [("large.test.", 81), ("small.test.", 80), ("spare.test.", 80)]
```

`Found.unknown` has the names whose addresses somebody still has to ask for, and `Found.attempts` the addresses to connect to, one after the other. That each server is in the order once, and none before one with a lower number, is proved for all answers and all numbers.

**The same by a program.** `lean-web-net` offers all of this, asked line by line with JSON; `Net.Run.Main` says where each part tells what there is to ask for. `cargo xtask differential net/openssl` holds its client of TLS to OpenSSL's server and its server to Node's client, `net/quic` its client and its server of QUIC each to OpenSSL's other end, `net/chromium`, `net/firefox` and `net/webkit` the profiles of `Net.Profile` to what each browser makes of a server that sends alerts as nobody does, `net/http1` its HTTP/1.1 to Node's client and server, `net/messages` what it reads of messages to Node's own parser, and `net/http2` its HTTP/2 to nghttp2 in Node. Our Node does what the texts say. Where the pinned one does not, [DIFFERENCES.md](../../DIFFERENCES.md#node) has an entry, and where they leave it open, [open-points.md](../../docs/open-points.md#network-protocols) has a row; `cargo xtask conformance net/profiles` runs a case for each, here and in Node. `Net.Node` has all of it as one profile, for the comparison alone.

**Not there yet:** the rest: DTLS, HTTP/3, the messages of the DNS, cookies, and the other protocols. The [plan](specs/069-network-protocols/plan.md) says in which order they come.

## What is where

- [Spec 069](specs/069-network-protocols/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Net/` is its library, `Net`. It may import `Compression` and `Crypto`, and Lean's own library. `lean/Net/Wire/` has how values become bytes, `lean/Net/Grammar/` how a grammar is read, `lean/Net/Http/` HTTP, `lean/Net/Tls/` TLS, `lean/Net/Quic/` QUIC, `lean/Net/Dns/` names, and `lean/Net/Gen/` what is generated from the RFCs.
- `crates/net-gen` reads the RFCs and generates it, `spec-data/` has the licenses and the corrections of what is read, and what makes each sentence of a text true (`marks.txt`), and `tests/` will have its own cases and what its suites are expected to do.

To build it and to check it alone, from the root of the repository:

```
lake build Net
cargo xtask full-check --cycle --sub-project net
```
