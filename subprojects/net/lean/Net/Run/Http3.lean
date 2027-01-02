import Net.Http.Capsules
import Net.Http.Http3Connection
import Net.Run.QuicConnection
import Net.Run.Read

/-!
# A client of HTTP/3, asked from outside

`{"ask": "http3", "do": …, "connection": <number>}` is a step of a connection, 0 when nobody says another one, and each lasts from one line to the next, over streams of QUIC that whoever asks has. `do` is one of these:

- `start` begins a connection. It can have `settings`, the identifiers and values of our own, `greases`, whether one of them is reserved, `greaseStream`, the number of a reserved type for a stream that says nothing, `pushes`, how many we take at once, and `before`, the settings that the server said the last time.
- `opened` tells the number `stream` of one that `open` has asked for, by its `use`.
- `request` sends a request on `stream`: its `method` and its `uri`, `fields`, and `hasContent`; `data` with `bytes` and `isEnd`, `trailers` with `fields`, `cancel`, and `datagram` with `bytes` go on with it.
- `received` brings the `bytes` of a `stream`, with `isEnd`; `reset` and `stopped` a `code` for one, `datagrams` the `bytes` of a datagram, and `over` the end of the connection.
- `cancelPush` gives a `push` up, `allowPushes` allows so many `more`, and `dropUnpromised` gives up those with a number below `old` whose promise has not come.
- `isTooLarge` says whether the head of a request, as for `request`, is larger than the server takes; `broken` that what a tunnel on `stream` leads to has broken, which `isWebSocket` or not.
- `leave` and `close` end it from here.

The answer has `acts`, what QUIC has to do: `open` with a `use`, `send`, `reset`, `stop`, `datagram`, `close`; `events`, what the application gets to know; and `isClosed`. Bytes are in hexadecimal digits.

`{"ask": "http3-client", "do": …}` is the same client over our own QUIC, and whoever asks has datagrams of UDP: `client`, `receive`, `expire` and `about` are as in `Net.Run.QuicConnection`, with the `origin` that is asked for and a `margin` for `about`; `request`, `data`, `trailers`, `datagram`, `cancel`, `leave` and `close` as above, and `request` says
the stream. An answer has what goes `out`, `events` and the `deadline`.

`{"ask": "qpack", "do": …}` is QPACK without a connection, both ends of it, which last too: `start` with `capacity`, `blocked` and what the encoder chooses; `encode` gives for `fields` on a `stream` what goes over the encoder's stream and the `section`; `section` and `instructions` are for the decoder,
`cancel` ends a stream, and `answers` are for the encoder.
-/

namespace Net.Run

open Protocol (Json)
open Net.Http Net.Http3

private def useName : Use → String
  | .request => "request"
  | .opening => "opening"
  | .control => "control"
  | .encoder => "encoder"
  | .decoder => "decoder"
  | .push _ => "push"
  | .other => "other"

private def actJson : Act → Json
  | .open' use bytes => .obj [("open", .str (useName use)), ("bytes", .str (Json.hexOf bytes))]
  | .send stream bytes isEnd => .obj [("send", ofNat stream), ("bytes", .str (Json.hexOf bytes)), ("isEnd", .bool isEnd)]
  | .reset stream code => .obj [("reset", ofNat stream), ("code", ofNat code)]
  | .stop stream code => .obj [("stop", ofNat stream), ("code", ofNat code)]
  | .datagram bytes => .obj [("datagram", .str (Json.hexOf bytes))]
  | .close code => .obj [("close", ofNat code)]

private def headJson (own : Http2.Head) : List (String × Json) :=
  [("method", .ofBytes own.method), ("scheme", ofOption .ofBytes own.scheme), ("authority", ofOption .ofBytes own.authority), ("path", ofOption .ofBytes own.path), ("fields", ofFields own.headers)]

private def eventJson : Http3.Event → Json
  | .part id part =>
    let (what, more) : String × List (String × Json) := match part with
      | .request head => ("request", headJson head)
      | .interim status headers => ("interim", [("status", ofNat status), ("fields", ofFields headers)])
      | .final status headers => ("final", [("status", ofNat status), ("fields", ofFields headers)])
      | .content bytes => ("content", [("bytes", .str (Json.hexOf bytes))])
      | .trailers fields => ("trailers", [("fields", ofFields fields)])
    .obj ([("is", .str what), ("stream", ofNat id)] ++ more)
  | .done id => .obj [("is", .str "done"), ("stream", ofNat id)]
  | .reset id code canRetry => .obj [("is", .str "reset"), ("stream", ofNat id), ("code", ofNat code), ("canRetry", .bool canRetry)]
  | .stopped id code => .obj [("is", .str "stopped"), ("stream", ofNat id), ("code", ofNat code)]
  | .promised push on request => .obj ([("is", .str "promised"), ("push", ofNat push), ("stream", ofNat on)] ++ headJson request)
  | .pushed push stream => .obj [("is", .str "pushed"), ("push", ofNat push), ("stream", ofNat stream)]
  | .withdrawn push => .obj [("is", .str "withdrawn"), ("push", ofNat push)]
  | .leaving from' => .obj [("is", .str "leaving"), ("stream", ofNat from')]
  | .settings => .obj [("is", .str "settings")]
  | .origins all => .obj [("is", .str "origins"), ("origins", .arr (all.map fun own => .ofBytes own.ascii))]
  | .datagram id bytes => .obj [("is", .str "datagram"), ("stream", ofNat id), ("bytes", .str (Json.hexOf bytes))]
  | .failed code => .obj [("is", .str "failed"), ("code", ofNat code)]
  | .sensitive id names => .obj [("is", .str "sensitive"), ("stream", ofNat id), ("names", .arr (names.map .ofBytes))]

/-- The step, or that it cannot be done. -/
private def told (own : Connection) (acts : List Act) (events : List Http3.Event := []) : Json × Option Connection :=
  (.obj [("acts", .arr (acts.map actJson)), ("events", .arr (events.map eventJson)), ("isClosed", .bool own.isClosed)], some own)

private def settingsOf (r : Json) (name : String) : Except String (Option Settings) :=
  r.getD name (fun own => do
    let all ← (← own.arr?).mapM fun one => match one with
      | .arr [id, value] => do return { identifier := .of (← id.nat?), value := .of (← value.nat?) : Http3.Setting }
      | _ => none
    some (Settings.of all).toOption) none

/-- One step of a connection of HTTP/3. -/
private def stepOf (own : Option Connection) (r : Json) : Except String (Json × Option Connection) := do
  let what ← r.get "do" Json.str?
  if what == "start" then
    let choices : Choices := {}
    let choices := { choices with settings := (← settingsOf r "settings").getD choices.settings, mostPushes := (← nat? r "pushes").getD 0, grease := if ← flag r "greases" true then choices.grease else none, greaseStream := ← nat? r "greaseStream",
                                  endsForStreams := ← flag r "endsForStreams" }
    let (own, acts) := Connection.start choices (← settingsOf r "before")
    return told own acts
  let some own := own | throw "no connection of HTTP/3 has begun"
  let orRefused (next : Option (Connection × List Act)) : Json × Option Connection := match next with
    | some (own, acts) => told own acts
    | none => (.obj [("refused", .bool true)], some own)
  match what with
  | "opened" =>
    let (own, acts) := own.opened (← oneOf [("control", Use.control), ("encoder", .encoder), ("decoder", .decoder)] r "use") (← nat r "stream")
    return told own acts
  | "request" =>
    let some head := Http2.Head.of (← bytes r "method") (← uri r "uri") (← flag r "isServer") (← fields r) (← bytes? r "protocol") | return (.obj [("refused", .bool true)], some own)
    return orRefused (own.request (← nat r "stream") head (← flag r "hasContent"))
  | "data" => return orRefused (own.sendData (← nat r "stream") (← digits r "bytes") (← flag r "isEnd"))
  | "trailers" => return orRefused (own.sendTrailers (← nat r "stream") {} (← fields r))
  | "cancel" =>
    let (own, acts, events) := own.cancel (← nat r "stream")
    return told own acts events
  | "datagram" => return orRefused ((own.datagram (← nat r "stream") (← digits r "bytes")).map fun act => (own, [act]))
  | "isTooLarge" =>
    let head := Http2.Head.of (← bytes r "method") (← uri r "uri") (← flag r "isServer") (← fields r) (← bytes? r "protocol")
    return (ofOption (fun head => .bool (own.isTooLarge head)) head, some own)
  | "broken" =>
    let (own, acts, events) := own.breakTunnel (← nat r "stream") (← flag r "isWebSocket")
    return told own acts events
  | "cancelPush" =>
    let (own, acts, events) := own.cancelPush (← nat r "push")
    return told own acts events
  | "allowPushes" =>
    let (own, acts) := own.allowPushes (← nat r "more")
    return told own acts
  | "dropUnpromised" =>
    let old ← nat r "old"
    let (own, acts, events) := own.dropUnpromised (· < old)
    return told own acts events
  | "received" =>
    let (own, acts, events) := own.received (fun _ => true) (← nat r "stream") (← digits r "bytes") (← flag r "isEnd")
    return told own acts events
  | "reset" =>
    let (own, acts, events) := own.resetBy (← nat r "stream") (← nat r "code")
    return told own acts events
  | "stopped" =>
    let (own, acts, events) := own.stoppedBy (← nat r "stream") (← nat r "code")
    return told own acts events
  | "datagrams" =>
    let (own, acts, events) := own.onDatagram (← digits r "bytes")
    return told own acts events
  | "over" =>
    let (own, events) := own.over
    return told own [] events
  | "leave" =>
    let (own, acts, events) := own.leave
    return told own acts events
  | "close" =>
    let (own, acts, events) := own.close
    return told own acts events
  | other => throw s!"what is `{other}`?"

/-- One step of one of the connections. -/
def askHttp3 (all : List (Nat × Connection)) (r : Json) : Except String (Json × List (Nat × Connection)) := do
  let number := (← nat? r "connection").getD 0
  let (said, own) ← stepOf (all.lookup number) r
  return (said, own.toList.map ((number, ·)) ++ all.filter (·.1 != number))

/-- A client of HTTP/3 over QUIC: the end of a connection that `quic-connection` has too, and what HTTP/3 has beside it. -/
structure Http3End where
  quic : QuicEnd := {}
  http : Option Client := none

private def saidJson : Http3.Said → Option Json
  | .http own => some (eventJson own)
  | .quic own => eventIn own

/-- A step of the client, and what goes out behind it. -/
private def Http3End.step (own : Http3End) (step : Client × List Http3.Said) (more : List (String × Json) := []) : Json × Http3End :=
  let (answer, quic) := { own.quic with connection := some step.1.quic }.said [] more
  let events : Json := .arr (step.2.filterMap saidJson)
  let answer : Json := match answer with
    | .obj all => .obj (all.map fun (name, value) => (name, if name == "events" then events else value))
    | other => other
  -- What has gone out is in the connection that `said` gives.
  (answer, { quic, http := some { step.1 with quic := quic.connection.getD step.1.quic } })

/-- One step of a client of HTTP/3 over datagrams of UDP. -/
def askHttp3Client (own : Http3End) (r : Json) : Except String (Json × Http3End) := do
  let own := { own with quic := { own.quic with now := ← r.getD "now" Json.nat? own.quic.now } }
  let now := own.quic.now
  let some one := own.http | do
    if (← r.get "do" Json.str?) != "client" then throw "no client has begun"
    return ← begin own r now
  let refused : Json × Http3End := (.obj [("refused", .bool true)], own)
  let orRefused (next : Option (Client × List Http3.Said)) : Json × Http3End := (next.map (own.step ·)).getD refused
  match ← r.get "do" Json.str? with
  | "client" => begin own r now
  | "receive" =>
    let (quic, events) := own.quic.settle 50 [] (one.quic.receive (← digits r "bytes") ((← nat? r "path").getD 0) .notEct now)
    return { own with quic }.step ({ one with quic := quic.connection.getD one.quic }.hearAll (fun _ => true) (fun _ => false) events now)
  | "expire" =>
    let (quic, events) := own.quic.settle 50 [] (one.quic.expire now)
    return { own with quic }.step ({ one with quic := quic.connection.getD one.quic }.hearAll (fun _ => true) (fun _ => false) events now)
  | "request" =>
    let some head := Http2.Head.of (← bytes r "method") (← uri r "uri") false (← fields r) (← bytes? r "protocol") | return refused
    return match one.request head (← flag r "hasContent") now with
      | some (id, step) => own.step step [("stream", ofNat id)]
      | none => refused
  | "data" => return orRefused (one.send (← nat r "stream") (← digits r "bytes") (← flag r "isEnd") now)
  | "trailers" => return orRefused (one.sendTrailers (← nat r "stream") {} (← fields r) now)
  | "datagram" => return orRefused (one.sendDatagram (← nat r "stream") (← digits r "bytes") now)
  | "cancel" => return own.step (one.cancel (← nat r "stream") now)
  | "leave" => return own.step (one.leave now)
  | "close" => return own.step (one.close now)
  | "about" => return (.obj [("isSpent", .bool (one.isSpent now ((← nat? r "margin").getD 0))), ("isDone", .bool one.http.isDone)], own)
  | other => throw s!"what is `{other}`?"
where
  begin (own : Http3End) (r : Json) (now : Nat) : Except String (Json × Http3End) := do
    let some origin := (← uri r "origin").origin? | throw "`origin` is an address"
    if !mayTry origin then return (.obj [("refused", .bool true)], own)
    let choices : Choices := {}
    let (answer, quic) ← own.quic.connect r (offerFor · origin) (parametersFor · choices)
    match quic.connection with
    | none => return (answer, { quic })
    | some connection =>
      -- Its first packets are in `answer`; our streams come with the next step that has keys for them.
      let (client, _) := Client.begin choices connection [] (← settingsOf r "before") now
      return (answer, { quic := { quic with connection := some client.quic }, http := some client })

/-- What a stream with the Capsule Protocol brings, byte by byte (RFC 9297, 3.2): `bytes`, and whether that `isEnd`, with the types that are `known`, whose value is a number of QUIC when they are in `numbers`, and how long a datagram may be, `mostDatagram`. -/
def askCapsules (r : Json) : Answer := do
  let (some known, some numbers) := ((← r.getD "known" Json.arr? []).mapM Json.nat?, (← r.getD "numbers" Json.arr? []).mapM Json.nat?) | throw "`known` and `numbers` have types"
  let rules : Capsules.Rules (Nat × Bytes) := {
    read := fun type => if numbers.contains type then some fun value => (VarInt.codec.parse value).toOption.map fun _ => (type, value) else if known.contains type then some fun value => some (type, value) else none }
  let rules := { rules with mostDatagram := (← nat? r "mostDatagram").getD rules.mostDatagram }
  let (items, last) := (← digits r "bytes").toList.foldl (init := (([] : List (Capsules.Item (Nat × Bytes))), ({} : Capsules.Reader))) fun (items, own) byte => let (more, own) := own.receive rules ⟨#[byte]⟩; (items ++ more, own)
  if items.contains .malformed || (← flag r "isEnd") && !last.canEnd then return .str "malformed"
  return .arr (items.map fun
    | .datagram bytes => .arr [.str "datagram", .str (Json.hexOf bytes)]
    | .capsule (type, value) => .arr [.str "capsule", ofNat type, .str (Json.hexOf value)]
    | .malformed => .null)

/-- What goes out on such a stream: a datagram with these `bytes`, or a capsule of a `type`, and the field of the request that says that there is one. -/
def writeCapsule (r : Json) : Answer := do
  let bytes ← digits r "bytes"
  return .obj [("out", .str (Json.hexOf (match ← nat? r "type" with | some type => Capsules.write type bytes | none => Capsules.writeDatagram bytes))), ("fields", ofFields [Capsules.field])]

/-- What a client tries next for an `origin`, whose services with HTTP/3 are at `services`, each `[<host>, <port>]`: HTTP/3 there or at the origin itself when it `isKnown` to speak that, then TCP (RFC 9114, 3.1 and 3.1.1). `failed` has the services that gave no connection, and null for the origin. -/
def askNextTry (r : Json) : Answer := do
  let some origin := (← uri r "origin").origin? | throw "`origin` is an address"
  let way : Json → Option AltSvc.Way
    | .null => some { origin }
    | .arr [host, .num (.ofNat port)] => do return { origin, service := some { protocol := protocolId, host := ← host.bytes?, port } }
    | _ => none
  let (some services, some failed) := ((← r.getD "services" Json.arr? []).mapM way, (← r.getD "failed" Json.arr? []).mapM way) | throw "`services` and `failed` have hosts with their ports"
  return match Try.next (services ++ [{ origin }]) origin (← flag r "isKnown") failed (← flag r "hasTcpFailed") with
    | .http3 way => let (host, port) := way.place; .obj [("http3", .arr [.ofBytes host, ofNat port]), ("name", ofOption .ofBytes way.serverName)]
    | .tcp => .str "tcp"
    | .none => .str "none"

/-- Whether a response with a `status` and its `fields` to a request with a `method` opens a tunnel with capsules, in HTTP/1.1 when it `isOne` and else in HTTP/3 (RFC 9297, 3.2 and 3.4). -/
def askUsesCapsules (r : Json) : Answer := do
  return match Capsules.isUsed { major := if ← flag r "isOne" then 1 else 3 } (← bytes r "method") (← nat r "status") (← fields r) (← flag r "isKnown") with
    | .error _ => .str "malformed"
    | .ok own => .bool own

/-- Whether a request for `uri` can go over a connection of HTTP/3 that was `made` for an address, whose certificate is for `names`, while the hosts that are `reachable` lead to the same place (RFC 9114, 3.3). -/
def askMayShare (r : Json) : Answer := do
  let (some made, some origin) := ((← uri r "made").origin?, (← uri r "uri").origin?) | throw "two addresses"
  let reachable ← strings r "reachable"
  let peer : Peer := { origin := made, identities := some { names := (← strings r "names").map String.toUTF8, addresses := [] }, isReachable := fun host => reachable.any (·.toUTF8 == host) }
  return .bool (mayShare (fun pattern host => lower pattern == lower host) peer origin)

/-- Both ends of QPACK. -/
structure QpackEnds where
  encoder : Qpack.Encoder := {}
  decoder : Qpack.Decoder := {}

private def answersJson (own : List Qpack.Answer) : Json := .str (Json.hexOf ⟨(own.flatMap Qpack.Answer.write).toArray⟩)

private def sectionJson (own : Qpack.Section) : Json := .obj [("stream", ofNat own.stream), ("fields", ofFields own.fields), ("never", .arr (own.never.map .bool))]

/-- One step of QPACK. -/
def askQpack (own : QpackEnds) (r : Json) : Except String (Json × QpackEnds) := do
  let failed (why : Qpack.Error) : Json × QpackEnds := (.obj [("error", ofNat why.code)], own)
  match ← r.get "do" Json.str? with
  | "start" =>
    let settings : Qpack.Settings := { capacity := (← nat? r "capacity").getD 0, blocked := (← nat? r "blocked").getD 0 }
    let choices : Qpack.Choices := {}
    let choices := { choices with capacity := (← nat? r "uses").getD choices.capacity, draining := (← nat? r "draining").getD choices.draining, isHuffman := ← flag r "isHuffman" true, indexes := ← flag r "indexes" true }
    return (.obj [], { encoder := { choices, peer := settings }, decoder := { settings } })
  | "encode" =>
    let (encoder, instructions, block) := own.encoder.section_ (← nat r "stream") (← fields r)
    return (.obj [("instructions", .str (Json.hexOf instructions)), ("section", .str (Json.hexOf block))], { own with encoder })
  | "answers" => match own.encoder.receive (← digits r "bytes") with
    | .error why => return failed why
    | .ok encoder => return (.obj [("known", ofNat encoder.known)], { own with encoder })
  | "instructions" => match own.decoder.receive (← digits r "bytes") with
    | .error why => return failed why
    | .ok (decoder, found, answers) => return (.obj [("sections", .arr (found.map sectionJson)), ("answers", answersJson answers), ("inserted", ofNat decoder.table.inserted)], { own with decoder })
  | "section" => match own.decoder.section_ (← nat r "stream") (← digits r "bytes").toList with
    | .error why => return failed why
    | .ok (decoder, found, answers) => return (.obj [("sections", .arr (found.toList.map sectionJson)), ("answers", answersJson answers)], { own with decoder })
  | "cancel" =>
    let (decoder, answers) := own.decoder.cancel (← nat r "stream")
    return (.obj [("answers", answersJson answers)], { own with decoder })
  | other => throw s!"what is `{other}`?"

end Net.Run
