import Net.Run.Read
import Net.WebSocket.Connection

/-!
# A client of WebSocket, asked from outside

`{"ask": "websocket", "do": …}`, where `do` is one of these:

- `address` says what the address `uri` means: its host, its port, its resource, and whether it is secure.
- `start` begins a connection to `uri` with `nonce`, `origin`, `protocols`, `extensions` (each what is offered of "permessage-deflate", `{}` or with its
  parameters) and `choices`; the answer has the bytes of the request.
- `stream` gives the fields of the same request on a stream of HTTP/2, and `answer` begins a connection there from the `status` and the `fields` of the answer.
- `route` says which of the proxies `socks`, `https` and `http` is taken for `uri`, which names go into the handshakes of TLS on the way, and the address that a script
  for proxies gets; `mayConnect` whether one more connection may be made to `peer` beside those that are `pending`.
- `receive` gives it `bytes` of the server, `end` the end of its connection, and `expire` the end of its patience.
- `send` sends `text` or `binary`, `close` closes with a `code` and a `reason` or with nothing, and `ping` and `pong` send `data`.
- `mask` masks `data` with a `key`, `accept` says what the server has to answer to a `key`, `frame` reads the first frame of `bytes`, and `delay` says how long a
  client waits behind `failures`.

`keys` has the keys for the frames that go out. An answer has `out`, the bytes; `events`; `state`; and `ends`, when the client ends the connection.
-/

namespace Net.Run

open Protocol (Json)
open Net.Http Net.WebSocket
open Compression.Deflate (Said)

def refusalName : Refusal → String
  | .http => "http"
  | .upgrade => "upgrade"
  | .connection => "connection"
  | .accept => "accept"
  | .protocol => "protocol"
  | .extensions => "extensions"

def stateName : WebSocket.State → String
  | .connecting => "connecting"
  | .isOpen => "open"
  | .closing => "closing"
  | .closed => "closed"

def eventOfWebSocket : WebSocket.Event → Json
  | .opened own => .obj [("is", .str "open"), ("protocol", ofOption .ofBytes own.protocol), ("extensions", ofOption .ofBytes own.extensions),
      ("cookies", .arr (own.cookies.map .ofBytes)), ("hasDeflate", .bool own.deflate.isSome)]
  | .refused why => .obj [("is", .str "refused"), ("why", .str (refusalName why))]
  | .message true data => .obj [("is", .str "text"), ("data", .ofBytes data)]
  | .message false data => .obj [("is", .str "binary"), ("data", .ofHex data)]
  | .pong data => .obj [("is", .str "pong"), ("data", .ofHex data)]
  | .failed why => .obj [("is", .str "fail"), ("code", ofNat why.number)]
  | .closed code reason isClean => .obj [("is", .str "close"), ("code", ofNat code), ("reason", .ofBytes reason), ("isClean", .bool isClean)]

/-- An answer, with the frames masked by the keys that came with the question. -/
def stepOf (r : Json) (step : ClientStep) (before : Bytes := .empty) : Except String (Json × Option Client) := do
  let keys ← r.getD "keys" (fun | .arr all => all.mapM Json.hex? | _ => none) []
  let some out := Frame.writeAll keys step.frames | throw s!"{step.frames.length} frames want as many keys"
  return (.obj [("out", .ofHex (before ++ out)), ("events", .arr (step.events.map eventOfWebSocket)), ("state", .str (stateName step.own.state)),
    ("ends", .bool step.ends)], some step.own)

def saidOf (own : Json) : Except String Said := do
  own.only ["server_no_context_takeover", "client_no_context_takeover", "server_max_window_bits", "client_max_window_bits"]
  let bits := match own.field? "client_max_window_bits" with
    | none => none
    | some own => some (Json.nat? own)
  return { serverNoTakeover := ← flag own "server_no_context_takeover", clientNoTakeover := ← flag own "client_no_context_takeover"
           serverWindowBits := ← nat? own "server_max_window_bits", clientWindowBits := bits }

def offerOf (r : Json) (address : Address) : Except String Offer := do
  let own : Offer := { address, nonce := ← digits r "nonce" }
  let deflates ← match r.field? "extensions" with
    | none => pure own.deflates
    | some (.arr all) => all.mapM saidOf
    | some _ => throw "`extensions` is a list"
  return { own with origin := ← bytes? r "origin", protocols := (← strings r "protocols").map String.toUTF8, deflates
                    needsDeflate := ← flag r "needsDeflate", others := ← fields r }

def choicesOf (r : Json) : Except String WebSocket.Choices := do
  let own : WebSocket.Choices := {}
  let r ← r.getD "choices" some (.obj [])
  r.only ["mostInFrame", "mostMessage", "answersEveryPing", "compresses"]
  return { mostInFrame := ← nat? r "mostInFrame", mostMessage := ← r.getD "mostMessage" Json.nat? own.mostMessage
           answersEveryPing := ← flag r "answersEveryPing" own.answersEveryPing, compresses := ← flag r "compresses" own.compresses }

/-- What the client does of its own accord, and nothing where it may not. -/
def act (r : Json) (own : Option Client) (does : WebSocket.Connection → Option WebSocket.Step) : Except String (Json × Option Client) := do
  let some own := own | throw "no connection has begun"
  let step := match own with
    | .connected own => does own
    | _ => none
  match step with
  | some step => stepOf r step.client
  | none => return (.obj [("refused", .str (stateName own.state))], some own)

def askWebSocket (own : Option Client) (r : Json) : Except String (Json × Option Client) := do
  match ← r.get "do" Json.str? with
  | "address" =>
    let found := (Address.of? (← uri r "uri")).map fun own =>
      Json.obj [("host", .ofBytes own.host), ("port", ofNat own.port), ("resource", .ofBytes own.resource), ("secure", .bool own.isSecure),
        ("written", .ofBytes own.write)]
    return (found.getD .null, own)
  | "start" =>
    let some address := Address.of? (← uri r "uri") | return (.obj [("refused", .str "address")], none)
    match Client.start (← offerOf r address) (← choicesOf r) with
    | none => return (.obj [("refused", .str "offer")], none)
    | some (client, bytes) => stepOf r { own := client } bytes
  | "stream" | "answer" =>
    let some address := Address.of? (← uri r "uri") | return (.obj [("refused", .str "address")], none)
    let offer ← offerOf r address
    if (← r.get "do" Json.str?) == "stream" then
      let some head := offer.head | return (.obj [("refused", .str "offer")], none)
      return (.arr (head.fields.map fun own => .arr [.ofBytes own.name, .ofBytes own.value]), own)
    let answered := { offer with others := [] }.answered (← nat r "status") (← fields r) true
    stepOf r (Client.answered offer (← choicesOf r) answered)
  | "route" =>
    let some address := Address.of? (← uri r "uri") | return (.null, own)
    let origin (name : String) : Except String (Option Origin) := do return (← bytes? r name).bind fun own => (Uri.parse own).origin?
    let proxies : Proxies := { socks := ← origin "socks", https := ← origin "https", http := ← origin "http" }
    let some route := address.route proxies.choose | return (.null, own)
    return (.obj [("proxy", ofOption (fun own : Origin => .ofBytes own.write) proxies.choose), ("asked", .ofBytes address.write),
      ("serverNames", .arr (route.serverNames.map (ofOption .ofBytes)))], own)
  | "mayConnect" =>
    let peer (own : Json) : Option WebSocket.Peer := do
      let port ← (own.field? "port").bind Json.nat?
      match (own.field? "address").bind Json.hex? with
      | some ip => return .address ip port
      | none => return .name (← (own.field? "name").bind Json.bytes?) port
    let pending ← r.getD "pending" (fun | .arr all => all.mapM peer | _ => none) []
    return (.bool (mayConnect (← nat r "most") pending (← r.get "peer" peer)), own)
  | "receive" =>
    let some own := own | throw "no connection has begun"
    stepOf r (own.receive (← digits r "bytes"))
  | "end" =>
    let some own := own | throw "no connection has begun"
    stepOf r own.ended
  | "expire" => act r own fun own => some own.expired
  | "send" =>
    match ← bytes? r "text" with
    | some text => act r own (·.send true text)
    | none => let data ← digits r "binary"; act r own (·.send false data)
  | "close" =>
    let why := (← nat? r "code").map fun code => { code, reason := .empty : Close }
    let reason := (← bytes? r "reason").getD .empty
    act r own (·.close (why.map ({ · with reason })))
  | "ping" => let data ← digits r "data"; act r own (·.signal false data)
  | "pong" => let data ← digits r "data"; act r own (·.signal true data)
  | "mask" => return (.obj [("data", .ofHex (masked (← digits r "key") (← digits r "data")))], own)
  | "accept" => return (.obj [("value", .ofBytes (acceptFor (← bytes r "key")))], own)
  | "delay" => return (.obj [("milliseconds", ofNat (delayBefore (← nat r "failures") (← nat r "random")))], own)
  | "versions" => return (.arr ((versionsOf (← fields r)).map ofNat), own)
  | other => throw s!"nothing to do for `{other}`"

end Net.Run
