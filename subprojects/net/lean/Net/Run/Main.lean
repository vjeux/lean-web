import Net.Run.Client
import Net.Run.Connections
import Net.Run.Cookies
import Net.Run.Http3
import Net.Run.Dns
import Net.Run.Named
import Net.Run.Places
import Net.Run.Quic
import Net.Run.QuicConnection
import Net.Run.QuicPackets
import Net.Run.QuicRecovery
import Net.Run.Secured
import Net.Run.Tls
import Net.Run.TlsServer
import Net.Run.WebSocket

/-!
# The program that answers about protocols

`lean-web-net` answers a line of JSON for each line of JSON (spec 069 FR21). `ask` says what is asked for:

- values that stand for themselves, with one answer each: `Net.Run.Values`;
- what a client does, and a cache that lasts from one line to the next: `Net.Run.Client`;
- where else the resources of an origin are, and for which origins a connection is, which last as well: `Net.Run.Places`;
- a connection of HTTP/1.1 or HTTP/2, or messages of the first, which last until the next one: `Net.Run.Connections`;
- a connection of TLS, which has its own lines, `Net.Run.Tls` for a client and `Net.Run.TlsServer` for a server, and what else TLS has,
  `Net.Run.Secured`;
- streams of QUIC, which last until the next ones, and its transport parameters, `quic`: `Net.Run.Quic`;
- the keys of QUIC's packets, acknowledgments and connection IDs, `quic-packets`: `Net.Run.QuicPackets`;
- which packets of QUIC were lost, and how many may be on their way, `quic-recovery`: `Net.Run.QuicRecovery`;
- one end of a connection of QUIC with its datagrams, `quic-connection`: `Net.Run.QuicConnection`;
- a client of WebSocket, which lasts until the next one, `websocket`: `Net.Run.WebSocket`;
- the cookies of a client, which last from one line to the next, `cookies`: `Net.Run.Cookies`;
- a connection of HTTP/3 over streams that whoever asks has, and QPACK by itself, `http3`, `qpack`: `Net.Run.Http3`;
- names of domains, and which servers have a service: `Net.Run.Dns`;
- every structure, rule, table and range of codes by the name that its text gives it: `Net.Run.Named`.

So a program that is asked for a TLS connection has a `connect`, one that is a server of TLS a `serve`, and one for HTTP an `http1`, `messages` or
`http2`; `over` hands what comes next to one of them, by the names `tls`, `served` and `http`, when there are more.
-/

namespace Net.Run

open Protocol (Json)

/-- What a line is for. -/
inductive Over where
  | tls | served | http
deriving BEq

/-- What lasts from one line to the next. -/
structure All where
  tls : State := {}
  served : Serving := {}
  http : Option Http := none
  cache : CacheState := {}
  places : Places := {}
  quic : QuicStreams := {}
  sender : QuicSender := {}
  packets : QuicPackets := {}
  ending : QuicEnd := {}
  webSocket : Option WebSocket.Client := none
  cookies : CookieJar := {}
  http3 : List (Nat × Http3.Connection) := []
  http3Client : Http3End := {}
  qpack : QpackEnds := {}
  /-- Which connection the last one was that began. -/
  over : Over := .tls

/-- The questions that have an answer by themselves. -/
def alone : List (String × (Json → Answer)) := readings ++ meanings ++ contents ++ decisions ++ ofNames ++ byName ++ ofTls ++
  [("capsules", askCapsules), ("usesCapsules", askUsesCapsules), ("writeCapsule", writeCapsule), ("mayShare", askMayShare), ("nextTry", askNextTry)]

/-- The answer to a line, and what lasts. -/
def respondAll (own : All) (r : Json) : Except String (IO (Json × All)) := do
  let ask ← r.get "ask" Json.str?
  let over ← match r.field? "over" with
    | none => pure (if ["http1", "messages", "http2"].contains ask then Over.http else if ["serve", "welcome"].contains ask then .served
      else if ask == "connect" then .tls else own.over)
    | some _ => oneOf [("http", Over.http), ("served", .served), ("tls", .tls)] r "over"
  if ask == "quic" then
    let (said, quic) ← askQuic own.quic r
    return pure (said, { own with quic })
  if ask == "quic-packets" then
    let (said, packets) ← askQuicPackets own.packets r
    return pure (said, { own with packets })
  if ask == "quic-connection" then
    let (said, ending) ← askQuicConnection own.ending r
    return pure (said, { own with ending })
  if ask == "http3" then
    let (said, http3) ← askHttp3 own.http3 r
    return pure (said, { own with http3 })
  if ask == "http3-client" then
    let (said, http3Client) ← askHttp3Client own.http3Client r
    return pure (said, { own with http3Client })
  if ask == "qpack" then
    let (said, qpack) ← askQpack own.qpack r
    return pure (said, { own with qpack })
  if ask == "cookies" then
    let (said, cookies) ← askCookies own.cookies r
    return pure (said, { own with cookies })
  if ask == "websocket" then
    let (said, webSocket) ← askWebSocket own.webSocket r
    return pure (said, { own with webSocket })
  if ask == "quic-recovery" then
    let (said, sender) ← askQuicRecovery own.sender r
    return pure (said, { own with sender })
  if let some (said, places) ← askPlaces own.places r then return pure (said, { own with places })
  if let some answer := alone.lookup ask then
    let said ← answer r
    return pure (said, own)
  if let some (said, cache) ← askCache own.cache r then return pure (said, { own with cache })
  match over with
  | .http => match ← askHttp own.http r with
    | some (said, http) => return pure (said, { own with http, over })
    | none => throw s!"nothing to answer to `{ask}`"
  | .served =>
    let (said, served) ← respondServer own.served r
    return pure (said, { own with served, over })
  | .tls =>
    let next ← respond own.tls r
    return do
      let (said, tls) ← next
      return (said, { own with tls, over })

end Net.Run

def main : IO UInt32 := Protocol.serveFrom {} Net.Run.respondAll
