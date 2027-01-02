import Net.Http.Alternatives
import Net.Http.Http2Connection

/-!
# A server's connection of HTTP/2

What a server does with the frames that come, and which frames it may send (RFC 9113, 3 to 8). Both ends keep the same books, so this is
the machine of `Net.Http.Http2Connection` with what is a server's own in front of it: `Connection.serve` opens a stream for a request before
the machine has its fields, and does itself what a client would do otherwise.

`Server` is what a program has. Requests come out of `Server.received` as `Part.request`, with their content and trailers behind them, and
`respond`, `sendData`, `sendTrailers` and `promise` answer.
-/

namespace Net.Http2

open Net.Http

/-- What a server chooses where the texts leave it open. -/
structure Serving where
  /-- A request whose head is wrong gets a 400 before its error (RFC 9113, 8.1.1), and one whose head is too large a 431 (RFC 9113, 10.5.1). -/
  answersFaults : Bool := true
  /-- A request that is one too many ends with REFUSED_STREAM, so that the client can send it again, and else with PROTOCOL_ERROR (RFC 9113,
  5.1.2). -/
  letsRetry : Bool := true
  /-- A priority in a frame that does not parse ends the connection, and else the frame says nothing (RFC 9218, 7). -/
  endsForPriorities : Bool := true
deriving DecidableEq, Repr, Inhabited

/-! ## What comes -/

/-- A client promises nothing, so nobody has to say for whom it may speak. -/
private def nobody : Head → Bool := fun _ => false

/-- The number of the frames that bring nothing goes up by one. -/
def Connection.countIdle (own : Connection) : Connection :=
  { own with idle := own.idle + 1 }

/-- The settings of a client. `ENABLE_PUSH` can be 1 as well, and `ENABLE_CONNECT_PROTOCOL` says nothing: "Receipt of this parameter by a
server does not have any impact" (RFC 8441, 3). The machine takes the others. -/
def Connection.takeClientSettings (own : Connection) (all : List Setting) : Outcome :=
  let all := all.filter (·.identifier != SettingId.ENABLE_CONNECT_PROTOCOL)
  match own.peer.applyAll false all with
  | .error code => own.fail code
  | .ok now =>
    let (after, frames, events) := own.takeSettings (all.filter (·.identifier != SettingId.ENABLE_PUSH))
    (if after.isClosed then after else { after with theirs := some now }, frames, if after.isClosed then events else events ++ [.settings])

/-- The client ended a stream: whoever answers it can stop. What it has got already it keeps. -/
def Connection.takeCancel (own : Connection) (id code : Nat) : Outcome :=
  match own.stream? id with
  | none => (own, [], [])
  | some stream =>
    let isOurs := stream.state = .closed && stream.closed = .byUs
    (own.update { stream with state := .closed, closed := if isOurs then .byUs else .byPeer }, [],
      if stream.state = .closed then [] else [.reset id (knownCode code) false])

/-- The client says that it ends the connection, and which of the pushed streams it has looked at (RFC 9113, 6.8): those above it are as if
nobody had promised them. Requests that it has sent are answered, and nothing more is promised. -/
def Connection.takeClientGoaway (own : Connection) (last code : Nat) (debug : Bytes) : Outcome :=
  let last := min last (own.goaway.getD last)
  let isLost (stream : Stream) := stream.id % 2 = 0 && last < stream.id && stream.state != .closed
  let events := (own.streams.filter isLost).map fun stream => Event.reset stream.id ErrorCode.REFUSED_STREAM true
  let streams := own.streams.map fun stream => if isLost stream then { stream with state := .closed, closed := .byUs } else stream
  ({ own with goaway := some last, streams }, [], events ++ [.leaving (knownCode code) last debug])

/-- Another priority for a response (RFC 9218, 7.1). It is kept until the stream is there: "Servers SHOULD buffer the most recently received
PRIORITY_UPDATE frame and apply it once the referenced stream is opened" (RFC 9218, 7). On a stream on which nothing more is sent it says
nothing: "Servers can discard frames where the prioritized stream ID refers to a stream in the "half-closed (local)" or "closed" state". Errors
of the connection are: stream 0; a pushed stream that nobody has promised, for "[s]ervers that receive a PRIORITY_UPDATE for a push stream in
the "idle" state MUST respond with a connection error of type PROTOCOL_ERROR"; more streams than may be there, "[t]he number of streams that
have been prioritized but remain in the "idle" state plus the number of active streams" (RFC 9218, 7.1); and a priority that is none
(`priorityFailure?`), as `serving` has it. -/
def Connection.takePriority (serving : Serving) (own : Connection) (id : Nat) (value : Bytes) : Outcome :=
  let (state, _) := own.stateOf id
  -- What is said of a stream that is over is forgotten.
  let others := own.priorities.filter fun (other, _) => other != id && (own.stateOf other).1 != .closed
  let waiting := (others.filter fun (other, _) => (own.stateOf other).1 = .idle).length + 1
  if id = 0 || state = .idle && id % 2 = 0 then own.fail ErrorCode.PROTOCOL_ERROR
  else if state = .idle && own.ours.maxConcurrentStreams.any (· < waiting + own.active true) then own.fail ErrorCode.PROTOCOL_ERROR
  else match priorityFailure? value, Priority.parse [value] with
    | none, some priority =>
      if state matches .halfClosedLocal | .closed then (own, [], [])
      else ({ own with priorities := (id, priority) :: others }, [], [.prioritized id priority])
    | _, _ => if serving.endsForPriorities then own.fail ErrorCode.PROTOCOL_ERROR else (own, [], [])

/-- With the stream of a request: "receiving a HEADERS frame as a server, causes the stream to become "open"", and all idle ones below it are
closed then (RFC 9113, 5.1 and 5.1.1). -/
def Connection.admit (own : Connection) (id : Nat) : Connection :=
  let takesProtocols := (own.ours :: own.sent).any (·.enableConnectProtocol)
  let stream : Stream :=
    { id, state := .open, sendWindow := own.peer.initialWindowSize, receiveWindow := own.ours.initialWindowSize
      inbound := { method := .empty, isRequest := true, takesProtocols } }
  { own with streams := own.streams ++ [stream], lastOwn := id }

/-- Whether the client has as many streams as the server allows (RFC 9113, 5.1.2). -/
def Connection.isFull (own : Connection) : Bool :=
  own.ours.maxConcurrentStreams.any (· ≤ own.active true)

/-- The beginning of a request, on a stream that is idle. "Streams initiated by a client MUST use odd-numbered stream identifiers", and
another one is "an unexpected stream identifier", an error of the connection (RFC 9113, 5.1.1). Behind the last stream that a `GOAWAY` of ours
named nobody looks at it (RFC 9113, 6.8). One more than we allow at once is refused before anybody has seen it: "An endpoint that receives a
HEADERS frame that causes its advertised concurrent stream limit to be exceeded MUST treat this as a stream error (Section 5.4.2) of type
PROTOCOL_ERROR or REFUSED_STREAM" (RFC 9113, 5.1.2), and the second of them lets the client send it again (RFC 9113, 8.7). In both cases the
fields still count for the table. [RFC 9113: 8.7/9] -/
def Connection.takeRequest (serving : Serving) (own : Connection) (frame : HeadersFrame) : Outcome :=
  let id := frame.stream_identifier
  if id % 2 = 0 then own.fail ErrorCode.PROTOCOL_ERROR
  else if own.ending.any (· < id) then { own with lastOwn := id }.act nobody true (.headers frame)
  else if own.isFull then
    let (own, frames, events) := (own.admit id).failed (.stream id (if serving.letsRetry then ErrorCode.REFUSED_STREAM else ErrorCode.PROTOCOL_ERROR))
    -- Nobody has heard of the request, and so nobody hears of its end.
    andThen (own, frames, if own.isClosed then events else []) (·.act nobody true (.headers frame))
  else (own.admit id).act nobody false (.headers frame)

/-- Whether a frame is one that gets to its own function: no field block is open, the settings of the client are there, its padding is right, and
it is not one too many of those that bring nothing (`isIdle`). In all other cases the machine does with it what every end does. -/
def Connection.isReadyFor (own : Connection) (frame : Frame) : Bool :=
  let isFirst := match frame with
    | .settings frame => !frame.ack_flag
    | _ => false
  !own.isClosed && own.block.isNone && (own.theirs.isSome || isFirst) && (!isIdle frame || own.idle < own.choices.mostIdle) &&
    (!own.choices.checksPadding || (paddingOf frame).toList.all (· == 0))

/-- What becomes of a frame on a stream that the server has promised: that is for the state of the stream alone, also behind a `GOAWAY` of ours,
which names streams of the client (RFC 9113, 6.8). -/
def Connection.servePushed (own : Connection) (frame : Frame) : Outcome :=
  let own := if isIdle frame then own.countIdle else own
  let id := streamOf frame
  let (state, closed) := own.stateOf id
  match state.receive false closed id frame with
  | .yes => own.act nobody false frame
  | .dropped =>
    let isLate := own.choices.detectsLate && !(frame matches .window_update _) &&
      (own.stream? id).any fun stream => stream.closedAt < own.settingsDone
    if isLate then own.fail ErrorCode.PROTOCOL_ERROR else own.act nobody true frame
  | .failed why => own.misplaced nobody why frame

/-- What a server does with a frame, but for the answer to a request that is wrong (`Connection.serve`): its own part, and else what the machine
does. "A client cannot push. Thus, servers MUST treat the receipt of a PUSH_PROMISE frame as a connection error (Section 5.4.1) of type
PROTOCOL_ERROR" (RFC 9113, 8.4). -/
def Connection.serveFrame (serving : Serving) (own : Connection) (frame : Received) : Outcome :=
  match frame with
  | .error _ => own.receive nobody frame
  | .ok one =>
    let asUsual := own.receive nobody frame
    let id := streamOf one
    if !own.isReadyFor one then asUsual
    -- "Once the GOAWAY is sent, the sender will ignore frames sent on streams initiated by the receiver if the stream has an identifier higher
    -- than the included last stream identifier" (RFC 9113, 6.8), but for what they do to the table and to the window of the connection.
    else if id % 2 = 1 && own.ending.any (· < id) && id ≤ own.lastOwn && (one matches .data _ | .headers _) then own.act nobody true one
    else match one with
      | .settings settings => if settings.ack_flag then asUsual else own.countIdle.takeClientSettings settings.setting
      | .headers head =>
        match (own.stateOf id).1, own.stream? id with
        | .idle, _ => own.takeRequest serving head
        -- "An endpoint that receives an unexpected stream identifier MUST respond with a connection error (Section 5.4.1) of type PROTOCOL_ERROR"
        -- (RFC 9113, 5.1.1): this number was passed over, and new ones are greater than all before.
        | .closed, none => own.fail ErrorCode.PROTOCOL_ERROR
        | _, _ => if id % 2 = 0 then own.servePushed one else asUsual
      | .data _ | .window_update _ => if id != 0 && id % 2 = 0 then own.servePushed one else asUsual
      | .push_promise _ => own.fail ErrorCode.PROTOCOL_ERROR
      | .rst_stream reset => if (own.stateOf id).1 = .idle then asUsual else own.countIdle.takeCancel id reset.error_code
      | .goaway goaway => own.takeClientGoaway goaway.last_stream_id goaway.error_code goaway.additional_debug_data
      | .priority_update update =>
        if own.choices.mostIdle ≤ own.idle then own.fail ErrorCode.ENHANCE_YOUR_CALM
        else own.countIdle.takePriority serving update.prioritized_stream_id update.priority_field_value
      | _ => asUsual

/-- An answer of the machine itself to a request that nobody gets: only a status code, which ends it. -/
def Connection.tellFault (own : Connection) (id status : Nat) : Option (Connection × List Frame) := do
  let value := (toString status).toUTF8
  -- The table that everybody has begins with `:status` at 8, and has 400 at 12 (see RFC 7541, A).
  let picked : Hpack.Representation := if status = 400 then .indexed 12 else .literal .without (.index 8) { bytes := value }
  let (own, block) ← own.encode [{ name := ":status".toUTF8, value }] [picked]
  return (own, blockFrames id own.peer.maxFrameSize block true none)

/-- What a server does with a frame. A request whose head is wrong is a stream error (RFC 9113, 8.1.1), and it gets an answer before that:
"an implementation SHOULD generate a 400 (Bad Request) status code" (RFC 9113, 8.2.1), for "a server MAY send an HTTP response prior to
closing or resetting the stream" (RFC 9113, 8.1.1). One whose head is larger than we take gets 431: "A server that receives a larger field
block than it is willing to handle can send an HTTP 431 (Request Header Fields Too Large) status code" (RFC 9113, 10.5.1), and as nothing was
wrong with it, the rest of the request is stopped with NO_ERROR (RFC 9113, 8.1). Trailers that are wrong come too late for an answer. Whether
any goes out is a choice, `serving`. -/
def Connection.serve (serving : Serving) (own : Connection) (frame : Received) : Outcome :=
  let (after, frames, events) := own.serveFrame serving frame
  -- The request whose head was whole with this frame, and wrong. One that was closed before has had its answer, and one too many is not wrong.
  let wrong := after.streams.find? fun stream => stream.inbound.isRequest && !stream.inbound.isBegun && stream.closed = .byUs &&
    (match (own.stateOf stream.id).1 with
      | .closed => false
      | .idle => !own.isFull
      | _ => true) && frames.any fun
      | .rst_stream reset => reset.stream_identifier = stream.id
      | _ => false
  let isEnd (id : Nat) : Bool := match own.block, frame with
    | some block, _ => block.id = id && block.isEnd
    | none, .ok (.headers head) => head.end_stream_flag
    | none, _ => false
  match wrong with
  | none => (after, frames, events)
  | some stream =>
    let isLarge := frames.any fun
      | .rst_stream reset => reset.error_code = ErrorCode.CANCEL
      | _ => false
    let events := events.filter fun
      | .reset id _ _ => id != stream.id
      | _ => true
    match if after.isClosed || !serving.answersFaults then none else after.tellFault stream.id (if isLarge then 431 else 400) with
    | none => (after, frames, events)
    | some (after, answer) =>
      -- When the request is over, the answer closes the stream in order, and "[a]n endpoint MUST NOT send frames other than PRIORITY on a
      -- closed stream" (RFC 9113, 5.1).
      let isOver := isEnd stream.id
      let others := frames.filterMap fun
        | .rst_stream reset =>
          if reset.stream_identifier != stream.id then some (.rst_stream reset)
          else if isOver then none
          else some (.rst_stream (if isLarge then { reset with error_code := ErrorCode.NO_ERROR } else reset))
        | other => some other
      (if isOver then after.update { stream with closed := .inOrder } else after, answer ++ others, events)

/-! ## A server -/

/-- A connection as a program has it that is the server. Only the functions here make one of it, so that nobody sends on it what only a client
may send. -/
structure Server where
  private mk ::
  /-- The books that both ends keep. -/
  own : Connection
  serving : Serving
deriving DecidableEq, Repr

namespace Server

/-- One that has sent an empty `SETTINGS`. -/
instance : Inhabited Server := ⟨{ own := { isServer := true, sent := [{}], settingsSent := 1 }, serving := {} }⟩

/-- What both ends do in the same way. -/
private def after (server : Server) (step : Option (Connection × List Frame)) : Option (Server × List Frame) :=
  step.map fun (own, frames) => ({ server with own }, frames)

/-- The beginning of a connection for a server, and its first bytes: "The server connection preface consists of a potentially empty
SETTINGS frame (Section 6.5) that MUST be the first frame the server sends in the HTTP/2 connection" (RFC 9113, 3.4), and "the server MUST
send a connection preface" also to a client that knew before that it speaks HTTP/2 (RFC 9113, 3.3). `none` for settings that are wrong, and
for one that says that a server takes pushes: "A server MUST NOT explicitly set this value to 1", and "if a server does include a value, it
MUST be 0" (RFC 9113, 6.5.2). -/
def start (choices : Choices) (settings : List Setting) (serving : Serving := {}) : Option (Server × Bytes) := do
  let .ok now := ({} : Settings).applyAll true settings | none
  let frame ← writeFrames [.settings { setting := settings }]
  return ({ own := { choices, isServer := true, sent := [now], settingsSent := 1 }, serving }, frame)

/-- The settings that a server says when nobody gives it others: as many requests at once as one is advised to allow
(`advisedStreams`). -/
def settings : List Setting :=
  [{ identifier := SettingId.MAX_CONCURRENT_STREAMS, value := advisedStreams }]

/-- New settings of a server (`Connection.changeSettings`), which never say that it takes pushes: "A server cannot set the SETTINGS_ENABLE_PUSH
setting to a value other than 0" (RFC 9113, 8.4). -/
def changeSettings (server : Server) (settings : List Setting) : Option (Server × List Frame) := do
  guard (settings.all fun one => one.identifier != SettingId.ENABLE_PUSH || one.value = 0)
  server.after (server.own.changeSettings settings)

/-- With more bytes of a client, frame by frame as `Connection.received` has them. They begin with `preface`: "Clients and servers MUST treat an
invalid connection preface as a connection error (Section 5.4.1) of type PROTOCOL_ERROR" (RFC 9113, 3.4), as soon as a byte of it is another
one. It gives the bytes that begin the next frame. -/
def received (server : Server) (bytes : Bytes) : (Server × List Frame × List Event) × Bytes :=
  let own := server.own
  let first := bytes.extract 0 preface.size
  let ((own, frames, events), rest) :=
    if own.isGreeted || own.isClosed then read own bytes
    else if first != preface.extract 0 first.size then (own.fail ErrorCode.PROTOCOL_ERROR, .empty)
    else if first.size < preface.size then ((own, [], []), bytes)
    else read { own with isGreeted := true } (bytes.extract preface.size bytes.size)
  (({ server with own }, pongsFirst frames, events), rest)
where
  read (own : Connection) (bytes : Bytes) : Outcome × Bytes :=
    go (bytes.size / 9 + 1) ({ own with skipped := own.skipped - bytes.size }, [], []) (bytes.extract own.skipped bytes.size)
  go : Nat → Outcome → Bytes → Outcome × Bytes
    | 0, now, bytes => (now, bytes)
    | fuel + 1, now, bytes =>
      if now.1.isClosed then (now, .empty)
      else match readFrame now.1.ours.maxFrameSize bytes with
        | none => (now, bytes)
        | some (frame, size) =>
          go fuel (andThen now fun own => { own with skipped := size - bytes.size }.serve server.serving frame)
            (bytes.extract size bytes.size)

/-- How soon a client wants a response: what its last frame said, and else the field `Priority` of the request, and else the defaults: "When
receiving an HTTP request that does not carry these priority parameters, a server SHOULD act as if their default values were specified" (RFC
9218, 4). The signals of RFC 7540 count for nothing, whether the client says that it has none or not (RFC 9218, 2.1). -/
def priorityOf (server : Server) (id : Nat) (request : Head) : Priority :=
  match server.own.priorities.find? (·.1 = id) with
  | some (_, priority) => priority
  | none => (Priority.parse (request.headers.values "priority")).getD {}

/-- A response on the stream of its request, or on one that was promised (RFC 9113, 8.1 and 8.4.2): "a server MAY send any number of interim
responses before the HEADERS frame containing a final response", none of which ends the stream, and then one that is final. `isEnd` says that
no content follows, and one that can have none (`hasContent`) has to say so, but for a tunnel; so has 205, for "a server MUST NOT generate
content in a 205 response" (RFC 9110, 15.3.6). The first `HEADERS` of a pushed one makes its stream active, and no more are than the client
allows (RFC 9113, 8.4.2 and 5.1.2). It can go out before all of the request is there: "A server MAY generate a final response before receiving an
entire request" (RFC 9113, 8.1.1). `picked` is for `responseFields?`. [RFC 9113: 8.1/24] -/
def respond (server : Server) (id status : Nat) (headers : Fields) (isEnd : Bool) (picked : List Hpack.Representation)
    (known : Http1.Knowledge := {}) : Option (Server × List Frame) := do
  let own := server.own
  let stream ← own.stream? id
  let method := stream.inbound.method
  guard (!own.isClosed && stream.inbound.isBegun && stream.inbound.status.isNone)
  guard (stream.state matches .open | .halfClosedRemote | .reservedLocal)
  guard (stream.state != .reservedLocal || own.peer.maxConcurrentStreams.all (own.active false < ·))
  guard (if isInterim status then !isEnd else isEnd || status != 205 && hasContent method status || Http.isTunnel method status)
  let (own, block) ← own.encode (← responseFields? known method status headers) picked
  let state ← stream.state.after .sendHeaders
  let state ← if isEnd then state.after .sendEnd else some state
  let status := if isInterim status then none else some status
  return ({ server with own := own.update { stream with
      state, inbound := { stream.inbound with status }, said := headers.map (·.name) } },
    blockFrames id own.peer.maxFrameSize block isEnd none)

/-- Content of a response, or bytes of a tunnel (`Connection.sendData`): not before the head of the final one (RFC 9113, 8.1). -/
def sendData (server : Server) (id : Nat) (data : Bytes) (isEnd : Bool) (padding : Option Nat := none) : Option (Server × List Frame) := do
  guard ((← server.own.stream? id).inbound.status.isSome)
  server.after (server.own.sendData id data isEnd padding)

/-- The trailers of a response, which end it (`Connection.sendTrailers`), behind the head of the final one. `TE` is no field of a response (RFC
9113, 8.2.2). -/
def sendTrailers (server : Server) (id : Nat) (known : Http1.Knowledge) (fields : Fields) (picked : List Hpack.Representation) :
    Option (Server × List Frame) := do
  guard ((← server.own.stream? id).inbound.status.isSome && !fields.has "te")
  server.after (server.own.sendTrailers id known fields picked)

/-- The end of a stream by the server. Behind a whole response, "a server MAY request that the client abort transmission of a request without
error by sending a RST_STREAM with an error code of NO_ERROR" (RFC 9113, 8.1). `REFUSED_STREAM` is not for a request that somebody has got: "If
frames that are on a stream are passed to the application layer for any stream, then REFUSED_STREAM MUST NOT be used for that stream" (RFC
9113, 8.7). [RFC 9113: 8.7/9] -/
def abort (server : Server) (id code : Nat) : Option (Server × List Frame) := do
  let stream ← server.own.stream? id
  guard (code != ErrorCode.REFUSED_STREAM || !stream.inbound.isBegun)
  server.after (some (server.own.abort id code))

/-- The other direction of a tunnel ends too (`Connection.closeTunnel`). -/
def closeTunnel (server : Server) (id : Nat) : Option (Server × List Frame) :=
  server.sendData id .empty true

/-- What is behind a tunnel broke (`Connection.breakTunnel`): "A proxy treats any error in the TCP connection, which includes receiving a TCP
segment with the RST bit set, as a stream error (Section 5.4.2) of type CONNECT_ERROR" (RFC 9113, 8.5). -/
def breakTunnel (server : Server) (id : Nat) (isWebSocket : Bool) : Option (Server × List Frame) :=
  server.after (some (server.own.breakTunnel id isWebSocket))

/-- A field block that promises a stream, in frames: a `PUSH_PROMISE`, whose payload has four bytes for the number of the stream (RFC 9113,
6.6), and a `CONTINUATION` for each piece that has no room (`blockFrames`). -/
def promiseFrames (on promised most : Nat) (block : Bytes) : List Frame :=
  let room := most - 4
  let rest := if block.size ≤ room then [] else pieces most (block.extract room block.size)
  .push_promise { stream_identifier := on, promised_stream_id := promised, field_block_fragment := block.extract 0 room
                  end_headers_flag := rest.isEmpty } :: blockFrames.go on rest

/-- A request that the server makes for the client, on the stream of one of the client's, and the number of the stream on which its response
goes out (RFC 9113, 8.4): not when "the SETTINGS_ENABLE_PUSH setting of the peer endpoint is set to 0", and not "unless that stream is either
"open" or "half-closed (remote)"" (RFC 9113, 6.6); one that is safe, cacheable, without content, and "for which the server is authoritative"
(`isGoodPromise`); and whole and valid (`Head.isValid`). Its stream is the next even one, which is idle: "those initiated by the server MUST
use even-numbered stream identifiers" (RFC 9113, 5.1.1). When there is none left the server can `leave`. Behind a `GOAWAY` of the client none
is promised (RFC 9113, 6.8), and none on a stream that is a tunnel (RFC 9113, 8.5). [RFC 9113: 5.1.1/14; 8.4.1/6, 8, 15] -/
def promise (isAuthoritative : Head → Bool) (server : Server) (on : Nat) (request : Head) (picked : List Hpack.Representation)
    (known : Http1.Knowledge := {}) : Option (Server × Nat × List Frame) := do
  let own := server.own
  let stream ← own.stream? on
  let id := own.lastPromised + 2
  guard (!own.isClosed && own.goaway.isNone && own.peer.enablePush && id < 2 ^ 31)
  guard (on % 2 = 1 && (stream.state matches .open | .halfClosedRemote) && stream.inbound.isBegun && !stream.inbound.isTunnel)
  guard (isGoodPromise isAuthoritative request && request.isValid known)
  let (own, block) ← own.encode (splitCookies request.fields) picked
  let promised : Stream :=
    { id, state := .reservedLocal, sendWindow := own.peer.initialWindowSize, receiveWindow := own.ours.initialWindowSize
      inbound := { method := request.method, isRequest := true, isBegun := true }, promised := some request }
  return ({ server with own := { own with streams := own.streams ++ [promised], lastPromised := id } }, id,
    promiseFrames on id own.peer.maxFrameSize block)

/-- With this number for the next stream that the server promises, as `Connection.skipTo` has it for a client. -/
def skipTo (server : Server) (id : Nat) : Option Server := do
  guard (!server.own.isClosed && id % 2 = 0 && server.own.lastPromised + 2 ≤ id && id < 2 ^ 31)
  return { server with own := { server.own with lastPromised := id - 2 } }

/-- Where else the resources of an origin are (RFC 7838, 4): of the origin of a stream that the client has opened, or of any origin. "When
using HTTP/2 ([RFC7540]), servers SHOULD instead send an ALTSVC frame" and not the field (RFC 7838, 3). `none` when the client could not use
it: on a stream that is over, for a value that is none of `Alt-Svc`, and for a frame that is larger than the client takes. -/
def tellAlternatives (server : Server) (about : About) (value : Bytes) : Option Frame := do
  let own := server.own
  let isThere : Bool := match about with
    | .stream id => (own.stream? id).any fun stream => stream.state != .closed
    | .origin _ => true
  guard (!own.isClosed && isThere && (AltSvc.Offered.read? [value]).isSome)
  let .unknown frame ← altSvcFrame? about value | none
  guard (frame.frame_payload.size ≤ own.peer.maxFrameSize)
  return .unknown frame

/-- For which origins the client may use the connection (RFC 8336, 2): "the ORIGIN frame ought be sent as soon as possible on a connection,
ideally before any HEADERS or PUSH_PROMISE frames" (RFC 8336, B). `none` for one that has no room in a frame. -/
def tellOrigins (server : Server) (all : List Origin) : Option (List Frame) := do
  guard !server.own.isClosed
  originFrames? server.own.peer.maxFrameSize all

/-- The first of two steps to an end without losses: "A server that is attempting to gracefully shut down a connection SHOULD send an initial
GOAWAY frame with the last stream identifier set to 2^31-1 and a NO_ERROR code. […] After allowing time for any in-flight stream creation (at
least one round-trip time), the server MAY send another GOAWAY frame with an updated last stream identifier" (RFC 9113, 6.8), which is
`leave`. Requests that come in between are taken. -/
def announceEnd (server : Server) : Option (Server × List Frame) :=
  let own := server.own
  if own.isClosed || own.ending.isSome then none
  else
    let last := 2 ^ 31 - 1
    some ({ server with own := { own with ending := some last } },
      [.goaway { last_stream_id := last, error_code := ErrorCode.NO_ERROR, additional_debug_data := .empty }])

/-- The end of the connection in order (`Connection.leave`), with the last stream that the server has taken: "a GOAWAY frame MUST include a
stream identifier that is greater than or equal to the given stream identifier", that of each one that somebody has got (RFC 9113, 8.7). [RFC 9113: 5.1.1/14] -/
def leave (server : Server) : Server × List Frame :=
  let (own, frames) := server.own.leave
  ({ server with own }, frames)

/-- The end of the connection with a code, with more for who looks for a fault, and with the last stream that the server still takes
(`Connection.tellEnd`). -/
def tellEnd (server : Server) (code : Nat) (debug : Bytes := .empty) (last : Option Nat := none) : Option (Server × List Frame) :=
  server.after (server.own.tellEnd code debug last)

/-- Whether everything is done on a connection that ends (`Connection.isDone`). -/
def isDone (server : Server) : Bool :=
  server.own.isDone

/-- How many bytes of data may be sent on a stream now (`Connection.room`). -/
def room (server : Server) (id : Nat) : Nat :=
  server.own.room id

/-- The bytes that whoever answers has read are free again (`Connection.giveRoom`). -/
def giveRoom (server : Server) (id : Option Nat) (increment : Nat) : Option (Server × List Frame) :=
  server.after (server.own.giveRoom id increment)

/-- A `PING`, to see whether the client is still there (`Connection.ping`). -/
def ping (server : Server) (data : Bytes) : Option Frame :=
  server.own.ping data

/-- Time has passed, and so many frames without use are forgotten (`Connection.calm`). -/
def calm (server : Server) (count : Nat) : Server :=
  { server with own := server.own.calm count }

/-- The answer to settings of the server that does not come (`Connection.settingsTimeout`). -/
def settingsTimeout (server : Server) : Server × List Frame × List Event :=
  let (own, frames, events) := server.own.settingsTimeout
  ({ server with own }, frames, events)

/-- The transport ended (`Connection.ended`). -/
def ended (server : Server) : Server × List Event :=
  let (own, events) := server.own.ended
  ({ server with own }, events)

end Server

end Net.Http2
