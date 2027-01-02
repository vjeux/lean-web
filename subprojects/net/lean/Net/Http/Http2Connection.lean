import Net.Http.Hpack
import Net.Http.Http2Extensions
import Net.Http.Priority

/-!
# A client's connection of HTTP/2

What a client does with the frames that come, and which frames it may send (RFC 9113, 3 to 8). `receive` is one step: it takes a
frame and gives the frames that have to be answered at once and what whoever asked gets to know. The other functions send
something. All of them are total, and what the text leaves to an implementation is in `Choices`.
-/

namespace Net.Http2

open Net.Http

/-- What a client chooses. -/
structure Choices where
  /-- Names and values that are no HTTP make a message malformed (RFC 9113, 8.2.1): an implementation should look at that. -/
  isStrict : Bool := true
  /-- Padding that is not zero is an error: "A receiver is not obligated to verify padding but MAY treat non-zero padding as a
  connection error" (RFC 9113, 6.1, 6.2 and 6.6). -/
  checksPadding : Bool := false
  /-- Whether pushed responses are taken. If not, each is refused: "Recipients of PUSH_PROMISE frames can choose to reject
  promised streams by returning a RST_STREAM referencing the promised stream identifier back to the sender of the PUSH_PROMISE"
  (RFC 9113, 6.6). -/
  takesPushes : Bool := false
  /-- How many pushed streams can be reserved: "A client that accepts server push SHOULD limit the number of streams it allows
  to be in the "reserved (remote)" state. An excessive number of server push streams can be treated as a stream error (Section
  5.4.2) of type ENHANCE_YOUR_CALM" (RFC 9113, 10.5). -/
  mostReserved : Nat := 100
  /-- How much room is worth a frame, when it is not half of the window (`isWorthwhile`): as much as the largest frame that
  everybody takes. -/
  leastRoom : Nat := 16384
  /-- How many frames that ask for work and bring nothing are taken, but for those that `calm` has forgotten: "Implementations
  SHOULD track the use of these features and set limits on their use. An endpoint MAY treat activity that is suspicious as a
  connection error (Section 5.4.1) of type ENHANCE_YOUR_CALM" (RFC 9113, 10.5). -/
  mostIdle : Nat := 10000
  /-- How large a list of fields may be, where that is less than what our `SETTINGS` say: "For any given request, a lower limit than what is
  advertised MAY be enforced" (RFC 9113, 6.5.2), whose size is counted as there (`listSize`). -/
  mostFields : Option Nat := none
  /-- How long a field block can get while it is put together, before it is decoded. -/
  mostBlock : Nat := 1048576
  hpack : Hpack.Limits := {}
  /-- An error of a stream ends the connection: "an endpoint MAY choose to treat a stream error as a connection error" (RFC
  9113, 5.4.1). -/
  endsForStreams : Bool := false
  /-- A frame on a stream that we have reset is an error once the peer must know that: "an endpoint that sends a SETTINGS frame
  after closing a stream can safely treat receipt of a DATA frame on that stream as an error after receiving an acknowledgment
  of the settings" (RFC 9113, 5.1). -/
  detectsLate : Bool := false
deriving DecidableEq, Repr

/-- A stream of a connection. -/
structure Stream where
  id : Nat
  state : State
  closed : Closed := .inOrder
  /-- How many bytes we may still send: "a simple integer value that indicates how many octets of data the sender is permitted
  to transmit" (RFC 9113, 6.9.1). It "can cause the available space in a flow-control window to become negative" when a setting
  changes, and nothing is sent then (RFC 9113, 6.9.2). -/
  sendWindow : Int
  /-- How many bytes the peer may still send. -/
  receiveWindow : Int
  /-- How large that window is when all that came is read. -/
  receiveSize : Int := receiveWindow
  /-- How many bytes are free again that the peer does not know of yet. -/
  owed : Nat := 0
  inbound : Inbound
  /-- The names of the fields of our request, for its trailers. -/
  said : List Bytes := []
  /-- The request that the server made for it, when it was pushed. -/
  promised : Option Head := none
  /-- How many `SETTINGS` we had sent when we closed it. -/
  closedAt : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- The largest window: "A sender MUST NOT allow a flow-control window to exceed 2^31-1 octets" (RFC 9113, 6.9.1). -/
def largestWindow : Int := 2 ^ 31 - 1

/-- A field block whose end has not come: "Field blocks MUST be transmitted as a contiguous sequence of frames, with no
interleaved frames of any other type or from any other stream" (RFC 9113, 4.3). -/
structure Block where
  /-- The stream that its frames are on. -/
  id : Nat
  /-- The stream that it promises. -/
  promised : Option Nat := none
  isEnd : Bool := false
  bytes : Bytes
  /-- Its fields are thrown away, but not what it does to the table. -/
  isDropped : Bool := false
deriving DecidableEq, Repr

/-- A connection as its client has it, or as its server has it (`Net.Http.Http2Server`). -/
structure Connection where
  choices : Choices := {}
  isServer : Bool := false
  /-- The first 24 bytes of the client have come, for a server (RFC 9113, 3.4). -/
  isGreeted : Bool := false
  /-- What the peer has acknowledged of our settings, and what it has not yet, the oldest first. "Upon receiving a SETTINGS
  frame with the ACK flag set, the sender of the altered settings can rely on the values from the oldest unacknowledged SETTINGS
  frame having been applied" (RFC 9113, 6.5.3). -/
  ours : Settings := {}
  sent : List Settings := []
  /-- What the peer has said, `none` before its first frame, which has to be a `SETTINGS`. -/
  theirs : Option Settings := none
  /-- The table with which we read, and that with which the peer does: "Each endpoint has an HPACK encoder context and an HPACK
  decoder context that are used for encoding and decoding all field blocks on a connection" (RFC 9113, 4.3.1). -/
  decoder : Hpack.Table := {}
  encoder : Hpack.Table := {}
  /-- The sizes that the peer has allowed since our last field block, which its first instructions have to say (RFC 7541,
  4.2). -/
  encoderSizes : List Nat := []
  /-- Whether the next block of the peer has to begin with a new size, for we made the table smaller (RFC 9113, 4.3.1). -/
  needsSize : Option Nat := none
  sendWindow : Int := 65535
  receiveWindow : Int := 65535
  /-- How large that window is when all that came is read. -/
  receiveSize : Int := 65535
  /-- How many bytes are free again that the peer does not know of yet. -/
  owed : Nat := 0
  streams : List Stream := []
  /-- The highest stream that the client has opened, and the highest one that the server has promised. -/
  lastOwn : Nat := 0
  lastPromised : Nat := 0
  /-- Streams that nobody has opened, for their numbers were passed over, and that have got a `RST_STREAM`. -/
  refused : List Nat := []
  block : Option Block := none
  /-- The last stream that the peer handles or may handle, when it has said that it ends (RFC 9113, 6.8). -/
  goaway : Option Nat := none
  /-- How many frames without use there were. -/
  idle : Nat := 0
  /-- What we have said last in a `GOAWAY`. -/
  ending : Option Nat := none
  /-- How many `SETTINGS` we have sent, and how many of them are acknowledged. -/
  settingsSent : Nat := 0
  settingsDone : Nat := 0
  /-- The priorities that a client gave its streams in frames, the last one of each, also before it opened them (RFC 9218, 7). -/
  priorities : List (Nat × Priority) := []
  /-- How many bytes still have to come of a frame that was refused by its first nine. -/
  skipped : Nat := 0
  isClosed : Bool := false
deriving DecidableEq, Repr

/-- What whoever asked gets to know. -/
inductive Event where
  /-- A part of a message. The bytes of its content count for the window of the stream and for that of the connection until they
  are read and given back (`giveRoom`), also when the stream has ended before that. -/
  | part (id : Nat) (part : Part)
  /-- The message on a stream is whole. -/
  | done (id : Nat)
  /-- The stream ended with this code. `canRetry` says that the server has not looked at the request: "Requests that have not
  been processed have not failed; clients MAY automatically retry them, even those with non-idempotent methods" (RFC 9113,
  8.7). -/
  | reset (id code : Nat) (canRetry : Bool)
  /-- The server has made this request itself, and answers it on the stream (RFC 9113, 8.4). -/
  | promised (id on : Nat) (request : Head)
  /-- The connection ended with an error of ours or of the peer. -/
  | failed (code : Nat)
  /-- The peer ends the connection; what is left of its streams goes on up to the stream `last` (RFC 9113, 6.8). It can say more, which is
  "intended for diagnostic purposes only and carries no semantic value. Debug information could contain security- or privacy-sensitive data". -/
  | leaving (code last : Nat) (debug : Bytes)
  /-- The client wants the response on this stream sooner or later than it said before (RFC 9218, 7.1). -/
  | prioritized (id : Nat) (priority : Priority)
  /-- An answer to a `PING` of ours: "The PING frame allows a client to safely test whether a connection is still active without
  sending a request" (RFC 9113, 8.7). -/
  | pong (data : Bytes)
  /-- The peer wants to know whether the connection is alive, and has its answer (RFC 9113, 6.7). -/
  | ping (data : Bytes)
  /-- The names of the fields that nobody may put into a table, in the head, the trailers or the promised request that comes next, one for
  each such field: "when a peer sends a header field that it received represented as a literal header field never indexed, it MUST use the same
  representation to forward this header field" (RFC 7541, 6.2.3), for which an encoder has `Hpack.Encoder.sensitive`. -/
  | sensitive (id : Nat) (names : List Bytes)
  /-- The peer says how much more can be sent. -/
  | room
  /-- The peer has said settings, which count now (`Connection.peer`). -/
  | settings
  /-- The peer goes by the oldest settings of ours that it had not acknowledged yet (`Connection.ours`): "the sender of the altered settings can
  rely on the values from the oldest unacknowledged SETTINGS frame having been applied" (RFC 9113, 6.5.3). -/
  | acknowledged
  /-- Bytes that count for the windows and that nobody reads: the padding of a stream, or a frame that was dropped, which counts
  for the connection only. They can be given back at once (`giveRoom`). -/
  | unread (id : Option Nat) (size : Nat)
  /-- Something that an extension of HTTP/2 says: alternative services (RFC 7838, 4), or origins (RFC 8336, 2). -/
  | extension (said : Extension)
deriving DecidableEq, Repr

/-- What a step gives: the connection behind it, the frames to send, and the events. -/
abbrev Outcome := Connection × List Frame × List Event

/-- With one event more, when the connection goes on. -/
def Outcome.telling (own : Outcome) (event : Event) : Outcome :=
  (own.1, own.2.1, if own.1.isClosed then own.2.2 else own.2.2 ++ [event])

/-- The settings that the peer goes by, or those from before it said something: "Prior to receiving a SETTINGS frame that sets a
value for SETTINGS_INITIAL_WINDOW_SIZE, an endpoint can only use the default initial window size when sending flow-controlled
frames" (RFC 9113, 6.9.2). -/
def Connection.peer (own : Connection) : Settings :=
  own.theirs.getD {}

/-! ## Streams -/

/-- A stream that is there. -/
def Connection.stream? (own : Connection) (id : Nat) : Option Stream :=
  own.streams.find? (·.id = id)

/-- The state of any stream: one that nobody has opened is idle when its number is still to come, and else closed: "an endpoint
may skip a stream identifier, with the effect being that the skipped stream is immediately closed" (RFC 9113, 5.1.1). The odd
ones are ours. -/
def Connection.stateOf (own : Connection) (id : Nat) : State × Closed :=
  match own.stream? id with
  | some stream => (stream.state, stream.closed)
  | none => (if (if id % 2 = 1 then own.lastOwn else own.lastPromised) < id then .idle else .closed, .inOrder)

/-- With another state of a stream. One that is closed stays, for what may still come on it. -/
def Connection.update (own : Connection) (stream : Stream) : Connection :=
  { own with streams := own.streams.map fun other => if other.id = stream.id then stream else other }

/-- How many of our streams are active: "Streams that are in the "open" state or in either of the "half-closed" states count
toward the maximum number of streams that an endpoint is permitted to open. […] Streams in either of the "reserved" states do
not count toward the stream limit" (RFC 9113, 5.1.2). -/
def Connection.active (own : Connection) (isOurs : Bool) : Nat :=
  (own.streams.filter fun stream => (stream.id % 2 == 1) == isOurs &&
    (stream.state matches .open | .halfClosedLocal | .halfClosedRemote)).length

/-- The last stream of the peer that a `GOAWAY` names: one that the server has promised, or for a server one that the client has opened.
It does not grow: "Endpoints MUST NOT increase the value they send in the
last stream identifier, since the peers might already have retried unprocessed requests on another connection" (RFC 9113,
6.8). -/
def Connection.lastTaken (own : Connection) : Nat :=
  let last := if own.isServer then own.lastOwn else own.lastPromised
  min last (own.ending.getD last)

/-- The end of the connection with an error of ours: a `GOAWAY` with "the stream identifier of the last stream that it
successfully received from its peer" (RFC 9113, 5.4.1), and nothing behind it. "If a frame causes a connection error, that error
MUST be reported" (RFC 9113, 5.4). -/
def Connection.fail (own : Connection) (code : Nat) : Outcome :=
  let last := own.lastTaken
  ({ own with isClosed := true, block := none, ending := some last },
    [.goaway { last_stream_id := last, error_code := code, additional_debug_data := .empty }], [.failed code])

/-- The end of a stream with an error of ours. Nothing is sent for one that we have reset already: "an endpoint SHOULD NOT send
more than one RST_STREAM frame for any stream" (RFC 9113, 5.4.2), and nothing for one that the peer has reset (RFC 9113, 6.4).
One that ended in order gets one when something still comes on it, and so does one whose number was passed over, once each. -/
def Connection.reset (own : Connection) (id code : Nat) : Outcome :=
  let frame := Frame.rst_stream { stream_identifier := id, error_code := code }
  match own.stream? id with
  | some stream =>
    if stream.state = .closed && stream.closed != .inOrder then (own, [], [])
    else
      let isOver := stream.state = .closed
      (own.update { stream with state := .closed, closed := .byUs, closedAt := own.settingsSent }, [frame], if isOver then []
        else [.reset id code false])
  | none => if own.refused.contains id then (own, [], []) else ({ own with refused := id :: own.refused }, [frame], [])

/-- One of the two. A stream that must not get a RST_STREAM takes the connection with it: one that is idle, for "RST_STREAM
frames MUST NOT be sent for a stream in the "idle" state", and one that the peer has reset (RFC 9113, 6.4); "an endpoint MAY
choose to treat a stream error as a connection error" (RFC 9113, 5.4.1). -/
def Connection.failed (own : Connection) : Failure → Outcome
  | .connection code => own.fail code
  | .stream id code =>
    let isMute := match own.stateOf id with
      | (.idle, _) | (.closed, .byPeer) => true
      | _ => false
    if own.choices.endsForStreams || isMute then own.fail code else own.reset id code

/-- One step behind another. -/
def andThen (first : Outcome) (next : Connection → Outcome) : Outcome :=
  let (own, frames, events) := first
  if own.isClosed then first
  else let (own, more, others) := next own; (own, frames ++ more, events ++ others)

/-- The peer has sent the last frame of a stream: "a frame with an END_STREAM flag set, which causes the stream to transition
into one of the "half-closed" states", or closes it (RFC 9113, 5.1). A message that ends too early is malformed (RFC 9113,
8.1.1). -/
def Connection.endInbound (own : Connection) (id : Nat) : Outcome :=
  match own.stream? id with
  | none => (own, [], [])
  | some stream =>
    if !stream.inbound.canEnd then own.failed (.stream id ErrorCode.PROTOCOL_ERROR)
    else (own.update { stream with state := (stream.state.after .receiveEnd).getD .closed }, [], [.done id])

/-! ## Field blocks -/

/-- The fields of a whole block, those of them that are never to be indexed, and the new table: "A decoding error in a field block MUST
be treated as a connection error (Section 5.4.1) of type COMPRESSION_ERROR" (RFC 9113, 4.3). After we made the table smaller, "[a]n endpoint
MUST treat a field block that follows an acknowledgment of the reduction to the maximum dynamic table size as a connection error […] of type
COMPRESSION_ERROR if it does not start with a conformant Dynamic Table Size Update instruction" (RFC 9113, 4.3.1). -/
def Connection.decode (own : Connection) (block : Bytes) : Option (Connection × Fields × Fields) := do
  let .ok all := Hpack.readAll own.choices.hpack (block.size + 1) block.toList | none
  if let some size := own.needsSize then
    let .resize maximum :: _ := all | none
    guard (maximum ≤ size)
  let .ok (decoder, fields) := Hpack.run own.ours.headerTableSize false own.decoder all | none
  let sensitive := ((Hpack.neverIndexed all).zip fields).filterMap fun (isSensitive, one) => if isSensitive then some one else none
  return ({ own with decoder, needsSize := none }, fields, sensitive)

/-- How large a list of fields is for `MAX_HEADER_LIST_SIZE`: "the uncompressed size of field lines, including the length of the
name and value in units of octets plus an overhead of 32 octets for each field line" (RFC 9113, 6.5.2), as an entry of HPACK's
table is counted. -/
def listSize (fields : Fields) : Nat :=
  (fields.map Hpack.sizeOf).sum

/-- The head or the trailers of a message, from the peer. "A client can discard responses that it cannot process. The field
block MUST be processed to ensure a consistent connection state" (RFC 9113, 10.5.1). When the message ends with them and may not
end there, nobody gets them: "Clients MUST NOT accept a malformed response" (RFC 9113, 8.1.1). -/
def Connection.takeFields (own : Connection) (id : Nat) (fields : Fields) (isEnd : Bool) : Outcome :=
  match own.stream? id with
  | none => (own, [], [])
  | some stream =>
    -- "An endpoint that receives a HEADERS frame that causes its advertised concurrent stream limit to be exceeded MUST treat
    -- this as a stream error (Section 5.4.2) of type PROTOCOL_ERROR or REFUSED_STREAM" (RFC 9113, 5.1.2).
    if stream.state = .reservedRemote && own.ours.maxConcurrentStreams.any (· ≤ own.active false) then
      own.failed (.stream id ErrorCode.REFUSED_STREAM)
    else if own.ours.maxHeaderListSize.any (· < listSize fields) || own.choices.mostFields.any (· < listSize fields) then own.reset id ErrorCode.CANCEL
    else match stream.inbound.fields own.choices.isStrict fields isEnd with
      | .error _ => own.failed (.stream id ErrorCode.PROTOCOL_ERROR)
      | .ok (inbound, part) =>
        if isEnd && !inbound.canEnd then own.failed (.stream id ErrorCode.PROTOCOL_ERROR) else
        let own := own.update { stream with inbound, state := (stream.state.after .receiveHeaders).getD stream.state }
        andThen (own, [], [.part id part]) fun own => if isEnd then own.endInbound id else (own, [], [])

/-- A promise of the server (RFC 9113, 6.6 and 8.4). The stream is reserved in all cases; a request that is no good, or one that
we don't want, resets it. "If a client receives a PUSH_PROMISE that does not include a complete and valid set of header fields
or the ":method" pseudo-header field identifies a method that is not safe, it MUST respond on the promised stream with a stream
error (Section 5.4.2) of type PROTOCOL_ERROR" (RFC 9113, 8.4.1). `isAuthoritative` says whether the server may answer for an
address, and `isRefused` that the promise is on a stream that can't have one. -/
def Connection.takePromise (isAuthoritative : Head → Bool) (own : Connection) (on promised : Nat) (fields : Fields) (isRefused :
  Bool := false) : Outcome :=
  let stream : Stream :=
    { id := promised, state := .reservedRemote, sendWindow := own.peer.initialWindowSize, receiveWindow :=
      own.ours.initialWindowSize, inbound := { method := "GET".toUTF8 } }
  let count := (own.streams.filter (·.state = .reservedRemote)).length
  let own := { own with lastPromised := promised }
  -- "After sending a GOAWAY frame, the sender can discard frames for streams initiated by the receiver with identifiers higher
  -- than the identified last stream" (RFC 9113, 6.8).
  if own.ending.any (· < promised) then (own, [], []) else
  let own := { own with streams := own.streams ++ [stream] }
  if isRefused then own.reset promised ErrorCode.CANCEL else
  match Head.parse own.choices.isStrict fields with
  | .error _ => own.failed (.stream promised ErrorCode.PROTOCOL_ERROR)
  | .ok request =>
    if !isGoodPromise isAuthoritative request then own.failed (.stream promised ErrorCode.PROTOCOL_ERROR)
    else if !own.choices.takesPushes then own.reset promised ErrorCode.CANCEL
    else if own.choices.mostReserved ≤ count then own.failed (.stream promised ErrorCode.ENHANCE_YOUR_CALM)
    else (own.update { stream with inbound := { method := request.method }, promised := some request }, [],
      [.promised promised on request])

/-- With the names of the fields that are never to be indexed, in front of the message that has them (`Event.sensitive`). -/
def tellSensitive (sensitive : Fields) (events : List Event) : List Event :=
  let names := sensitive.map (·.name)
  if names.isEmpty then events
  else events.flatMap fun
    | .part id part => [.sensitive id names, .part id part]
    | .promised id on request => [.sensitive id names, .promised id on request]
    | event => [event]

/-- A block that is whole: "A receiving endpoint reassembles the field block by concatenating its fragments and then
decompresses the block to reconstruct the field section", and does so "even if the frames are to be discarded" (RFC 9113,
4.3). -/
def Connection.takeBlock (isAuthoritative : Head → Bool) (own : Connection) (block : Block) : Outcome :=
  match own.decode block.bytes with
  | none => own.fail ErrorCode.COMPRESSION_ERROR
  | some (own, fields, sensitive) =>
    let own := { own with block := none }
    let taken : Outcome := match block.promised with
      | some promised => own.takePromise isAuthoritative block.id promised fields block.isDropped
      | none => if block.isDropped then (own, [], []) else own.takeFields block.id fields block.isEnd
    (taken.1, taken.2.1, tellSensitive sensitive taken.2.2)

/-- With a piece of a block, the first one or a later one. -/
def Connection.addToBlock (isAuthoritative : Head → Bool) (own : Connection) (block : Block) (isWhole : Bool) : Outcome :=
  if own.choices.mostBlock < block.bytes.size then own.fail ErrorCode.ENHANCE_YOUR_CALM
  else if isWhole then own.takeBlock isAuthoritative block
  else ({ own with block := some block }, [], [])

/-! ## Settings and windows -/

/-- The settings of the peer, applied at once and acknowledged: "Once all values have been processed, the recipient MUST
immediately emit a SETTINGS frame with the ACK flag set" (RFC 9113, 6.5.3). A new initial window changes all streams: "a
receiver MUST adjust the size of all stream flow-control windows that it maintains by the difference between the new value and
the old value", and one that gets too large is a connection error FLOW_CONTROL_ERROR; that of the connection stays (RFC 9113,
6.9.2). "If a server does include" the extended `CONNECT`, it cannot take it back: "A sender MUST NOT send a
SETTINGS_ENABLE_CONNECT_PROTOCOL parameter with the value of 0 after previously sending a value of 1" (RFC 8441, 3), and
`NO_RFC7540_PRIORITIES` does not change behind the first frame: "Receivers that detect a change MAY treat it as a connection
error of type PROTOCOL_ERROR" (RFC 9218, 2.1). -/
def Connection.takeSettings (own : Connection) (all : List Setting) : Outcome :=
  let before := own.peer
  match before.applyAll true all with
  | .error code => own.fail code
  | .ok now =>
    if own.theirs.isSome && (before.enableConnectProtocol && !now.enableConnectProtocol ||
      before.noPriorities != now.noPriorities) then own.fail ErrorCode.PROTOCOL_ERROR
    else
      let difference : Int := (now.initialWindowSize : Int) - before.initialWindowSize
      let streams := own.streams.map fun stream => if stream.state = .closed then stream
        else { stream with sendWindow := stream.sendWindow + difference }
      if streams.any fun stream => largestWindow < stream.sendWindow then own.fail ErrorCode.FLOW_CONTROL_ERROR
      else
        let encoderSizes := if now.headerTableSize = before.headerTableSize then own.encoderSizes else own.encoderSizes ++
          [now.headerTableSize]
        ({ own with theirs := some now, streams, encoderSizes }, [.settings { ack_flag := true, setting := [] }], [.room])

/-- The peer goes by our oldest settings now. An acknowledgment of nothing is an error. When the table may be only smaller than
its encoder has it, the next block has to say so, however little there is in it (RFC 9113, 4.3.1); of several such sizes with no
block between them it is the smallest one: "the smallest maximum table size that occurs in that interval MUST be signaled in a
dynamic table size update" (RFC 7541, 4.2). -/
def Connection.takeAcknowledgment (own : Connection) : Outcome :=
  match own.sent with
  | [] => own.fail ErrorCode.PROTOCOL_ERROR
  | now :: more =>
    let difference : Int := (now.initialWindowSize : Int) - own.ours.initialWindowSize
    let streams := own.streams.map fun stream => if stream.state = .closed then stream
      else { stream with receiveWindow := stream.receiveWindow + difference, receiveSize := stream.receiveSize + difference }
    if streams.any fun stream => largestWindow < stream.receiveWindow then own.fail ErrorCode.FLOW_CONTROL_ERROR
    else
      let needsSize := if now.headerTableSize < own.decoder.maximum then
        some (min now.headerTableSize (own.needsSize.getD now.headerTableSize)) else own.needsSize
      ({ own with ours := now, sent := more, streams, needsSize, settingsDone := own.settingsDone + 1 }, [], [])

/-- More room to send: "A sender that receives a WINDOW_UPDATE frame updates the corresponding window by the amount specified in
the frame. […] If a sender receives a WINDOW_UPDATE that causes a flow-control window to exceed this maximum, it MUST terminate
either the stream or the connection, as appropriate" (RFC 9113, 6.9.1). An increment of 0 is an error PROTOCOL_ERROR of the
stream, or of the connection for its own window (RFC 9113, 6.9). -/
def Connection.takeWindow (own : Connection) (id increment : Nat) : Outcome :=
  if id = 0 then
    if increment = 0 then own.fail ErrorCode.PROTOCOL_ERROR
    else if largestWindow < own.sendWindow + increment then own.fail ErrorCode.FLOW_CONTROL_ERROR
    else ({ own with sendWindow := own.sendWindow + increment }, [], [.room])
  else match own.stream? id with
    | none => (own, [], [])
    | some stream =>
      if increment = 0 then own.failed (.stream id ErrorCode.PROTOCOL_ERROR)
      else if largestWindow < stream.sendWindow + increment then own.failed (.stream id ErrorCode.FLOW_CONTROL_ERROR)
      else (own.update { stream with sendWindow := stream.sendWindow + increment }, [], [.room])

/-- Data that nobody gets, for they are on a stream that can't take them, or wrong. They count all the same: "A receiver that
receives a flow-controlled frame MUST always account for its contribution against the connection flow-control window" (RFC 9113,
6.9), and their room can be given back at once. More of them than there is room for is an error FLOW_CONTROL_ERROR. -/
def Connection.countData (own : Connection) (size : Nat) : Outcome :=
  if own.receiveWindow < size then own.fail ErrorCode.FLOW_CONTROL_ERROR
  else ({ own with receiveWindow := own.receiveWindow - size }, [], if size = 0 then [] else [.unread none size])

/-- Data of the peer. All of the payload counts for both windows (RFC 9113, 6.9), also when the frame is dropped or wrong
(`countData`). One that is larger than a window is an error FLOW_CONTROL_ERROR. -/
def Connection.takeData (own : Connection) (frame : DataFrame) (isDropped : Bool) : Outcome :=
  let size := frame.payload
  let id := frame.stream_identifier
  match if isDropped then none else own.stream? id with
  | none => own.countData size
  | some stream =>
    if stream.receiveWindow < size then andThen (own.countData size) (·.failed (.stream id ErrorCode.FLOW_CONTROL_ERROR))
    else match stream.inbound.data frame.data with
      | .error _ => andThen (own.countData size) (·.failed (.stream id ErrorCode.PROTOCOL_ERROR))
      | .ok (inbound, part) =>
        if own.receiveWindow < size then own.fail ErrorCode.FLOW_CONTROL_ERROR
        else
          let own := { own.update { stream with inbound, receiveWindow := stream.receiveWindow - size } with
            receiveWindow := own.receiveWindow - size }
          let padding := size - frame.data.size
          let events := (if frame.data.size = 0 then [] else [Event.part id part]) ++
            if padding = 0 then [] else [.unread (some id) padding]
          andThen (own, [], events) fun own => if frame.end_stream_flag then own.endInbound id else (own, [], [])

/-! ## The end -/

/-- The peer says that it ends the connection, and up to which stream it has handled something (RFC 9113, 6.8): "The receiver of
the GOAWAY frame can treat the streams as though they had never been created at all, thereby allowing those streams to be
retried later on a new connection", those above it. With several such frames the last one counts, and its number does not grow.
No new stream is opened behind it. -/
def Connection.takeGoaway (own : Connection) (last code : Nat) (debug : Bytes) : Outcome :=
  let last := min last (own.goaway.getD last)
  let isLost (stream : Stream) := stream.id % 2 = 1 && last < stream.id && stream.state != .closed
  let events := (own.streams.filter isLost).map fun stream => Event.reset stream.id ErrorCode.REFUSED_STREAM true
  let streams := own.streams.map fun stream => if isLost stream then { stream with state := .closed, closed := .byUs }
    else stream
  ({ own with goaway := some last, streams }, [], events ++ [.leaving (knownCode code) last debug])

/-- The peer ended a stream: "The REFUSED_STREAM error code can be included in a RST_STREAM frame to indicate that the stream is
being closed prior to any processing having occurred. Any request that was sent on the reset stream can be safely retried" (RFC
9113, 8.7). Behind a whole response it says that the rest of the request is not wanted: "Clients MUST NOT discard responses as a
result of receiving such a RST_STREAM" (RFC 9113, 8.1). -/
def Connection.takeReset (own : Connection) (id code : Nat) : Outcome :=
  match own.stream? id with
  | none => (own, [], [])
  | some stream =>
    let isWhole := stream.state = .halfClosedRemote
    let isOurs := stream.state = .closed && stream.closed = .byUs
    (own.update { stream with state := .closed, closed := if isOurs then .byUs else .byPeer }, [],
      if stream.state = .closed || isWhole then [] else [.reset id (knownCode code) (code = ErrorCode.REFUSED_STREAM)])

/-- The transport ended. "If the TCP connection is closed or reset while streams remain in the "open" or "half-closed" states,
then the affected streams cannot be automatically retried" (RFC 9113, 5.4.3) but by what their methods allow: without a `GOAWAY`
"the last stream identifier is effectively the highest possible stream identifier" (RFC 9113, 6.8). -/
def Connection.ended (own : Connection) : Connection × List Event :=
  let events := (own.streams.filter (·.state != .closed)).map fun stream => Event.reset stream.id ErrorCode.INTERNAL_ERROR false
  ({ own with streams := [], isClosed := true, block := none }, events)

/-- A frame of another type than those of RFC 9113. A client hears what the two that it knows say. "The ALTSVC frame is intended for
receipt by clients. A device acting as a server MUST ignore it" (RFC 7838, 4), and an ORIGIN frame "allows a server to indicate what
origin(s)" (RFC 8336, 2). What is about a stream says nothing any more once that is closed. -/
def Connection.takeExtension (own : Connection) (frame : HttpFrame) : Outcome :=
  if own.isServer then (own, [], [])
  else match Extension.read? frame with
    | .ok none => (own, [], [])
    | .ok (some said) =>
      let isLate := match said with
        | .alternatives (.stream id) _ => ((own.stateOf id).1 matches .idle | .closed)
        | _ => false
      (own, [], if isLate then [] else [.extension said])
    | .error why => own.failed why

/-! ## One frame -/

/-- Whether a frame is there for nothing, or could be there to make work: the ones that RFC 9113, 10.5 names. -/
def isIdle : Frame → Bool
  | .ping frame => !frame.ack_flag
  | .settings frame => !frame.ack_flag
  | .priority _ | .unknown _ | .rst_stream _ => true
  | .data frame => frame.data.size = 0 && !frame.end_stream_flag
  | .continuation frame => frame.field_block_fragment.size = 0
  | _ => false

/-- What has to be zero in a frame that is padded. -/
def paddingOf : Frame → Bytes
  | .data frame => frame.padding
  | .headers frame => frame.padding
  | .push_promise frame => frame.padding
  | _ => .empty

/-- Whether data, a head or a promise is on this stream, or 0 where the frame is for the connection. -/
def streamOf : Frame → Nat
  | .data frame => frame.stream_identifier
  | .headers frame => frame.stream_identifier
  | .priority frame => frame.stream_identifier
  | .rst_stream frame => frame.stream_identifier
  | .push_promise frame => frame.stream_identifier
  | .window_update frame => frame.stream_identifier
  | .continuation frame => frame.stream_identifier
  | .unknown frame => frame.stream_identifier
  | .settings _ | .ping _ | .goaway _ | .priority_update _ => 0

/-- What a frame does that is on a stream or for the connection, when it may be there. -/
def Connection.act (isAuthoritative : Head → Bool) (own : Connection) (isDropped : Bool) : Frame → Outcome
  | .data frame => own.takeData frame isDropped
  | .headers frame =>
    own.addToBlock isAuthoritative { id := frame.stream_identifier, isEnd := frame.end_stream_flag, bytes :=
                                     frame.field_block_fragment, isDropped } frame.end_headers_flag
  | .push_promise frame =>
    let promised := frame.promised_stream_id
    -- "A client that has both set this parameter to 0 and had it acknowledged MUST treat the receipt of a PUSH_PROMISE frame as
    -- a connection error" (RFC 9113, 6.5.2), and a stream that is not idle, or that is not the server's to open, is an error
    -- too (RFC 9113, 6.6).
    let id := frame.stream_identifier
    -- "Frame types other than DATA or stream management frames (RST_STREAM, WINDOW_UPDATE, and PRIORITY) MUST NOT be sent on a
    -- connected stream and MUST be treated as a stream error" (RFC 9113, 8.5). The block still counts for the table.
    let isOnTunnel := (own.stream? id).any fun stream => stream.state != .closed && stream.inbound.isTunnel
    if !own.ours.enablePush || promised % 2 = 1 || promised ≤ own.lastPromised then own.fail ErrorCode.PROTOCOL_ERROR
    else
      let taken := own.addToBlock isAuthoritative { id, promised := some promised, bytes := frame.field_block_fragment,
                                                    isDropped :=
                                                    isDropped || isOnTunnel } frame.end_headers_flag
      if isOnTunnel then andThen taken (·.failed (.stream id ErrorCode.PROTOCOL_ERROR)) else taken
  | .rst_stream frame => own.takeReset frame.stream_identifier frame.error_code
  | .settings frame => if frame.ack_flag then own.takeAcknowledgment.telling .acknowledged
      else (own.takeSettings frame.setting).telling .settings
  -- "Receivers of a PING frame that does not include an ACK flag MUST send a PING frame with the ACK flag set in response, with
  -- an identical frame payload" (RFC 9113, 6.7), before anything else.
  | .ping frame => if frame.ack_flag then (own, [], [.pong frame.opaque_data])
      else (own, [.ping { ack_flag := true, opaque_data := frame.opaque_data }], [.ping frame.opaque_data])
  | .goaway frame => own.takeGoaway frame.last_stream_id frame.error_code frame.additional_debug_data
  -- One that comes late says nothing any more: "A receiver MUST NOT treat this as an error" (RFC 9113, 6.9).
  | .window_update frame => if isDropped then (own, [], [])
      else own.takeWindow frame.stream_identifier frame.window_size_increment
  -- Without a block before it: "A recipient that observes violation of this rule MUST respond with a connection error (Section
  -- 5.4.1) of type PROTOCOL_ERROR" (RFC 9113, 6.10).
  | .continuation _ => own.fail ErrorCode.PROTOCOL_ERROR
  -- "If a client receives a PRIORITY_UPDATE frame, it MUST respond with a connection error of type PROTOCOL_ERROR" (RFC 9218,
  -- 7.1).
  | .priority_update _ => own.fail ErrorCode.PROTOCOL_ERROR
  -- "Implementations MUST ignore and discard frames of unknown types" (RFC 9113, 4.1; RFC 9113, 5.5); priorities say nothing to
  -- a client.
  | .priority _ => (own, [], [])
  | .unknown frame => own.takeExtension frame

/-- What a client does with a frame that is wrong by its first nine bytes, or by its padding. Before the first `SETTINGS`
nothing else can be there: "Clients and servers MUST treat an invalid connection preface as a connection error (Section 5.4.1)
of type PROTOCOL_ERROR" (RFC 9113, 3.4), and what a server of HTTP/1.1 says is none. In the middle of a field block nothing but
its next piece (RFC 9113, 6.10). Data count for the window of the connection, whatever is wrong with them (`countData`). -/
def Connection.refuse (own : Connection) (why : Failure) (start : FrameStart) : Outcome :=
  let isAwaited := match own.block with
    | some block => start.type = 0x09 && start.id = block.id
    | none => own.theirs.isSome || start.type = 0x04
  if !isAwaited then own.fail ErrorCode.PROTOCOL_ERROR
  else match why with
    | .connection code => own.fail code
    | .stream _ _ => andThen (if start.type = 0x00 then own.countData start.length else (own, [], [])) (·.failed why)

/-- What a client does with a frame that the state of its stream does not allow. What it does to the connection stays: data
count for its window, and a field block for the table, for one "needs to reassemble field blocks and perform decompression even
if the frames are to be discarded" (RFC 9113, 4.3). A CONTINUATION here goes on with no block, which is an error PROTOCOL_ERROR
of the connection on every stream (RFC 9113, 6.10). -/
def Connection.misplaced (isAuthoritative : Head → Bool) (own : Connection) (why : Failure) (frame : Frame) : Outcome :=
  match why, frame with
  | _, .continuation _ => own.fail ErrorCode.PROTOCOL_ERROR
  | .connection code, _ => own.fail code
  | .stream _ _, .data frame => andThen (own.countData frame.payload) (·.failed why)
  | .stream _ _, .headers _ => andThen (own.act isAuthoritative true frame) (·.failed why)
  | .stream _ _, _ => own.failed why

/-- What a client does with a frame, or with one that is wrong by its form (RFC 9113, 4 to 6). The first frame has to be a
`SETTINGS`: "Clients and servers MUST treat an invalid connection preface as a connection error (Section 5.4.1) of type
PROTOCOL_ERROR" (RFC 9113, 3.4). While a field block is open, only its next piece may come, no frame of an extension either (RFC
9113, 4.3; RFC 9113, 5.5; RFC 9113, 6.2; RFC 9113, 6.10). -/
def Connection.receive (isAuthoritative : Head → Bool) (own : Connection) (frame : Received) : Outcome :=
  if own.isClosed then (own, [], [])
  else
    let isUseless := match frame with
      | .error _ => true
      | .ok frame => isIdle frame
    let own := if isUseless then { own with idle := own.idle + 1 } else own
    if own.choices.mostIdle < own.idle then own.fail ErrorCode.ENHANCE_YOUR_CALM
    else match frame with
    | .error (why, start) => own.refuse why start
    | .ok frame =>
      if own.choices.checksPadding && !(paddingOf frame).toList.all (· == 0) then own.fail ErrorCode.PROTOCOL_ERROR
      else match own.block, frame with
        | some block, .continuation next =>
          if next.stream_identifier != block.id then own.fail ErrorCode.PROTOCOL_ERROR
          else own.addToBlock isAuthoritative { block with bytes := block.bytes ++
                                                           next.field_block_fragment } next.end_headers_flag
        | some _, _ => own.fail ErrorCode.PROTOCOL_ERROR
        | none, frame =>
          let isFirst := match frame with
            | .settings frame => !frame.ack_flag
            | _ => false
          let id := streamOf frame
          if own.theirs.isNone && !isFirst then own.fail ErrorCode.PROTOCOL_ERROR
          else if id = 0 then own.act isAuthoritative false frame
          -- "Once the GOAWAY is sent, the sender will ignore frames sent on streams initiated by the receiver if the stream has
          -- an identifier higher than the included last stream identifier", but for what they do to the table and to the window
          -- of the connection (RFC 9113, 6.8).
          else if id % 2 = 0 && own.ending.any (· < id) && id ≤ own.lastPromised then own.act isAuthoritative true frame
          else
            let (state, closed) := own.stateOf id
            match state.receive true closed id frame with
            | .yes => own.act isAuthoritative false frame
            | .dropped =>
              let isLate := own.choices.detectsLate && !(frame matches .rst_stream _ | .window_update _) &&
                (own.stream? id).any fun stream => stream.closedAt < own.settingsDone
              if isLate then own.fail ErrorCode.PROTOCOL_ERROR else own.act isAuthoritative true frame
            | .failed why => own.misplaced isAuthoritative why frame

/-- Frames in the order in which they go out: "PING responses SHOULD be given higher priority than any other frame" (RFC 9113,
6.7). None of the others is a piece of a field block, so that one can stand between any two. -/
def pongsFirst (frames : List Frame) : List Frame :=
  let (pongs, others) := frames.partition fun
    | .ping frame => frame.ack_flag
    | _ => false
  pongs ++ others

/-- With more bytes of the peer: every frame that is there is read at once, for "[e]ndpoints MUST read and process HTTP/2 frames
from the TCP receive buffer as soon as data is available" (RFC 9113, 5.2.2). It gives the bytes that begin the next frame. A
frame that is refused by its first nine bytes is not waited for, and what still comes of it is passed over. -/
def Connection.received (isAuthoritative : Head → Bool) (own : Connection) (bytes : Bytes) : Outcome × Bytes :=
  let ((own, frames, events), rest) := go (bytes.size / 9 + 1) ({ own with skipped := own.skipped - bytes.size }, [], [])
    (bytes.extract own.skipped bytes.size)
  ((own, pongsFirst frames, events), rest)
where
  go : Nat → Outcome → Bytes → Outcome × Bytes
    | 0, now, bytes => (now, bytes)
    | fuel + 1, now, bytes =>
      if now.1.isClosed then (now, .empty)
      else match readFrame now.1.ours.maxFrameSize bytes with
        | none => (now, bytes)
        | some (frame, size) => go fuel (andThen now fun own =>
            { own with skipped := size - bytes.size }.receive isAuthoritative frame) (bytes.extract size bytes.size)

/-! ## Sending -/

/-- The beginning of a connection, and the first bytes that go out on it: "The client sends the client connection preface as the
first application data octets of a connection". These are the 24 bytes of `preface`, and "[t]his sequence MUST be followed by a
SETTINGS frame (Section 6.5), which MAY be empty"; and "clients are permitted to send additional frames to the server
immediately after sending the client connection preface, without waiting to receive the server connection preface" (RFC 9113,
3.4). `settings` are the values that the frame has, in their order. -/
def Connection.start (choices : Choices) (settings : List Setting) : Option (Connection × Bytes) := do
  let .ok now := ({} : Settings).applyAll false settings | none
  let frame ← writeFrames [.settings { setting := settings }]
  return ({ choices, sent := [now], settingsSent := 1 }, preface ++ frame)

/-- The settings that a client says when nobody gives it others: no pushes (RFC 9113, 6.5.2), or as many at once as one is
advised to allow (`advisedStreams`). -/
def Choices.settings (own : Choices) : List Setting :=
  if own.takesPushes then [{ identifier := SettingId.MAX_CONCURRENT_STREAMS, value := advisedStreams }]
  else [{ identifier := SettingId.ENABLE_PUSH, value := 0 }]

/-- How much larger the window of a stream gets at most by settings of ours that are not acknowledged yet: each of them changes
it "by the difference between the new value and the old value" (RFC 9113, 6.9.2). -/
def Connection.stillToCome (own : Connection) : Int :=
  own.sent.foldl (fun most now => max most ((now.initialWindowSize : Int) - own.ours.initialWindowSize)) 0

/-- New settings of ours, which count when they are acknowledged. A smaller window than before does not stop what is on its way:
"the receiver MUST be prepared to receive data that exceeds this window size, since the sender might send data that exceeds the
lower limit prior to processing the SETTINGS frame" (RFC 9113, 6.9.3): until then the old one counts. Two of them do not change
any more: "Senders MUST NOT change the SETTINGS_NO_RFC7540_PRIORITIES value after the first SETTINGS frame" (RFC 9218, 2.1), and
who can do the extended `CONNECT` cannot take it back (RFC 8441, 3). None are sent that make the window of a stream too large
once they count: that is a connection error (RFC 9113, 6.9.2), and it would be of our own making. -/
def Connection.changeSettings (own : Connection) (settings : List Setting) : Option (Connection × List Frame) :=
  let before := own.sent.getLast?.getD own.ours
  match before.applyAll false settings with
  | .error _ => none
  | .ok now =>
    let difference : Int := (now.initialWindowSize : Int) - own.ours.initialWindowSize
    if own.isClosed || now.noPriorities != before.noPriorities || before.enableConnectProtocol &&
      !now.enableConnectProtocol || own.streams.any fun stream => stream.state != .closed &&
      largestWindow < stream.receiveWindow + stream.owed + difference then none
    else some ({ own with sent := own.sent ++ [now], settingsSent := own.settingsSent + 1 },
      [.settings { setting := settings }])

/-- The number of the next stream of ours: the next odd one, for "[s]treams initiated by a client MUST use odd-numbered stream
identifiers", and higher than all before (RFC 9113, 5.1.1). -/
def Connection.next (own : Connection) : Nat :=
  if own.lastOwn = 0 then 1 else own.lastOwn + 2

/-- With this number for the next stream of ours, or `none` for one that is not ours or not higher than all before: "an endpoint may skip a
stream identifier, with the effect being that the skipped stream is immediately closed" (RFC 9113, 5.1.1). -/
def Connection.skipTo (own : Connection) (id : Nat) : Option Connection := do
  guard (!own.isClosed && id % 2 = 1 && own.next ≤ id && id < 2 ^ 31)
  return { own with lastOwn := id - 2 }

/-- The signals of priority that go out now. What we say of the old ones ourselves counts from when it is sent (RFC 9218,
2.1). -/
def Connection.signals (own : Connection) : Signals :=
  Signals.of (own.sent.getLast?.getD own.ours) own.theirs

/-- Whether another request can be sent: not when the peer has said that it ends, for "[r]eceivers of a GOAWAY frame MUST NOT open additional
streams on the connection" (RFC 9113, 6.8), which says nothing of who has sent one; not when the numbers are used up, for "[s]tream
identifiers cannot be reused" (RFC 9113, 5.1.1), and not more than the peer takes: "Endpoints MUST NOT exceed the limit set by
their peer" (RFC 9113, 5.1.2). An extended `CONNECT` needs the peer's setting (RFC 8441, 3). -/
def Connection.canOpen (own : Connection) (head : Head) : Bool :=
  !own.isClosed && own.goaway.isNone && own.lastOwn + 2 < 2 ^ 31 &&
    own.peer.maxConcurrentStreams.all (own.active true < ·) &&
    (head.protocol.isNone || own.peer.enableConnectProtocol)

/-- Pieces of at most so many bytes, at least one. -/
def pieces (most : Nat) (bytes : Bytes) : List Bytes :=
  if most = 0 then [bytes] else go (bytes.size + 1) bytes
where
  go : Nat → Bytes → List Bytes
    | 0, own => [own]
    | fuel + 1, own => if own.size ≤ most then [own] else own.extract 0 most :: go fuel (own.extract most own.size)

/-- A field block as frames on a stream: a `HEADERS`, and a `CONTINUATION` for each piece that has no room: "A field block that
does not fit within a HEADERS frame is continued in a CONTINUATION frame" (RFC 9113, 6.2). The last one says that the block
ends. `most` is what the peer takes in a frame: "Values greater than 2^14 (16,384) MUST NOT be sent unless the receiver has set
a larger value for SETTINGS_MAX_FRAME_SIZE" (RFC 9113, 4.1). `priority` is the signal of RFC 7540, whose five bytes are in the
first frame. -/
def blockFrames (id most : Nat) (block : Bytes) (isEnd : Bool) (priority : Option (Bool × Nat × Nat)) : List Frame :=
  let room := if priority.isSome then most - 5 else most
  let first := block.extract 0 room
  let rest := if block.size ≤ room then [] else pieces most (block.extract room block.size)
  let head : HeadersFrame :=
    { stream_identifier := id, field_block_fragment := first, end_stream_flag := isEnd, end_headers_flag := rest.isEmpty,
      exclusive := priority.map (·.1), stream_dependency := priority.map (·.2.1), weight := priority.map (·.2.2) }
  .headers head :: go rest
where
  go : List Bytes → List Frame
    | [] => []
    | [last] => [.continuation { stream_identifier := id, field_block_fragment := last, end_headers_flag := true }]
    | piece :: more => .continuation { stream_identifier := id, field_block_fragment := piece } :: go more

/-- The frames of a field block with padding in the first one, a `HEADERS` or a `PUSH_PROMISE`: "Padding can be used to obscure the exact size
of frame content" (RFC 9113, 10.7). It is zeros, and it counts for no window. `none` for more than 255 bytes, whose number has no room in the one
byte that says it, and when the frame gets larger than `most`. -/
def padHead (most padding : Nat) (frames : List Frame) : Option (List Frame) := do
  let zeros : Bytes := ⟨Array.replicate padding 0⟩
  guard (padding < 256)
  match frames with
  | .headers head :: more =>
    guard (1 + (if head.weight.isSome then 5 else 0) + head.field_block_fragment.size + padding ≤ most)
    return .headers { head with padding := zeros, pad_length := some padding } :: more
  | .push_promise promise :: more =>
    guard (1 + 4 + promise.field_block_fragment.size + padding ≤ most)
    return .push_promise { promise with padding := zeros, pad_length := some padding } :: more
  | _ => none

/-- A block of fields, by the representations that an encoder has picked for them, which have to give just these fields. The
sizes that the peer has allowed since the last block come first: "its HPACK encoder MUST start the next field block with a
Dynamic Table Size Update instruction that sets the dynamic table to a size that is less than or equal to the reduced maximum"
(RFC 9113, 4.3.1). -/
def Connection.encode (own : Connection) (fields : Fields) (picked : List Hpack.Representation) : Option (Connection × Bytes) :=
  do
  let all := Hpack.updates own.encoderSizes ++ picked
  let .ok (encoder, given) := Hpack.run own.peer.headerTableSize false own.encoder all | none
  guard (given == fields)
  return ({ own with encoder, encoderSizes := [] }, Hpack.encode all)

/-- How an encoder writes the fields of the next block, in whose table the sizes count that come first. `encode` takes them
(`Connection.encode_pick`). -/
def Connection.pick (own : Connection) (encoder : Hpack.Encoder) (fields : Fields) : List Hpack.Representation :=
  encoder.pickAll (own.encoder.resizeAll own.encoderSizes) fields

/-- A request on a new stream: "A client sends an HTTP request on a new stream, using a previously unused stream identifier"
(RFC 9113, 8.1), `next`. It is one that the peer would not call malformed (`Head.isValid`). `hasContent` says that data or
trailers follow. `priority` is the signal of RFC 7540, which stays away when the server says that it does not look at it, or we
that we don't use it (`signals`). -/
def Connection.request (own : Connection) (head : Head) (hasContent : Bool) (picked : List Hpack.Representation) (order :
  List String := requestNames) (priority : Option (Bool × Nat × Nat) := none) (known : Http1.Knowledge := {}) :
    Option (Connection × Nat × List Frame) := do
  guard (own.canOpen head && head.isValid known order)
  let id := own.next
  let priority := priority.filter fun _ => own.signals.hasOld
  let (own, block) ← own.encode (splitCookies (head.fields order)) picked
  let stream : Stream :=
    { id, state := if hasContent then .open
      else .halfClosedLocal, sendWindow := own.peer.initialWindowSize, receiveWindow := own.ours.initialWindowSize, inbound :=
      { method := head.method }, said := head.headers.map (·.name) }
  return ({ own with streams := own.streams ++ [stream], lastOwn := id }, id,
    blockFrames id own.peer.maxFrameSize block (!hasContent) priority)

/-- How many bytes of data may be sent on a stream now: "The sender MUST NOT send a flow-controlled frame with a length that
exceeds the space available in either of the flow-control windows advertised by the receiver" (RFC 9113, 6.9.1), nor a frame
that is larger than the peer takes. Before the peer said something, "an endpoint can only use the default initial window
size". -/
def Connection.room (own : Connection) (id : Nat) : Nat :=
  match own.stream? id with
  | some stream => if stream.state.canSend true (.data { stream_identifier := id, data := .empty }) then
      min (min own.sendWindow stream.sendWindow).toNat own.peer.maxFrameSize else 0
  | none => 0

/-- Data on a stream, with padding if somebody wants some: "Padding can be added to DATA frames to obscure the size of messages"
(RFC 9113, 6.1), and it is zeros. "After sending a flow-controlled frame, the sender reduces the space available in both windows
by the length of the transmitted frame", and "[f]rames with zero length with the END_STREAM flag set (that is, an empty DATA
frame) MAY be sent if there is no available space in either flow-control window" (RFC 9113, 6.9.1). -/
def Connection.sendData (own : Connection) (id : Nat) (data : Bytes) (isEnd : Bool) (padding : Option Nat := none) :
  Option (Connection × List Frame) := do
  let stream ← own.stream? id
  let frame : DataFrame :=
    { stream_identifier := id, data, end_stream_flag := isEnd, padding := ⟨Array.replicate (padding.getD 0) 0⟩, pad_length :=
      padding }
  guard (!own.isClosed && stream.state.canSend true (.data frame) && padding.all (· < 256))
  guard (frame.payload ≤ own.room id || frame.payload = 0 && isEnd)
  let state := if isEnd then (stream.state.after .sendEnd).getD stream.state else stream.state
  let own := { own with sendWindow := own.sendWindow - frame.payload }
  return (own.update { stream with state, sendWindow := stream.sendWindow - frame.payload }, [.data frame])

/-- The trailers of a request, which end it: "Trailer fields are carried in a field block that also terminates the stream" (RFC
9113, 8.1). They are what `trailers?` makes of the fields, and `picked` is for these. -/
def Connection.sendTrailers (own : Connection) (id : Nat) (known : Http1.Knowledge) (fields : Fields) (picked : List
  Hpack.Representation) : Option (Connection × List Frame) := do
  let stream ← own.stream? id
  let state ← if stream.state = .open || stream.state = .halfClosedRemote then stream.state.after .sendEnd else none
  guard (!own.isClosed && !stream.inbound.isTunnel)
  let (own, block) ← own.encode (← trailers? known stream.said fields) picked
  return (own.update { stream with state }, blockFrames id own.peer.maxFrameSize block true none)

/-- Whether so much room is worth a frame: "Receivers are advised to have mechanisms in place to avoid sending WINDOW_UPDATE
frames with very small increments; see Section 4.2.3.3 of [RFC1122]" (RFC 9113, 6.9.1). That section says for TCP to wait until
it is half of the buffer or a whole segment, and here it is half of the window, `size`, or `least`. A peer never waits for what
is kept back: when all is read, it has more than half of the window left. -/
def isWorthwhile (least : Nat) (size : Int) (owed : Nat) : Bool :=
  least ≤ owed || size ≤ 2 * owed

/-- The bytes that whoever asked has read are free again: "The receiver of a frame sends a WINDOW_UPDATE frame as it consumes
data and frees up space in flow-control windows. Separate WINDOW_UPDATE frames are sent for the stream- and connection-level
flow-control windows" (RFC 9113, 6.9.1). Few of them wait until there are more (`isWorthwhile`). More than were read make the
window larger, but not larger than the largest one, and no frame gives more than that at once: "The legal range for the
increment to the flow-control window is 1 to 2^31-1 (2,147,483,647) octets" (RFC 9113, 6.9). What our settings still add to the
window of a stream counts for that, too (`stillToCome`). On a stream whose end has come nobody needs any more. -/
def Connection.giveRoom (own : Connection) (id : Option Nat) (increment : Nat) : Option (Connection × List Frame) :=
  if own.isClosed || increment = 0 then none
  else match id with
    | none =>
      let owed := own.owed + increment
      let receiveSize := max own.receiveSize (own.receiveWindow + owed)
      if largestWindow < own.receiveWindow + owed || largestWindow < owed then none
      else if !isWorthwhile own.choices.leastRoom receiveSize owed then some ({ own with owed, receiveSize }, [])
      else some ({ own with receiveWindow := own.receiveWindow + owed, owed := 0, receiveSize },
        [.window_update { stream_identifier := 0, window_size_increment := owed }])
    | some id => do
      let stream ← own.stream? id
      let owed := stream.owed + increment
      let receiveSize := max stream.receiveSize (stream.receiveWindow + owed)
      guard ((stream.state matches .open | .halfClosedLocal | .reservedRemote) &&
        stream.receiveWindow + owed + own.stillToCome ≤ largestWindow && owed ≤ largestWindow)
      if !isWorthwhile own.choices.leastRoom receiveSize owed then return (own.update { stream with owed, receiveSize }, [])
      return (own.update { stream with receiveWindow := stream.receiveWindow + owed, owed := 0, receiveSize },
        [.window_update { stream_identifier := id, window_size_increment := owed }])

/-- The end of a stream that nobody has made a mistake on. Nothing goes out for one that is closed, for "[a]n endpoint MUST NOT
send frames other than PRIORITY on a closed stream" (RFC 9113, 5.1), and nothing for an idle one (RFC 9113, 6.4). -/
def Connection.abort (own : Connection) (id code : Nat) : Connection × List Frame :=
  if own.isClosed || ((own.stateOf id).1 matches .idle | .closed) then (own, [])
  else let (own, frames, _) := own.reset id code; (own, frames)

/-- The client does not want a stream any more: "the client can send a RST_STREAM frame, using either the CANCEL or
REFUSED_STREAM code" (RFC 9113, 8.4.2; RFC 9113, 7). -/
def Connection.cancel (own : Connection) (id : Nat) : Connection × List Frame :=
  own.abort id ErrorCode.CANCEL

/-- A `PING`, to see whether the connection is alive (RFC 9113, 6.7; RFC 9113, 8.7). -/
def Connection.ping (own : Connection) (data : Bytes) : Option Frame :=
  if own.isClosed || data.size != 8 then none else some (.ping { opaque_data := data })

/-- The end of the connection in order: "Endpoints SHOULD always send a GOAWAY frame before closing a connection so that the
remote peer can know whether a stream has been partially processed or not" (RFC 9113, 6.8; RFC 9113, 9.1). Its number does not
grow: "Endpoints MUST NOT increase the value they send in the last stream identifier". The transport is closed when no stream is
active any more. -/
def Connection.leave (own : Connection) : Connection × List Frame :=
  let last := own.lastTaken
  ({ own with ending := some last },
    [.goaway { last_stream_id := last, error_code := ErrorCode.NO_ERROR, additional_debug_data := .empty }])

/-- The end of the connection as a program says it itself: with a code, with more for who looks for a fault, for "[e]ndpoints MAY append opaque
data to the frame payload of any GOAWAY frame" (RFC 9113, 6.8), and with the last stream of the peer that it still takes, `lastTaken` when it says
none. A lower one counts as that, for "a GOAWAY frame MUST include a stream identifier that is greater than or equal to the given stream
identifier" (RFC 9113, 8.7) when somebody has got something of a stream, and a higher one than before as the one before (RFC 9113, 6.8). With an
error nothing comes behind it: "After sending the GOAWAY frame for an error condition, the endpoint MUST close the TCP connection" (RFC 9113,
5.4.1). `none` for a stream that is not the peer's, and for what has no room in a frame. -/
def Connection.tellEnd (own : Connection) (code : Nat) (debug : Bytes := .empty) (last : Option Nat := none) :
    Option (Connection × List Frame) := do
  let asked := last.getD own.lastTaken
  guard (!own.isClosed && (asked = 0 || (asked % 2 = 1) = own.isServer) && asked < 2 ^ 31)
  guard (code < 2 ^ 32 && 8 + debug.size ≤ own.peer.maxFrameSize)
  let last := max own.lastTaken (min asked (own.ending.getD asked))
  let own := { own with ending := some last }
  let own := if code = ErrorCode.NO_ERROR then own else { own with isClosed := true, block := none }
  return (own, [.goaway { last_stream_id := last, error_code := code, additional_debug_data := debug }])

/-- Time has passed, and so many frames without use are forgotten: `Choices.mostIdle` is a limit for a while, and not for all
the days that a connection may last. How many are forgotten in a second is for whoever has a clock. -/
def Connection.calm (own : Connection) (count : Nat) : Connection :=
  { own with idle := own.idle - count }

/-- Whether everything is done on a connection that ends. A server that has only said that the end comes still takes requests
(`Connection.announceEnd`). -/
def Connection.isDone (own : Connection) : Bool :=
  own.isClosed || (own.goaway.isSome || own.ending.any (· < 2 ^ 31 - 1)) && own.streams.all (·.state = .closed)

/-- The answer to settings of ours that does not come: "it MAY issue a connection error (Section 5.4.1) of type
SETTINGS_TIMEOUT" (RFC 9113, 6.5.3). When that is, is a choice. -/
def Connection.settingsTimeout (own : Connection) : Outcome :=
  if own.sent.isEmpty then (own, [], []) else own.fail ErrorCode.SETTINGS_TIMEOUT

/-- Below a tunnel: "The END_STREAM flag on a DATA frame is treated as being equivalent to the TCP FIN bit", so it goes in both
directions one after the other, and "[a] TCP connection error is signaled with RST_STREAM" (RFC 9113, 8.5). A WebSocket's stream
is the same (RFC 8441, 5): its end is END_STREAM, and what breaks it is RST_STREAM with CANCEL. -/
def Connection.breakTunnel (own : Connection) (id : Nat) (isWebSocket : Bool) : Connection × List Frame :=
  own.abort id (if isWebSocket then ErrorCode.CANCEL else ErrorCode.CONNECT_ERROR)

/-- The other direction of a tunnel ends too: "A client is expected to send a DATA frame with the END_STREAM flag set after
receiving a frame with the END_STREAM flag set" (RFC 9113, 8.5). -/
def Connection.closeTunnel (own : Connection) (id : Nat) : Option (Connection × List Frame) :=
  own.sendData id .empty true

/-- Another priority for a response (RFC 9218, 7.1). A stream that nobody has opened counts as an active one then: "The number
of streams that have been prioritized but remain in the "idle" state plus the number of active streams […] MUST NOT exceed the
value of the SETTINGS_MAX_CONCURRENT_STREAMS parameter." So it can only be the next one, `next`: no other stream becomes active
before it, and with more of them a client could be at the limit before it opens the first. -/
def Connection.prioritize (own : Connection) (id : Nat) (priority : Priority) : Option (List Frame) := do
  let (state, _) := own.stateOf id
  let frame ← priorityUpdate? id state priority
  guard (!own.isClosed && own.signals.hasUpdates)
  guard (state != .idle || id = own.next && own.peer.maxConcurrentStreams.all (own.active true < ·))
  return [frame]

/-- The stream on which the server has promised the response that a request would get: "Once a client receives a PUSH_PROMISE
frame and chooses to accept the pushed response, the client SHOULD NOT issue any requests for the promised response until after
the promised stream has closed" (RFC 9113, 8.4.2). -/
def Connection.promisedFor? (own : Connection) (head : Head) : Option Nat :=
  (own.streams.find? fun stream => stream.state != .closed && stream.promised.any fun other =>
    other.method == head.method && other.scheme == head.scheme && other.authority == head.authority &&
      other.path == head.path).map (·.id)

/-- Whether a request can go in the early data of TLS: "TLS early data MAY be used to send requests, provided that the guidance
in [RFC8470] is observed" (RFC 9113, 9.2.3): somebody can send them twice, so only safe ones without content go there. They go
by the settings that nobody has changed yet (`Connection.peer`). -/
def mayBeEarly (head : Head) (hasContent : Bool) : Bool :=
  isSafe head.method && !hasContent && head.protocol.isNone

/-! ## Which connection a request takes -/

/-- Whether a connection can be used for another address (RFC 9113, 9.1.1): "Connections that are made to an origin server,
either directly or through a tunnel created using the CONNECT method (Section 8.5), MAY be reused for requests with multiple
different URI authority components. A connection can be reused as long as the origin server is authoritative (Section 10.1). For
TCP connections without TLS, this depends on the host having resolved to the same IP address. For "https" resources, connection
reuse additionally depends on having a certificate that is valid for the host in the URI." To a proxy all requests go over one
connection. `isSame` says that the host leads to the same IP address. "Clients SHOULD NOT open more than one HTTP/2 connection
to a given host and port pair" (RFC 9113, 9.1), so one that can be used is taken before another is made. -/
def canReuse (isNamed : (pattern host : Bytes) → Bool) (isProxy : Bool) (peer : Peer) (origin : Origin) : Bool :=
  isProxy || origin == peer.origin ||
    origin.scheme == peer.origin.scheme && origin.port = peer.origin.port && peer.isReachable origin.host &&
      (origin.scheme != "https".toUTF8 || peer.isAuthoritative isNamed { major := 2 } origin)

end Net.Http2
