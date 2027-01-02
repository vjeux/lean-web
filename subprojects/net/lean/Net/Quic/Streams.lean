import Net.Quic.Parameters
import Net.Quic.Receiving
import Net.Quic.Sending

/-!
# All streams of a connection

Which streams there are, who may open one, and how much all of them may send together (RFC 9000, 2 to 4). `Streams.receive` takes a frame that
is about streams, and `Streams.take` gives the next one that has to go out. The packets are not seen here: whoever sends them says later which
frames were acknowledged or lost (`Streams.acked`, `Streams.lost`).

It is one machine for both roles, for they differ only in who opens which streams.
-/

namespace Net.Quic

/-- A stream of a connection: "A bidirectional stream is composed of sending and receiving parts" (RFC 9000, 3.4), and "Unidirectional streams
use either the sending or receiving state machine, depending on the stream type and endpoint role. Bidirectional streams use both state machines at both
endpoints" (RFC 9000, 3). "STREAM frames (Section 19.8) encapsulate data sent by an application" (RFC 9000, 2.2). -/
structure Stream where
  id : Nat
  sending : Option Sending := none
  receiving : Option Receiving := none
  /-- Which goes first: one with a smaller number, and of the same the one that has waited longest. "A QUIC implementation SHOULD provide ways in
  which an application can indicate the relative priority of streams" (RFC 9000, 2.3). -/
  urgency : Nat := 3
  /-- Whether others that are as urgent send in turn with it, and not only once it has nothing more to send. -/
  takesTurns : Bool := true
  /-- Whether a frame was sent or has come on it. -/
  isUsed : Bool := false
deriving DecidableEq, Repr

/-- Whether nothing more happens to it: "The simplest model presents the stream as "open" when either sending or receiving parts are in a
non-terminal state and "closed" when both sending and receiving streams are in terminal states" (RFC 9000, 3.4). -/
def Stream.isClosed (own : Stream) : Bool :=
  own.sending.all (·.state.isTerminal) && own.receiving.all (·.state.isTerminal)

/-- The states of a bidirectional stream as HTTP/2 has them: "Table 2 shows a more complex mapping of bidirectional stream states that loosely correspond to
the stream states defined in HTTP/2 [HTTP2]" (RFC 9000, 3.4). Its note says when one is idle: "| Note (*1): A stream is considered "idle" if it has not yet been |
created or if the receiving part of the stream is in the "Recv" | state without yet having received any frames" (RFC 9000, 3.4). -/
inductive StreamState where
  | idle | «open» | halfClosedRemote | halfClosedLocal | closed
deriving DecidableEq, Repr

/-- The line of that table for the states of both parts. It has every pair of them, and "Ready" with "Recv" twice: as idle while no frame has come or gone, and as open
behind one. -/
def StreamState.of (sending : SendState) (receiving : ReceiveState) (isUsed : Bool) : StreamState :=
  match sending, receiving with
  | .ready, .recv => if isUsed then .open else .idle
  | .ready, .sizeKnown | .send, .recv | .send, .sizeKnown | .dataSent, .recv | .dataSent, .sizeKnown => .open
  | .ready, _ | .send, _ | .dataSent, _ => .halfClosedRemote
  | _, .recv | _, .sizeKnown => .halfClosedLocal
  | _, _ => .closed

/-- What an endpoint chooses about its streams. -/
structure StreamChoices where
  /-- Other bytes at a place that came before are an error (`Pieces.differs`). -/
  compares : Bool := false
  /-- A stream that the peer no longer wants, and of which all has gone out, is reset only once something of it is lost (`Sending.stop`). -/
  defersReset : Bool := false
  /-- How large the window of a stream may get, and that of the connection. -/
  mostWindow : Nat := 16777216
deriving DecidableEq, Repr

/-- All streams, and what limits them. -/
structure Streams where
  isServer : Bool := false
  /-- Those that are not closed. Of a closed one nothing is kept: its number says that it was there. So a frame that comes late for one is passed
  over, also when it says another final size: "Generating these errors is not mandatory, because requiring that an endpoint generate these errors
  also means that the endpoint needs to maintain the final size state for closed streams" (see RFC 9000, 4.5). -/
  all : List Stream := []
  /-- How many streams of the peer came that are for both directions, and how many for one. -/
  theirBidi : Nat := 0
  theirUni : Nat := 0
  /-- How many of them are closed, which make room for others. -/
  closedBidi : Nat := 0
  closedUni : Nat := 0
  /-- How many streams the peer may open, and how many we may. "Separate limits apply to unidirectional and bidirectional streams" (RFC 9000,
  4.6). -/
  creditBidi : Credit := {}
  creditUni : Credit := {}
  allowedBidi : Allowance := {}
  allowedUni : Allowance := {}
  /-- How many bytes the peer may send on all streams, how many of those it has sent, and how many of these are used up: "Connection flow control,
  which prevents senders from exceeding a receiver's buffer capacity for the connection by limiting the total bytes of stream data sent in STREAM
  frames on all streams" (RFC 9000, 4.1). -/
  credit : Credit := {}
  received : Nat := 0
  used : Nat := 0
  /-- And how many we may send. -/
  allowed : Allowance := {}
  /-- What we said of new streams, and what the peer did. -/
  ours : Parameters := {}
  theirs : Parameters := {}
  /-- Whether somebody wanted to open a stream that the limit did not allow. -/
  wantsBidi : Bool := false
  wantsUni : Bool := false
  choices : StreamChoices := {}
deriving DecidableEq, Repr

/-- What the application gets to know: "An application protocol can also request to be informed of state changes on streams, including when the peer has opened or
reset a stream, when a peer aborts reading on a stream, when new data is available, and when data can or cannot be written to the stream due to flow
control" (RFC 9000, 2.4). -/
inductive StreamEvent where
  /-- The peer has opened it. -/
  | opened (id : Nat)
  /-- There is something to read on it, or its end. -/
  | readable (id : Nat)
  /-- The peer has reset it, with this code. -/
  | reset (id code : Nat)
  /-- The peer reads no more of it, and said this code. -/
  | stopped (id code : Nat)
  /-- More can be written to it. -/
  | writable (id : Nat)
  /-- More streams can be opened, of this kind. -/
  | openable (isOneWay : Bool)
  /-- All that was written has come, or the peer knows that it was reset. -/
  | finished (id : Nat)
deriving DecidableEq, Repr

namespace Streams

/-! ## Which streams there are -/

/-- The streams of a new connection: "An endpoint limits the cumulative number of incoming streams a peer can open" (RFC 9000, 4.6), for which "Initial limits are
set in the transport parameters; see Section 18.2. Subsequent limits are advertised using MAX_STREAMS frames; see Section 19.11" (RFC 9000, 4.6), and "A receiver
sets initial limits for all streams through transport parameters during the handshake (Section 7.4). Subsequently, a receiver sends MAX_STREAM_DATA frames (Section
19.10) or MAX_DATA frames (Section 19.9) to the sender to advertise larger limits" (RFC 9000, 4.1). Before the server has said its parameters, a client has those
that it remembers of it, or none, and then it can't send (`hear`). [RFC 9000: 7.4/2; 21.8/7; RFC 9001: 4.6.1/6] -/
def start (isServer : Bool) (ours : Parameters) (theirs : Parameters := {}) (choices : StreamChoices := {}) : Streams where
  isServer := isServer
  ours := ours
  theirs := theirs
  creditBidi := { limit := ours.initial_max_streams_bidi }
  creditUni := { limit := ours.initial_max_streams_uni }
  allowedBidi := { limit := theirs.initial_max_streams_bidi }
  allowedUni := { limit := theirs.initial_max_streams_uni }
  credit := { limit := ours.initial_max_data, mostWindow := max ours.initial_max_data choices.mostWindow }
  allowed := { limit := theirs.initial_max_data }
  choices := choices

/-- Whether we have opened the stream with this ID. -/
def isOurs (own : Streams) (id : Nat) : Bool :=
  (StreamKind.of id).isServers == own.isServer

/-- How many streams of the same type as this one were there. -/
def count (own : Streams) (id : Nat) : Nat :=
  match own.isOurs id, (StreamKind.of id).isOneWay with
  | true, false => own.allowedBidi.used
  | true, true => own.allowedUni.used
  | false, false => own.theirBidi
  | false, true => own.theirUni

/-- Whether there ever was this stream. -/
def wasOpened (own : Streams) (id : Nat) : Bool :=
  id / 4 < own.count id

def stream? (own : Streams) (id : Nat) : Option Stream :=
  own.all.find? (·.id = id)

/-- A stream that is new: a bidirectional one has both parts, and of a unidirectional one each endpoint has the part that it does: "For a
bidirectional stream, the receiving part enters the "Recv" state when the sending part initiated by the endpoint (type 0 for a client, type 1 for a
server) enters the "Ready" state" (RFC 9000, 3.2), and "The sending part of a bidirectional stream initiated by a peer (type 0 for a server, type 1
for a client) starts in the "Ready" state when the receiving part is created" (RFC 9000, 3.1). "The conditions for opening a stream are slightly more complex for a
bidirectional stream because the opening of either the send or receive side causes the stream to open in both directions" (RFC 9000, 3). -/
def fresh (own : Streams) (id : Nat) (urgency : Nat := 3) : Stream :=
  let (isOurs, isOneWay) := (own.isOurs id, (StreamKind.of id).isOneWay)
  let limit := own.ours.streamLimit isOurs isOneWay
  { id, urgency,
    sending := if isOurs || !isOneWay then some { limit := own.theirs.streamLimit (!isOurs) isOneWay } else none,
    receiving := if !isOurs || !isOneWay then some { credit := { limit, mostWindow := max limit own.choices.mostWindow } } else none }

/-- Open a stream: "The sending part of a stream that the endpoint initiates (types 0 and 2 for clients, 1 and 3 for servers) is opened by the
application" (RFC 9000, 3.1). `none` when the peer allows no more: "An endpoint MUST NOT open more streams than permitted by the current stream limit
set by its peer. For instance, a server that receives a unidirectional stream limit of 3 is permitted to open streams 3, 7, and 11, but not stream 15"
(RFC 9000, 19.11). It gets the next number, so that "A QUIC endpoint MUST NOT reuse a stream ID within a connection" (RFC 9000, 2.1).

The numbers are given when a stream is opened and not when its first frame goes out: "An implementation might choose to defer allocating a stream ID
to a stream until it sends the first STREAM frame and enters this state, which can allow for better stream prioritization" (RFC 9000, 3.1). -/
def openNew (own : Streams) (isOneWay : Bool) (urgency : Nat := 3) : Option Nat × Streams :=
  let allowed := if isOneWay then own.allowedUni else own.allowedBidi
  if allowed.room = 0 then (none, if isOneWay then { own with wantsUni := true } else { own with wantsBidi := true })
  else
    let id := StreamKind.nth { isServers := own.isServer, isOneWay } allowed.used
    let own := if isOneWay then { own with allowedUni := allowed.use 1 } else { own with allowedBidi := allowed.use 1 }
    (some id, { own with all := own.all ++ [own.fresh id urgency] })

/-- With another state of a stream, which goes away once it is closed and makes room for another one: "Implementations might choose to increase limits as
streams are closed, to keep the number of streams available to peers roughly consistent" (RFC 9000, 4.6). -/
def update (own : Streams) (stream : Stream) : Streams :=
  if stream.isClosed then
    let own := { own with all := own.all.filter (·.id ≠ stream.id) }
    if own.isOurs stream.id then own
    else if (StreamKind.of stream.id).isOneWay then { own with closedUni := own.closedUni + 1 } else { own with closedBidi := own.closedBidi + 1 }
  else { own with all := own.all.map fun other => if other.id = stream.id then stream else other }

/-- Create the streams of the peer up to this one: "A stream ID that is used out of order results in all streams of that type with lower-numbered stream
IDs also being opened" (RFC 9000, 2.1), for "Before a stream is created, all streams of the same type with lower-numbered stream IDs MUST be created" (RFC 9000,
3.2). [RFC 9000: 21.8/5] -/
def openTheirs (own : Streams) (id : Nat) : Streams × List StreamEvent :=
  let kind := StreamKind.of id
  let ids := (List.range' (own.count id) (id / 4 + 1 - own.count id)).map kind.nth
  let own := { own with all := own.all ++ ids.map own.fresh }
  (if kind.isOneWay then { own with theirUni := id / 4 + 1 } else { own with theirBidi := id / 4 + 1 }, ids.map .opened)

/-- Whether the peer sends on the stream that a frame is about, or receives on it. -/
inductive Role where
  | sends | receives
deriving DecidableEq, Repr

/-- The peer has said its parameters, and for streams that were opened before, with those that were remembered, the new limits count: "Once the handshake
completes, the client updates the flow control limits on all sending streams using the updated values of initial_max_stream_data_bidi_remote and
initial_max_stream_data_uni" (RFC 9000, 7.4.1). -/
def hear (own : Streams) (theirs : Parameters) : Streams × List StreamEvent :=
  let all := own.all.map fun stream =>
    { stream with sending := stream.sending.map (·.grow (theirs.streamLimit (!own.isOurs stream.id) (StreamKind.of stream.id).isOneWay)) }
  let next := { own with
    theirs, all, allowed := own.allowed.grow theirs.initial_max_data
    allowedBidi := own.allowedBidi.grow theirs.initial_max_streams_bidi, allowedUni := own.allowedUni.grow theirs.initial_max_streams_uni }
  (next, (if own.allowedBidi.room = 0 && next.allowedBidi.room ≠ 0 then [.openable false] else []) ++
    if own.allowedUni.room = 0 && next.allowedUni.room ≠ 0 then [.openable true] else [])

/-- Look up the stream that a frame of the peer is about, which the peer opens with it when it was not there, or the code of an error: "STREAM frames
implicitly create a stream and carry stream data" (RFC 9000, 19.8). `role` says what the peer does on it.

* On a stream that only we send on, the peer has nothing to send: "An endpoint that receives a RESET_STREAM frame for a send-only stream MUST terminate
  the connection with error STREAM_STATE_ERROR" (RFC 9000, 19.4), and "An endpoint that receives a STREAM_DATA_BLOCKED frame for a send-only stream
  MUST terminate the connection with error STREAM_STATE_ERROR" (RFC 9000, 19.13).
* On one that we only receive on, it takes nothing: "An endpoint that receives a STOP_SENDING frame for a receive-only stream MUST terminate the
  connection with error STREAM_STATE_ERROR" (RFC 9000, 19.5), and "An endpoint that receives a MAX_STREAM_DATA frame for a receive-only stream MUST
  terminate the connection with error STREAM_STATE_ERROR" (RFC 9000, 19.10).
* One of ours has to be there: "An endpoint MUST terminate the connection with error STREAM_STATE_ERROR if it receives a STREAM frame for a locally
  initiated stream that has not yet been created, or for a send-only stream" (RFC 9000, 19.8); "Receiving a STOP_SENDING frame for a locally initiated
  stream that has not yet been created MUST be treated as a connection error of type STREAM_STATE_ERROR" (RFC 9000, 19.5), and "Receiving a
  MAX_STREAM_DATA frame for a locally initiated stream that has not yet been created MUST be treated as a connection error of type STREAM_STATE_ERROR"
  (RFC 9000, 19.10).
* One of the peer's has to be below the limit: "An endpoint that receives a frame with a stream ID exceeding the limit it has sent MUST treat this as a
  connection error of type STREAM_LIMIT_ERROR" (RFC 9000, 4.6). "Only streams with a stream ID less than "(max_streams * 4 + first_stream_id_of_type)"
  can be opened; see Table 1" (RFC 9000, 4.6). "An endpoint MUST terminate a connection with an error of type STREAM_LIMIT_ERROR if a peer opens more streams than
  was permitted" (RFC 9000, 19.11).

It is `none` for a stream that is closed, of which nothing is kept. [RFC 9000: 21.8/7] -/
def find (own : Streams) (id : Nat) (role : Role) : Except Nat (Option Stream × Streams × List StreamEvent) :=
  let (isOurs, isOneWay) := (own.isOurs id, (StreamKind.of id).isOneWay)
  if isOneWay && (isOurs == (role == .sends)) then .error ErrorCode.STREAM_STATE_ERROR
  else if own.wasOpened id then .ok (own.stream? id, own, [])
  else if isOurs then .error ErrorCode.STREAM_STATE_ERROR
  else if (if isOneWay then own.creditUni.limit else own.creditBidi.limit) ≤ id / 4 then .error ErrorCode.STREAM_LIMIT_ERROR
  else let (own, events) := own.openTheirs id; .ok (own.stream? id, own, events)

/-! ## What the peer sends -/

/-- What a step gives: the streams behind it and what the application gets to know, or the code of an error that ends the connection. -/
abbrev Outcome := Except Nat (Streams × List StreamEvent)

/-- Bytes of a stream count for the connection: "A receiver maintains a cumulative sum of bytes received on all streams, which is used to check for
violations of the advertised connection or stream data limits" (RFC 9000, 4.1), and "An endpoint MUST terminate a connection with an error of type
FLOW_CONTROL_ERROR if it receives more data than the maximum data value that it has sent" (RFC 9000, 19.9). "All data sent in STREAM frames counts
toward this limit. The sum of the final sizes on all streams -- including streams in terminal states -- MUST NOT exceed the value advertised by a
receiver" (RFC 9000, 19.9). -/
def receiveMore (own : Streams) (more : Nat) : Except Nat Streams :=
  if own.credit.limit < own.received + more then .error ErrorCode.FLOW_CONTROL_ERROR else .ok { own with received := own.received + more }

/-- With a stream on which something was received or read, and what that used up of the limit of the connection. -/
def updateReceiving (own : Streams) (stream : Stream) (before after : Receiving) : Streams :=
  { own with used := own.used + (after.used - before.used) }.update { stream with receiving := some after, isUsed := true }

/-- The frame is about a stream; `next` says what it does to it when that is not closed. -/
def onStream (own : Streams) (id : Nat) (role : Role) (next : Streams → Stream → Outcome) : Outcome := do
  let (stream, own, events) ← own.find id role
  match stream with
  | none => return (own, events)
  | some stream => let (own, more) ← next own stream; return (own, events ++ more)

/-- One of the frames that are about streams and their limits, or `none` for another one.

* STREAM: the data is put in its place (`Receiving.take`). "In the "Recv" state, the endpoint receives STREAM and STREAM_DATA_BLOCKED frames" (RFC
  9000, 3.2).
* RESET_STREAM: the stream ends at once (`Receiving.takeReset`). "An endpoint that sends a STOP_SENDING frame MAY ignore the error code in any RESET_STREAM
  frames subsequently received for that stream" (RFC 9000, 3.5), and then nobody is told of it. "For a bidirectional stream, RESET_STREAM has no effect on data
  flow in the opposite direction. Both endpoints MUST maintain flow control state for the stream in the unterminated direction until that direction enters a
  terminal state" (RFC 9000, 4.4).
* STOP_SENDING: "A STOP_SENDING frame requests that the receiving endpoint send a RESET_STREAM frame" (RFC 9000, 3.5), `Sending.stop`. "Receiving a
  STOP_SENDING frame for an unopened stream indicates that the remote peer no longer wishes to receive data on this stream" (RFC 9000, 3.2).
* MAX_STREAM_DATA: "Receiving a MAX_STREAM_DATA frame for an unopened stream indicates that the remote peer has opened the stream and is providing flow
  control credit" (RFC 9000, 3.2).
* STREAM_DATA_BLOCKED creates a stream of the peer like the others, and asks for nothing: "The receiving part of a stream initiated by a peer (types 1
  and 3 for a client, or 0 and 2 for a server) is created when the first STREAM, STREAM_DATA_BLOCKED, or RESET_STREAM frame is received for that stream.
  For bidirectional streams initiated by a peer, receipt of a MAX_STREAM_DATA or STOP_SENDING frame for the sending part of the stream also creates the
  receiving part" (RFC 9000, 3.2), so "An endpoint opens a bidirectional stream when a MAX_STREAM_DATA or STOP_SENDING frame is received from the peer
  for that stream" (RFC 9000, 3.2).
* MAX_DATA and MAX_STREAMS: the limits of the connection. "A MAX_DATA frame (type=0x10) is used in flow control to inform the peer of the maximum amount of
  data that can be sent on the connection as a whole" (RFC 9000, 19.9), and "A MAX_STREAMS frame (type=0x12 or 0x13) informs the peer of the cumulative number of
  streams of a given type it is permitted to open" (RFC 9000, 19.11). A count of more than 2^60 is refused: "This value cannot exceed 2^60, as it is not possible to
  encode stream IDs larger than 2^62-1. Receipt of a frame that permits opening of a stream larger than this limit MUST be treated as a connection error of type
  FRAME_ENCODING_ERROR" (RFC 9000, 19.11), and in a STREAMS_BLOCKED, "This value cannot exceed 2^60, as it is not possible to encode stream IDs larger than 2^62-1.
  Receipt of a frame that encodes a larger stream ID MUST be treated as a connection error of type STREAM_LIMIT_ERROR or FRAME_ENCODING_ERROR" (RFC 9000, 19.14).
* DATA_BLOCKED and STREAMS_BLOCKED ask for nothing: our limits grow without them. "A STREAMS_BLOCKED frame does not open the stream, but informs the peer
  that a new stream was needed and the stream limit prevented the creation of the stream" (RFC 9000, 19.14).

[RFC 9000: 12.4/35, 36] -/
def receive (own : Streams) : Frame → Option Outcome
  | .stream frame => some do
    own.onStream frame.stream_id.value .sends fun own stream => do
      let some receiving := stream.receiving | return (own, [])
      let (more, after) ← receiving.take frame own.choices.compares
      let own ← own.receiveMore more
      let hasNews := receiving.state.isOpen && receiving.stopped.isNone && (receiving.pieces.ready < after.pieces.ready || receiving.state ≠ after.state)
      return (own.updateReceiving stream receiving after, if hasNews then [.readable stream.id] else [])
  | .reset_stream frame => some do
    own.onStream frame.stream_id.value .sends fun own stream => do
      let some receiving := stream.receiving | return (own, [])
      let (more, after) ← receiving.takeReset frame.application_protocol_error_code.value frame.final_size.value
      let own ← own.receiveMore more
      -- The event tells the application, so that the stream is done. Who has given the stream up is told nothing.
      match after.readReset with
      | some (code, after) =>
        return (own.updateReceiving stream receiving after, if receiving.stopped.isNone then [.reset stream.id code] else [])
      | none => return (own.updateReceiving stream receiving after, [])
  | .stop_sending frame => some do
    own.onStream frame.stream_id.value .receives fun own stream => do
      let some sending := stream.sending | return (own, [])
      let code := frame.application_protocol_error_code.value
      let isNew := !sending.state.isTerminal && sending.reset.isNone && sending.asked.isNone
      return (own.update { stream with sending := some (sending.stop code own.choices.defersReset), isUsed := true }, if isNew then [.stopped stream.id code] else [])
  | .max_stream_data frame => some do
    own.onStream frame.stream_id.value .receives fun own stream => do
      let some sending := stream.sending | return (own, [])
      let after := sending.grow frame.maximum_stream_data.value
      let hasNews := sending.credit = 0 && 0 < after.credit && after.canWrite
      return (own.update { stream with sending := some after, isUsed := true }, if hasNews then [.writable stream.id] else [])
  | .stream_data_blocked frame => some do
    own.onStream frame.stream_id.value .sends fun own stream => return (own.update { stream with isUsed := true }, [])
  | .max_data frame => some do
    let isBlocked := own.allowed.room = 0
    let own := { own with allowed := own.allowed.grow frame.maximum_data.value }
    let waiting := own.all.filter fun stream => stream.sending.any fun sending => sending.canWrite && 0 < sending.credit
    return (own, if isBlocked && own.allowed.room ≠ 0 then waiting.map (.writable ·.id) else [])
  | .max_streams frame => some do
    if mostStreams < frame.maximum_streams.value then throw ErrorCode.FRAME_ENCODING_ERROR
    if frame.type = 0x12 then
      let next := own.allowedBidi.grow frame.maximum_streams.value
      return ({ own with allowedBidi := next, wantsBidi := own.wantsBidi && next.room = 0 }, if own.allowedBidi.room = 0 && next.room ≠ 0 then [.openable
        false] else [])
    else
      let next := own.allowedUni.grow frame.maximum_streams.value
      return ({ own with allowedUni := next, wantsUni := own.wantsUni && next.room = 0 }, if own.allowedUni.room = 0 && next.room ≠ 0 then [.openable
        true] else [])
  | .streams_blocked frame => some do
    if mostStreams < frame.maximum_streams.value then throw ErrorCode.FRAME_ENCODING_ERROR
    return (own, [])
  | .data_blocked _ => some (.ok (own, []))
  | _ => none

/-! ## What the application does -/

/-- Do something with the part that sends. -/
def onSending (own : Streams) (id : Nat) (next : Sending → Sending) : Streams :=
  match own.stream? id with
  | some stream => own.update { stream with sending := stream.sending.map next }
  | none => own

/-- Read from a stream, at most this much, and whether that was its end: it "can: * read data; and" stop reading (see RFC 9000, 2.4). -/
def read (own : Streams) (id most : Nat) : (Bytes × Bool) × Streams :=
  match own.stream? id with
  | some stream =>
    match stream.receiving with
    | some receiving =>
      let (bytes, after) := receiving.read most
      ((bytes, after.state = .dataRead), own.updateReceiving stream receiving after)
    | none => ((.empty, false), own)
  | none => ((.empty, false), own)



/-- Read no more: "* abort reading of the stream and request closure, possibly resulting in a STOP_SENDING frame (Section 19.5)" (RFC 9000, 2.4). "An
endpoint that wishes to terminate both directions of a bidirectional stream can terminate one direction by sending a RESET_STREAM frame, and it can
encourage prompt termination in the opposite direction by sending a STOP_SENDING frame" (RFC 9000, 3.5). -/
def stopReading (own : Streams) (id code : Nat) : Streams :=
  match own.stream? id with
  | some stream =>
    match stream.receiving with
    | some receiving => own.updateReceiving stream receiving (receiving.stop code)
    | none => own
  | none => own

/-- Say how urgent a stream is, and "An implementation uses information provided by the application to determine how to allocate resources to active
streams" (RFC 9000, 2.3). -/
def prioritize (own : Streams) (id urgency : Nat) : Streams :=
  { own with all := own.all.map fun stream => if stream.id = id then { stream with urgency } else stream }

/-! ## What goes out -/

/-- Look whether limits have to grow: of each stream by what was read of it, of the connection by what was read of all, and the counts of streams by those
that are closed. "A receiver can advertise a larger limit for a connection by sending a MAX_DATA frame, which indicates the maximum of the sum of the absolute
byte offsets of all streams" (RFC 9000, 4.1). Nobody waits for the peer to ask, for it may not: "An endpoint MUST NOT wait to receive this signal before advertising additional credit"
(RFC 9000, 4.6). [RFC 9000: 5.3/14; 21.7/7, 8] -/
def raise (own : Streams) (now rtt : Nat) : Streams :=
  { own with
    all := own.all.map fun stream => { stream with receiving := stream.receiving.map (·.grow now rtt) }
    credit := own.credit.raise own.used now rtt
    creditBidi := own.creditBidi.raise own.closedBidi now rtt
    creditUni := own.creditUni.raise own.closedUni now rtt }

/-- What has to be known of a frame that went out when its packet is acknowledged or lost. -/
inductive Carried where
  | stream (id first last : Nat) (fin : Bool)
  | reset (id : Nat)
  | stop (id : Nat)
  | limit (limit : Nat)
  | streamLimit (id limit : Nat)
  | count (isOneWay : Bool) (limit : Nat)
  | blocked (limit : Nat)
  | streamBlocked (id limit : Nat)
  | countBlocked (isOneWay : Bool) (limit : Nat)
deriving DecidableEq, Repr

/-- Whether there is data that only the limit of the connection keeps back. -/
def isBlocked (own : Streams) : Bool :=
  own.allowed.room = 0 && own.all.any fun stream => stream.sending.any fun sending =>
    (sending.state matches .ready | .send) && sending.reset.isNone && sending.out.sent < min sending.out.stop sending.limit

/-- The next frame of the connection's own limits. "* The current connection maximum data is sent in MAX_DATA frames", and "* The limit on streams of a given type is
sent in MAX_STREAMS frames" (RFC 9000, 13.3). "* Blocked signals are carried in DATA_BLOCKED, STREAM_DATA_BLOCKED, and STREAMS_BLOCKED frames. DATA_BLOCKED frames
have connection scope, STREAM_DATA_BLOCKED frames have stream scope, and STREAMS_BLOCKED frames are scoped to a specific stream type" (RFC 9000, 13.3). "A sender
SHOULD send a DATA_BLOCKED frame (type=0x14) when it wishes to send data but is unable to do so due to connection-level flow control" (RFC 9000, 19.12), "An
endpoint that is unable to open a new stream due to the peer's limits SHOULD send a STREAMS_BLOCKED frame (Section 19.14)" (RFC 9000, 4.6), and "A sender SHOULD send
a STREAMS_BLOCKED frame (type=0x16 or 0x17) when it wishes to open a stream but is unable to do so due to the maximum stream limit set by its peer; see Section
19.11" (RFC 9000, 19.14). -/
def takeLimits (own : Streams) : Option (Frame × Carried × Streams) :=
  if own.credit.isOwed then
    some (.max_data { maximum_data := .of own.credit.limit }, .limit own.credit.limit, { own with credit := { own.credit with isOwed := false } })
  else if own.creditBidi.isOwed then
    some (.max_streams { type := 0x12, maximum_streams := .of own.creditBidi.limit }, .count false own.creditBidi.limit,
      { own with creditBidi := { own.creditBidi with isOwed := false } })
  else if own.creditUni.isOwed then
    some (.max_streams { type := 0x13, maximum_streams := .of own.creditUni.limit }, .count true own.creditUni.limit,
      { own with creditUni := { own.creditUni with isOwed := false } })
  else if own.allowed.owesBlocked own.isBlocked then
    some (.data_blocked { maximum_data := .of own.allowed.limit }, .blocked own.allowed.limit, { own with allowed := own.allowed.told })
  else if own.allowedBidi.owesBlocked own.wantsBidi then
    some (.streams_blocked { type := 0x16, maximum_streams := .of own.allowedBidi.limit }, .countBlocked false own.allowedBidi.limit,
      { own with allowedBidi := own.allowedBidi.told })
  else if own.allowedUni.owesBlocked own.wantsUni then
    some (.streams_blocked { type := 0x17, maximum_streams := .of own.allowedUni.limit }, .countBlocked true own.allowedUni.limit,
      { own with allowedUni := own.allowedUni.told })
  else none

/-- The next frame of one stream that has no data: "The receiver of a stream sends MAX_STREAM_DATA frames (Section 19.10) and STOP_SENDING frames (Section
19.5)", and "The sender of a stream sends just three frame types that affect the state of a stream at either the sender or the receiver: STREAM (Section
19.8), STREAM_DATA_BLOCKED (Section 19.13), and RESET_STREAM (Section 19.4)" (RFC 9000, 3.3). -/
def takeControl (stream : Stream) : Option (Frame × Carried × Stream) :=
  let id := stream.id
  (stream.sending.bind (·.takeReset id)).map (fun (frame, next) => (.reset_stream frame, .reset id, { stream with sending := some next })) <|>
  (stream.receiving.bind (·.takeStop id)).map (fun (frame, next) => (.stop_sending frame, .stop id, { stream with receiving := some next })) <|>
  (stream.receiving.bind (·.takeLimit id)).map (fun (frame, next) =>
    (.max_stream_data frame, .streamLimit id next.credit.limit, { stream with receiving := some next })) <|>
  (stream.sending.bind (·.takeBlocked id)).map fun (frame, next) =>
    (.stream_data_blocked frame, .streamBlocked id next.limit, { stream with sending := some next })

/-- The stream whose data goes next: the most urgent one, and of those the first. -/
def nextStream (own : Streams) : Option Stream :=
  (own.all.filter fun stream => stream.sending.any (·.hasData own.allowed.room)).foldl (init := none) fun best stream =>
    if best.any (·.urgency ≤ stream.urgency) then best else some stream

/-- The next STREAM frame, in at most this many bytes. A stream that takes turns goes behind the others then. One frame has as much of one stream as fits:
"Implementations are advised to include as few streams as necessary in outgoing packets without losing transmission efficiency to underfilled packets" (RFC
9000, 13), and "Stream multiplexing is achieved by interleaving STREAM frames from multiple streams into one or more QUIC packets" (RFC 9000, 13). -/
def takeData (own : Streams) (bytes : Nat) : Option (Frame × Carried × Streams) := do
  let stream ← own.nextStream
  let sending ← stream.sending
  let (frame, new, next) ← sending.take stream.id bytes own.allowed.room
  let first := (frame.offset.map (·.value)).getD 0
  let stream := { stream with sending := some next, isUsed := true }
  let own := { own with allowed := own.allowed.use new }
  let own := if stream.takesTurns then { own with all := own.all.filter (·.id ≠ stream.id) ++ [stream] } else own.update stream
  return (.stream frame, .stream stream.id first (first + frame.stream_data.size) frame.fin, own)

/-- Whether a frame has room in so many bytes. -/
def fits (frame : Frame) (bytes : Nat) : Bool :=
  (Frame.codec.write frame).toOption.any (·.size ≤ bytes)

/-- The next frame that has to go out, in at most this many bytes: first what is about limits and ends, then data. Nothing is sent for the limits alone when whoever
makes packets asks only once it sends something: "As an optimization, an endpoint could send frames related to flow control only when there are other frames to
send, ensuring that flow control does not cause extra packets to be sent" (RFC 9000, 4.2). -/
def take (own : Streams) (bytes : Nat) : Option (Frame × Carried × Streams) :=
  let control := own.takeLimits <|> (own.all.findSome? takeControl).map fun (frame, carried, stream) =>
    (frame, carried, own.update { stream with isUsed := true })
  match control with
  | some (frame, carried, next) => if fits frame bytes then some (frame, carried, next) else none
  | none => own.takeData bytes

/-- Whether there is something to send. -/
def hasFrames (own : Streams) : Bool :=
  own.takeLimits.isSome || own.all.any (fun stream => (takeControl stream).isSome) || own.nextStream.isSome

/-! ## What became of it -/

/-- A packet with this frame was acknowledged. -/
def acked (own : Streams) (carried : Carried) : Streams × List StreamEvent :=
  let after (id : Nat) (next : Sending → Sending) : Streams × List StreamEvent :=
    match own.stream? id with
    | some stream =>
      let sending := stream.sending.map next
      (own.update { stream with sending }, if sending.any (·.state.isTerminal) && !stream.sending.any (·.state.isTerminal) then [.finished id] else [])
    | none => (own, [])
  match carried with
  | .stream id first last fin => after id (·.acked first last fin)
  | .reset id => after id (·.resetAcked)
  | _ => (own, [])

/-- A packet with this frame was lost, or it may be and a probe has the same again: "QUIC packets that are determined to be lost are not retransmitted whole.
The same applies to the frames that are contained within lost packets. Instead, the information that might be carried in frames is sent again in new frames
as needed. New frames and packets are used to carry information that is determined to have been lost. In general, information is sent again when a packet
containing that information is determined to be lost, and sending ceases when a packet containing that information is acknowledged" (RFC 9000, 13.3). -/
def lost (own : Streams) (carried : Carried) : Streams :=
  let onReceiving (id : Nat) (next : Receiving → Receiving) : Streams :=
    match own.stream? id with
    | some stream => own.update { stream with receiving := stream.receiving.map next }
    | none => own
  match carried with
  | .stream id first last fin => own.onSending id (·.lost first last fin)
  | .reset id => own.onSending id (·.resetLost)
  | .stop id => onReceiving id (·.stopLost)
  | .limit limit => { own with credit := own.credit.lost limit }
  | .streamLimit id limit => onReceiving id (·.limitLost limit)
  | .count isOneWay limit =>
    if isOneWay then { own with creditUni := own.creditUni.lost limit } else { own with creditBidi := own.creditBidi.lost limit }
  | .blocked limit => { own with allowed := own.allowed.blockedLost limit }
  | .streamBlocked id limit => own.onSending id (·.blockedLost limit)
  | .countBlocked isOneWay limit =>
    if isOneWay then { own with allowedUni := own.allowedUni.blockedLost limit } else { own with allowedBidi := own.allowedBidi.blockedLost limit }

/-- Say again what keeps us back, when nothing else was sent for a long time (`Sending.remind`): "If a sender is blocked for a period longer than the idle
timeout (Section 10.1), the receiver might close the connection even when the sender has data that is available for transmission" (RFC 9000, 4.1). -/
def remind (own : Streams) : Streams :=
  { own with allowed := { own.allowed with blockedAt := none }, all := own.all.map fun stream => { stream with sending := stream.sending.map (·.remind) } }

/-- The connection is over: "A CONNECTION_CLOSE frame causes all streams to immediately become closed; open streams can be assumed to be implicitly reset" (RFC 9000, 10.2), and "If there are open streams that have not been explicitly closed, they are implicitly closed when the connection is closed" (RFC 9000, 19.19). Nothing can be written or opened any more, and what has come before can still be read. -/
def close (own : Streams) : Streams :=
  let full (one : Allowance) : Allowance := { one with limit := one.used, blockedAt := some one.used }
  { own with
    all := own.all.filterMap fun stream => stream.receiving.map fun _ => { stream with sending := none }
    allowed := full own.allowed, allowedBidi := full own.allowedBidi, allowedUni := full own.allowedUni, wantsBidi := false, wantsUni := false }

end Streams

end Net.Quic
