import Net.Gen.Packets.Quic
import Net.Gen.Registries.Quic
import Net.Quic.Limits
import Net.Quic.Pieces
import Net.Quic.StreamKind

/-!
# The receiving part of a stream

The states in which a stream is for who receives on it (RFC 9000, 3.2), what each frame of the peer does to it, and when the peer may send
more. "Instead, the receiving part of a stream tracks the delivery of data to the application, some of which cannot be observed by the sender"
(RFC 9000, 3.2).
-/

namespace Net.Quic

/-- The states of the part of a stream that receives (RFC 9000, 3.2). -/
inductive ReceiveState where
  /-- "The initial state for the receiving part of a stream is "Recv"." -/
  | recv
  /-- "When a STREAM frame with a FIN bit is received, the final size of the stream is known; see Section 4.5. The receiving part of the stream
  then enters the "Size Known" state." -/
  | sizeKnown
  /-- All data is there: "The "Data Recvd" state persists until stream data has been delivered to the application." -/
  | dataRecvd
  /-- The application has all data, "which is a terminal state". -/
  | dataRead
  /-- A RESET_STREAM has come. -/
  | resetRecvd
  /-- The application knows of it, "which is a terminal state". -/
  | resetRead
deriving DecidableEq, Repr

/-- What moves the part that receives to another state. -/
inductive ReceiveMove where
  | receiveFin | receiveReset | allReceived | readAll | readReset
deriving DecidableEq, Repr

/-- The state behind such a move, or `none` where the state does not allow it. This is the second figure of RFC 9000, 3:

* "Once all data for the stream has been received, the receiving part enters the "Data Recvd" state. This might happen as a result of
  receiving the same STREAM frame that causes the transition to "Size Known"."
* "Once stream data has been delivered, the stream enters the "Data Read" state, which is a terminal state."
* "Receiving a RESET_STREAM frame in the "Recv" or "Size Known" state causes the stream to enter the "Reset Recvd" state."
* "Once the application receives the signal indicating that the stream was reset, the receiving part of the stream transitions to the "Reset
  Read" state, which is a terminal state."

Of the two moves that the figure calls optional neither is here. "It is possible that all stream data has already been received when a
RESET_STREAM is received (that is, in the "Data Recvd" state)", and then the application still gets the data: "A RESET_STREAM signal might be
suppressed or withheld if stream data is completely received and is buffered to be read by the application. If the RESET_STREAM is suppressed,
the receiving part of the stream remains in "Data Recvd"" (RFC 9000, 3.2). Data that comes behind a RESET_STREAM is thrown away. -/
def ReceiveState.after : ReceiveState → ReceiveMove → Option ReceiveState
  | .recv, .receiveFin | .sizeKnown, .receiveFin => some .sizeKnown
  | .sizeKnown, .allReceived => some .dataRecvd
  | .dataRecvd, .readAll => some .dataRead
  | .recv, .receiveReset | .sizeKnown, .receiveReset => some .resetRecvd
  | .dataRecvd, .receiveReset => some .dataRecvd
  | .resetRecvd, .readReset => some .resetRead
  | _, _ => none

/-- Whether nothing more happens to this part. -/
def ReceiveState.isTerminal (own : ReceiveState) : Bool :=
  own matches .dataRead | .resetRead

/-- Whether more can come: a stream in any other state has all, or a RESET_STREAM. -/
def ReceiveState.isOpen (own : ReceiveState) : Bool :=
  own matches .recv | .sizeKnown

/-- What the part of a stream that receives has. -/
structure Receiving where
  state : ReceiveState := .recv
  /-- "Incoming data is buffered and can be reassembled into the correct order for delivery to the application" (RFC 9000, 3.2). -/
  pieces : Pieces := {}
  /-- How many bytes the peer may send: "* Stream flow control, which prevents a single stream from consuming the entire receive buffer for a connection
  by limiting the amount of data that can be sent on each stream" (RFC 9000, 4.1). "A MAX_STREAM_DATA frame indicates the maximum absolute byte offset of
  a stream" (RFC 9000, 4.1). -/
  credit : Credit := {}
  /-- The place behind the last byte that came, which counts for the limits: "When counting data toward this limit, an endpoint accounts for
  the largest received offset of data that is sent or received on the stream" (RFC 9000, 19.10). -/
  highest : Nat := 0
  /-- "The final size is the amount of flow control credit that is consumed by a stream" (RFC 9000, 4.5), once it is known: "An endpoint will know the
  final size for a stream when the receiving part of the stream enters the "Size Known" or "Reset Recvd" state (Section 3)" (RFC 9000, 4.5). -/
  size : Option Nat := none
  /-- The code of the RESET_STREAM that came. -/
  reset : Option Nat := none
  /-- The code with which the application has given up reading. -/
  stopped : Option Nat := none
  /-- Whether a STOP_SENDING has to go out, for the first time or again. -/
  owesStop : Bool := false
deriving DecidableEq, Repr

namespace Receiving

/-- With the state behind a move, when its state allows that. -/
def move (own : Receiving) (move : ReceiveMove) : Receiving :=
  { own with state := (own.state.after move).getD own.state }

/-- How many bytes count as used up: those that were read, and all that came once nobody will read them. "Endpoints need to eventually agree on the
amount of flow control credit that has been consumed on every stream, to be able to account for all bytes for connection-level flow control" (RFC 9000,
4.4). -/
def used (own : Receiving) : Nat :=
  if own.reset.isSome || own.stopped.isSome then own.highest else own.pieces.start

/-- Whether all data has come: every byte up to the final size was read or can be read. -/
def isWhole (own : Receiving) : Bool :=
  own.size = some (own.pieces.start + own.pieces.ready)

/-- Look whether all has come. What an application no longer wants counts as read. -/
def settle (own : Receiving) : Receiving :=
  let own := if own.state = .sizeKnown && own.isWhole then own.move .allReceived else own
  if own.state = .dataRecvd && own.pieces.waiting.isEmpty && own.stopped.isSome then own.move .readAll else own

/-- What is wrong with a stream whose data ends at `stop`, or with the final size `size`, for what is known of it: "Once a final size for a
stream is known, it cannot change. If a RESET_STREAM or STREAM frame is received indicating a change in the final size for the stream, an
endpoint SHOULD respond with an error of type FINAL_SIZE_ERROR". "A receiver SHOULD treat receipt of data at or beyond the final size as an
error of type FINAL_SIZE_ERROR, even after a stream is closed" (RFC 9000, 4.5), and a size that is below what came is one as well (see RFC
9000, 20.1). -/
def sizeFailure? (own : Receiving) (stop : Nat) (size : Option Nat) : Option Nat :=
  let highest := max own.highest stop
  if own.size.any (· < highest) || size.any (· < highest) || size.any fun size => own.size.any (· ≠ size) then
    some ErrorCode.FINAL_SIZE_ERROR
  else none

/-- Whether an offset is one that a stream can have: "The largest offset delivered on a stream -- the sum of the offset and data length --
cannot exceed 2^62-1, as it is not possible to provide flow control credit for that data. Receipt of a frame that exceeds this limit MUST be
treated as a connection error of type FRAME_ENCODING_ERROR or FLOW_CONTROL_ERROR" (RFC 9000, 19.8). -/
def offsetFailure? (stop : Nat) : Option Nat :=
  if mostNumber < stop then some ErrorCode.FRAME_ENCODING_ERROR else none

/-- A STREAM frame has come (RFC 9000, 19.8): "The final size is the sum of the Offset and Length fields of a STREAM frame with a FIN flag,
noting that these fields might be implicit" (RFC 9000, 4.5). It gives how many bytes more count for the connection, or the code of an error:
"A receiver MUST close the connection with an error of type FLOW_CONTROL_ERROR if the sender violates the advertised connection or stream data limits"
(RFC 9000, 4.1), and "An endpoint MUST terminate a connection with an error of type FLOW_CONTROL_ERROR if it receives more data than the largest maximum
stream data that it has sent for the affected stream. This includes violations of remembered limits in Early Data; see Section 7.4.1" (RFC 9000, 19.10).

"After all data has been received, any STREAM or STREAM_DATA_BLOCKED frames for the stream can be discarded" (RFC 9000, 3.2), and so can data
behind a RESET_STREAM: "On receipt of a RESET_STREAM frame, an endpoint will tear down state for the matching stream and ignore further data arriving on
that stream" (RFC 9000, 4.4). Nobody reads what comes behind a STOP_SENDING: "STREAM frames received after sending a STOP_SENDING frame are still counted toward
connection and stream flow control, even though these frames can be discarded upon receipt" (RFC 9000, 3.5). `compares` says that other bytes
at the same place are an error (`Pieces.differs`). -/
def take (own : Receiving) (frame : StreamFrame) (compares : Bool := false) : Except Nat (Nat × Receiving) := do
  let place := (frame.offset.map (·.value)).getD 0
  let stop := place + frame.stream_data.size
  if let some code := offsetFailure? stop then throw code
  if let some code := own.sizeFailure? stop (if frame.fin then some stop else none) then throw code
  if own.credit.limit < stop then throw ErrorCode.FLOW_CONTROL_ERROR
  let more := stop - own.highest
  let own := { own with highest := max own.highest stop }
  if !own.state.isOpen then return (more, own)
  if compares && own.pieces.differs place frame.stream_data then throw ErrorCode.PROTOCOL_VIOLATION
  let pieces := own.pieces.add place frame.stream_data
  let pieces := if own.stopped.isSome then (pieces.read pieces.size).2 else pieces
  let own := { own with pieces, size := if frame.fin then some stop else own.size }
  return (more, settle (if frame.fin then own.move .receiveFin else own))

/-- A RESET_STREAM has come: "Alternatively, the Final Size field of a RESET_STREAM frame carries this value" (RFC 9000, 4.5), and "The receiver MUST
use the final size of the stream to account for all bytes sent on the stream in its connection-level flow controller" (RFC 9000, 4.5). "A receiver
of RESET_STREAM can discard any data that it already received on that stream" (RFC 9000, 19.4): "An implementation MAY interrupt delivery of
stream data, discard any data that was not consumed, and signal the receipt of the RESET_STREAM" (RFC 9000, 3.2), which is done here: "This might cause
the delivery of stream data to the application to be interrupted." Nobody has to: "Sending a RESET_STREAM means that an endpoint cannot guarantee delivery
of stream data; however, there is no requirement that stream data not be delivered if a RESET_STREAM is received" (RFC 9000, 3.2). -/
def takeReset (own : Receiving) (code size : Nat) : Except Nat (Nat × Receiving) := do
  if let some code := own.sizeFailure? 0 (some size) then throw code
  if own.credit.limit < size then throw ErrorCode.FLOW_CONTROL_ERROR
  let more := size - own.highest
  let own := { own with highest := size, size := some size }
  if !own.state.isOpen then return (more, own)
  return (more, { own.move .receiveReset with pieces := { own.pieces with waiting := [] }, reset := some code, owesStop := false })

/-- Read: what there is, at most this much. "Once stream data has been delivered, the stream enters the "Data Read" state" (RFC 9000, 3.2). -/
def read (own : Receiving) (most : Nat) : Bytes × Receiving :=
  let (bytes, pieces) := own.pieces.read most
  let own := { own with pieces }
  (bytes, if own.state = .dataRecvd && own.size = some pieces.start then own.move .readAll else own)

/-- The application gets to know that the stream was reset, and with which code. -/
def readReset (own : Receiving) : Option (Nat × Receiving) :=
  match own.state, own.reset with
  | .resetRecvd, some code => some (code, own.move .readReset)
  | _, _ => none

/-- The application reads no more: "If an application is no longer interested in the data it is receiving on a stream, it can abort reading the
stream and specify an application error code. If the stream is in the "Recv" or "Size Known" state, the transport SHOULD signal this by
sending a STOP_SENDING frame to prompt closure of the stream in the opposite direction" (RFC 9000, 3.5). "A receiver MAY send a
STOP_SENDING frame in any state where it has not received a RESET_STREAM frame -- that is, states other than "Reset Recvd" or "Reset Read". However, there
is little value in sending a STOP_SENDING frame in the "Data Recvd" state, as all stream data has been received" (RFC 9000, 3.3), and none goes out then.
What is there counts as read. -/
def stop (own : Receiving) (code : Nat) : Receiving :=
  if own.stopped.isSome then own
  else
    let own := { own with stopped := some code, pieces := (own.pieces.read own.pieces.size).2 }
    if own.state.isOpen then { own with owesStop := true } else settle own

/-- Whether a larger limit is of use, which it is while more can come that somebody reads: "The receiver only sends MAX_STREAM_DATA frames in the
"Recv" state" (RFC 9000, 3.3), and "A MAX_STREAM_DATA frame can be sent for streams in the "Recv" state; see Section 3.2" (RFC 9000, 19.10). Of the state
"Size Known" the text says: "In this state, the endpoint no longer needs to send MAX_STREAM_DATA frames; it only receives any retransmissions of stream
data" (RFC 9000, 3.2). -/
def takesMore (own : Receiving) : Bool :=
  own.state = .recv && own.stopped.isNone

/-- "As data is consumed by the application and buffer space becomes available, the endpoint sends MAX_STREAM_DATA frames to allow the peer to
send more data" (RFC 9000, 3.2). -/
def grow (own : Receiving) (now rtt : Nat) : Receiving :=
  if own.takesMore then { own with credit := own.credit.raise own.pieces.start now rtt } else own

/-- The MAX_STREAM_DATA frame that has to go out: "A MAX_STREAM_DATA frame (type=0x11) is used in flow control to inform a peer of the maximum amount of
data that can be sent on a stream" (RFC 9000, 19.10). "A receiver can advertise a larger limit for a stream by sending a MAX_STREAM_DATA frame with
the corresponding stream ID" (RFC 9000, 4.1). -/
def takeLimit (own : Receiving) (id : Nat) : Option (MaxStreamDataFrame × Receiving) :=
  if own.credit.isOwed && own.takesMore then
    some ({ stream_id := .of id, maximum_stream_data := .of own.credit.limit }, { own with credit := { own.credit with isOwed := false } })
  else none

/-- The STOP_SENDING frame that has to go out: "An endpoint uses a STOP_SENDING frame (type=0x05) to communicate that incoming data is being
discarded on receipt per application request. STOP_SENDING requests that a peer cease transmission on a stream. A STOP_SENDING frame can be sent for streams in the
"Recv" or "Size Known" states; see Section 3.2" (RFC 9000, 19.5). "STOP_SENDING SHOULD only be sent for a stream that has not been reset by the peer" (RFC
9000, 3.5). -/
def takeStop (own : Receiving) (id : Nat) : Option (StopSendingFrame × Receiving) :=
  match own.owesStop && own.state.isOpen, own.stopped with
  | true, some code =>
    some ({ stream_id := .of id, application_protocol_error_code := .of code }, { own with owesStop := false })
  | _, _ => none

/-- A packet with a MAX_STREAM_DATA was lost: "* The current maximum stream data offset is sent in MAX_STREAM_DATA frames. Like MAX_DATA, an updated value is sent when the packet containing the most recent MAX_STREAM_DATA
frame for a stream is lost or when the limit is updated, with care taken to prevent the frame from being sent too often. An endpoint SHOULD stop
sending MAX_STREAM_DATA frames when the receiving part of the stream enters a "Size Known" or "Reset Recvd" state" (RFC 9000, 13.3), as
`takeLimit` does. -/
def limitLost (own : Receiving) (limit : Nat) : Receiving :=
  { own with credit := own.credit.lost limit }

/-- A packet with a STOP_SENDING was lost: "An endpoint is expected to send another STOP_SENDING frame if a packet containing a previous
STOP_SENDING is lost. However, once either all stream data or a RESET_STREAM frame has been received for the stream -- that is, the stream is in any state
other than "Recv" or "Size Known" -- sending a STOP_SENDING frame is unnecessary" (RFC 9000, 3.5). "Similarly, a request to cancel stream transmission, as
encoded in a STOP_SENDING frame, is sent until the receiving part of the stream enters either a "Data Recvd" or "Reset Recvd" state; see Section 3.5" (RFC
9000, 13.3). -/
def stopLost (own : Receiving) : Receiving :=
  if own.state.isOpen && own.stopped.isSome then { own with owesStop := true } else own

end Receiving

end Net.Quic
