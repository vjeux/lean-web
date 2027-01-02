import Net.Gen.Packets.Quic
import Net.Quic.Outgoing
import Net.Quic.StreamKind

/-!
# The sending part of a stream

The states in which a stream is for who sends on it (RFC 9000, 3.1), and what it sends in them. `Sending.take` gives the next frame of data, and
the packet that has it is acknowledged or lost later (`Sending.acked`, `Sending.lost`).
-/

namespace Net.Quic

/-- The states of the part of a stream that sends (RFC 9000, 3.1). -/
inductive SendState where
  /-- "The "Ready" state represents a newly created stream that is able to accept data from the application." -/
  | ready
  /-- "In the "Send" state, an endpoint transmits -- and retransmits as necessary -- stream data in STREAM frames." -/
  | send
  /-- All has gone out, with the FIN bit: "From this state, the endpoint only retransmits stream data as necessary." -/
  | dataSent
  /-- A RESET_STREAM has gone out. -/
  | resetSent
  /-- The peer has all data, "which is a terminal state". -/
  | dataRecvd
  /-- The peer has the RESET_STREAM, "which is a terminal state". -/
  | resetRecvd
deriving DecidableEq, Repr

/-- What moves the part that sends to another state. A frame with the FIN bit is two of them: "sending | STREAM with a FIN bit set can cause
two state transitions" (RFC 9000, 3). -/
inductive SendMove where
  | sendStream | sendBlocked | sendFin | sendReset | allAcked | resetAcked
deriving DecidableEq, Repr

/-- The state behind such a move, or `none` where the state does not allow it. This is the first figure of RFC 9000, 3.1:

* "Sending the first STREAM or STREAM_DATA_BLOCKED frame causes a sending part of a stream to enter the "Send" state."
* "After the application indicates that all stream data has been sent and a STREAM frame containing the FIN bit is sent, the sending part of
  the stream enters the "Data Sent" state."
* "Once all stream data has been successfully acknowledged, the sending part of the stream enters the "Data Recvd" state, which is a terminal
  state."
* "From any state that is one of "Ready", "Send", or "Data Sent", an application can signal that it wishes to abandon transmission of stream
  data. Alternatively, an endpoint might receive a STOP_SENDING frame from its peer. In either case, the endpoint sends a RESET_STREAM
  frame, which causes the stream to enter the "Reset Sent" state." So "An endpoint MAY send a RESET_STREAM as the first frame that
  mentions a stream; this causes the sending part of that stream to open and then immediately transition to the "Reset Sent" state."
* "Once a packet containing a RESET_STREAM has been acknowledged, the sending part of the stream enters the "Reset Recvd" state, which is a
  terminal state."

Two moves are in no figure. When the peer has all data although a RESET_STREAM went out behind it, the stream is done as well: the frame
"is sent until acknowledged or until all stream data is acknowledged by the peer (that is, either the "Reset Recvd" or "Data Recvd" state is
reached on the sending part of the stream)" (RFC 9000, 13.3). And what is sent again in the state "Data Sent" changes nothing. -/
def SendState.after : SendState → SendMove → Option SendState
  | .ready, .sendStream | .ready, .sendBlocked | .send, .sendStream | .send, .sendBlocked => some .send
  | .send, .sendFin | .dataSent, .sendStream | .dataSent, .sendFin => some .dataSent
  | .ready, .sendReset | .send, .sendReset | .dataSent, .sendReset | .resetSent, .sendReset => some .resetSent
  | .dataSent, .allAcked | .resetSent, .allAcked => some .dataRecvd
  | .resetSent, .resetAcked => some .resetRecvd
  | _, _ => none

/-- Whether nothing more happens to this part. -/
def SendState.isTerminal (own : SendState) : Bool :=
  own matches .dataRecvd | .resetRecvd

/-- spec 069 FR9: "A sender MUST NOT send any of these frames from a terminal state ("Data Recvd" or "Reset Recvd")" (RFC 9000, 3.3): no move
leads out of one. -/
theorem SendState.terminal_stays (own : SendState) (move : SendMove) (h : own.isTerminal) : own.after move = none := by
  cases own <;> cases move <;> first | rfl | cases h

/-- spec 069 FR9: "A sender MUST NOT send a STREAM or STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or any terminal state
-- that is, after sending a RESET_STREAM frame" (RFC 9000, 3.3). -/
theorem SendState.silent_behind_reset (own : SendState) (move : SendMove) (h : move matches .sendStream | .sendBlocked | .sendFin)
    (gone : own matches .resetSent | .resetRecvd | .dataRecvd) : own.after move = none := by
  cases own <;> cases move <;> simp_all [after]

/-- What the part of a stream that sends has. -/
structure Sending where
  state : SendState := .ready
  out : Outgoing := {}
  /-- How many bytes the peer takes, "the maximum absolute byte offset of a stream" (RFC 9000, 4.1). -/
  limit : Nat := 0
  /-- The application has said that nothing more comes: it can "* end the stream (clean termination), resulting in a STREAM frame (Section
  19.8) with the FIN bit set; and" do more (RFC 9000, 2.4). -/
  isEnded : Bool := false
  /-- Whether the FIN bit has still to go out, for the first time or again, and whether the peer has it. -/
  owesFin : Bool := false
  isFinAcked : Bool := false
  /-- The code of a RESET_STREAM that has gone out or has still to, and how many bytes the stream has for it. "The content of a RESET_STREAM
  frame MUST NOT change when it is sent again" (RFC 9000, 13.3). -/
  reset : Option (Nat × Nat) := none
  /-- Whether that frame has to go out, for the first time or again. -/
  owesReset : Bool := false
  /-- The code of a STOP_SENDING that came when all data had gone out, and that is answered once some of it is lost. -/
  asked : Option Nat := none
  /-- The limit for which a STREAM_DATA_BLOCKED has gone out. -/
  blockedAt : Option Nat := none
deriving DecidableEq, Repr

namespace Sending

/-- Whether the application can still write: not behind the end that it gave, nor once the stream is reset. "An endpoint MUST NOT send data on a
stream at or beyond the final size" (RFC 9000, 4.5). -/
def canWrite (own : Sending) : Bool :=
  !own.isEnded && own.reset.isNone

/-- The application can "* write data, understanding when stream flow control credit (Section 4.1) has successfully been reserved to send the
written data" (RFC 9000, 2.4): what it writes is kept, and how much of it can go out is `credit`. -/
def write (own : Sending) (bytes : Bytes) : Sending :=
  if own.canWrite then { own with out := own.out.push bytes } else own

/-- How many bytes more the peer would take on this stream now: what was written may go out as far as that, and then the application can
write again. -/
def credit (own : Sending) : Nat :=
  own.limit - own.out.stop

/-- The application has written all. -/
def finish (own : Sending) : Sending :=
  if own.canWrite then { own with isEnded := true, owesFin := true } else own

/-- The application gives the stream up: it can "* reset the stream (abrupt termination), resulting in a RESET_STREAM frame (Section 19.4) if the
stream was not already in a terminal state" (RFC 9000, 2.4). What the frame says of the size are the bytes that went out: "Assuming that every
contiguous byte on the stream was sent once, the final size is the number of bytes sent. More generally, this is one higher than the offset of the
byte with the largest offset sent on the stream, or zero if no bytes were sent. A sender always communicates the final size of a stream to the
receiver reliably, no matter how the stream is terminated" (RFC 9000, 4.5). -/
def abort (own : Sending) (code : Nat) : Sending :=
  if own.state.isTerminal || own.reset.isSome then own
  else { own with reset := some (code, own.out.sent), owesReset := true, owesFin := false, asked := none }

/-- The peer wants no more: "An endpoint that receives a STOP_SENDING frame MUST send a RESET_STREAM frame if the stream is in the "Ready" or
"Send" state. If the stream is in the "Data Sent" state, the endpoint MAY defer sending the RESET_STREAM frame until the packets containing
outstanding data are acknowledged or declared lost", which `defers` says. "An endpoint SHOULD copy the error code from the STOP_SENDING frame
to the RESET_STREAM frame it sends" (RFC 9000, 3.5). [RFC 9000: 11.2/6] -/
def stop (own : Sending) (code : Nat) (defers : Bool) : Sending :=
  if own.state = .dataSent && own.reset.isNone && defers then { own with asked := own.asked.or (some code) } else own.abort code

/-- The peer takes more: "A sender MUST ignore any MAX_STREAM_DATA or MAX_DATA frames that do not increase flow control limits" (RFC 9000,
4.1). "The endpoint respects the flow control limits set by its peer and continues to accept and process MAX_STREAM_DATA frames" (RFC 9000, 3.1).
Behind the end a larger limit changes nothing: "MAX_STREAM_DATA frames might be received until the peer receives the final stream offset. The
endpoint can safely ignore any MAX_STREAM_DATA frames it receives from its peer for a stream in this state" (RFC 9000, 3.1). -/
def grow (own : Sending) (limit : Nat) : Sending :=
  { own with limit := max own.limit limit }

/-- Whether there is data that the limit of this stream keeps back: "If a sender has sent data up to the limit, it will be unable to send new
data and is considered blocked" (RFC 9000, 4.1). -/
def isBlocked (own : Sending) : Bool :=
  (own.state matches .ready | .send) && own.reset.isNone && own.limit ≤ own.out.sent && own.out.sent < own.out.stop

/-- Whether a STREAM_DATA_BLOCKED has to go out: "An endpoint in the "Send" state generates STREAM_DATA_BLOCKED frames if it is blocked from
sending by stream flow control limits (Section 4.1)" (RFC 9000, 3.1), one for each limit. "A sender SHOULD send a STREAM_DATA_BLOCKED frame (type=0x15)
when it wishes to send data but is unable to do so due to stream-level flow control" (RFC 9000, 19.13). "The endpoint does not need to check flow control limits or send
STREAM_DATA_BLOCKED frames for a stream in this state" (RFC 9000, 3.1), when all has gone out. -/
def owesBlocked (own : Sending) : Bool :=
  own.isBlocked && own.blockedAt != some own.limit

/-- Whether a STREAM frame can go out when the connection has room for this many new bytes: data that was lost or is new, or the end. -/
def hasData (own : Sending) (room : Nat) : Bool :=
  (own.state matches .ready | .send | .dataSent) && own.reset.isNone &&
    (!own.out.lost.isEmpty || own.out.sent < min own.out.stop (min own.limit (own.out.sent + room)) ||
      own.owesFin && own.out.sent = own.out.stop)

/-- With the state behind a move, when its state allows that. -/
def move (own : Sending) (move : SendMove) : Sending :=
  { own with state := (own.state.after move).getD own.state }

/-- How many bytes of a STREAM frame are not data, when its data has this many. -/
def overhead (id place size : Nat) : Nat :=
  1 + VarInt.shortest id + (if place = 0 then 0 else VarInt.shortest place) + VarInt.shortest size

/-- The next STREAM frame, in at most this many bytes, with at most this many new bytes of data, for that much the connection still allows:
"Senders MUST NOT send data in excess of either limit" (RFC 9000, 4.1), and "An endpoint MUST NOT send data on any stream without ensuring that it is
within the flow control limits set by its peer" (RFC 9000, 2.2). "The data sent on a stream MUST NOT exceed the largest maximum stream data value
advertised by the receiver" (RFC 9000, 19.10).
The frame has the bytes that stand there ("The first byte in the stream has an offset of 0"), without an offset when that is 0: "When the
Offset field is absent, the offset is 0." When all data goes out with it or is out, it has the FIN bit: "* The FIN bit (0x01) indicates that the frame marks
the end of the stream. The final size of the stream is the sum of the offset and the length of this frame." "When a Stream Data field has a length of 0, the offset in the STREAM frame is the offset of the next byte that would
be sent" (RFC 9000, 19.8).

It says too how many of its bytes are new, which count for the limit of the connection. -/
def take (own : Sending) (id bytes room : Nat) : Option (StreamFrame × Nat × Sending) :=
  if !own.hasData room then none else
  let place := own.out.place
  let most := bytes - overhead id place bytes
  let frame (place : Nat) (data : Bytes) (fin : Bool) : StreamFrame :=
    { fin, stream_id := .of id, offset := if place = 0 then none else some (.of place), stream_data := data }
  match own.out.next most (min own.limit (own.out.sent + room)) with
  | some ((place, data), out) =>
    let fin := own.isEnded && place + data.size = out.stop
    let next := { own with out, owesFin := own.owesFin && !fin }
    some (frame place data fin, out.sent - own.out.sent, if fin then (next.move .sendStream).move .sendFin else next.move .sendStream)
  | none =>
    if own.owesFin && own.out.lost.isEmpty && own.out.sent = own.out.stop && overhead id place 0 ≤ bytes then
      some (frame own.out.stop .empty true, 0, ({ own with owesFin := false }.move .sendStream).move .sendFin)
    else none

/-- The RESET_STREAM frame that has to go out: "An endpoint uses a RESET_STREAM frame (type=0x04) to abruptly terminate the sending part of a
stream. After sending a RESET_STREAM, an endpoint ceases transmission and retransmission of STREAM frames on the identified stream" (RFC 9000,
19.4). -/
def takeReset (own : Sending) (id : Nat) : Option (ResetStreamFrame × Sending) :=
  match own.owesReset, own.reset with
  | true, some (code, size) =>
    some ({ stream_id := .of id, application_protocol_error_code := .of code, final_size := .of size },
      { own with owesReset := false }.move .sendReset)
  | _, _ => none

/-- The STREAM_DATA_BLOCKED frame that has to go out, with "the limit that is causing blocking at the time that they are transmitted" (RFC
9000, 13.3). -/
def takeBlocked (own : Sending) (id : Nat) : Option (StreamDataBlockedFrame × Sending) :=
  if own.owesBlocked then
    some ({ stream_id := .of id, maximum_stream_data := .of own.limit }, { own with blockedAt := some own.limit }.move .sendBlocked)
  else none

/-- Once the peer has all that was written and the end, nothing is left to do, and a RESET_STREAM isn't needed any more. -/
def settle (own : Sending) : Sending :=
  if own.out.isDone && own.isFinAcked then { own.move .allAcked with owesReset := false } else own

/-- A packet with a STREAM frame was acknowledged: the bytes from `first` up to `last`, and the FIN bit if it had one. -/
def acked (own : Sending) (first last : Nat) (fin : Bool) : Sending :=
  settle { own with out := own.out.ack first last, isFinAcked := own.isFinAcked || fin, owesFin := own.owesFin && !fin }

/-- A packet with a RESET_STREAM was acknowledged. -/
def resetAcked (own : Sending) : Sending :=
  { own.move .resetAcked with owesReset := false }

/-- A packet with a STREAM frame was lost: "Application data sent in STREAM frames is retransmitted in new STREAM frames unless the endpoint
has sent a RESET_STREAM for that stream. Once an endpoint sends a RESET_STREAM frame, no further STREAM frames are needed" (RFC 9000, 13.3). When a STOP_SENDING waits for an answer, it has one now: "If any outstanding data
is declared lost, the endpoint SHOULD send a RESET_STREAM frame instead of retransmitting the data" (RFC 9000, 3.5). -/
def lost (own : Sending) (first last : Nat) (fin : Bool) : Sending :=
  if own.reset.isSome || own.state.isTerminal then own
  else
    let next := { own with out := own.out.lose first last, owesFin := own.owesFin || fin && !own.isFinAcked }
    match own.asked with
    | some code => if next.owesFin || !next.out.lost.isEmpty then next.abort code else next
    | none => next

/-- A packet with a RESET_STREAM was lost: "Cancellation of stream transmission, as carried in a RESET_STREAM frame, is sent until acknowledged or
until all stream data is acknowledged by the peer (that is, either the "Reset Recvd" or "Data Recvd" state is reached on the sending part of the
stream)" (RFC 9000, 13.3). -/
def resetLost (own : Sending) : Sending :=
  if own.state = .resetSent then { own with owesReset := true } else own

/-- A packet with a STREAM_DATA_BLOCKED was lost: "A new frame is sent if a packet containing the most recent frame for a scope is lost, but
only while the endpoint is blocked on the corresponding limit" (RFC 9000, 13.3), which `owesBlocked` looks at. -/
def blockedLost (own : Sending) (limit : Nat) : Sending :=
  if own.blockedAt = some limit then { own with blockedAt := none } else own

/-- Nothing was acknowledged for so long that the peer could give up: "To keep the connection from closing, a sender that is flow control
limited SHOULD periodically send a STREAM_DATA_BLOCKED or DATA_BLOCKED frame when it has no ack-eliciting packets in flight" (RFC 9000,
4.1). -/
def remind (own : Sending) : Sending :=
  { own with blockedAt := none }

end Sending

end Net.Quic
