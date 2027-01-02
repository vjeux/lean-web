import Compression.Deflate.Send
import Net.WebSocket.Frame
import Net.WebSocket.Handshake

/-!
# A connection of WebSocket, from the client's side

What a client does with the frames of its server, and which ones it sends (RFC 6455, 5 to 8 and 10; RFC 7692, 6). `Connection` is there from
when the connection is established until it is closed, and `Client` from the first byte of the handshake on. Nothing here waits or draws
random numbers: the frames that go out are given as they are, and `Frame.writeAll` masks each with a key of its own.
-/

namespace Net.WebSocket

open Net.Http
open Compression.Deflate (Agreement)

/-! ## Closing codes -/

/-- "Endpoints MAY use the following pre-defined status codes when sending a Close frame" (RFC 6455, 7.4.1). By the erratum 3227 each side may say
1011. [RFC 6455: 7.4.1/1 to 9, 19 to 22, 24 to 27, 30, 31] -/
inductive Code where
  | normal | goingAway | protocol | unacceptable | inconsistent | policy | tooBig | missingExtension | unexpected
deriving DecidableEq, Repr

def Code.number : Code → Nat
  | .normal => 1000
  | .goingAway => 1001
  | .protocol => 1002
  | .unacceptable => 1003
  | .inconsistent => 1007
  | .policy => 1008
  | .tooBig => 1009
  | .missingExtension => 1010
  | .unexpected => 1011

/-- What an application is told for a connection without a code: 1005 where the Close frame had none, and 1006 where there was no Close frame
(RFC 6455, 7.1.5). -/
def noCode : Nat := 1005
def noClose : Nat := 1006

/-- The codes that never stand in a Close frame: each of 1005, 1006 and 1015 "is a reserved value and MUST NOT be set as a status code in a Close
control frame by an endpoint" (RFC 6455, 7.4.1). [RFC 6455: 7.4.1/13, 14, 16, 17, 32, 33] -/
def neverSent : List Nat := [1005, 1006, 1015]

/-- Whether somebody may send this code: one that is defined, or one from 3000 to 4999, "reserved for use by libraries, frameworks, and applications"
and "for private use". "Status codes in the range 0-999 are not used", 1004 is reserved, and so are all others below 3000 (RFC 6455, 7.4.2).
[RFC 6455: 7.4.1/10; 7.4.2/1 to 6, 9, 10] -/
def maySend (code : Nat) : Bool :=
  [Code.normal, .goingAway, .protocol, .unacceptable, .inconsistent, .policy, .tooBig, .missingExtension, .unexpected].any (·.number = code) ||
    3000 ≤ code && code < 5000

/-- The body of a Close frame: "If there is a body, the first two bytes of the body MUST be a 2-byte unsigned integer (in network byte order)
representing a status code", and behind it "the body MAY contain UTF-8-encoded data with value /reason/" (RFC 6455, 5.5.1). [RFC 6455: 5.5.1/2 to 4;
7.1.6/1; 7.4/1] -/
structure Close where
  code : Nat
  reason : Bytes := .empty
deriving DecidableEq, Repr

def Close.write (own : Option Close) : Bytes :=
  own.elim .empty fun own => ⟨#[(own.code / 256).toUInt8, own.code.toUInt8]⟩ ++ own.reason

/-- What the body of a Close frame says: nothing, or a code that may stand there with a reason in UTF-8. An error for anything else. -/
def Close.read (body : Bytes) : Except Unit (Option Close) :=
  if body.size = 0 then .ok none
  else if body.size = 1 then .error ()
  else
    let code := body[0]!.toNat * 256 + body[1]!.toNat
    let reason := body.extract 2 body.size
    if neverSent.contains code || !reason.validateUTF8 then .error () else .ok (some { code, reason })

/-! ## Choices, state and events -/

/-- What the text leaves to a client. -/
structure Choices where
  /-- The payload of a frame has at most so many bytes, and a longer message goes out in several: "A sender MAY create fragments of any size for
  non-control messages" (RFC 6455, 5.4). Without one each message is a single frame. [RFC 6455: 5.4/21; 6.1/7] -/
  mostInFrame : Option Nat := none
  /-- The largest message that the client takes, whole and decompressed: "Implementations that have implementation- and/or platform-specific limitations
  regarding the frame size or total message size after reassembly from multiple frames MUST protect themselves against exceeding those limits", and
  "SHOULD impose a limit" (RFC 6455, 10.4). [RFC 6455: 10.4/1, 3] -/
  mostMessage : Nat := 2 ^ 30
  /-- "If an endpoint receives a Ping frame and has not yet sent Pong frame(s) in response to previous Ping frame(s), the endpoint MAY elect to send a
  Pong frame for only the most recently processed Ping frame" (RFC 6455, 5.5.3). Browsers answer each. [RFC 6455: 5.5.3/4] -/
  answersEveryPing : Bool := true
  /-- Messages go out compressed where both sides can. -/
  compresses : Bool := true
deriving DecidableEq, Repr

/-- A message of which there are some frames. -/
structure Begun where
  isText : Bool
  isCompressed : Bool
  data : Bytes
deriving DecidableEq, Repr

/-- The states of a connection (RFC 6455, 4.1, 7.1.3 and 7.1.4): "A connection is defined to initially be in a CONNECTING state", it is OPEN when the
answer of the server was right, "[u]pon either sending or receiving a Close control frame" it is CLOSING, and CLOSED when the TCP connection is.
[RFC 6455: 4.1/2, 101; 7.1.3/1; 7.1.4/1] -/
inductive State where
  | connecting | isOpen | closing | closed
deriving DecidableEq, Repr

structure Connection where
  choices : Choices := {}
  /-- How the server's messages are read, and how the client writes its own. -/
  deflate : Option (Agreement × Agreement) := none
  /-- What the next compressed message of the server can copy from. -/
  window : Bytes := .empty
  /-- Bytes that are no whole frame yet. -/
  bytes : Bytes := .empty
  message : Option Begun := none
  hasSent : Bool := false
  /-- The Close frame of the server: the first one, and none comes behind it. -/
  received : Option (Option Close) := none
  isClosed : Bool := false
deriving Repr

def Connection.state (own : Connection) : State :=
  if own.isClosed then .closed else if own.hasSent || own.received.isSome then .closing else .isOpen

/-- What a client gets to know. -/
inductive Event where
  /-- "_The WebSocket Connection is Established_" (RFC 6455, 4.1). -/
  | opened (own : Opened)
  /-- There is no connection, and why. -/
  | refused (why : Refusal)
  /-- "_A WebSocket Message Has Been Received_" (RFC 6455, 6.2). The data of a text are UTF-8. -/
  | message (isText : Bool) (data : Bytes)
  /-- A Pong came, to a Ping of ours or on its own. Nobody answers it. [RFC 6455: 5.5.3/5, 7] -/
  | pong (data : Bytes)
  /-- The client had to _Fail the WebSocket Connection_, and with which code. -/
  | failed (why : Code)
  /-- "_The WebSocket Connection is Closed_" (RFC 6455, 7.1.4), with its code and its reason, and whether cleanly. -/
  | closed (code : Nat) (reason : Bytes) (isClean : Bool)
deriving Repr

/-- What follows from something: frames that go out in this order, what the client gets to know, and whether it ends the TCP connection behind them. -/
structure Step where
  own : Connection
  /-- When they go out is up to whoever runs this: "the implementation MAY delay the actual transmission arbitrarily, e.g., buffering data so as to send fewer IP
  packets" (RFC 6455, 2.1). [RFC 6455: 2.1/11] -/
  frames : List Frame := []
  events : List Event := []
  /-- "To _Close the WebSocket Connection_, an endpoint closes the underlying TCP connection" (RFC 6455, 7.1.1), behind what it has to send, and its session of TLS
  before it. [RFC 6455: 7.1.1/1, 2] -/
  ends : Bool := false
deriving Repr

def Opcode.frame (own : Opcode) (payload : Bytes) (isFinal : Bool := true) (rsv1 : Bool := false) : Frame :=
  { isFinal, rsv1, opcode := own.number, payload }

/-! ## The end -/

/-- What the application is told when the TCP connection is closed: the code and the reason of the server's Close frame, "the first Close control frame
received by the application"; 1005 and the empty string where it says none; and 1006 without such a frame. "If the TCP connection was closed after the
WebSocket closing handshake was completed, the WebSocket connection is said to have been closed _cleanly_" (RFC 6455, 7.1.4). [RFC 6455: 7.1.4/1 to 3;
7.1.5/3 to 5; 7.1.6/3, 4] -/
def Connection.closedEvent (own : Connection) : Event :=
  match own.received with
  | some (some close) => .closed close.code close.reason own.hasSent
  | some none => .closed noCode .empty own.hasSent
  | none => .closed noClose .empty false

/-- The server has closed the TCP connection, or it was lost: then "the client MUST _Fail the WebSocket Connection_" (RFC 6455, 7.2.1), which has nothing
left to send. [RFC 6455: 7.1.4/1; 7.2.1/3] -/
def Connection.ended (own : Connection) : Step :=
  if own.isClosed then { own } else { own := { own with isClosed := true }, events := [own.closedEvent] }

/-- To _Fail the WebSocket Connection_: "the endpoint SHOULD send a Close frame with an appropriate status code (Section 7.4) before proceeding to
_Close the WebSocket Connection_", where it has sent none yet, and it "MUST NOT continue to attempt to process data (including a responding Close frame)
from the remote endpoint" (RFC 6455, 7.1.7). Only then is it the client that closes. [RFC 6455: 7.1.1/1, 3; 7.1.7/2, 4, 6; 7.2.1/2; 10.7/3] -/
def Connection.fail (own : Connection) (why : Code) : Step :=
  let frames := if own.hasSent then [] else [Opcode.close.frame (Close.write (some { code := why.number }))]
  { own := { own with isClosed := true, hasSent := true, bytes := .empty, message := none }, frames
    events := [.failed why, .closed noClose .empty false], ends := true }

/-- To _Start the WebSocket Closing Handshake_ with a code and a reason, or with neither (RFC 6455, 7.1.2). None when there is nothing to close, when the
code may not be sent, when the reason is no UTF-8, and when the frame would have more than 125 bytes. "An endpoint MAY delay sending a Close frame until
its current message is sent" (RFC 6455, 5.5.1): here a message goes out as a whole. [RFC 6455: 5.5.1/12; 7.1.2/1; 7.3/3; 7.4.1/1] -/
def Connection.close (own : Connection) (why : Option Close := none) : Option Step :=
  let body := Close.write why
  if own.isClosed || own.hasSent || 125 < body.size || !why.all (fun own => maySend own.code && own.reason.validateUTF8) then none
  else some { own := { own with hasSent := true }, frames := [Opcode.close.frame body] }

/-- The client has waited long enough for the server to close: "the client SHOULD wait for the server to close the connection but MAY close the connection
at any time after sending and receiving a Close message, e.g., if it has not received a TCP Close from the server in a reasonable time period" (RFC 6455,
5.5.1), and where no Close has come back it gives up. Without a handshake that has begun nothing ends: "clients SHOULD NOT close the connection" (RFC 6455,
7.1.7). [RFC 6455: 5.5.1/14 to 16; 7.1.1/2, 4 to 6; 7.1.2/2; 7.1.7/7; 7.2.1/4; 7.3/2] -/
def Connection.expired (own : Connection) : Step :=
  if own.isClosed || !own.hasSent then { own } else { own.ended with ends := true }

/-! ## Messages that go out -/

/-- The frames of a message (RFC 6455, 5.4 and 6.1): one with `FIN` and the opcode of its type; or a first one with the opcode and without `FIN`, others
with the opcode 0, and `FIN` at the last, in the order of the data. They stand behind each other, so no other message is between them. "RSV1" is set at the
first one of a message that is compressed, and at no other (RFC 7692, 6.1). The opcode says what was in it before: "PMCEs do not change the opcode field".
[RFC 6455: 5.4/10, 11, 18, 19, 27, 28; 6.1/6, 7, 9, 11; RFC 7692: 6/2, 3; 6.1/6, 13, 16, 18] -/
def framesOf (most : Option Nat) (isText isCompressed : Bool) (data : Bytes) : List Frame :=
  let size := max 1 (most.getD (max 1 data.size))
  let count := max 1 ((data.size + size - 1) / size)
  (List.range count).map fun i =>
    { isFinal := i + 1 = count, rsv1 := isCompressed && i = 0
      opcode := if i != 0 then Opcode.continuation.number else if isText then Opcode.text.number else Opcode.binary.number
      payload := data.extract (i * size) ((i + 1) * size) }

/-- To _Send a WebSocket Message_ (RFC 6455, 6.1): "The endpoint MUST ensure the WebSocket connection is in the OPEN state", so none goes out behind a Close
frame, sent or received; and a text has to be UTF-8. With "permessage-deflate" the payload is the compressed one, or the one "as is" with the bit unset
(RFC 7692, 6.1). It is the only extension that there is, so none stands before or behind it that would get the message from it. [RFC 6455: 5.1/12; 5.5.1/8; 5.6/7; 6.1/1,
3, 4, 6, 9, 11, 17; 10.3/11, 14, 15; 10.7/8; RFC 7692: 5/50; 6/1; 6.1/1, 3, 4, 6 to 10, 13 to 15, 19, 20] -/
def Connection.send (own : Connection) (isText : Bool) (data : Bytes) : Option Step :=
  if own.state != .isOpen || isText && !data.validateUTF8 then none
  else
    let compressed := if own.choices.compresses then own.deflate.map fun (_, writes) => writes.compress data else none
    some { own, frames := framesOf own.choices.mostInFrame isText compressed.isSome (compressed.getD data) }

/-- A Ping, which "may serve either as a keepalive or as a means to verify that the remote endpoint is still responsive", at any time "after the connection is
established and before the connection is closed" (RFC 6455, 5.5.2), or a Pong that nobody asked for. None with more than 125 bytes. [RFC 6455: 5.5/6;
5.5.2/2, 6; 5.5.3/5] -/
def Connection.signal (own : Connection) (isPong : Bool) (data : Bytes) : Option Step :=
  if own.isClosed || own.hasSent || 125 < data.size then none
  else some { own, frames := [(if isPong then Opcode.pong else .ping).frame data] }

/-! ## Frames that come -/

/-- What is wrong with a frame by its head alone, for which nobody has to wait for its payload:

* it is masked: "A client MUST close a connection if it detects a masked frame. In this case, it MAY use the status code 1002" (RFC 6455, 5.1);
* a reserved bit is set for which no extension is there, or RSV1 on a frame that is not the first one of a message: "An endpoint MUST NOT set the "Per-Message
  Compressed" bit of control frames and non-first fragments of a data message. An endpoint receiving such a frame MUST _Fail the WebSocket Connection_"
  (RFC 7692, 6.1);
* its opcode is none that there is;
* a control frame has more than 125 bytes or is a fragment;
* a message begins in the middle of another one, or goes on where none has begun: "The fragments of one message MUST NOT be interleaved between the fragments
  of another message" (RFC 6455, 5.4);
* or the message would be larger than the client takes.

[RFC 6455: 5.1/7, 8; 5.2/13, 14, 17, 62 to 64; 5.4/10, 11, 17, 19, 28; 5.5/6; 10.4/1, 3; 10.7/1, 2; RFC 7692: 6.1/16, 17] -/
def Connection.wrong (own : Connection) (head : Head) : Option Code :=
  match Opcode.of? head.opcode with
  | none => some .protocol
  | some opcode =>
    let isFirst := opcode == .text || opcode == .binary
    if head.mask.isSome || head.rsv2 || head.rsv3 || head.rsv1 && !(own.deflate.isSome && isFirst) then some .protocol
    else if opcode.isControl then if 125 < head.length || !head.isFinal then some .protocol else none
    else if isFirst == own.message.isSome then some .protocol
    else if own.choices.mostMessage < (own.message.elim 0 (·.data.size)) + head.length then some .tooBig
    else none

/-- A message whose last frame is there. A compressed one is decompressed as a whole with what came before it, "subject to the constraints for the original data
type again" (RFC 7692, 6.1), and a text has to be UTF-8: 1007 where it is not, "data within a message that was not consistent with the type of the message"
(RFC 6455, 7.4.1). [RFC 6455: 5.6/6 to 11; 6.2/5 to 8; 8.1/1, 2; RFC 7692: 6/4 to 10; 6.1/21, 22; 6.2/1, 3, 4, 6, 8 to 12, 15 to 17] -/
def Connection.delivered (own : Connection) (whole : Begun) : Step :=
  let own := { own with message := none }
  let read : Except Code (Connection × Bytes) :=
    match whole.isCompressed, own.deflate with
    | true, some (reads, _) =>
      let found := Compression.Deflate.message whole.data { output := some own.choices.mostMessage } .standard reads own.window
      match found.ended with
      | .done => .ok ({ own with window := reads.next own.window found.output }, found.output)
      | .limit _ => .error .tooBig
      | _ => .error .inconsistent
    | _, _ => .ok (own, whole.data)
  match read with
  | .error why => own.fail why
  | .ok (own, data) =>
    if whole.isText && !data.validateUTF8 then own.fail .inconsistent else { own, events := [.message whole.isText data] }

/-- A frame (RFC 6455, 5.4, 5.5 and 6.2). "An endpoint MUST be capable of handling control frames in the middle of a fragmented message": they do nothing to it.

* A Ping gets a Pong with the same data, "unless it already received a Close frame", at once.
* A Close frame is answered with one that says the same, when the client has sent none: "the endpoint typically echos the status code it received".
* The data of a message come together in the order of its frames, and the next one behind the last is one of a new message.

[RFC 6455: 5.4/8, 12, 16, 20, 22; 5.5.1/1, 9, 11, 16; 5.5.2/1, 3, 4; 5.5.3/1, 3; 6.2/2 to 9] -/
def Connection.take (own : Connection) (frame : Frame) : Step :=
  match own.wrong { frame with length := frame.payload.size }, Opcode.of? frame.opcode with
  | some why, _ => own.fail why
  | none, none => own.fail .protocol
  | none, some .ping => { own, frames := if own.received.isSome then [] else [Opcode.pong.frame frame.payload] }
  | none, some .pong => { own, events := [.pong frame.payload] }
  | none, some .close =>
    match Close.read frame.payload with
    | .error () => own.fail .protocol
    | .ok close =>
      { own := { own with received := some close, hasSent := true, message := none, bytes := .empty }
        frames := if own.hasSent then [] else [Opcode.close.frame (Close.write close)] }
  | none, some opcode =>
    let begun := own.message.getD { isText := opcode == .text, isCompressed := frame.rsv1, data := .empty }
    let begun := { begun with data := begun.data ++ frame.payload }
    if frame.isFinal then own.delivered begun else { own := { own with message := some begun } }

/-- All frames that are there. Behind a Close frame "a peer discards any further data received" (see RFC 6455, 1.4), and so it does behind a mistake. -/
def Connection.takeAll : (fuel : Nat) → Connection → List Frame → List Event → Step
  | 0, own, frames, events => { own, frames, events }
  | fuel + 1, own, frames, events =>
    if own.isClosed || own.received.isSome then { own := { own with bytes := .empty }, frames, events }
    else
      let with' (step : Step) : Step := { step with frames := frames ++ step.frames, events := events ++ step.events }
      match Frame.read own.bytes with
      | .more none => { own, frames, events }
      | .more (some head) => match own.wrong head with
        | some why => with' (own.fail why)
        | none => { own, frames, events }
      | .wrong => with' (own.fail .protocol)
      | .frame frame rest =>
        let step := { own with bytes := rest }.take frame
        if step.ends then with' step else takeAll fuel step.own (frames ++ step.frames) (events ++ step.events)

/-- Bytes of the server: "Incoming data MUST be parsed as WebSocket frames" (RFC 6455, 6.2), wherever they are cut. A frame has two bytes at least.
[RFC 6455: 6.2/2; 10.7/1] -/
def Connection.receive (own : Connection) (bytes : Bytes) : Step :=
  if own.isClosed then { own }
  else
    let all := own.bytes ++ bytes
    let step := Connection.takeAll (all.size / 2 + 1) { own with bytes := all } [] []
    if own.choices.answersEveryPing then step
    else
      let isPong (frame : Frame) : Bool := frame.opcode == Opcode.pong.number
      { step with frames := (step.frames.foldr (fun frame (all : List Frame) =>
        if isPong frame && all.any isPong then all else frame :: all) []) }

/-! ## The bytes -/

/-- The bytes of frames, each masked with the next key: "a client MUST mask all frames that it sends to the server", whether over TLS or not (RFC 6455, 5.1),
and "[c]lients MUST choose a new masking key for each frame, using an algorithm that cannot be predicted by end applications that provide data" (RFC 6455,
10.3). Whoever runs this draws the keys, one for each frame, from a strong source of entropy, when the data are there and nothing of them can change any more.
None when there are fewer keys than frames, or one that has not four bytes. [RFC 6455: 5.1/2; 5.2/30, 40; 5.3/1, 4 to 6; 5.5.1/7; 6.1/13; 10.3/8, 11, 14, 15] -/
def Frame.writeAll : (keys : List Bytes) → List Frame → Option Bytes
  | _, [] => some .empty
  | [], _ :: _ => none
  | key :: keys, frame :: frames => do
    let first ← { frame with mask := some key }.write?
    let rest ← Frame.writeAll keys frames
    return first ++ rest

/-- spec 069 FR14, FR23: every frame that a client sends is masked, with the key that was drawn for it: whoever reads the bytes finds the first key at the first frame,
and the frames behind it in the rest. -/
theorem client_frames_masked {key : Bytes} {keys : List Bytes} {frame : Frame} {frames : List Frame} {bytes : Bytes}
    (h : Frame.writeAll (key :: keys) (frame :: frames) = some bytes) :
    ∃ rest, Frame.writeAll keys frames = some rest ∧ Frame.read bytes = .frame { frame with mask := some key } rest := by
  simp only [Frame.writeAll, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨first, wrote, rest, all, rfl⟩ := h
  exact ⟨rest, all, read_write wrote rest⟩

/-! ## From the first byte on -/

/-- A client, from its request on. -/
inductive Client where
  /-- The request has gone out: "the client MUST wait for a response from the server before sending any further data" (RFC 6455, 4.1). -/
  | connecting (offer : Offer) (choices : Choices) (http : Http1.Connection)
  | connected (own : Connection)
  | over
deriving Repr

def Client.state : Client → State
  | .connecting .. => .connecting
  | .connected own => own.state
  | .over => .closed

/-- A client with the bytes of its request. None when it may not ask so. [RFC 6455: 4.1/2, 7, 40, 83] -/
def Client.start (offer : Offer) (choices : Choices := {}) : Option (Client × Bytes) := do
  let asked ← offer.request
  let (http, bytes) := ({} : Http1.Connection).send asked
  return (.connecting offer choices http, bytes)

/-- What follows for a client. -/
structure ClientStep where
  own : Client
  frames : List Frame := []
  events : List Event := []
  ends : Bool := false
deriving Repr

def Step.client (own : Step) (before : List Event := []) : ClientStep :=
  { own := if own.own.isClosed then .over else .connected own.own, frames := own.frames, events := before ++ own.events, ends := own.ends }

/-- No connection came of it: "If the WebSocket connection could not be established, it is also said that _The WebSocket Connection is Closed_, but not
_cleanly_" (RFC 6455, 7.1.4). Nothing is sent, for the other side is none of WebSocket: "An endpoint MAY omit sending a Close frame if it believes the other side
is unlikely to be able to receive and process the Close frame" (RFC 6455, 7.1.7). [RFC 6455: 4.1/34, 37; 7.1.4/3; 7.1.7/5] -/
def refused (why : Refusal) (ends : Bool) : ClientStep :=
  { own := .over, events := [.refused why, .closed noClose .empty false], ends }

/-- What follows from an answer, and from the bytes that are behind it already. A client that cannot do without "permessage-deflate" and did not get it "starts the closing
handshake with close code 1010" (RFC 7692, 5.1), and "[t]he list of extensions that are needed SHOULD appear in the /reason/ part" (RFC 6455, 7.4.1).
[RFC 6455: 4.1/99, 101; 7.4.1/26 to 28; RFC 7692: 5/48, 49; 5.1/12] -/
def Client.answered (offer : Offer) (choices : Choices) (said : Except Refusal Opened) (rest : Bytes := .empty) : ClientStep :=
  match said with
  | .error why => refused why true
  | .ok opened =>
    let own : Connection := { choices, deflate := opened.deflate }
    if offer.needsDeflate && opened.deflate.isNone then
      let why : Close := { code := Code.missingExtension.number, reason := Compression.Gen.Deflate.Messages.extension.toUTF8 }
      ((own.close (some why)).getD { own }).client [.opened opened]
    else (own.receive rest).client [.opened opened]

/-- Bytes of the server. Before the connection is established they are a response of HTTP; behind one with 101 that is right they are frames.
[RFC 6455: 4.1/84, 86, 99, 101] -/
def Client.receive (own : Client) (bytes : Bytes) : ClientStep :=
  match own with
  | .over => { own }
  | .connected own => (own.receive bytes).client
  | .connecting offer choices http =>
    let (http, events) := http.received bytes
    let found : Option (Except Refusal Opened × Bytes) := events.findSome? fun
      | .switched head rest => some (offer.answered head.status head.headers, rest)
      | .final _ | .response _ | .failed _ | .tunnel .. | .unanswered _ => some (.error .http, .empty)
      | _ => none
    match found with
    | none => { own := .connecting offer choices http }
    | some (said, rest) => Client.answered offer choices said rest

/-- The server has closed the connection, or it was lost. [RFC 6455: 4.1/34; 7.2.1/3] -/
def Client.ended : Client → ClientStep
  | .over => { own := .over }
  | .connected own => own.ended.client
  | .connecting .. => refused .http false

end Net.WebSocket
