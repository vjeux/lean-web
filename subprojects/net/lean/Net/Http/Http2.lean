import Net.Gen.Packets.Http2
import Net.Gen.Registries.Http2
import Net.Http.Client
import Net.Http.Http1

/-!
# HTTP/2: settings, streams and messages

What RFC 9113 says beside its frames (`Net.Http2.Frame`): the settings of each side, the states of a stream with the frames that
each allows, the errors, how a message of HTTP is a list of fields and some data, and what TLS has to be like. The connection
that puts them together is in `Net.Http.Http2Connection`.
-/

namespace Net.Http2

open Net.Http

/-! ## Errors -/

/-- An error of one side, with its code (RFC 9113, 5.4): "An error condition that renders the entire connection unusable is a
connection error. An error in an individual stream is a stream error." -/
inductive Failure where
  /-- The connection ends: "An endpoint that encounters a connection error SHOULD first send a GOAWAY frame (Section 6.8) with
  the stream identifier of the last stream that it successfully received from its peer. […] After sending the GOAWAY frame for
  an error condition, the endpoint MUST close the TCP connection" (RFC 9113, 5.4.1). -/
  | connection (code : Nat)
  /-- The stream ends: "An endpoint that detects a stream error sends a RST_STREAM frame (Section 6.4) that contains the stream
  identifier of the stream where the error occurred. The RST_STREAM frame includes an error code that indicates the type of
  error" (RFC 9113, 5.4.2). -/
  | stream (id code : Nat)
deriving DecidableEq, Repr

/-- The code that a received one counts as: "Unknown or unsupported error codes MUST NOT trigger any special behavior. These MAY
be treated by an implementation as being equivalent to INTERNAL_ERROR" (RFC 9113, 7). -/
def knownCode (code : Nat) : Nat :=
  if code ≤ ErrorCode.HTTP_1_1_REQUIRED then code else ErrorCode.INTERNAL_ERROR

/-! ## Settings -/

/-- What one side has said of itself in `SETTINGS`: "Settings are not negotiated; they describe characteristics of the sending
peer, which are used by the receiving peer" (RFC 9113, 6.5). Each has its value from before anybody said something. -/
structure Settings where
  /-- "the maximum size of the compression table used to decode field blocks, in units of octets" (RFC 9113, 6.5.2). -/
  headerTableSize : Nat := 4096
  /-- "This setting can be used to enable or disable server push. […] For a client, this value indicates that it is willing to
  receive PUSH_PROMISE frames. For a server, this initial value has no effect, and is equivalent to the value 0" (RFC 9113,
  6.5.2). -/
  enablePush : Bool := true
  /-- "the maximum number of concurrent streams that the sender will allow. This limit is directional: it applies to the number
  of streams that the sender permits the receiver to create. Initially, there is no limit to this value" (RFC 9113, 6.5.2). 0 is
  a number like others. -/
  maxConcurrentStreams : Option Nat := none
  /-- "the sender's initial window size (in units of octets) for stream-level flow control" (RFC 9113, 6.5.2). -/
  initialWindowSize : Nat := 65535
  /-- "the size of the largest frame payload that the sender is willing to receive, in units of octets" (RFC 9113, 6.5.2). -/
  maxFrameSize : Nat := 16384
  /-- "This advisory setting informs a peer of the maximum field section size that the sender is prepared to accept" (RFC 9113,
  6.5.2). -/
  maxHeaderListSize : Option Nat := none
  /-- Whether a client may use the extended `CONNECT` (RFC 8441, 3). -/
  enableConnectProtocol : Bool := false
  /-- Whether the priorities of RFC 7540 mean nothing to who sent it (RFC 9218, 2.1). -/
  noPriorities : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- How many streams of the peer one should allow at least: "It is recommended that this value be no smaller than 100, so as to
not unnecessarily limit parallelism" (RFC 9113, 6.5.2). -/
def advisedStreams : Nat := 100

/-- With one setting: "Each parameter in a SETTINGS frame replaces any existing value for that parameter" (RFC 9113, 6.5).
Values that are not allowed are errors of the connection (RFC 9113, 6.5.2):

* of `ENABLE_PUSH`, "[a]ny value other than 0 or 1", and 1 from a server: "A client MUST treat receipt of a SETTINGS frame with
  SETTINGS_ENABLE_PUSH set to 1 as a connection error (Section 5.4.1) of type PROTOCOL_ERROR";
* of `INITIAL_WINDOW_SIZE`, "[v]alues above the maximum flow-control window size of 2^31-1", which are of type
  FLOW_CONTROL_ERROR;
* of `MAX_FRAME_SIZE`, those that are not "between this initial value and the maximum allowed frame size (2^24-1 or 16,777,215
  octets), inclusive";
* of `ENABLE_CONNECT_PROTOCOL` (RFC 8441, 3) and `NO_RFC7540_PRIORITIES` (RFC 9218, 2.1) others than 0 or 1.

"An endpoint that receives a SETTINGS frame with any unknown or unsupported identifier MUST ignore that setting." -/
def Settings.apply (isFromServer : Bool) (own : Settings) (setting : Setting) : Except Nat Settings :=
  let value := setting.value
  let id := setting.identifier
  let flag (to : Bool → Settings) : Except Nat Settings := if 1 < value then .error ErrorCode.PROTOCOL_ERROR
    else .ok (to (value = 1))
  if id = SettingId.HEADER_TABLE_SIZE then .ok { own with headerTableSize := value }
  else if id = SettingId.ENABLE_PUSH then
    if isFromServer && value = 1 then .error ErrorCode.PROTOCOL_ERROR else flag fun enablePush => { own with enablePush }
  else if id = SettingId.MAX_CONCURRENT_STREAMS then .ok { own with maxConcurrentStreams := some value }
  else if id = SettingId.INITIAL_WINDOW_SIZE then
    if 2 ^ 31 - 1 < value then .error ErrorCode.FLOW_CONTROL_ERROR else .ok { own with initialWindowSize := value }
  else if id = SettingId.MAX_FRAME_SIZE then
    if value < 2 ^ 14 || 2 ^ 24 - 1 < value then .error ErrorCode.PROTOCOL_ERROR else .ok { own with maxFrameSize := value }
  else if id = SettingId.MAX_HEADER_LIST_SIZE then .ok { own with maxHeaderListSize := some value }
  else if id = SettingId.ENABLE_CONNECT_PROTOCOL then flag fun enableConnectProtocol => { own with enableConnectProtocol }
  else if id = SettingId.NO_RFC7540_PRIORITIES then flag fun noPriorities => { own with noPriorities }
  else .ok own

/-- With all of a frame: "The values in the SETTINGS frame MUST be processed in the order they appear, with no other frame
processing between values" (RFC 9113, 6.5.3), so the last one of a setting counts. -/
def Settings.applyAll (isFromServer : Bool) (own : Settings) (all : List Setting) : Except Nat Settings :=
  all.foldlM (Settings.apply isFromServer) own

/-! ## The states of a stream -/

/-- "The lifecycle of a stream is shown in Figure 2" (RFC 9113, 5.1). -/
inductive State where
  /-- "All streams start in the "idle" state." -/
  | idle
  /-- "one that has been promised by sending a PUSH_PROMISE frame". -/
  | reservedLocal
  /-- One that "has been reserved by a remote peer". -/
  | reservedRemote
  /-- "may be used by both peers to send frames of any type". -/
  | «open»
  /-- "cannot be used for sending frames other than WINDOW_UPDATE, PRIORITY, and RST_STREAM". -/
  | halfClosedLocal
  /-- "no longer being used by the peer to send frames". -/
  | halfClosedRemote
  /-- "the terminal state". -/
  | closed
deriving DecidableEq, Repr, Inhabited

/-- What moves a stream to another state: a frame that one sends or receives, and apart from it the flag for the end: "the
END_STREAM flag is processed as a separate event to the frame that bears it; a HEADERS frame with the END_STREAM flag set can
cause two state transitions". A CONTINUATION is a part of the frame that it follows (RFC 9113, 5.1). -/
inductive Move where
  | sendHeaders | receiveHeaders | sendPromise | receivePromise | sendEnd | receiveEnd | sendReset | receiveReset
deriving DecidableEq, Repr

/-- The state behind such a move, or that the state does not allow it. This is Figure 2 of RFC 9113, 5.1:

* "Sending a HEADERS frame as a client, or receiving a HEADERS frame as a server, causes the stream to become "open"."
* A promise reserves an idle stream, which "transitions to "reserved (local)"" for who sent it, and to "reserved (remote)" for
  who received it.
* From `reserved (local)`, "[t]he endpoint can send a HEADERS frame. This causes the stream to open in a "half-closed (remote)"
  state"; from `reserved (remote)`, "[r]eceiving a HEADERS frame causes the stream to transition to "half-closed (local)"".
* "An endpoint sending an END_STREAM flag causes the stream state to become "half-closed (local)"; an endpoint receiving an
  END_STREAM flag causes the stream state to become "half-closed (remote)"", and the other one closes it: "A stream enters the
  "closed" state after an endpoint both sends and receives a frame with an END_STREAM flag set."
* "A stream also enters the "closed" state after an endpoint either sends or receives a RST_STREAM frame", but for one that is
  idle (RFC 9113, 6.4). -/
def State.after : State → Move → Option State
  | .idle, .sendHeaders | .idle, .receiveHeaders => some .open
  | .idle, .sendPromise => some .reservedLocal
  | .idle, .receivePromise => some .reservedRemote
  | .idle, _ | .closed, _ => none
  | _, .sendReset | _, .receiveReset => some .closed
  | .reservedLocal, .sendHeaders => some .halfClosedRemote
  | .reservedRemote, .receiveHeaders => some .halfClosedLocal
  | .open, .sendHeaders | .open, .receiveHeaders => some .open
  | .open, .sendEnd => some .halfClosedLocal
  | .open, .receiveEnd => some .halfClosedRemote
  | .halfClosedLocal, .receiveHeaders => some .halfClosedLocal
  | .halfClosedLocal, .receiveEnd => some .closed
  | .halfClosedRemote, .sendHeaders => some .halfClosedRemote
  | .halfClosedRemote, .sendEnd => some .closed
  | _, _ => none

/-- Whether a frame may be sent on a stream in this state (RFC 9113, 5.1; RFC 9113, 6.1 to 6.6). `PRIORITY` always may: "Note
that PRIORITY can be sent and received in any stream state." Those that are for the connection are no matter of a state, and
those of an extension neither: "Receipt of frames for which the semantics are unknown cannot be treated as an error". `isClient`
says who sends, for "PUSH_PROMISE frames MUST NOT be sent by the client" (RFC 9113, 8.4.1). -/
def State.canSend (isClient : Bool) (state : State) : Frame → Bool
  | .priority _ | .settings _ | .ping _ | .goaway _ | .priority_update _ | .unknown _ => true
  | .data _ => (state matches .open | .halfClosedRemote)
  | .headers _ => (state matches .idle | .reservedLocal | .open | .halfClosedRemote)
  | .continuation _ => (state matches .open | .halfClosedLocal | .halfClosedRemote | .reservedLocal | .closed)
  | .push_promise _ => !isClient && (state matches .open | .halfClosedRemote)
  | .rst_stream _ => !(state matches .idle | .closed)
  | .window_update _ => (state matches .reservedRemote | .open | .halfClosedLocal | .halfClosedRemote)

/-- How a stream was closed, for what still comes on it. -/
inductive Closed where
  /-- We reset it, and the peer may not know that yet. -/
  | byUs
  /-- The peer reset it: "After receiving a RST_STREAM on a stream, the receiver MUST NOT send additional frames for that
  stream, except for PRIORITY" (RFC 9113, 6.4). -/
  | byPeer
  /-- Both have ended it, or nobody has used it (RFC 9113, 5.1.1). -/
  | inOrder
deriving DecidableEq, Repr

/-- What becomes of a frame on a stream. -/
inductive Taken where
  /-- It does what it says. -/
  | yes
  /-- It is dropped, but for what it does to the connection: "An endpoint MUST minimally process and then discard any frames it
  receives in this state. This means updating header compression state for HEADERS and PUSH_PROMISE frames. […] Additionally,
  the content of DATA frames counts toward the connection flow-control window" (RFC 9113, 5.1). -/
  | dropped
  | failed (why : Failure)
deriving DecidableEq, Repr

/-- What becomes of a frame that comes on a stream in this state (RFC 9113, 5.1):

* `idle`: "Receiving any frame other than HEADERS or PRIORITY on a stream in this state MUST be treated as a connection error
  (Section 5.4.1) of type PROTOCOL_ERROR. If this stream is initiated by the server, as described in Section 5.1.1, then
  receiving a HEADERS frame MUST also be treated as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." A client gets no
  `HEADERS` on a stream that it has not opened either: that is "an unexpected stream identifier" (RFC 9113, 5.1.1). `isClient`
  says who receives.
* `reserved (local)`: "Receiving any type of frame other than RST_STREAM, PRIORITY, or WINDOW_UPDATE", and `reserved (remote)`:
  "any type of frame other than HEADERS, RST_STREAM, or PRIORITY", are errors of the connection too.
* `half-closed (remote)`: "If an endpoint receives additional frames, other than WINDOW_UPDATE, PRIORITY, or RST_STREAM, for a
  stream that is in this state, it MUST respond with a stream error (Section 5.4.2) of type STREAM_CLOSED."
* `closed`: what comes behind our own reset is dropped; else data are a stream error STREAM_CLOSED (RFC 9113, 6.1), and "[a]n
  endpoint MAY treat receipt of any other type of frame on a closed stream as a connection error (Section 5.4.1) of type
  STREAM_CLOSED". So are data behind a reset of the peer, for that stream must not get a RST_STREAM (RFC 9113, 6.4). A
  WINDOW_UPDATE or RST_STREAM can come late.
* A `PUSH_PROMISE` needs a stream that is open or half-closed (local), or one that we have reset, and one that who receives it
  has opened: "PUSH_PROMISE frames MUST only be sent on a peer-initiated stream" (RFC 9113, 6.6), for "[p]romised requests are
  always associated with an explicit request from the client" (RFC 9113, 8.4.1). -/
def State.receive (isClient : Bool) (state : State) (closed : Closed) (id : Nat) (frame : Frame) : Taken :=
  let protocol := Taken.failed (.connection ErrorCode.PROTOCOL_ERROR)
  let isOurs := (id % 2 = 1) == isClient
  match state, frame with
  | _, .priority _ | _, .unknown _ => .yes
  | _, .push_promise _ =>
    if isOurs && (state matches .open | .halfClosedLocal || state = .closed && closed = .byUs) then .yes else protocol
  | .idle, .headers _ => if isClient then protocol else .yes
  | .idle, _ => protocol
  | .reservedLocal, .rst_stream _ | .reservedLocal, .window_update _ => .yes
  | .reservedLocal, _ => protocol
  | .reservedRemote, .headers _ | .reservedRemote, .rst_stream _ => .yes
  | .reservedRemote, _ => protocol
  | .halfClosedRemote, .rst_stream _ | .halfClosedRemote, .window_update _ => .yes
  | .halfClosedRemote, _ => .failed (.stream id ErrorCode.STREAM_CLOSED)
  | .closed, .rst_stream _ | .closed, .window_update _ => .dropped
  | .closed, .data _ => match closed with
    | .byUs => .dropped
    | .inOrder => .failed (.stream id ErrorCode.STREAM_CLOSED)
    | .byPeer => .failed (.connection ErrorCode.STREAM_CLOSED)
  | .closed, _ => if closed = .byUs then .dropped else .failed (.connection ErrorCode.STREAM_CLOSED)
  | .open, _ | .halfClosedLocal, _ => .yes

/-! ## Frames as bytes -/

/-- The bytes that a client begins with: "the connection preface starts with the string "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"",
which is 0x505249202a20485454502f322e300d0a0d0a534d0d0a0d0a (RFC 9113, 3.4). A `SETTINGS` follows it. -/
def preface : Bytes :=
  "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8

/-- Whether a frame that is wrong ends the connection: "A frame size error in a frame that could alter the state of the entire
connection MUST be treated as a connection error (Section 5.4.1); this includes any frame carrying a field block (Section 4.3)
(that is, HEADERS, PUSH_PROMISE, and CONTINUATION), a SETTINGS frame, and any frame with a stream identifier of 0" (RFC 9113,
4.2). -/
def altersConnection (type id : Nat) : Bool :=
  id = 0 || [0x01, 0x04, 0x05, 0x09].contains type

/-- Whether a frame of this type is for the connection, on stream 0, or for a stream, on any other one: another place for it is
an error PROTOCOL_ERROR of the connection (RFC 9113, 6.1 to 6.8 and 6.10; RFC 9218, 7.1). `WINDOW_UPDATE` and those of an
extension can be on both. -/
def isInPlace (type id : Nat) : Bool :=
  if [0x04, 0x06, 0x07, 0x10].contains type then id = 0
  else if [0x00, 0x01, 0x02, 0x03, 0x05, 0x09].contains type then id != 0
  else true

/-- How many bytes a frame has to have at least for what it must contain: with the flag for padding a byte for its length, and
with that for a priority five more in `HEADERS` (RFC 9113, 6.1, 6.2 and 6.6). -/
def leastLength (type flags : Nat) : Nat :=
  let padding := (flags.testBit 3).toNat
  match type with
  | 0x00 => padding
  | 0x01 => padding + if flags.testBit 5 then 5 else 0
  | 0x05 => padding + 4
  | 0x07 => 8
  | 0x10 => 4
  | _ => 0

/-- What is wrong with a frame by its first nine bytes (RFC 9113, 4.2 and 6). First that it is on a stream where its type can't
be (`isInPlace`), which ends the connection whatever its length is. Then its length: "An endpoint MUST send an error code of
FRAME_SIZE_ERROR if a frame exceeds the size defined in SETTINGS_MAX_FRAME_SIZE, exceeds any limit defined for the frame type,
or is too small to contain mandatory frame data." It is 5 for `PRIORITY`, where another one is an error of the stream (RFC 9113,
6.3); 4 for `RST_STREAM` (RFC 9113, 6.4) and `WINDOW_UPDATE` (RFC 9113, 6.9) and 8 for `PING` (RFC 9113, 6.7), where another one
is an error of the connection, also one that is larger than what we take, `most`; a multiple of 6 for `SETTINGS`, and 0 for its
acknowledgment (RFC 9113, 6.5). Whether the stream can have an error of its own is for its state to say
(`Connection.receive`). -/
def headerFailure? (most length type flags id : Nat) : Option Failure :=
  let size := if altersConnection type id then Failure.connection ErrorCode.FRAME_SIZE_ERROR
    else .stream id ErrorCode.FRAME_SIZE_ERROR
  let exactly (n : Nat) (why : Failure) : Option Failure := if length = n then none else some why
  if !isInPlace type id then some (.connection ErrorCode.PROTOCOL_ERROR)
  else match type with
    | 0x02 => exactly 5 (.stream id ErrorCode.FRAME_SIZE_ERROR)
    | 0x03 | 0x06 | 0x08 => exactly (if type = 0x06 then 8 else 4) (.connection ErrorCode.FRAME_SIZE_ERROR)
    | _ =>
      let isWrong := match type with
        | 0x04 => length % 6 != 0 || flags.testBit 0 && length != 0
        | _ => length < leastLength type flags
      if most < length || isWrong then some size else none

/-- The nine bytes before each frame, without what is reserved (RFC 9113, 4.1). -/
structure FrameStart where
  length : Nat
  type : Nat
  flags : Nat
  id : Nat
deriving DecidableEq, Repr

/-- What some bytes begin with, when nine of them are there. -/
def FrameStart.read? (bytes : Bytes) : Option FrameStart :=
  if bytes.size < 9 then none
  else
    let at_ (i : Nat) := (bytes[i]?.getD 0).toNat
    some { length := at_ 0 * 65536 + at_ 1 * 256 + at_ 2, type := at_ 3, flags := at_ 4, id :=
           (at_ 5 % 128) * 16777216 + at_ 6 * 65536 + at_ 7 * 256 + at_ 8 }

/-- A frame that is there, or what is wrong with it and its first nine bytes. -/
abbrev Received := Except (Failure × FrameStart) Frame

/-- The frame that some bytes begin with, and how many bytes it has: "All frames begin with a fixed 9-octet header followed by a
variable-length frame payload" (RFC 9113, 4.1). `none` when there are not enough. What is left to be wrong when the first bytes
are right is padding that is as long as the payload or longer: "the recipient MUST treat this as a connection error (Section
5.4.1) of type PROTOCOL_ERROR" (RFC 9113, 6.1, 6.2 and 6.6). -/
def readFrame (most : Nat) (bytes : Bytes) : Option (Received × Nat) := do
  let start ← FrameStart.read? bytes
  match headerFailure? most start.length start.type start.flags start.id with
  | some why => return (.error (why, start), 9 + start.length)
  | none =>
    if bytes.size < 9 + start.length then none
    else match Frame.codec.read (bytes.extract 0 (9 + start.length)) 0 with
      | .ok (frame, next) => return (.ok frame, next)
      | .error _ => return (.error (.connection ErrorCode.PROTOCOL_ERROR, start), 9 + start.length)

/-- Frames as bytes, one behind the other; `none` when one of them can't be written. -/
def writeFrames (all : List Frame) : Option Bytes :=
  (all.mapM fun frame => (Frame.codec.write frame).toOption).map (join .empty)

/-- How long the payload of a frame of data is, with its padding: "The entire DATA frame payload is included in flow control,
including the Pad Length and Padding fields if present" (RFC 9113, 6.1). The nine bytes before it are not counted (RFC 9113,
6.9.1). -/
def DataFrame.payload (own : DataFrame) : Nat :=
  own.data.size + own.padding.size + own.pad_length.isSome.toNat

/-! ## Fields of a message -/

/-- What can be wrong with a message: "A malformed request or response is one that is an otherwise valid sequence of HTTP/2
frames but is invalid due to the presence of extraneous frames, prohibited fields or pseudo-header fields, the absence of
mandatory pseudo-header fields, the inclusion of uppercase field names, or invalid field names and/or values" (RFC 9113, 8.1.1).
All of them are a stream error PROTOCOL_ERROR: "Clients MUST NOT accept a malformed response." -/
inductive Malformed where
  | frame | name | value | pseudo | connection | length
deriving DecidableEq, Repr

/-- Whether a name can be one of a field: "A field name MUST NOT contain characters in the ranges 0x00-0x20, 0x41-0x5a, or
0x7f-0xff (all ranges inclusive)", and but for a colon in front of a pseudo-header field "field names MUST NOT include a colon"
(RFC 9113, 8.2.1). `isStrict` asks for a token, as an implementation should. -/
def isName (isStrict : Bool) (own : Bytes) : Bool :=
  let inside := if own.toList.head? == some 0x3a then own.toList.drop 1 else own.toList
  !inside.isEmpty && inside.all fun b => 0x20 < b && b < 0x7f && !(0x41 ≤ b && b ≤ 0x5a) && b != 0x3a &&
    (!isStrict || isTchar b)

/-- Whether a value can be one of a field: "A field value MUST NOT contain the zero value (ASCII NUL, 0x00), line feed (ASCII
LF, 0x0a), or carriage return (ASCII CR, 0x0d) at any position. A field value MUST NOT start or end with an ASCII whitespace
character" (RFC 9113, 8.2.1). `isStrict` allows only what RFC 9110, 5.5 does. -/
def isValue (isStrict : Bool) (own : Bytes) : Bool :=
  own.toList.all (fun b => b != 0 && b != 0x0a && b != 0x0d) && !own.toList.head?.any isBlank &&
    !own.toList.getLast?.any isBlank && (!isStrict || Http.isValue own)

/-- Whether a field is one of a connection of HTTP/1.1: "This includes the Connection header field and those listed as having
connection-specific semantics in Section 7.6.1 of [HTTP] (that is, Proxy-Connection, Keep-Alive, Transfer-Encoding, and
Upgrade)" (RFC 9113, 8.2.2). "The only exception to this is the TE header field, which MAY be present in an HTTP/2 request; when
it is, it MUST NOT contain any value other than "trailers"." -/
def isOfConnection (isRequest : Bool) (own : Field) : Bool :=
  ["connection", "proxy-connection", "keep-alive", "transfer-encoding", "upgrade"].any (sameName own.name ·.toUTF8) ||
    sameName own.name "te".toUTF8 && !(isRequest && lower own.value == "trailers".toUTF8)

/-- Fields as they may be sent: "Field names MUST be converted to lowercase when constructing an HTTP/2 message" (RFC 9113,
8.2), without those of a connection of HTTP/1.1, for "[a]n endpoint MUST NOT generate an HTTP/2 message containing
connection-specific header fields" (RFC 9113, 8.2.2). -/
def sentFields (isRequest : Bool) (all : Fields) : Fields :=
  (all.filter fun own => !isOfConnection isRequest own).map fun own => { own with name := lower own.name }



/-- Whether a field gives a part of what a message is about: "HTTP/2 uses special pseudo-header fields beginning with a ':'
character (ASCII 0x3a) to convey message control data" (RFC 9113, 8.3). -/
def isPseudo (own : Field) : Bool :=
  own.name.toList.head? == some 0x3a

/-- The pseudo-header fields of a list and the others, when each may be there (RFC 9113, 8.3): only those that are `known` for
this kind of message, each once, and all of them before the others. -/
def splitFields (known : List String) (isRequest isStrict : Bool) (all : Fields) : Except Malformed (Fields × Fields) := do
  let (pseudo, others) := all.span isPseudo
  if !all.all (fun own => isName isStrict own.name) then throw .name
  if !all.all (fun own => isValue isStrict own.value) then throw .value
  if others.any isPseudo then throw .pseudo
  let names := pseudo.map (·.name)
  if !names.all (fun name => known.any (·.toUTF8 == name)) || !isOnce names then throw .pseudo
  if others.any (isOfConnection isRequest) then throw .connection
  return (pseudo, others)
where
  isOnce : List Bytes → Bool
    | [] => true
    | a :: more => !more.contains a && isOnce more

/-- `Cookie` in one line: "If there are multiple Cookie header fields after decompression, these MUST be concatenated into a
single octet string using the two-octet delimiter of 0x3b, 0x20 (the ASCII string "; ")" (RFC 9113, 8.2.3). -/
def joinCookies (all : Fields) : Fields :=
  let isCookie (own : Field) := sameName own.name "cookie".toUTF8
  match all.filter isCookie with
  | [] | [_] => all
  | first :: more =>
    let whole := { first with value := join "; ".toUTF8 ((first :: more).map (·.value)) }
    let (before, behind) := all.span fun own => !isCookie own
    before ++ [whole] ++ behind.filter fun own => !isCookie own

/-- `Cookie` with each pair in a line of its own: "To allow for better compression efficiency, the Cookie header field MAY be
split into separate header fields, each with one or more cookie-pairs" (RFC 9113, 8.2.3). -/
def splitCookies (all : Fields) : Fields :=
  all.flatMap fun own =>
    if sameName own.name "cookie".toUTF8 then
      ((parts own.value).filter (·.size != 0)).map fun value => { own with value }
    else [own]

/-! ## Requests -/

/-- What a request is about, and its fields (RFC 9113, 8.3.1). -/
structure Head where
  method : Bytes
  scheme : Option Bytes := none
  authority : Option Bytes := none
  path : Option Bytes := none
  /-- The protocol of the tunnel that an extended `CONNECT` asks for: "A new pseudo-header field :protocol MAY be included on
  request HEADERS indicating the desired protocol to be spoken on the tunnel created by CONNECT" (RFC 8441, 4). -/
  protocol : Option Bytes := none
  headers : Fields := []
deriving DecidableEq, Repr

/-- The names of the pseudo-header fields of a request, in the order in which RFC 9113 names them. In which order a client
writes them is its choice. -/
def requestNames : List String :=
  [":method", ":scheme", ":authority", ":path", ":protocol"]

/-- What a request for an address has (RFC 9113, 8.3.1):

* `:method`, `:scheme` ("The scheme is taken from the target URI") and `:path`, which "includes the path and query parts of the
  target URI": ""http" or "https" URIs that do not contain a path component MUST include a value of '/'". The exception is "an
  OPTIONS request for an "http" or "https" URI that does not include a path component; these MUST include a ":path"
  pseudo-header field with a value of '*'", whatever else the URI has, and so has one for the whole server, `isServer`;
* `:authority`, "unless there is no authority information to convey", and never "the deprecated userinfo subcomponent". `Host`
  is not sent beside it, so that they cannot differ;
* for `CONNECT` only `:method` and "the host and port to connect to" in `:authority`: "The ":scheme" and ":path" pseudo-header
  fields MUST be omitted" (RFC 9113, 8.5). With a `:protocol` it has all of them, and `:authority` is that of the address (RFC
  8441, 4).

The fields are those that may be sent (`sentFields`). A `:protocol` is only for `CONNECT`: it says "the desired protocol to be
spoken on the tunnel created by CONNECT" (RFC 8441, 4). -/
def Head.of (method : Bytes) (uri : Uri) (isServer : Bool) (headers : Fields) (protocol : Option Bytes := none) : Option Head :=
  do
  -- "Endpoints MUST NOT generate pseudo-header fields other than those defined in this document" (RFC 9113, 8.3).
  guard (!headers.any isPseudo && (protocol.isNone || method == "CONNECT".toUTF8))
  let headers := (sentFields true headers).without ["host"]
  if method == "CONNECT".toUTF8 && protocol.isNone then
    let .authority host port ← targetFor method uri true false | none
    return { method, authority := some (Target.authority host port).write, headers }
  let path := if method == "OPTIONS".toUTF8 && (isServer || uri.path.size = 0) then "*".toUTF8
    else (if uri.path.size = 0 then "/".toUTF8 else uri.path) ++ uri.query.elim .empty ("?".toUTF8 ++ ·)
  return { method, scheme := some (← uri.scheme), authority := uri.authority.map withoutUserinfo, path := some path, protocol,
           headers }

/-- The list of fields that a request is, its pseudo-header fields in this order and before all others (RFC 9113, 8.3).
"Individual HTTP/2 requests do not carry an explicit indicator of protocol version. All HTTP/2 requests implicitly have a
protocol version of "2.0"" (RFC 9113, 8.3.1). -/
def Head.fields (own : Head) (order : List String := requestNames) : Fields :=
  let value? : String → Option Bytes
    | ":method" => some own.method
    | ":scheme" => own.scheme
    | ":authority" => own.authority
    | ":path" => own.path
    | ":protocol" => own.protocol
    | _ => none
  (order.filterMap fun name => (value? name).map fun value => { name := name.toUTF8, value }) ++ own.headers

/-- Whether an authority is one that a tunnel can lead to: "The ":authority" pseudo-header field contains the host and port to
connect to (equivalent to the authority-form of the request-target of CONNECT requests […])" (RFC 9113, 8.5), and both are
there: "There is no default port" (RFC 9110, 9.3.6), and a port has 16 bits and is not 0, as in HTTP/1.1 (`isTarget`). -/
def isTunnelTarget (own : Bytes) : Bool :=
  let parts := Authority.parse own
  (Grammar.Http1.authority_form.find own).isSome && parts.host.size != 0 &&
    (parts.port.bind decimal?).any fun port => 0 < port && port < 2 ^ 16

/-- The request that a list of fields is: "All HTTP/2 requests MUST include exactly one valid value for the ":method",
":scheme", and ":path" pseudo-header fields, unless they are CONNECT requests" (RFC 9113, 8.3.1). An extended `CONNECT` has all
of them (RFC 8441, 4). What stands in them has the form that its grammar asks for, for one "MUST treat a request or response
that contains undefined or invalid pseudo-header fields as malformed" (RFC 9113, 8.3): a scheme, and for `http` and `https` a
host that is not empty (RFC 9110, 4.2.1 and 4.2.2) with its port and a path that is not empty either, with its query. A plain
`CONNECT` has a host and a port, and nothing else of these: one "that does not conform to these restrictions is malformed" (RFC
9113, 8.5). The name of a protocol is a token, as in `Upgrade` (RFC 8441, 4). A path and a query can have a few characters of the URL
Standard that the grammar does not have (`isOriginForm`; spec 069 DEC-17). -/
def Head.parse (isStrict : Bool) (all : Fields) : Except Malformed Head := do
  let (pseudo, others) ← splitFields requestNames true isStrict all
  let value? (name : String) := pseudo.value? name
  let some method := value? ":method" | throw .pseudo
  let own : Head :=
    { method, scheme := value? ":scheme", authority := value? ":authority", path := value? ":path", protocol :=
      value? ":protocol", headers := joinCookies others }
  if !isToken method then throw .pseudo
  if method == "CONNECT".toUTF8 && own.protocol.isNone then
    if own.scheme.isSome || own.path.isSome || !own.authority.any isTunnelTarget then throw .pseudo
  else
    let some scheme := own.scheme | throw .pseudo
    let some path := own.path | throw .pseudo
    if (Grammar.Uri.scheme.find scheme).isNone then throw .pseudo
    if own.protocol.any fun name => method != "CONNECT".toUTF8 || !isToken name then throw .pseudo
    let isAsterisk := path == "*".toUTF8 && method == "OPTIONS".toUTF8
    let isHost (own : Bytes) : Bool := (Authority.parse own).host.size != 0 && (Grammar.Http.Host.find own).isSome
    if (defaultPort scheme).isSome && !((isAsterisk || isOriginForm path) && own.authority.all isHost) then throw .pseudo
  return own

/-- Whether no field stands there twice whose value is no list (`Http1.isOnceEach`), but for `Cookie`, which can have several
lines in HTTP/2 (RFC 9113, 8.2.3). -/
def isOnceEach (known : Http1.Knowledge) (headers trailers : Fields) : Bool :=
  Http1.isOnceEach { known with lists := "Cookie" :: known.lists } headers trailers

/-- Whether a request can be sent: by the same rules as one that comes, with all of its names and values (RFC 9113, 8.2.1, 8.2.2
and 8.3.1). A line end in a value would be another field where somebody passes it on to a server of HTTP/1.1. And what stands in
the pseudo-header fields has the form that its grammar asks for, for "[a] sender MUST NOT generate protocol elements that do not
match the grammar defined by the corresponding ABNF rules" (RFC 9110, 2.2): a scheme, a host that is not empty with its port, a
path with its query or `*`, and the name of a protocol. A few characters of the URL Standard are sent all the same (spec 069
DEC-17). -/
def Head.isValid (own : Head) (known : Http1.Knowledge := {}) (order : List String := requestNames) : Bool :=
  let isPlain := own.method == "CONNECT".toUTF8 && own.protocol.isNone
  let isWeb := own.scheme.any fun scheme => (defaultPort scheme).isSome
  let isHost (own : Bytes) : Bool := (Authority.parse own).host.size != 0 && (Grammar.Http.Host.find own).isSome
  (Head.parse true (own.fields order)).isOk && isOnceEach known own.headers [] &&
    (isPlain || !isWeb || own.authority.any isHost && own.path.all fun path => path == "*".toUTF8 || isOriginForm path)

/-- The authority that a request is for: "The recipient of an HTTP/2 request MUST NOT use the Host header field to determine the target
URI if ":authority" is present" (RFC 9113, 8.3.1). -/
def Head.site (own : Head) : Option Bytes :=
  own.authority.orElse fun _ => own.headers.value? "host"

/-- Whether `Host` names the same as `:authority`, where both are there: "A server SHOULD treat a request as malformed if it contains a
Host header field that identifies an entity that differs from the entity in the ":authority" pseudo-header field. The values of
fields need to be normalized to compare them" (RFC 9113, 8.3.1): the host in small letters and without escapes that nobody needs, and the
port that the scheme has when none is there. A plain `CONNECT` has no scheme, and its `Host` can be without the port (see RFC 9112, 3.2.3). -/
def Head.isOneSite (own : Head) : Bool :=
  let text (n : Nat) : Bytes := (toString n).toUTF8
  let normal (site : Bytes) : Option Bytes × Bytes × Option Bytes :=
    let parts := Authority.parse site
    let port := parts.port.map fun port => (decimal? port).elim port text
    (parts.userinfo, lower ⟨(normalEscapes parts.host.toList).toArray⟩, port.orElse fun _ => (own.scheme.bind defaultPort).map text)
  match own.authority, own.headers.value? "host" with
  | some a, some b =>
    let ((user, host, port), (otherUser, otherHost, otherPort)) := (normal a, normal b)
    user == otherUser && host == otherHost && (port == otherPort || own.scheme.isNone && otherPort.isNone)
  | _, _ => true

/-- Where a tunnel leads that a client asks a server for. -/
inductive Tunnel where
  /-- To a host and its port (RFC 9113, 8.5). -/
  | host (authority : Bytes)
  /-- To a service of a protocol: "Upon receiving a CONNECT request bearing the :protocol pseudo-header field, the server establishes a
  tunnel to another service of the protocol type indicated by the pseudo-header field" (RFC 8441, 4). -/
  | service (protocol : Bytes)
deriving DecidableEq, Repr

/-- The tunnel that a request asks for. With a `:protocol` it is never one to its host: "the server MUST NOT create a tunnel to the host
indicated by the :authority as it would with a CONNECT method request that was not modified by this extension" (RFC 8441, 4). -/
def Head.tunnel? (own : Head) : Option Tunnel :=
  if own.method != "CONNECT".toUTF8 then none
  else match own.protocol with
    | some protocol => some (.service protocol)
    | none => own.authority.map .host

/-- The trailers that are sent for these: fields as they may be sent, without a pseudo-header field (RFC 9113, 8.1), by the same
rules as others (RFC 9113, 8.2.1), each once in the whole message if it is no list, whose fields have the names `said`, and only
those that are known to be trailers: "A sender MUST NOT generate a trailer field unless the sender knows the corresponding
header field name's definition permits the field to be sent in trailers" (RFC 9110, 6.5.1). -/
def trailers? (known : Http1.Knowledge) (said : List Bytes) (all : Fields) : Option Fields := do
  let all := sentFields true all
  guard (all.all fun own => known.trailers.any (sameName own.name ·.toUTF8))
  guard (isOnceEach known (said.map fun name => { name, value := .empty }) all)
  let .ok _ := splitFields [] true true all | none
  return all

/-- The request that opens a WebSocket on a stream (RFC 8441, 5): `CONNECT` with ":protocol" `websocket`, "https" for "wss" and
"http" for "ws", and "[t]he remainder of the target URI is the same as the WebSocket URI". `Connection`, `Upgrade` and `Host`
are not there, and `Sec-WebSocket-Key` neither, for ":protocol" is instead of it. The fields for the origin, the version, the
protocols and the extensions are those of RFC 6455, `headers`. -/
def webSocket (uri : Uri) (headers : Fields) : Option Head := do
  let scheme ← uri.scheme
  let scheme ← if lower scheme == "wss".toUTF8 then some "https" else if lower scheme == "ws".toUTF8 then some "http" else none
  Head.of "CONNECT".toUTF8 { uri with scheme := some scheme.toUTF8 } false
    (headers.without ["Sec-WebSocket-Key", "Sec-WebSocket-Accept"]) (some "websocket".toUTF8)

/-- How a WebSocket is asked for where HTTP/2 is spoken: on a stream of the server itself by the extended `CONNECT`; and "[i]f a
client wishing to speak WebSockets connects via HTTP/2 to an HTTP proxy, it should continue to use a traditional CONNECT (i.e.,
not with a :protocol pseudo-header field) to tunnel through that proxy to the WebSocket server via HTTP" (RFC 8441, 7). -/
def webSocketThrough (isProxied : Bool) (uri : Uri) (headers : Fields) : Option Head :=
  if isProxied then
    let scheme := if (uri.scheme.map lower) == some "wss".toUTF8 then "https" else "http"
    Head.of "CONNECT".toUTF8 { uri with scheme := some scheme.toUTF8 } false []
  else webSocket uri headers

/-! ## Responses -/

/-- What a list of fields is as a response: "For HTTP/2 responses, a single ":status" pseudo-header field is defined that
carries the HTTP status code field […]. This pseudo-header field MUST be included in all responses, including interim responses;
otherwise, the response is malformed" (RFC 9113, 8.3.2). Its version is 2.0. "HTTP/2 does not support the 101 (Switching
Protocols) informational status code" (RFC 9113, 8.6). -/
def readResponse (isStrict : Bool) (all : Fields) : Except Malformed (Nat × Fields) := do
  let (pseudo, headers) ← splitFields [":status"] false isStrict all
  let some value := pseudo.value? ":status" | throw .pseudo
  let some status := (if value.size = 3 then decimal? value else none) | throw .pseudo
  if status = 101 || status < 100 then throw .pseudo
  return (status, headers)

/-- The list of fields that a response is, as a server sends it: `:status` before all others (RFC 9113, 8.3.2), and those that may be
sent (`sentFields`). `none` when a client would call it malformed, when a field stands there twice that is no list, or when it says how
long its content is where that must not be: "A server MUST NOT send a Content-Length header field in any response with a status code of
1xx (Informational) or 204 (No Content)", or "in any 2xx (Successful) response to a CONNECT request" (RFC 9110, 8.6). "All valid status
codes are within the range of 100 to 599, inclusive" (RFC 9110, 15), and `Set-Cookie` can have several lines (see RFC 9110, 5.3). `method`
is that of the request. -/
def responseFields? (known : Http1.Knowledge) (method : Bytes) (status : Nat) (headers : Fields) : Option Fields := do
  let headers := sentFields false headers
  let all := { name := ":status".toUTF8, value := (toString status).toUTF8 } :: headers
  guard (status ≤ 599 && (readResponse true all).isOk && isOnceEach { known with lists := "Set-Cookie" :: known.lists } headers [])
  guard (!(isInterim status || status = 204 || Http.isTunnel method status) || !headers.has "content-length")
  return all

/-- The trailers of a response: "Trailers MUST NOT include pseudo-header fields (Section 8.3). An endpoint that receives
pseudo-header fields in trailers MUST treat the request or response as malformed" (RFC 9113, 8.1). -/
def readTrailers (isStrict : Bool) (all : Fields) : Except Malformed Fields :=
  (splitFields [] false isStrict all).map (·.2)

/-- What has come of a message on a stream (RFC 9113, 8.1): "one HEADERS frame (followed by zero or more CONTINUATION frames)
containing the header section", with interim responses before it, "zero or more DATA frames containing the message content", and
"optionally, one HEADERS frame […] containing the trailer section". A request that comes to a server is the same without an interim
one. -/
structure Inbound where
  /-- The method of the request, which says whether the response has content. -/
  method : Bytes
  /-- It is a request, which comes to a server. -/
  isRequest : Bool := false
  /-- Its head has come, when it is a request. -/
  isBegun : Bool := false
  /-- The server takes an extended `CONNECT` (RFC 8441, 3). -/
  takesProtocols : Bool := false
  /-- The status code of the final response, when it has come, or when the server has sent it. -/
  status : Option Nat := none
  /-- How long the content has to be, by its own field. -/
  length : Option Nat := none
  /-- How much of it has come. -/
  received : Nat := 0
  hasTrailers : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- What a step of a message is for whoever asked. -/
inductive Part where
  | request (head : Head)
  | interim (status : Nat) (headers : Fields)
  | final (status : Nat) (headers : Fields)
  | content (bytes : Bytes)
  | trailers (fields : Fields)
deriving DecidableEq, Repr

/-- Whether the stream is a tunnel now (RFC 9113, 8.5): "In HTTP/2, the CONNECT method establishes a tunnel over a single HTTP/2
stream to a remote host, rather than converting the entire connection to a tunnel." -/
def Inbound.isTunnel (own : Inbound) : Bool :=
  own.status.any (Http.isTunnel own.method)

/-- With a list of fields of a request, for a server: its head, and then trailers, which end it. A length that says nothing makes it
malformed (RFC 9113, 8.1.1), and so do a `Host` that names another one than `:authority` (`Head.isOneSite`) and a `:protocol` that the
server has not said it takes, for nobody else knows that name (RFC 8441, 3 and 4). What follows a `CONNECT` is for its tunnel, so that no
length counts there and no trailers come. -/
def Inbound.asked (isStrict : Bool) (own : Inbound) (all : Fields) (isEnd : Bool) : Except Malformed (Inbound × Part) := do
  if own.isBegun then
    if own.method == "CONNECT".toUTF8 || own.hasTrailers || !isEnd then throw .frame
    let (_, trailers) ← splitFields [] true isStrict all
    return ({ own with hasTrailers := true }, .trailers trailers)
  let head ← Head.parse isStrict all
  if !head.isOneSite || head.protocol.isSome && !own.takesProtocols then throw .pseudo
  let some length := contentLength false head.headers | throw .length
  return ({ own with method := head.method, isBegun := true, length := if head.method == "CONNECT".toUTF8 then none else length },
    .request head)

/-- With a list of fields. "A HEADERS frame with the END_STREAM flag set that carries an informational status code is
malformed", and so is a "HEADERS frame without the END_STREAM flag set after receiving […] a final (non-informational) status
code" (RFC 9113, 8.1). On a tunnel there are no more fields: "Frame types other than DATA or stream management frames
(RST_STREAM, WINDOW_UPDATE, and PRIORITY) MUST NOT be sent on a connected stream and MUST be treated as a stream error" (RFC
9113, 8.5). -/
def Inbound.fields (isStrict : Bool) (own : Inbound) (all : Fields) (isEnd : Bool) : Except Malformed (Inbound × Part) := do
  if own.isRequest then return ← own.asked isStrict all isEnd
  if own.status.isSome then
    if own.isTunnel || own.hasTrailers || !isEnd then throw .frame
    return ({ own with hasTrailers := true }, .trailers (← readTrailers isStrict all))
  let (status, headers) ← readResponse isStrict all
  if isInterim status then
    if isEnd then throw .frame
    return (own, .interim status headers)
  let some length := contentLength false headers | throw .length
  return ({ own with status := some status, length := if hasContent own.method status then length else none },
    .final status headers)

/-- With data: they cannot come before the head of the request or of the final response. -/
def Inbound.data (own : Inbound) (bytes : Bytes) : Except Malformed (Inbound × Part) := do
  if own.isRequest then
    if !own.isBegun then throw .frame
  else
    let some status := own.status | throw .frame
    if !Http.isTunnel own.method status && !hasContent own.method status && bytes.size != 0 then throw .frame
  let received := own.received + bytes.size
  if own.length.any (· < received) then throw .length
  return ({ own with received }, .content bytes)

/-- Whether a message can end here: "A request or response is also malformed if the value of a content-length header field does
not equal the sum of the DATA frame payload lengths that form the content, unless the message is defined as having no content"
(RFC 9113, 8.1.1). And its head has to be there. -/
def Inbound.canEnd (own : Inbound) : Bool :=
  (if own.isRequest then own.isBegun else own.status.isSome) && own.length.all (· = own.received)

/-! ## Pushed requests -/

/-- Whether a client takes a request that the server made for it (RFC 9113, 8.4): "Promised requests MUST be safe (see Section
9.2.1 of [HTTP]) and cacheable (see Section 9.2.3 of [HTTP]). Promised requests cannot include any content or a trailer
section", and the server has to be authoritative for it, `isAuthoritative`. If not, the client has to reset the promised stream
with PROTOCOL_ERROR. [RFC 9113: 8.4.1/8] -/
def isGoodPromise (isAuthoritative : Head → Bool) (own : Head) : Bool :=
  isSafe own.method && isCacheableMethod own.method && own.protocol.isNone && own.authority.isSome && isAuthoritative own &&
    (own.headers.value? "content-length").all fun value => decimal? value == some 0

/-! ## Beginning, and TLS -/

/-- The name of HTTP/2 in a handshake of TLS: "The "h2" string is serialized into an ALPN protocol identifier as the two-octet
sequence: 0x68, 0x32" (RFC 9113, 3.1). -/
def protocolId : Bytes :=
  "h2".toUTF8

/-- Whether a connection speaks HTTP/2 (RFC 9113, 3.2; RFC 9113, 3.3): over TLS when the server has chosen "h2" in the
handshake, for "HTTP/2 connections over TLS MUST use protocol negotiation in TLS", and without TLS only when the client knows it
already. "The "h2c" protocol identifier MUST NOT be sent by a client", so it is no answer. -/
def isSpoken (isSecure : Bool) (chosen : Option Bytes) (isKnown : Bool) : Bool :=
  if isSecure then chosen == some protocolId else isKnown

/-- What a connection of TLS below HTTP/2 is like. -/
structure Secured where
  /-- 0x0303 is TLS 1.2, 0x0304 is TLS 1.3. -/
  version : Nat
  /-- The name of its cipher suite. -/
  suite : String
  isCompressed : Bool := false
  /-- How many bits the ephemeral key exchange has, over a finite field and over an elliptic curve. -/
  finiteField : Option Nat := none
  curve : Option Nat := none
deriving DecidableEq, Repr

/-- Whether TLS is good enough (RFC 9113, 9.2): "Implementations of HTTP/2 MUST use TLS version 1.2 [TLS12] or higher"; and of
TLS 1.2, "[a] deployment of HTTP/2 over TLS 1.2 MUST disable compression", with "at least 2048 bits for cipher suites that use
ephemeral finite field Diffie-Hellman (DHE) […] and 224 bits for cipher suites that use ephemeral elliptic curve Diffie-Hellman
(ECDHE)" (RFC 9113, 9.2.1), and "SHOULD NOT use any of the prohibited cipher suites listed in Appendix A" (RFC 9113, 9.2.2). An
endpoint may end the connection then with INADEQUATE_SECURITY, and "MUST NOT generate this error in reaction to the negotiation
of a cipher suite that is not prohibited". -/
def Secured.isGood (own : Secured) : Bool :=
  0x0304 ≤ own.version ||
    own.version = 0x0303 && !own.isCompressed && own.finiteField.all (2048 ≤ ·) && own.curve.all (224 ≤ ·) &&
      !prohibitedSuites.contains own.suite

/-- The suite and the group that a client of HTTP/2 always offers with TLS 1.2: "deployments of HTTP/2 that use TLS 1.2 MUST
support TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256 [TLS-ECDHE] with the P-256 elliptic curve" (RFC 9113, 9.2.2). It takes finite
fields of up to 4096 bits (RFC 9113, 9.2.1), and sends the name of the server where it has one (RFC 9113, 9.2). -/
def requiredSuite : String × String :=
  ("TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256", "secp256r1")

/-- What a client says of the server in the handshake: "If the server is identified by a domain name [DNS-TERMS], clients MUST
send the server_name TLS extension unless an alternative mechanism to indicate the target host is used" (RFC 9113, 9.2). An
address of version 4 or 6 is no name, and a dot at the end is no part of one there (`Net.Tls.hostName?`). -/
def serverName? (host : Bytes) : Option Bytes :=
  (Reference.of host).hostName?

/-- Whether something may be compressed that goes over a secured channel: "Implementations communicating on a secure channel
MUST NOT compress content that includes both confidential and attacker-controlled data unless separate compression dictionaries
are used for each source of data. Compression MUST NOT be used if the source of data cannot be reliably determined" (RFC 9113,
10.6). -/
def mayCompress (isSecured hasSecrets hasForeign isSourceKnown hasOwnDictionaries : Bool) : Bool :=
  !isSecured || isSourceKnown && (!(hasSecrets && hasForeign) || hasOwnDictionaries)

/-- What TLS can do below a connection of HTTP/2. -/
inductive TlsEvent where
  /-- A new handshake of TLS 1.2. -/
  | renegotiation
  /-- The server asks for a certificate behind the handshake of TLS 1.3. -/
  | certificateRequest
  /-- Another message of TLS 1.3 behind the handshake. -/
  | other
deriving DecidableEq, Repr

/-- Whether one end of HTTP/2 may do that once the preface is sent. No renegotiation (RFC 9113, 9.2.1), and "HTTP/2 servers MUST NOT
send post-handshake TLS 1.3 CertificateRequest messages" (RFC 9113, 9.2.3). -/
def TlsEvent.isAllowed : TlsEvent → Bool
  | .renegotiation | .certificateRequest => false
  | .other => true

/-- What that means: "An endpoint MUST treat a TLS renegotiation as a connection error (Section 5.4.1) of type PROTOCOL_ERROR"
(RFC 9113, 9.2.1), once the preface is sent; "HTTP/2 clients MUST treat a TLS post-handshake CertificateRequest message as a
connection error (Section 5.4.1) of type PROTOCOL_ERROR", also when the client offered to answer such messages; and
"NewSessionTicket and KeyUpdate […] can be used as they have no direct interaction with HTTP/2" (RFC 9113, 9.2.3). -/
def TlsEvent.failure? (hasBegun : Bool) : TlsEvent → Option Failure
  | .renegotiation => if hasBegun then some (.connection ErrorCode.PROTOCOL_ERROR) else none
  | .certificateRequest => some (.connection ErrorCode.PROTOCOL_ERROR)
  | .other => none

end Net.Http2
