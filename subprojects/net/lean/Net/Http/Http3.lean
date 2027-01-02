import Net.Gen.Registries.Http3
import Net.Http.Priority
import Net.Http.Qpack

/-!
# HTTP/3

A connection of HTTP/3 as its client has it (RFC 9114), over the streams of QUIC. Messages are those of HTTP/2 (`Net.Http2.Head`, `Net.Http2.Inbound`), whose rules are nearly all the same (see RFC 9114, 4), and so
are their fields; QPACK writes them (`Net.Qpack`).

Nothing here opens a stream by itself: a step takes what came on a stream of QUIC, and gives what the application has to do to QUIC (`Act`) and what whoever asked gets to know (`Event`). Who runs a connection knows the numbers of its streams, and
whether QUIC allows another one.
-/

namespace Net.Http3

open Net.Http
open Net.Http2 (Head Inbound Malformed)

/-- The name of HTTP/3 in a handshake of TLS, and by it an alternative service says that it speaks HTTP/3: "HTTP/3 support is indicated by selecting the ALPN token "h3" in the TLS handshake" (RFC 9114, 3.2). A client offers others beside it when it speaks these too. [RFC 9114: 3.1/7; 3.1.1/1; 3.2/7, 8] -/
def protocolId : Bytes := "h3".toUTF8

/-! ## Settings -/

/-- The settings of HTTP/3 that the extensions have: `SETTINGS_ENABLE_CONNECT_PROTOCOL` "is 0x08 (decimal 8), as in HTTP/2" (RFC 9220, 3). [RFC 9220: 1/1, 2; 3/6; 5/1, 2] -/
def SettingId.ENABLE_CONNECT_PROTOCOL : Nat := 0x08

/-- `SETTINGS_H3_DATAGRAM`. [RFC 9297: 2.1.1/1; 5.1/1, 2] -/
def SettingId.H3_DATAGRAM : Nat := 0x33

/-- "Datagram or Capsule Protocol parse error" (RFC 9297, 5.2). [RFC 9297: 5.2/1, 2] -/
def ErrorCode.H3_DATAGRAM_ERROR : Nat := 0x33

/-- What one end has said of itself; before it has, each setting has the value that it has without a word. [RFC 9114: 7.2.4/3; 7.2.4.1/2; 7.2.4.2/2, 4, 8] -/
structure Settings where
  /-- How large a list of fields may be: none for no limit. [RFC 9114: 4.2.2/5] -/
  maxFieldSection : Option Nat := none
  qpack : Qpack.Settings := {}
  /-- It takes an extended `CONNECT`. [RFC 9220: 3/3, 6] -/
  takesProtocols : Bool := false
  /-- It takes datagrams of HTTP. [RFC 9297: 2/4; 2.1.1/1, 3] -/
  takesDatagrams : Bool := false
deriving DecidableEq, Repr

/-- The settings of a frame. Each comes once, one of HTTP/2 that has no place here is an error, one that is 0 or 1 has no other value, and one that nobody knows says nothing (RFC 9114, 7.2.4 and 7.2.4.1). All mistakes are of type
H3_SETTINGS_ERROR. [RFC 9114: 7.2.4/14 to 17, 21; 7.2.4.1/2, 4, 7, 10; 9/8; A.3/4, 5, 8 to 17; RFC 9297: 2.1.1/2 to 4, 10] -/
def Settings.of (all : List Setting) : Except Nat Settings := do
  let ids := all.map (·.identifier.value)
  if ids.eraseDups.length != ids.length || ids.any fun id => 2 ≤ id && id ≤ 5 then throw ErrorCode.H3_SETTINGS_ERROR
  let value? (id : Nat) : Option Nat := (all.find? (·.identifier.value = id)).map (·.value.value)
  let flag (id : Nat) : Except Nat Bool := match value? id with
    | none | some 0 => .ok false
    | some 1 => .ok true
    | some _ => .error ErrorCode.H3_SETTINGS_ERROR
  return {
    maxFieldSection := value? SettingId.MAX_FIELD_SECTION_SIZE
    qpack := { capacity := (value? Qpack.SettingId.QPACK_MAX_TABLE_CAPACITY).getD 0, blocked := (value? Qpack.SettingId.QPACK_BLOCKED_STREAMS).getD 0 }
    takesProtocols := ← flag SettingId.ENABLE_CONNECT_PROTOCOL
    takesDatagrams := ← flag SettingId.H3_DATAGRAM }

/-- The identifiers, types and codes that are reserved so that nobody relies on them: "0x1f * N + 0x21 for non-negative integer values of N" (RFC 9114, 7.2.4.1). [RFC 9114: 6.2.3/1; 7.2.4.1/4; 7.2.8/1; 8.1/21; 11.2.1/14] -/
def reserved (n : Nat) : Nat := 0x1f * n + 0x21

/-- The settings that an end says, each that is not as it is without a word, and one that is reserved, whose number and value `grease` has: "Endpoints SHOULD include at least one such setting in their SETTINGS frame" (RFC 9114, 7.2.4.1). Who takes datagrams
says so always. [RFC 9114: 7.2.4/14, 16, 17; 7.2.4.1/6; RFC 9297: 2.1.1/2, 10, 11] -/
def Settings.write (own : Settings) (grease : Option (Nat × Nat)) : List Setting :=
  let one (id value : Nat) : Setting := { identifier := id, value }
  let some' (id value : Nat) : List Setting := if value = 0 then [] else [one id value]
  some' Qpack.SettingId.QPACK_MAX_TABLE_CAPACITY own.qpack.capacity ++ own.maxFieldSection.toList.map (one SettingId.MAX_FIELD_SECTION_SIZE) ++ some' Qpack.SettingId.QPACK_BLOCKED_STREAMS own.qpack.blocked ++
    some' SettingId.ENABLE_CONNECT_PROTOCOL own.takesProtocols.toNat ++ some' SettingId.H3_DATAGRAM own.takesDatagrams.toNat ++ grease.toList.map fun (n, value) => one (reserved n) value

/-- Whether a client can go on with settings that come behind 0-RTT, for which it used these from before: what the server took then it has to take still, and a setting that it leaves out counts as one without a word. Others are an error, of type
H3_SETTINGS_ERROR (RFC 9114, 7.2.4.2), and QPACK has one of its own for its table (`Net.Qpack.Encoder.settings`). [RFC 9114: 7.2.4.2/11, 13, 14, 22, 23; RFC 9297: 2.1.1/6, 9] -/
def Settings.isCompatible (before now : Settings) : Bool :=
  (match before.maxFieldSection, now.maxFieldSection with
    | _, none => true
    | none, some _ => false
    | some a, some b => a ≤ b) &&
    before.qpack.blocked ≤ now.qpack.blocked && (!before.takesProtocols || now.takesProtocols) && (!before.takesDatagrams || now.takesDatagrams)

/-! ## Frames -/

/-- On which stream a frame stands (RFC 9114, 7). [RFC 9114: 7/2] -/
inductive Place where
  | control | request | push
deriving DecidableEq, Repr

/-- Whether a frame of this type may be on such a stream, as the table of RFC 9114, 7 has it, with erratum 7780, and for the frames of extensions their own texts: RFC 9412 has the client read `ORIGIN` on the control stream, and it says nothing elsewhere (RFC 8336, 2.1); nobody sends a client a `PRIORITY_UPDATE`. Types that HTTP/2 had and
that have no frame here are on none; all others that nobody knows say nothing. [RFC 9114: 4.1/18, 20; 7/2, 5, 7; 7.2.1/3; 7.2.2/5, 6; 7.2.3/16, 17; 7.2.4/6, 7; 7.2.5/20; 7.2.6/7, 12; 7.2.7/4, 5, 7; 7.2.8/2, 4, 7; 9/8; RFC 9412: 2/4] -/
def isInPlace (place : Place) (type : Nat) : Bool :=
  let named := [(0x00, "DATA"), (0x01, "HEADERS"), (0x03, "CANCEL_PUSH"), (0x04, "SETTINGS"), (0x05, "PUSH_PROMISE"), (0x07, "GOAWAY")]
  if [0x02, 0x06, 0x08, 0x09, 0x0d].contains type || Frame.firstType type = some 0xf0700 then false
  
  else match (named.find? (·.1 = type)).bind fun (_, name) => framePlaces.find? (·.1 == name) with
    | none => true
    | some (_, control, request, push, _) => (match place with | .control => control | .request => request | .push => push) != "No"

/-- What a stream that carries frames has in hand. A frame can be large, and the content of a `DATA` frame is given on as it comes: "endpoints SHOULD begin processing partial HTTP messages once enough of the message has been received to make progress"
(RFC 9114, 4.1). [RFC 9114: 4.1/33] -/
structure Reader where
  /-- Bytes that are no whole frame yet. -/
  bytes : Bytes := .empty
  /-- How many bytes still have to come of a `DATA` frame. -/
  left : Nat := 0
  /-- How many of a frame that says nothing. -/
  skipped : Nat := 0
deriving DecidableEq

/-- What is read of a stream. -/
inductive Item where
  | content (bytes : Bytes)
  | frame (own : Frame)

/-- The frames that have come, one behind the other, each with its type and its length in front (RFC 9114, 7.1). Its place is looked at before its payload has come, and so is its length: none may be longer than `most`, but for `DATA`. A payload that is not just the fields of
its frame is an error of type H3_FRAME_ERROR, as is one in which a length of its own doesn't fit. [RFC 9114: 4.1/14, 15; 7.1/5 to 10; 7.2.1/1; 7.2.8/4, 7; 9/8; 10.8/3] -/
def Reader.next (own : Reader) (place : Place) (most : Nat) : Except Nat (Option Item × Reader) :=
  let size := own.bytes.size
  let behind (n : Nat) : Bytes := own.bytes.extract n size
  if size = 0 then .ok (none, own)
  else if own.skipped != 0 then .ok (none, { own with bytes := behind own.skipped, skipped := own.skipped - size })
  else if own.left != 0 then .ok (some (.content (own.bytes.extract 0 own.left)), { own with bytes := behind own.left, left := own.left - size })
  else match VarInt.at? own.bytes with
    | none => .ok (none, own)
    | some (type, pos) =>
      if !isInPlace place type then .error ErrorCode.H3_FRAME_UNEXPECTED
      else match VarInt.at? own.bytes pos with
        | none => .ok (none, own)
        | some (length, pos) =>
          if type = 0 then .ok (some (.content .empty), { own with bytes := behind pos, left := length })
          else if (Frame.firstType type).isNone then .ok (none, { own with bytes := behind (pos + length), skipped := pos + length - size })
          else if most < length then .error ErrorCode.H3_EXCESSIVE_LOAD
          else if size < pos + length then .ok (none, own)
          else match Frame.codec.parse (own.bytes.extract 0 (pos + length)) with
            | .ok frame => .ok (some (.frame frame), { own with bytes := behind (pos + length) })
            | .error _ => .error ErrorCode.H3_FRAME_ERROR

/-- Whether a stream may end here: "When a stream terminates cleanly, if the last frame on the stream was truncated, this MUST be treated as a connection error of type H3_FRAME_ERROR" (RFC 9114, 7.1). [RFC 9114: 7.1/11] -/
def Reader.canEnd (own : Reader) : Bool := own.bytes.size = 0 && own.left = 0 && own.skipped = 0

/-- The bytes of a frame that a client sends; none of one that cannot be written, or that only a server may send: "A client MUST NOT send a PUSH_PROMISE frame" (RFC 9114, 7.2.5). [RFC 9114: 7.2.5/21] -/
def write : Frame → Bytes
  | .push_promise _ | .origin _ => .empty
  | own => (Frame.codec.write own).toOption.getD .empty

/-! ## A connection -/

/-- What a client chooses. -/
structure Choices where
  /-- A name that is no token makes a message malformed. Of values only those with a NUL, a CR or an LF do, whatever is chosen. [RFC 9114: 10.3/2, 4 to 7] -/
  isStrict : Bool := true
  settings : Settings := { qpack := { capacity := 65536, blocked := 100 }, maxFieldSection := some 262144 }
  /-- The number and the value of the setting that is reserved. [RFC 9114: 7.2.4.1/6] -/
  grease : Option (Nat × Nat) := some (0, 0)
  /-- The number of a reserved type for a stream that says nothing, when there is to be one. [RFC 9114: 6.2.3/3] -/
  greaseStream : Option Nat := none
  qpack : Qpack.Choices := {}
  /-- Whether pushed responses are taken, and how many at once: "A client that accepts server push SHOULD limit the number of push IDs it issues at a time" (RFC 9114, 10.5). With 0 none is. [RFC 9114: 4.6/6; 7.2.7/2, 8; 10.5/5] -/
  mostPushes : Nat := 0
  /-- How long a frame may be that is no `DATA`. -/
  mostFrame : Nat := 1048576
  /-- How many frames and streams that bring nothing are taken, but for those that `calm` has forgotten: "An endpoint MAY treat activity that is suspicious as a connection error of type H3_EXCESSIVE_LOAD" (RFC 9114, 10.5). [RFC 9114: 10.5/14, 15] -/
  mostIdle : Nat := 10000
  /-- An error of a stream ends the connection. [RFC 9114: 8/12] -/
  endsForStreams : Bool := false
deriving DecidableEq, Repr

/-- What a stream of the connection is for. [RFC 9114: 6.1/1; 6.2/2, 3; 6.2.1/1, 2; 6.2.2/3, 4; RFC 9204: 4.2/2, 4] -/
inductive Use where
  /-- A request of ours, and its response. -/
  | request
  /-- One of the peer's whose type is not known yet. -/
  | opening
  | control | encoder | decoder
  /-- The response to a promised request. -/
  | push (id : Nat)
  /-- One of a type that nobody knows: we read no more of it. -/
  | other
deriving DecidableEq, Repr

/-- A stream of a request or of a push. -/
structure Stream where
  id : Nat
  use : Use
  reader : Reader := {}
  inbound : Inbound
  /-- The names of the fields of our request, for its trailers. -/
  said : List Bytes := []
  /-- We may still send on it, and the peer may still. -/
  isSending : Bool := true
  isReceiving : Bool := true
  /-- A section waits for entries of QPACK's table, and what came behind it waits too; `hasEnded` when its end is there. -/
  waits : Bool := false
  hasEnded : Bool := false
  /-- The peer said that it does not handle it (RFC 9114, 5.2). -/
  isRefused : Bool := false
deriving DecidableEq

/-- A push that the server has promised, by its push ID, with the requests on which it did: "they MAY be considered by user agents when deciding how to use pushed resources" (RFC 9114, 4.6). [RFC 9114: 4.6/14, 16, 31 to 33; 7.2.5/12] -/
structure Push where
  id : Nat
  /-- The request that it answers, as its fields, when that is known. -/
  request : Option Fields := none
  /-- On which requests it was promised. -/
  on : List Nat := []
  /-- The stream of its response, when that has come. -/
  stream : Option Nat := none
  /-- We don't want it, or the server has taken it back. -/
  isCancelled : Bool := false
deriving DecidableEq, Repr

/-- A connection as its client has it. What its ends have agreed on is here, and says nothing of another connection (RFC 9114, 9). [RFC 9114: 9/3] -/
structure Connection where
  choices : Choices := {}
  /-- What the server has said, `none` before it has; until then what it said the last time counts, `before`. [RFC 9114: 7.2.4.2/2, 3, 8, 11, 13] -/
  theirs : Option Settings := none
  before : Option Settings := none
  decoder : Qpack.Decoder := {}
  encoder : Qpack.Encoder := {}
  /-- The one-way streams of the peer that matter, each with its number: one of each kind (RFC 9114, 6.2.1; RFC 9204, 4.2). -/
  control : Option Nat := none
  theirEncoder : Option Nat := none
  theirDecoder : Option Nat := none
  /-- Our own ones, by their numbers, and what waits for that of each of QPACK's. [RFC 9204: 4.2/6, 7, 11, 12] -/
  ourControl : Option Nat := none
  ourEncoder : Option Nat := none
  ourDecoder : Option Nat := none
  forDecoder : Bytes := .empty
  forEncoder : Bytes := .empty
  controlReader : Reader := {}
  /-- The streams of the peer whose type has not come whole, each with its first bytes, and those of other types. -/
  opening : List (Nat × Bytes) := []
  others : List Nat := []
  streams : List Stream := []
  pushes : List Push := []
  /-- The push IDs that came at the head of a stream. [RFC 9114: 6.2.2/10, 11] -/
  used : List Nat := []
  /-- The largest push ID that the server may use, when we have said one (RFC 9114, 7.2.7). -/
  maxPush : Option Nat := none
  /-- What the server has said last in a `GOAWAY`: it handles no request from this stream on. And what we have. -/
  goaway : Option Nat := none
  ending : Option Nat := none
  idle : Nat := 0
  isClosed : Bool := false
deriving DecidableEq

/-- What has to be done to QUIC. -/
inductive Act where
  /-- Open a one-way stream for this, whose first bytes these are. Its number is then told (`Connection.opened`). -/
  | open' (use : Use) (bytes : Bytes)
  | send (stream : Nat) (bytes : Bytes) (isEnd : Bool := false)
  /-- Give up what we send on a stream, and read no more of it: each with a code (RFC 9114, 8). -/
  | reset (stream code : Nat)
  | stop (stream code : Nat)
  | datagram (bytes : Bytes)
  /-- End the connection with a code (RFC 9114, 5.3). -/
  | close (code : Nat)
deriving DecidableEq, Repr

/-- What whoever asked gets to know. -/
inductive Event where
  | part (id : Nat) (part : Http2.Part)
  | done (id : Nat)
  /-- The stream ended with this code. `canRetry` says that the server has not looked at the request. [RFC 9114: 4.1.1/9, 17; 5.2/7] -/
  | reset (id code : Nat) (canRetry : Bool)
  /-- The server wants no more of the request: its response goes on. [RFC 9114: 4.1/38; 4.1.1/15] -/
  | stopped (id code : Nat)
  /-- The server will answer this request itself, for which there is a push (RFC 9114, 4.6), and the response to one begins on this stream. -/
  | promised (push on : Nat) (request : Head)
  | pushed (push stream : Nat)
  | withdrawn (push : Nat)
  /-- The server handles no request from this stream on (RFC 9114, 5.2). -/
  | leaving (from' : Nat)
  | settings
  /-- Origins that the server says it is authoritative for (RFC 9412, 2). -/
  | origins (all : List Origin)
  /-- A datagram of HTTP for a request (RFC 9297, 2). -/
  | datagram (id : Nat) (bytes : Bytes)
  | failed (code : Nat)
  /-- The names of the fields of the next message that nobody may put into a table (RFC 9204, 4.5.4). -/
  | sensitive (id : Nat) (names : List Bytes)
deriving DecidableEq, Repr

abbrev Outcome := Connection × List Act × List Event

def andThen (first : Outcome) (next : Connection → Outcome) : Outcome :=
  if first.1.isClosed then first
  else
    let second := next first.1
    (second.1, first.2.1 ++ second.2.1, first.2.2 ++ second.2.2)

namespace Connection

/-- The settings of the server that count now. [RFC 9114: 7.2.4.2/1 to 4, 8, 11, 13, 14] -/
def peer (own : Connection) : Settings := (own.theirs.orElse fun _ => own.before).getD {}

def stream? (own : Connection) (id : Nat) : Option Stream := own.streams.find? (·.id = id)

/-- A stream as it is now; one on which nobody sends any more is gone. -/
def update (own : Connection) (stream : Stream) : Connection :=
  { own with streams := if !stream.isSending && !stream.isReceiving then own.streams.filter (·.id != stream.id) else own.streams.map fun one => if one.id = stream.id then stream else one }

/-- An error that ends the connection (RFC 9114, 8): QUIC tells the server the code. Requests that have no answer yet end with it, and nobody knows whether the server has looked at them, unless it said so: "clients MUST assume that any request that was sent, whether
in whole or in part, might have been processed" (RFC 9114, 5.4). [RFC 9114: 5.3/2, 7; 5.4/3] -/
def fail (own : Connection) (code : Nat) : Outcome :=
  ({ own with isClosed := true, streams := [] }, [.close code], own.streams.map (fun one => .reset one.id code one.isRefused) ++ [.failed code])

/-- Nobody reads a stream any more: QPACK's decoder says so to the encoder (RFC 9204, 2.2.2.2), on the stream that it has for that. [RFC 9204: 2.2.2.2/1, 3; 4.4.2/1] -/
def answer (own : Connection) (answers : List Qpack.Answer) : Outcome :=
  let bytes : Bytes := ⟨(answers.flatMap Qpack.Answer.write).toArray⟩
  if bytes.isEmpty then (own, [], [])
  else match own.ourDecoder with
    | some id => (own, [.send id bytes], [])
    | none => ({ own with forEncoder := own.forEncoder ++ bytes }, [], [])

/-- An error of one stream: what we send on it is given up, and no more of it is read, each with the code (RFC 9114, 8). A response that is not whole is none. Of a client the code is never H3_REQUEST_REJECTED, but where the server has asked for that.
[RFC 9114: 4.1.1/4, 5, 14, 16; 4.1.2/12, 14; 8/12] -/
def endStream (own : Connection) (id code : Nat) (told := true) : Outcome :=
  if own.choices.endsForStreams && code != ErrorCode.H3_REQUEST_CANCELLED then own.fail code
  else match own.stream? id with
    | none => (own, [], [])
    | some stream =>
      let (decoder, answers) := if stream.isReceiving then own.decoder.cancel id else (own.decoder, [])
      let acts := (if stream.isSending then [Act.reset id code] else []) ++ if stream.isReceiving then [Act.stop id code] else []
      andThen ({ own with decoder }.update { stream with isSending := false, isReceiving := false }, acts, if told then [.reset id code stream.isRefused] else []) fun own => own.answer answers

/-- The size of a list of fields as RFC 9114, 4.2.2 counts it: "the length of the name and value in bytes plus an overhead of 32 bytes for each field". [RFC 9114: 4.2.2/4] -/
def listSize (fields : Fields) : Nat := (fields.map Hpack.sizeOf).sum

/-- The fields of a response as a page would have them: blanks around a value are gone, and so is a `TE` that only says `trailers`, both of which the text calls malformed (RFC 9114, 4.2 and 10.3) and both browsers that speak HTTP/3 take. [RFC 9114: 4.2/10; 10.3/4 to 7] -/
def readable (fields : Fields) : Fields :=
  let trim (own : Bytes) : Bytes := ⟨((own.toList.dropWhile isBlank).reverse.dropWhile isBlank).reverse.toArray⟩
  let isTrailers (own : Field) : Bool := own.name == "te".toUTF8 && lower (trim own.value) == "trailers".toUTF8
  (fields.filter fun own => !isTrailers own).map fun own => { own with value := trim own.value }

/-- The fields of a message: its head or its trailers. Larger ones than we take end the stream: "A client can discard responses that it cannot process" (RFC 9114, 4.2.2). A second final response, and trailers with a `:status`, make the message malformed. Of
several lines `Cookie` in a request that is promised one is made (`Net.Http2.Head.parse`). [RFC 9114: 4.1/3, 8, 10, 12, 24 to 26; 4.1.2/2 to 8, 12, 14; 4.2/7, 9, 10; 4.2.2/1, 3; 4.3/1, 3, 6 to 11; 4.3.2/1, 2, 4; 4.5/1; 10.3/2, 6; 10.5.1/6] -/
def takeFields (own : Connection) (stream : Stream) (fields : Fields) (sensitive : List Bytes) : Outcome :=
  if own.choices.settings.maxFieldSection.any (· < listSize fields) then own.endStream stream.id ErrorCode.H3_REQUEST_CANCELLED
  -- "a HEADERS or DATA frame after the trailing HEADERS frame, is considered invalid" (RFC 9114, 4.1), and so is one on a tunnel (RFC 9114, 4.4).
  else if stream.inbound.hasTrailers || stream.inbound.isTunnel then own.fail ErrorCode.H3_FRAME_UNEXPECTED
  -- Whether the message ends here is seen when the stream does.
  else match (if own.choices.isStrict && !fields.all (Http2.isName true ·.name) then .error .name else stream.inbound.fields false (readable fields) stream.inbound.status.isSome) with
    | .error _ => own.endStream stream.id ErrorCode.H3_MESSAGE_ERROR
    | .ok (inbound, part) => (own.update { stream with inbound }, [], (if sensitive.isEmpty then [] else [.sensitive stream.id sensitive]) ++ [.part stream.id part])

/-- A request that the server promises, by its push ID, which may not be larger than we have allowed. Promised again it has to be the same; one that has been cancelled, or that is done, says nothing. A request that nobody may push, or for which the server has no word, is
refused with `CANCEL_PUSH`. [RFC 9114: 4.6/14, 18, 26 to 29, 31, 32; 5.2/9; 7.2.3/1, 2, 13, 19, 20; 7.2.5/10, 12 to 15, 19; 10.4/7] -/
def takePromise (isAuthoritative : Head → Bool) (own : Connection) (on push : Nat) (fields : Fields) : Outcome :=
  if own.maxPush.all (· < push) then own.fail ErrorCode.H3_ID_ERROR
  else match own.pushes.find? (·.id = push) with
    | some known =>
      if known.request.any (· != fields) then own.fail ErrorCode.H3_GENERAL_PROTOCOL_ERROR
      else if known.isCancelled then (own, [], [])
      else learn { known with on := known.on ++ [on] }
    | none =>
      if own.used.contains push then (own, [], [])
      -- What comes behind our own `GOAWAY` nobody takes any more (RFC 9114, 5.2).
      else if own.ending.any (· ≤ push) then ({ own with pushes := own.pushes ++ [{ id := push, on := [on], isCancelled := true }] }, own.ourControl.toList.map fun control => .send control (write (.cancel_push { push_id := push })), [])
      else learn { id := push, on := [on] }
where
  learn (known : Push) : Outcome :=
    let put (known : Push) : Connection := { own with pushes := own.pushes.filter (·.id != push) ++ [known] }
    let known := { known with request := some fields }
    match (Head.parse own.choices.isStrict fields).toOption.filter (Http2.isGoodPromise isAuthoritative) with
    | some request => (put known, [], [.promised push on request] ++ (known.stream.filter fun _ => known.on.length = 1).toList.map (.pushed push))
    | none =>
      let acts := if known.stream.isSome then [] else own.ourControl.toList.map fun control => Act.send control (write (.cancel_push { push_id := push }))
      let refused := ({ put { known with isCancelled := true } with idle := own.idle + 1 }, acts, [])
      known.stream.elim refused fun stream => andThen refused (·.endStream stream ErrorCode.H3_REQUEST_CANCELLED false)

/-- A section of QPACK on a stream: its fields, or nothing yet when it waits for entries of the table. [RFC 9114: 4.2.1/3; RFC 9204: 2.1.2/5; 2.2.1/3] -/
def decode (own : Connection) (id : Nat) (block : Bytes) : Except Nat (Connection × Option Qpack.Section × List Qpack.Answer) :=
  match own.decoder.section_ id block.toList with
  | .error why => .error why.code
  | .ok (decoder, found, answers) => .ok ({ own with decoder }, found, answers)

/-- The names of the fields of a section that nobody may put into a table. -/
def sensitiveOf (own : Qpack.Section) : List Bytes := ((own.fields.zip own.never).filter (·.2)).map (·.1.name)

end Connection

/-- What a frame is for whose section waits: a message's fields, or a promise. It is known again by the frame that stands at the head of the stream's bytes. -/
def sectionOf : Frame → Option (Bytes × Option Nat)
  | .headers frame => some (frame.encoded_field_section, none)
  | .push_promise frame => some (frame.encoded_field_section, some frame.push_id.value)
  | _ => none

/-! ## What comes on a request -/

namespace Connection

/-- The end of a stream: its last frame has to be whole, and there has to be a final response. Content that is shorter than its own length says is taken, as both browsers that speak HTTP/3 take it; longer one is not (`Net.Http2.Inbound.data`). Without a response
nobody knows what the server has done. Of a tunnel it is the end of what comes through it, as TCP has one. [RFC 9114: 4.1/27; 4.1.2/9, 10; 4.4/21; 5.4/3; 7.1/11; RFC 9220: 3/10] -/
def ended (own : Connection) (stream : Stream) : Outcome :=
  if !stream.reader.canEnd then own.fail ErrorCode.H3_FRAME_ERROR
  else if stream.inbound.status.isNone then (own.update { stream with isReceiving := false, isSending := false }, [], [.reset stream.id ErrorCode.H3_NO_ERROR false])
  else (own.update { stream with isReceiving := false }, [], [.done stream.id])

/-- One frame of a stream, or what there is of one that is `DATA`; `none` when nothing whole is there. "Receipt of an invalid sequence of frames MUST be treated as a connection error of type H3_FRAME_UNEXPECTED", so a `DATA` frame before the response and behind the
trailers (RFC 9114, 4.1). [RFC 9114: 4.1/10 to 12, 14, 15, 18 to 20, 25, 26, 33; 4.4/9, 13, 16, 18; 6.2.2/4; 7.2.1/2; 7.2.2/1; 7.2.5/1, 5, 7, 10, 20; RFC 9297: 3.1/4; 3.2/23] -/
def readOne (isAuthoritative : Head → Bool) (own : Connection) (stream : Stream) : Option Outcome :=
  match stream.reader.next (if stream.use = .request then .request else .push) own.choices.mostFrame with
  | .error code => some (own.fail code)
  | .ok (none, reader) => if reader.bytes.size < stream.reader.bytes.size then some (own.update { stream with reader }, [], []) else none
  | .ok (some (.content bytes), reader) =>
    if stream.inbound.hasTrailers || stream.inbound.status.isNone then some (own.fail ErrorCode.H3_FRAME_UNEXPECTED)
    else match stream.inbound.data bytes with
      | .error _ => some (own.endStream stream.id ErrorCode.H3_MESSAGE_ERROR)
      | .ok (inbound, part) => some (own.update { stream with reader, inbound }, [], if bytes.isEmpty then [] else [.part stream.id part])
  | .ok (some (.frame frame), reader) =>
    match sectionOf frame with
    | none => some (own.update { stream with reader }, [], [])
    | some (block, push) =>
      if push.isSome && stream.inbound.isTunnel then some (own.fail ErrorCode.H3_FRAME_UNEXPECTED)
      else if push.any (fun push => own.maxPush.all (· < push)) then some (own.fail ErrorCode.H3_ID_ERROR)
      else match own.decode stream.id block with
        | .error code => some (own.fail code)
        -- The frame stays where it is until its section can be read.
        | .ok (own, none, answers) => some ((own.update { stream with waits := true }).answer answers)
        | .ok (own, some found, answers) =>
          let stream := { stream with reader }
          some (andThen ((own.update stream).answer answers) fun own => match push with
            | some push => own.takePromise isAuthoritative stream.id push found.fields
            | none => own.takeFields stream found.fields (sensitiveOf found))

/-- All that can be read of a stream; `fuel` is how many frames that may be. -/
def readOn (isAuthoritative : Head → Bool) (id : Nat) : (fuel : Nat) → Connection → Outcome
  | 0, own => (own, [], [])
  | fuel + 1, own => match own.stream? id with
    | none => (own, [], [])
    | some stream =>
      if stream.waits || !stream.isReceiving then (own, [], [])
      else match own.readOne isAuthoritative stream with
        | some first => andThen first (readOn isAuthoritative id fuel)
        | none => if stream.hasEnded then own.ended stream else (own, [], [])

/-- Bytes on a stream of a request or a push. -/
def onMessage (isAuthoritative : Head → Bool) (own : Connection) (stream : Stream) (bytes : Bytes) (isEnd : Bool) : Outcome :=
  let all := stream.reader.bytes ++ bytes
  let own := own.update { stream with reader := { stream.reader with bytes := all }, hasEnded := stream.hasEnded || isEnd }
  own.readOn isAuthoritative stream.id (all.size + 2)

/-- Sections that waited on QPACK's table and wait no more: each is that of the frame that its stream begins with still. What came behind that is read then. [RFC 9204: 2.2.1/6] -/
def release (isAuthoritative : Head → Bool) (own : Connection) (found : List Qpack.Section) (answers : List Qpack.Answer) : Outcome :=
  found.foldl (fun before one => andThen before fun own => match own.stream? one.stream with
    | none => (own, [], [])
    | some stream => match stream.reader.next (if stream.use = .request then .request else .push) own.choices.mostFrame with
      | .ok (some (.frame frame), reader) =>
        let stream := { stream with reader, waits := false }
        let own := own.update stream
        andThen (match sectionOf frame with
          | some (_, some push) => own.takePromise isAuthoritative stream.id push one.fields
          | _ => own.takeFields stream one.fields (sensitiveOf one)) (readOn isAuthoritative stream.id (reader.bytes.size + 2))
      | _ => (own, [], [])) (own.answer answers)

end Connection

/-! ## The other streams -/

namespace Connection

/-- The settings of the server, which its first frame has. Behind 0-RTT they have to go with those that were used. QPACK's encoder writes with them from now on. [RFC 9114: 7.2.4/3; 7.2.4.2/4, 13, 14, 22, 23; RFC 9204: 3.2.3/7, 8] -/
def takeSettings (own : Connection) (all : List Setting) : Outcome :=
  match Settings.of all with
  | .error code => own.fail code
  | .ok theirs =>
    if own.before.any fun before => !before.isCompatible theirs then own.fail ErrorCode.H3_SETTINGS_ERROR
    else match own.encoder.settings theirs.qpack with
      | .error why => own.fail why.code
      | .ok encoder => ({ own with theirs := some theirs, encoder }, [], [.settings])

/-- The server goes away: it handles no request whose stream has this number or a larger one, and the number never grows. Those that it will not handle can be asked again elsewhere, whatever their method, and nobody waits for them here. Nothing goes out for that, as in both browsers that speak HTTP/3: the server gives their streams up itself. [RFC 9114: 3.3/12; 4.1.1/9; 5.2/2 to 8, 11, 13, 21 to 23;
7.2.6/1, 6, 8, 9, 11; RFC 9110: 9.2.2/7] -/
def takeGoaway (own : Connection) (from' : Nat) : Outcome :=
  if from' % 4 != 0 || own.goaway.any (· < from') then own.fail ErrorCode.H3_ID_ERROR
  else
    let isRefused (one : Stream) : Bool := one.use = .request && from' ≤ one.id && one.inbound.status.isNone
    let refused := (own.streams.filter isRefused).map (·.id)
    ({ own with goaway := some from', streams := own.streams.filter (!isRefused ·), others := refused ++ own.others }, [], .leaving from' :: refused.map fun id => .reset id ErrorCode.H3_REQUEST_REJECTED true)

/-- A frame on the server's control stream, whose first one has to be `SETTINGS`, which comes only there: "a known frame type is required to be in a specific location, such as the SETTINGS frame as the first frame of the control stream […], an unknown frame type does not satisfy that
requirement" (RFC 9114, 9). [RFC 9114: 6.2.1/3, 4; 7.2.3/1, 2, 20, 22, 23; 7.2.4/4, 5; 9/11; RFC 9412: 2/2, 4; 2.1/10] -/
def onControl (own : Connection) : Frame → Outcome
  | .settings frame => if own.theirs.isSome then own.fail ErrorCode.H3_FRAME_UNEXPECTED else own.takeSettings frame.setting
  | frame =>
    if own.theirs.isNone then own.fail ErrorCode.H3_MISSING_SETTINGS
    else match frame with
      | .goaway frame => own.takeGoaway frame.stream_id_push_id.value
      | .cancel_push frame =>
        let push := frame.push_id.value
        if own.maxPush.all (· < push) then own.fail ErrorCode.H3_ID_ERROR
        else
          let known : Push := (own.pushes.find? (·.id = push)).getD { id := push }
          ({ own with pushes := own.pushes.filter (·.id != push) ++ [{ known with isCancelled := true }] }, [], if known.isCancelled then [] else [.withdrawn push])
      | .origin frame => (own, [], [.origins (frame.origin_entry.filterMap fun one => Origin.parse? one.ascii_origin)])
      | _ => (own, [], [])

/-- Bytes of the control stream. -/
def readControl : (fuel : Nat) → Connection → Outcome
  | 0, own => (own, [], [])
  | fuel + 1, own =>
    -- Before the settings nothing may stand there, not even a frame that says nothing.
    let isFirst := own.theirs.isNone
    if isFirst && (VarInt.at? own.controlReader.bytes).any (·.1 != 4) then
      let (type, _) := (VarInt.at? own.controlReader.bytes).getD (0, 0)
      own.fail (if isInPlace .control type then ErrorCode.H3_MISSING_SETTINGS else if type ≤ 1 then ErrorCode.H3_MISSING_SETTINGS else ErrorCode.H3_FRAME_UNEXPECTED)
    else match own.controlReader.next .control own.choices.mostFrame with
      | .error code => own.fail code
      | .ok (none, reader) =>
        if reader.bytes.size = own.controlReader.bytes.size then (own, [], [])
        else andThen ({ own with controlReader := reader, idle := own.idle + 1 }, [], []) (readControl fuel)
      | .ok (some (.content _), _) => own.fail ErrorCode.H3_FRAME_UNEXPECTED
      | .ok (some (.frame frame), reader) => andThen ({ own with controlReader := reader }.onControl frame) (readControl fuel)

/-- A stream that the server has pushed: the push ID stands in front of its response. One of an ID that it may not use is an error, and so is a second one. The response waits for nobody: a promise can come behind it. [RFC 9114: 4.1/19; 4.6/10, 16, 37 to 40, 43; 5.2/9; 6.2.2/3, 4, 9 to 11;
7.2.3/15] -/
def onPush (isAuthoritative : Head → Bool) (own : Connection) (stream push : Nat) (rest : Bytes) (isEnd : Bool) : Outcome :=
  if own.maxPush.all (· < push) || own.used.contains push then own.fail ErrorCode.H3_ID_ERROR
  else
    let known : Push := (own.pushes.find? (·.id = push)).getD { id := push }
    let known : Push := { known with stream := some stream }
    let own : Connection := { own with used := push :: own.used, pushes := own.pushes.filter (·.id != push) ++ [known] }
    if known.isCancelled || own.ending.any (· ≤ push) then ({ own with others := stream :: own.others }, [.stop stream ErrorCode.H3_REQUEST_CANCELLED], [])
    else
      let one : Stream := { id := stream, use := .push push, inbound := { method := "GET".toUTF8 }, isSending := false }
      andThen ({ own with streams := own.streams ++ [one] }, [], if known.request.isSome then [.pushed push stream] else []) (·.onMessage isAuthoritative one rest isEnd)

/-- What is wrong when a stream ends that has to last as long as the connection (RFC 9114, 6.2.1; RFC 9204, 4.2). [RFC 9114: 6.2.1/6, 7; RFC 9204: 4.2/9, 10] -/
def closesCritical (own : Connection) (id : Nat) : Bool := own.control = some id || own.theirEncoder = some id || own.theirDecoder = some id

/-- Bytes on a stream of the peer that has a use. -/
def onCritical (isAuthoritative : Head → Bool) (own : Connection) (id : Nat) (bytes : Bytes) (isEnd : Bool) : Outcome :=
  let taken : Outcome :=
    if own.control = some id then
      let all := own.controlReader.bytes ++ bytes
      { own with controlReader := { own.controlReader with bytes := all } }.readControl (all.size + 2)
    else if own.theirEncoder = some id then match own.decoder.receive bytes with
      | .error why => own.fail why.code
      | .ok (decoder, found, answers) => { own with decoder }.release isAuthoritative found answers
    else match own.encoder.receive bytes with
      | .error why => own.fail why.code
      | .ok encoder => ({ own with encoder }, [], [])
  andThen taken fun own => if isEnd then own.fail ErrorCode.H3_CLOSED_CRITICAL_STREAM else (own, [], [])

/-- Bytes on a one-way stream of the server whose first number, its type, may not have come yet. Each of the three that matter comes once. Of any other we read no more, and say so: "Recipients of unknown stream types MUST either abort reading of the stream or discard incoming data without
further processing" (RFC 9114, 6.2). One that ends before its type is there says nothing. [RFC 9114: 6.2/2, 3, 19 to 23, 27; 6.2.1/1, 3, 5; 6.2.2/3; 6.2.3/4; 9/8, 9; RFC 9204: 4.2/2, 4, 7, 8, 13] -/
def onOpening (isAuthoritative : Head → Bool) (own : Connection) (id : Nat) (bytes : Bytes) (isEnd : Bool) : Outcome :=
  let all := ((own.opening.find? (·.1 = id)).map (·.2)).getD .empty ++ bytes
  let from' (pos : Nat) : Bytes := all.extract pos all.size
  let gone := { own with opening := own.opening.filter (·.1 != id) }
  let wait : Outcome := if isEnd then ({ gone with others := id :: own.others, idle := own.idle + 1 }, [], []) else ({ gone with opening := gone.opening ++ [(id, all)] }, [], [])
  let critical (before : Option Nat) (own : Connection) (pos : Nat) : Outcome :=
    if before.isSome then own.fail ErrorCode.H3_STREAM_CREATION_ERROR else own.onCritical isAuthoritative id (from' pos) isEnd
  match VarInt.at? all with
  | none => wait
  | some (0, pos) => critical own.control { gone with control := some id } pos
  | some (1, pos) => match VarInt.at? all pos with
    | none => wait
    | some (push, pos) => gone.onPush isAuthoritative id push (from' pos) isEnd
  | some (2, pos) => critical own.theirEncoder { gone with theirEncoder := some id } pos
  | some (3, pos) => critical own.theirDecoder { gone with theirDecoder := some id } pos
  | some _ => ({ gone with others := id :: own.others, idle := own.idle + 1 }, if isEnd then [] else [.stop id ErrorCode.H3_STREAM_CREATION_ERROR], [])

/-- Too much that brings nothing. [RFC 9114: 10.5/14, 15] -/
def excessive (own : Connection) : Outcome := if own.choices.mostIdle < own.idle then own.fail ErrorCode.H3_EXCESSIVE_LOAD else (own, [], [])

/-- Bytes on a stream of QUIC, and whether its end came with them: the one step for all that streams bring. A stream that the server opens in both directions has no use in HTTP/3, and is an error (RFC 9114, 6.1). [RFC 9114: 6.1/1, 7, 8; 6.2/2; A.3/25] -/
def received (isAuthoritative : Head → Bool) (own : Connection) (id : Nat) (bytes : Bytes) (isEnd : Bool) : Outcome :=
  if own.isClosed || own.others.contains id then (own, [], [])
  else if id % 4 = 1 then own.fail ErrorCode.H3_STREAM_CREATION_ERROR
  else match own.stream? id with
    | some stream => if stream.isReceiving then own.onMessage isAuthoritative stream bytes isEnd else (own, [], [])
    | none =>
      if id % 4 != 3 then (own, [], [])
      else andThen (if own.closesCritical id then own.onCritical isAuthoritative id bytes isEnd else own.onOpening isAuthoritative id bytes isEnd) excessive

end Connection

namespace Connection

/-- The server has given a stream up, with a code that says why: of one that it has not looked at, that a request can be asked again, and any code that nobody knows is as H3_NO_ERROR (RFC 9114, 8). A response of which a part has come is none: "if a stream is cancelled after receiving a partial response, the response
SHOULD NOT be used" (RFC 9114, 4.1.1); one that is whole stays, and that is known before. [RFC 9114: 4.1/38; 4.1.1/1, 9, 15 to 17; 6.2/26, 27; 6.2.1/7; 8/14; 9/8; A.4.1/5] -/
def resetBy (own : Connection) (id code : Nat) : Outcome :=
  if own.isClosed then (own, [], [])
  else if own.closesCritical id then own.fail ErrorCode.H3_CLOSED_CRITICAL_STREAM
  else match own.stream? id with
    | none => ({ own with opening := own.opening.filter (·.1 != id), others := if id % 4 = 3 then id :: own.others else own.others }, [], [])
    | some stream =>
      if !stream.isReceiving then (own, [], [])
      else
        let (decoder, answers) := own.decoder.cancel id
        let refused := stream.isRefused || code = ErrorCode.H3_REQUEST_REJECTED
        let acts := if stream.isSending then [Act.reset id (if code = ErrorCode.H3_REQUEST_REJECTED then code else ErrorCode.H3_REQUEST_CANCELLED)] else []
        andThen ({ own with decoder }.update { stream with isReceiving := false, isSending := false }, acts, [.reset id code refused]) (·.answer answers)

/-- The server wants no more of what we send on a stream (QUIC's STOP_SENDING). Its response can still come, and counts. None of the streams that last as long as the connection can be stopped. [RFC 9114: 4.1/38; 4.1.1/14, 15; 6.2.1/6; RFC 9204: 4.2/9] -/
def stoppedBy (own : Connection) (id code : Nat) : Outcome :=
  if own.isClosed then (own, [], [])
  else if own.ourControl = some id || own.ourEncoder = some id || own.ourDecoder = some id then own.fail ErrorCode.H3_CLOSED_CRITICAL_STREAM
  else match own.stream? id with
    | none => (own, [], [])
    | some stream => (own.update { stream with isSending := false }, [], if stream.isSending then [.stopped id code] else [])

/-- A datagram of QUIC: the number of a request's stream, divided by four, and what it has for that request (RFC 9297, 2.1). One without a whole number, or with one that no stream can have, is an error, and so is one that came though we never said that we take any. One for a stream that is over, or that is not there
yet, says nothing. A request that has no use for it ends. [RFC 9297: 2/2, 3, 12, 13; 2.1/4 to 6, 9, 11 to 13] -/
def onDatagram (own : Connection) (bytes : Bytes) (takes : Nat → Bool := fun _ => true) : Outcome :=
  if own.isClosed then (own, [], [])
  else match VarInt.at? bytes with
    | none => own.fail ErrorCode.H3_DATAGRAM_ERROR
    | some (quarter, pos) =>
      if 2 ^ 60 ≤ quarter || !own.choices.settings.takesDatagrams then own.fail ErrorCode.H3_DATAGRAM_ERROR
      else match own.stream? (4 * quarter) with
        | none => (own, [], [])
        | some stream =>
          if !stream.isReceiving then (own, [], [])
          else if !takes stream.id then own.endStream stream.id ErrorCode.H3_DATAGRAM_ERROR
          else (own, [], [.datagram stream.id (bytes.extract pos bytes.size)])

/-- QUIC says that the connection is over: what has no answer yet ends with it. [RFC 9114: 5.1/2; 5.4/3] -/
def over (own : Connection) : Connection × List Event :=
  ({ own with isClosed := true, streams := [] }, own.streams.map fun one => .reset one.id ErrorCode.H3_NO_ERROR one.isRefused)

/-! ## What a client does -/

/-- A stream of a type that is reserved, with any bytes, so that no server relies on there being none. It can be opened at any time, as it changes nothing at the other end: "They MAY also be sent on connections where no data is currently being transferred" (RFC 9114, 6.2.3), and it ends in order.
[RFC 9114: 6.2/24, 25; 6.2.3/1, 3, 6, 7] -/
def grease (n : Nat) (bytes : Bytes := .empty) : Act := .open' .other ((VarInt.codec.write (.of (reserved n))).toOption.getD .empty ++ bytes)

/-- A new connection: first of all its control stream, whose first frame are our settings, sent "as soon as the transport is ready to send data" and without a word of the server (RFC 9114, 7.2.4.2). `before` are the settings that the server said the last time, for 0-RTT: "Clients SHOULD store the settings the server
provided in the HTTP/3 connection where resumption information was provided" (RFC 9114, 7.2.4.2), which `peer` has. [RFC 9114: 3.2/10; 6.2/13, 18; 6.2.1/1, 3; 7.2.4/4, 20; 7.2.4.2/2, 3, 6, 8, 10 to 13; 7.2.7/1, 3, 8, 11, 12; RFC 9204: 3.2.3/4, 8] -/
def start (choices : Choices) (before : Option Settings := none) : Connection × List Act :=
  let own : Connection :=
    { choices, before, decoder := { settings := choices.settings.qpack }, encoder := { choices := choices.qpack, peer := (before.getD {}).qpack }, maxPush := if choices.mostPushes = 0 then none else some (choices.mostPushes - 1) }
  let frames := write (.settings { setting := choices.settings.write choices.grease }) ++ own.maxPush.elim .empty fun push => write (.max_push_id { push_id := push })
  (own, .open' .control (⟨#[0]⟩ ++ frames) :: (if choices.qpack.indexes then [.open' .encoder ⟨#[2]⟩] else []) ++ (if choices.settings.qpack.capacity = 0 then [] else [.open' .decoder ⟨#[3]⟩]) ++ choices.greaseStream.toList.map (grease ·))

/-- QUIC has given a stream that we wanted its number. -/
def opened (own : Connection) (use : Use) (id : Nat) : Connection × List Act :=
  let send (bytes : Bytes) : List Act := if bytes.isEmpty then [] else [.send id bytes]
  match use with
  | .control => ({ own with ourControl := some id }, [])
  | .encoder => ({ own with ourEncoder := some id, forDecoder := .empty }, send own.forDecoder)
  | .decoder => ({ own with ourDecoder := some id, forEncoder := .empty }, send own.forEncoder)
  | _ => (own, [])

/-- Whether another request can be sent: not when the server goes away, and an extended `CONNECT` only when it takes one. How many streams there may be is for QUIC to say. [RFC 9114: 5.2/10; 7.2.4.2/1; RFC 9220: 3/3] -/
def canOpen (own : Connection) (head : Head) : Bool := !own.isClosed && own.goaway.isNone && (head.protocol.isNone || own.peer.takesProtocols)

/-- Whether the list of a request's fields is larger than what the server says it takes: "An implementation that has received this parameter SHOULD NOT send an HTTP message header that exceeds the indicated size, as the peer will likely refuse to process it" (RFC 9114, 4.2.2). [RFC 9114: 4.2.2/4 to 6] -/
def isTooLarge (own : Connection) (head : Head) : Bool := own.peer.maxFieldSection.any (· < listSize (Http2.splitCookies (head.fields Http2.requestNames)))

/-- Bytes for the stream of QPACK's encoder. [RFC 9204: 2.1.3/5; 4.2/2, 3, 7] -/
def tellDecoder (own : Connection) (bytes : Bytes) : Connection × List Act :=
  if bytes.isEmpty then (own, []) else match own.ourEncoder with
    | some id => (own, [.send id bytes])
    | none => ({ own with forDecoder := own.forDecoder ++ bytes }, [])

/-- A request on a new stream, whose number QUIC has given: one that no server would call malformed (`Net.Http2.Head.isValid`), its head in one `HEADERS` frame, in small letters, `Cookie` in lines of its own (RFC 9114, 4.2.1), and nothing that belongs to a connection. A path may begin with `//`, by the erratum 7014 of RFC 9114. `hasContent` says that something follows; without it the stream ends
here. One whose list of fields is larger than the server says it takes goes out all the same, as in both browsers that speak HTTP/3, and the server answers; who wants to know before looks at `isTooLarge`. Until `opened` has told of the encoder's stream no section names an entry of the table. [RFC 9114: 4.1/1, 2, 10, 24, 28; 4.2/6, 9, 10; 4.2.1/3 to 5; 4.3/4, 10; 4.3.1/2 to 4, 7, 8,
10, 12 to 20, 22; 4.4/5 to 10; 6.1/1, 4; 7.2.2/1, 4, 5; 7.2.4.2/1, 10] -/
def request (own : Connection) (id : Nat) (head : Head) (hasContent : Bool) (order : List String := Http2.requestNames) (known : Http1.Knowledge := {}) (credit : Nat := 2 ^ 62) : Option (Connection × List Act) := do
  guard (own.canOpen head && head.isValid known order && id % 4 = 0 && (own.stream? id).isNone)
  let fields := Http2.splitCookies (head.fields order)
  let (encoder, instructions, block) := own.encoder.section_ id fields credit
  let isOpen := hasContent || head.method == "CONNECT".toUTF8
  let stream : Stream := { id, use := .request, inbound := { method := head.method }, said := head.headers.map (·.name), isSending := isOpen }
  let (own, acts) := { own with encoder, streams := own.streams ++ [stream] }.tellDecoder instructions
  return (own, acts ++ [.send id (write (.headers { encoded_field_section := block })) !isOpen])

/-- Content of a request, in one `DATA` frame, or what goes through a tunnel. With `isEnd` nothing more is sent, and nobody waits for an answer first. [RFC 9114: 4.1/11, 28, 29, 39; 4.4/9, 13, 14, 16, 20, 22; 7.2.1/1, 2, 5; RFC 9220: 3/9, 10; RFC 9297: 3.1/4] -/
def sendData (own : Connection) (id : Nat) (data : Bytes) (isEnd : Bool) : Option (Connection × List Act) := do
  let stream ← own.stream? id
  guard (!own.isClosed && stream.isSending && stream.use = .request)
  return (own.update { stream with isSending := !isEnd }, [.send id (if data.isEmpty then .empty else write (.data { data })) isEnd])

/-- The trailers of a request, which end it. [RFC 9114: 4.1/12, 28; 4.3/8] -/
def sendTrailers (own : Connection) (id : Nat) (known : Http1.Knowledge) (fields : Fields) : Option (Connection × List Act) := do
  let stream ← own.stream? id
  guard (!own.isClosed && stream.isSending && stream.use = .request && !stream.inbound.isTunnel)
  let (encoder, instructions, block) := own.encoder.section_ id (← Http2.trailers? known stream.said fields)
  let (own, acts) := ({ own with encoder }.update { stream with isSending := false }).tellDecoder instructions
  return (own, acts ++ [.send id (write (.headers { encoded_field_section := block })) true])

/-- Nobody wants the response any more: both directions of the stream end, with H3_REQUEST_CANCELLED. Of a push that has no stream yet the server is told with `CANCEL_PUSH`. [RFC 9114: 4.1.1/1, 4, 5, 12, 14; 4.6/18, 43; 7.2.3/1, 2, 13, 15, 16; 7.2.5/19] -/
def cancel (own : Connection) (id : Nat) : Outcome := own.endStream id ErrorCode.H3_REQUEST_CANCELLED false

def cancelPush (own : Connection) (push : Nat) : Outcome :=
  match own.pushes.find? (·.id = push) with
  | none => (own, [], [])
  | some known =>
    let own := { own with pushes := own.pushes.map fun one => if one.id = push then { one with isCancelled := true } else one }
    if known.isCancelled then (own, [], []) else match known.stream with
      | some stream => own.cancel stream
      | none => (own, own.ourControl.toList.map fun id => .send id (write (.cancel_push { push_id := push })), [])

/-- What a stream of a push has brought whose promise does not come "in a reasonable amount of time" (RFC 9114, 4.6) is thrown away, and no more of it is read. Whoever has a clock says for which push IDs that time is over. [RFC 9114: 4.6/41] -/
def dropUnpromised (own : Connection) (isOld : Nat → Bool) : Outcome :=
  (own.pushes.filter fun one => one.request.isNone && one.stream.isSome && !one.isCancelled && isOld one.id).foldl (fun before one => andThen before (·.cancelPush one.id)) (own, [], [])

/-- The server may use more push IDs: as many as are done with, never fewer than before. [RFC 9114: 4.6/6; 7.2.7/1 to 4, 13; 10.5/5] -/
def allowPushes (own : Connection) (more : Nat) : Connection × List Act :=
  match own.maxPush with
  | none => (own, [])
  | some before => ({ own with maxPush := some (before + more) }, if more = 0 then [] else own.ourControl.toList.map fun id => .send id (write (.max_push_id { push_id := before + more })))

/-- Another priority for a response (RFC 9218, 7.2). -/
def prioritize (own : Connection) (limit : Nat) (priority : Priority) (what : Prioritized) : List Act :=
  ((priorityUpdate? limit (fun push => own.pushes.any (·.id = push)) priority what).bind fun frame => own.ourControl.map fun id => .send id (write frame)).toList

/-- The end of the connection in order: the client takes no push from this ID on, "a push ID" in its `GOAWAY` (RFC 9114, 5.2), which never grows. The connection is closed when nothing is under way any more (`isDone`), with H3_NO_ERROR, or with a code that is reserved for that. What it gives up by that it cancels, and a push that is promised later too (`takePromise`): "Implementations SHOULD select an error code from this space with
some probability when they would have sent H3_NO_ERROR" (RFC 9114, 8.1). [RFC 9114: 3.3/12; 5.2/1, 4, 6, 8, 21, 29, 30, 32 to 34; 7.2.6/1, 6, 7, 10; 8.1/2, 21, 22] -/
def leave (own : Connection) : Outcome :=
  let next := (own.used.foldl (fun most push => max most (push + 1)) 0)
  let push := min next (own.ending.getD next)
  let given := own.pushes.filter fun one => push ≤ one.id && !one.isCancelled
  given.foldl (fun before one => andThen before (·.cancelPush one.id)) ({ own with ending := some push }, own.ourControl.toList.map fun id => .send id (write (.goaway { stream_id_push_id := push })), [])

def close (own : Connection) (grease : Option Nat := none) : Connection × List Act × List Event :=
  let (ended, events) := own.over
  (ended, [.close (grease.elim ErrorCode.H3_NO_ERROR reserved)], events)

/-- Whether nothing is under way any more on a connection that ends. [RFC 9114: 5.1/3; 5.2/33] -/
def isDone (own : Connection) : Bool := own.isClosed || (own.goaway.isSome || own.ending.isSome) && own.streams.isEmpty

/-- A datagram of HTTP for a request: only when both ends take them, for a request that has a use for them, which whoever calls this knows, and while we may still send on its stream. [RFC 9297: 2/2, 10; 2.1/4, 5, 10; 2.1.1/5] -/
def datagram (own : Connection) (id : Nat) (bytes : Bytes) : Option Act := do
  let stream ← own.stream? id
  guard (!own.isClosed && stream.isSending && stream.use = .request && own.choices.settings.takesDatagrams && own.peer.takesDatagrams)
  let .ok bytes := Datagram.codec.write { quarter_stream_id := .of (id / 4), http_datagram_payload := bytes } | none
  return .datagram bytes

/-- What breaks a tunnel at its other end: "A TCP connection error is signaled by abruptly terminating the stream" (RFC 9114, 4.4), and of a WebSocket with H3_REQUEST_CANCELLED (RFC 9220, 3). Its end in order is that of the stream, `sendData` with `isEnd`. [RFC 9114: 4.4/20, 23; RFC 9220: 3/9, 11] -/
def breakTunnel (own : Connection) (id : Nat) (isWebSocket : Bool) : Outcome :=
  own.endStream id (if isWebSocket then ErrorCode.H3_REQUEST_CANCELLED else ErrorCode.H3_CONNECT_ERROR) false

/-- Time has passed, and so many frames without use are forgotten. -/
def calm (own : Connection) (count : Nat) : Connection := { own with idle := own.idle - count }

end Connection

end Net.Http3
