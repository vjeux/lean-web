import Net.Http.Http2Connection

/-!
# What stacks do otherwise with HTTP/2

The machine of `Net.Http.Http2Connection` goes by RFC 9113. A stack that does something else stands in front of it: it looks at
each frame first, and lets the machine have what it has nothing to say about. So every difference has a field here with the
stack that has it (spec 069 FR22, DEC-15): in `Leeway` where the texts leave it open, which a program can have too, and in
`Departures` where it goes against them. The values of a stack are in its profile.
-/

namespace Net.Http2

open Net.Http

/-- What a stack does where the texts let it choose, or say nothing. `docs/open-points.md` has each. -/
structure Leeway where
  /-- What comes on a stream that is closed is dropped, however it was closed: "An endpoint can perform this minimal processing
  for all streams that are in the "closed" state" (RFC 9113, 5.1). It can also take a head or a promise there for an error of the
  connection, and by another sentence data there are one of the stream (RFC 9113, 6.1). The stream of such a promise is refused
  (RFC 9113, 6.6): nghttp2. -/
  dropsBehindEnd : Bool := false
  /-- What the path and the host of a promised request look like is asked with every scheme, where the text says it for `http` and
  `https` only (RFC 9113, 8.3.1): nghttp2. -/
  checksEveryScheme : Bool := false
  /-- Data and heads behind the end of a message, and data before any head, end the connection, for "an endpoint MAY choose to
  treat a stream error as a connection error" (RFC 9113, 5.4.1): nghttp2. -/
  endsForOrder : Bool := false
  /-- An increment of 0, one that makes a window too large, and more data than a stream has room for do that too (RFC 9113, 6.9
  and 6.9.1): nghttp2. -/
  endsForWindows : Bool := false
  /-- The size of a frame is looked at before its place, and a wrong one always ends the connection, where a `PRIORITY` or too
  many data are an error of their stream (RFC 9113, 4.2 and 6.3): nghttp2. -/
  endsForSizes : Bool := false
  /-- A padded frame without a byte is an error PROTOCOL_ERROR of the connection, where it is too small for what it has to have
  (RFC 9113, 4.2), for "a generic error code (such as PROTOCOL_ERROR or INTERNAL_ERROR) can always be used in place of more
  specific error codes" (RFC 9113, 5.4): nghttp2. -/
  endsForNoPadding : Bool := false
  /-- Content where there is none, and more of it than its length says, ends the connection with INTERNAL_ERROR, where it is an
  error PROTOCOL_ERROR of the stream (RFC 9113, 8.1.1), by the same sentence and that of `endsForOrder`: Node. -/
  endsForLength : Bool := false
  /-- An answer to a `PING` that nobody has sent ends the connection with INTERNAL_ERROR: Node. RFC 9113, 6.7 says nothing of
  it. -/
  endsForPongs : Bool := false
  /-- A `GOAWAY` with an error ends the connection at once, though what the server still handles goes on (RFC 9113, 6.8):
  Node. -/
  endsWithPeer : Bool := false
  /-- The last stream of a `GOAWAY` is one of ours, or 0, and no higher than one said before, or the connection ends with
  PROTOCOL_ERROR. "Endpoints MUST NOT increase the value" (RFC 9113, 6.8), but no text says what who receives it does:
  nghttp2. -/
  checksLast : Bool := false
  /-- An error code that nobody knows is handed on as it is. It "MAY be treated by an implementation as being equivalent to
  INTERNAL_ERROR" (RFC 9113, 7): Node. -/
  keepsCodes : Bool := false
  /-- A length is one number and there once in a head and its trailers, and one in the trailers has to be right. None is in an
  interim response, and one of 0 is left out of a 204, where any other is an error. "A server MUST NOT send" these (RFC 9110,
  8.6), but no text says what who receives them does: nghttp2. -/
  checksLengths : Bool := false
  /-- A head has no more `CONTINUATION` frames than this, or the connection ends with INTERNAL_ERROR. "An endpoint MAY treat activity
  that is suspicious as a connection error (Section 5.4.1) of type ENHANCE_YOUR_CALM" (RFC 9113, 10.5), and a general code can stand
  for that one (RFC 9113, 5.4): nghttp2. -/
  mostContinuations : Option Nat := none
  /-- A `SETTINGS` frame has no more settings than this, or the connection ends with ENHANCE_YOUR_CALM (RFC 9113, 10.5): nghttp2. -/
  mostSettings : Option Nat := none
  /-- An `ORIGIN` frame whose last entry goes on behind its end says nothing at all, where the entries before that count. RFC 8336 says nothing
  of it: nghttp2. -/
  dropsCutOrigins : Bool := false
  /-- An `ALTSVC` frame without a value ends the connection with INTERNAL_ERROR, where it says nothing. RFC 7838 says nothing of it: Node. -/
  endsForNoValue : Bool := false
  /-- A head has no more fields than this, those with a colon among them, or its stream is reset with ENHANCE_YOUR_CALM: "A client can
  discard responses that it cannot process" (RFC 9113, 10.5.1): Node, by its option `maxHeaderListPairs`. -/
  mostFields : Option Nat := none
deriving DecidableEq, Repr

/-- What a stack does although a text says something else. The profile of a browser has these, for it does what its browser does;
for Node they are there for the comparison with it alone, and `DIFFERENCES.md` has each. -/
structure Departures extends Leeway where
  /-- `PRIORITY` is not looked at but for its size, also on stream 0, where it "MUST" be an error (RFC 9113, 6.3), and
  `PRIORITY_UPDATE` is a type that nobody knows, where a client "MUST respond with a connection error" (RFC 9218, 7.1):
  nghttp2. -/
  ignoresPriorities : Bool := false
  /-- A `DATA` frame without a byte is passed over behind an interim response, where it is an extraneous frame that makes the
  response malformed (RFC 9113, 8.1.1): Node. -/
  takesEmptyData : Bool := false
  /-- A `RST_STREAM` with NO_ERROR is the end of a message, though only one behind a whole response says that nothing is wrong
  (RFC 9113, 8.1): Node. -/
  takesResetForEnd : Bool := false
  /-- A field whose name or value has something in it that it cannot have is left out, where the message is malformed (RFC 9113,
  8.2.1), but for one with a capital letter in its name, and for pseudo-fields: nghttp2. -/
  dropsBadFields : Bool := false
  /-- The server can promise the answer to a request with any method and one that says how long its content is, where one that
  is not safe or has content is an error of the promised stream (RFC 9113, 8.4 and 8.4.1): nghttp2. -/
  takesAnyPromise : Bool := false
  /-- The path of a promised request can have any byte in it but control characters and a space, and its host those that stand
  in some host, where others than the grammar has make the request malformed (RFC 9113, 8.3): nghttp2. -/
  takesAnyPath : Bool := false
  /-- `te: trailers` can be in a response too, where RFC 9113, 8.2.2 has it in a request only: nghttp2. -/
  takesTe : Bool := false
  /-- An `ALTSVC` frame on stream 0 without an origin, or on another stream with one, ends the connection with INTERNAL_ERROR, where it "MUST be
  ignored" (RFC 7838, 4): Node. -/
  endsForAltSvc : Bool := false
  /-- Behind a `GOAWAY` of ours no promise on a stream of ours counts, also one whose own stream is not above the last one that the `GOAWAY` says, where "the sender can
  discard frames for streams initiated by the receiver with identifiers higher than the identified last stream" (RFC 9113, 6.8): nghttp2. -/
  dropsPromises : Bool := false
  /-- Nothing that comes is read any more once one of the two has said that the connection ends and no stream is left, though the connection is
  still there: a `PING` "MUST" get an answer then too (RFC 9113, 6.7): nghttp2. -/
  stopsWhenDone : Bool := false
  /-- An `ORIGIN` frame is passed over with one of the last four flags and not with one of the first four, where RFC 8336, 2.2 says just the
  opposite: nghttp2. -/
  swapsOriginFlags : Bool := false
deriving DecidableEq, Repr

/-- A connection as a stack has it. nghttp2 reads all that has come at once before it sends anything, so what it does behind an
error depends on where the network has cut the bytes; here each frame comes alone. -/
structure Stack where
  own : Connection
  departs : Departures := {}
  /-- The streams on which a head has come, be it an interim one. -/
  begun : List Nat := []
  /-- The streams whose head has said how long the content is. -/
  measured : List Nat := []
  /-- How many pings of ours have no answer yet. -/
  pings : Nat := 0
  /-- How many `CONTINUATION` frames the head has that is being read. -/
  continuations : Nat := 0
deriving DecidableEq, Repr

/-- The fields of a block as a stack hands them on, or `none` when it does not take the message for something that the text lets
pass. `trailing` is for trailers: how long the content was, when a length in them could say so. -/
def Departures.told? (departs : Departures) (isRequest : Bool) (trailing : Option (Option Nat)) (all : Fields) :
    Option Fields := do
  let isLeftOut (own : Field) : Bool := departs.dropsBadFields && !isPseudo own &&
    !own.name.toList.any (fun b => 0x41 ≤ b && b ≤ 0x5a) &&
    (!isToken own.name || !Http.isValue own.value)
  let kept : Fields := all.filter (!isLeftOut ·)
  -- One that is left out still ends the pseudo-fields.
  guard (!(all.dropWhile isPseudo).any isPseudo)
  if !departs.checksLengths then return kept
  let lengths := kept.values "content-length"
  let isPlain (own : Bytes) : Bool := (decimal? own).any (· < 2 ^ 63)
  guard (lengths.length ≤ 1 && lengths.all isPlain)
  if isRequest then return kept
  if let some received := trailing then
    guard (lengths.all fun own => received.isSome && decimal? own == received)
  match kept.value? ":status" with
  | none => return kept
  | some status =>
    if status == "204".toUTF8 then
      guard (lengths.all (· == "0".toUTF8))
      return kept.without ["content-length"]
    guard (lengths.isEmpty || status.data[0]? != some 0x31)
    return kept

/-- Whether the scheme of a request is one of the two for which RFC 9113, 8.3.1 says what its path looks like. -/
def isOfWeb (all : Fields) : Bool :=
  (all.value? ":scheme").any fun scheme => (defaultPort (lower scheme)).isSome

/-- Whether `takesAnyPath` or `checksEveryScheme` lets the path and the host of a request pass. -/
def isAnyRequest (all : Fields) : Bool :=
  let isPath (own : Bytes) : Bool := own.size != 0 && own.toList.all fun b => 0x21 ≤ b && b != 0x7f
  let isHost (own : Bytes) : Bool := own.size != 0 && own.toList.all fun b =>
    let c := Char.ofNat b.toNat
    b < 0x80 && (c.isAlphanum || "!$%&'()*+,-.:;=[]_~".toList.contains c)
  let isWeb := isOfWeb all
  let isOptions := all.value? ":method" == some "OPTIONS".toUTF8
  (all.value? ":path").any (fun path => isPath path && (!isWeb || path.data[0]? == some 0x2f || isOptions &&
    path == "*".toUTF8)) &&
    (all.value? ":authority").any isHost

/-- Whether a head has more fields than a stack takes (`mostFields`). They are counted without those that it leaves out, and one that
is wrong among the first ones, as `isRight` says, is found before. So is a length in trailers where there can be none, `trailing` as
for `told?`; whether it is that of the content shows only at the end. -/
def Departures.isTooLong (departs : Departures) (isRequest : Bool) (trailing : Option (Option Nat)) (isRight : Fields → Bool)
    (all : Fields) : Bool :=
  let kept (n : Nat) : Fields := (departs.told? isRequest (trailing.filter (·.isNone)) (all.take n)).getD []
  let isTooMuch (own : Fields) : Bool := departs.mostFields.any (· < own.length)
  isTooMuch all && ((List.range (all.length + 1)).find? fun n => isTooMuch (kept n)).any fun n => isRight (kept n)

/-- A head that is too long: its stream is reset with ENHANCE_YOUR_CALM, or the one that it promises, which is there only for that, so
that its method says nothing. -/
def Connection.takeTooLong (own : Connection) (block : Block) : Outcome :=
  match block.promised with
  | none => own.reset block.id ErrorCode.ENHANCE_YOUR_CALM
  | some promised =>
    let stream : Stream :=
      { id := promised, state := .reservedRemote, sendWindow := own.peer.initialWindowSize
        receiveWindow := own.ours.initialWindowSize, inbound := { method := "GET".toUTF8 } }
    { own with lastPromised := promised, streams := own.streams ++ [stream] }.reset promised ErrorCode.ENHANCE_YOUR_CALM

/-- A block that is whole, on a stream that can have one: the machine gets what the stack hands on, written once more without
the table, which has moved already. -/
def Stack.takeBlock (isAuthoritative : Head → Bool) (stack : Stack) (block : Block) : Outcome :=
  match stack.own.decode block.bytes with
  | none => stack.own.fail ErrorCode.COMPRESSION_ERROR
  | some (own, fields, sensitive) =>
    let own := { own with block := none }
    let trailing := if block.promised.isSome then none else (own.stream? block.id).bind fun stream =>
      stream.inbound.status.map fun status =>
        if stack.measured.contains block.id || !hasContent stream.inbound.method status then none
          else some stream.inbound.received
    let told := (stack.departs.told? block.promised.isSome trailing fields).filter fun told =>
      block.promised.isNone || isAnyRequest told ||
        !(if isOfWeb told then stack.departs.takesAnyPath else stack.departs.checksEveryScheme)
    let isStrict := own.choices.isStrict
    let isTaken (one : Field) : Bool := stack.departs.takesTe && block.promised.isNone && one.name == "te".toUTF8 &&
      lower one.value == "trailers".toUTF8
    -- That one is missing shows at the end only.
    let isTrailing := block.promised.isNone && ((own.stream? block.id).bind (·.inbound.status)).isSome
    let isRight (first : Fields) : Bool :=
      let names := if block.promised.isSome then requestNames else if isTrailing then [] else [":status"]
      (splitFields names block.promised.isSome isStrict (first.filter (!isTaken ·))).isOk &&
        (first.filter (·.name == ":status".toUTF8)).all fun status => (readResponse isStrict [status]).isOk
    if stack.departs.isTooLong block.promised.isSome trailing isRight fields then own.takeTooLong block else
    match told, block.promised with
    | none, none => own.failed (.stream block.id ErrorCode.PROTOCOL_ERROR)
    -- A promise of nothing, for the machine to refuse.
    | none, some promised => own.receive isAuthoritative (.ok (.push_promise {
        end_headers_flag := true, stream_identifier := block.id, promised_stream_id := promised,
          field_block_fragment := .empty }))
    | some told, _ =>
      let method := told.value? ":method"
      let isAny := stack.departs.takesAnyPromise && block.promised.isSome
      let forMachine := (told.filter fun one => !isTaken one && !(isAny && one.name == "content-length".toUTF8)).map fun one =>
        if isAny && one.name == ":method".toUTF8 && isToken one.value then { one with value := "GET".toUTF8 }
        else if stack.departs.takesAnyPath && one.name == ":path".toUTF8 then { one with value := "/".toUTF8 }
        else if stack.departs.takesAnyPath && one.name == ":authority".toUTF8 then { one with value := "a".toUTF8 }
        else one
      let bytes := Hpack.encode (forMachine.map fun one =>
        .literal .without (.literal { bytes := one.name, isHuffman := false }) { bytes := one.value, isHuffman := false })
      let frame : Frame := match block.promised with
        | some promised => .push_promise {
            end_headers_flag := true, stream_identifier := block.id, promised_stream_id := promised,
              field_block_fragment := bytes }
        | none => .headers {
            end_headers_flag := true, end_stream_flag := block.isEnd, stream_identifier := block.id,
              field_block_fragment := bytes }
      let (own, frames, events) := own.receive isAuthoritative (.ok frame)
      let headers := told.filter (!isPseudo ·)
      (own, frames, (tellSensitive (sensitive.filter told.contains) events).map fun
        | .part id (.interim status _) => .part id (.interim status headers)
        | .part id (.final status _) => .part id (.final status headers)
        | .part id (.trailers _) => .part id (.trailers headers)
        | .promised id on request => .promised id on { request with
            method := method.getD request.method, headers := joinCookies headers, path := told.value? ":path"
            authority := told.value? ":authority" }
        | event => event)

/-- The end of the connection that a stack makes for something else than an error of its own, with a `GOAWAY` that says
NO_ERROR. -/
def Connection.finish (own : Connection) (events : List Event) : Outcome :=
  let (own, frames, _) := own.fail ErrorCode.NO_ERROR
  (own, frames, events)

/-- What a stack does with a frame instead of the machine, or `none` when it lets the machine have it. No field block is
open. -/
def Stack.look (isAuthoritative : Head → Bool) (stack : Stack) (frame : Frame) : Option Outcome :=
  let (own, departs) := (stack.own, stack.departs)
  let state (id : Nat) := (own.stateOf id).1
  let isTooLate (id : Nat) : Option Outcome :=
    if state id = .halfClosedRemote && departs.endsForOrder then some (own.fail ErrorCode.STREAM_CLOSED)
    else if state id = .closed && departs.dropsBehindEnd then some (own.act isAuthoritative true frame)
    else none
  match frame with
  | .priority_update _ => if departs.ignoresPriorities then some (own, [], []) else none
  | .settings settings => if departs.mostSettings.any (· < settings.setting.length) then
      some (own.fail ErrorCode.ENHANCE_YOUR_CALM) else none
  | .headers head => isTooLate head.stream_identifier
  | .push_promise promise =>
    let promised := promise.promised_stream_id
    if own.ending.isSome && departs.dropsPromises && promise.end_headers_flag && own.ours.enablePush && promise.stream_identifier % 2 = 1 then
      -- No such promise counts, whatever else is wrong with it, but for what it does to the table.
      match own.decode promise.field_block_fragment with
      | some (own, _) => some (own, [], [])
      | none => some (own.fail ErrorCode.COMPRESSION_ERROR)
    else if own.ours.enablePush && promised % 2 = 0 && own.lastPromised < promised then isTooLate promise.stream_identifier
    else none
  | .data data => do
    let id := data.stream_identifier
    if let some outcome := isTooLate id then return outcome
    let stream ← own.stream? id
    if departs.endsForOrder && !stack.begun.contains id then return own.fail ErrorCode.PROTOCOL_ERROR
    if departs.endsForWindows && stream.receiveWindow < (data.payload : Int) then return own.fail ErrorCode.FLOW_CONTROL_ERROR
    let isWrong := match stream.inbound.data data.data with
      | .error _ => true
      | .ok _ => false
    if !isWrong then none
    if data.data.size != 0 then if departs.endsForLength then return own.fail ErrorCode.INTERNAL_ERROR else none
    if departs.takesEmptyData && stack.begun.contains id && !data.end_stream_flag then return own.countData data.payload
    none
  | .window_update update => do
    let stream ← own.stream? update.stream_identifier
    guard (departs.endsForWindows && !(stream.state matches .closed | .reservedRemote))
    if update.window_size_increment = 0 then return own.fail ErrorCode.PROTOCOL_ERROR
    guard (largestWindow < stream.sendWindow + update.window_size_increment)
    return own.fail ErrorCode.FLOW_CONTROL_ERROR
  | .ping ping => if ping.ack_flag && departs.endsForPongs && stack.pings = 0 then some (own.fail ErrorCode.INTERNAL_ERROR)
      else none
  | .goaway goaway =>
    let (last, code) := (goaway.last_stream_id, goaway.error_code)
    if departs.checksLast && (last != 0 && last % 2 = 0 || own.goaway.any (· < last)) then
      some (own.fail ErrorCode.PROTOCOL_ERROR)
    else if departs.endsWithPeer && code != ErrorCode.NO_ERROR then
      some (own.finish [.leaving (if departs.keepsCodes then code else knownCode code) last goaway.additional_debug_data])
    else none
  | .unknown frame =>
    let id := frame.stream_identifier
    if frame.type = altSvcType then
      match AltSvcPayload.codec.parse frame.frame_payload with
      | .error _ => if departs.endsForSizes then some (own.fail ErrorCode.FRAME_SIZE_ERROR) else none
      | .ok said =>
        let isMisplaced := (id = 0) = (said.origin.size = 0)
        let isThere : Bool := id = 0 || !(state id matches .idle | .closed)
        if departs.endsForAltSvc && isMisplaced || departs.endsForNoValue && !isMisplaced && isThere && said.alt_svc_field_value.size = 0 then
          some (own.fail ErrorCode.INTERNAL_ERROR)
        else none
    else if frame.type = originType then
      let isCut := (originPayload.parse frame.frame_payload).toOption.isNone
      if departs.dropsCutOrigins && isCut || departs.swapsOriginFlags && 16 ≤ frame.flags then some (own, [], [])
      else if departs.swapsOriginFlags then some (own.takeExtension { frame with flags := 0 })
      else none
    else none
  | _ => none

/-- What a stack does with a frame that is wrong by its form. -/
def Stack.lookAtWrong (stack : Stack) (start : FrameStart) : Option Outcome :=
  let (own, departs) := (stack.own, stack.departs)
  let isPadded := [0x00, 0x01, 0x05].contains start.type && start.flags.testBit 3
  let isWrongSize := own.ours.maxFrameSize < start.length || match start.type with
    | 0x02 => start.length != 5
    | 0x03 | 0x08 => start.length != 4
    | 0x04 => start.length % 6 != 0 || start.flags.testBit 0 && start.length != 0
    | 0x06 => start.length != 8
    | _ => start.length < leastLength start.type start.flags
  -- The settings are counted by the length of their frame, before anybody looks at its stream.
  if start.type = 0x04 && !isWrongSize && departs.mostSettings.any (· < start.length / 6) then
    some (own.fail ErrorCode.ENHANCE_YOUR_CALM)
  else if departs.ignoresPriorities && (start.type = 0x10 && start.length ≤ own.ours.maxFrameSize ||
    start.type = 0x02 && start.id = 0 && start.length = 5) then some (own, [], [])
  else if departs.dropsBehindEnd && start.type = 0x00 && start.id != 0 && (own.stateOf start.id).1 = .closed &&
    start.length ≤ own.ours.maxFrameSize then some (own.countData start.length)
  else if departs.endsForOrder && start.type = 0x00 && start.length ≤ own.ours.maxFrameSize &&
    (own.stateOf start.id).1 = .halfClosedRemote then
    some (own.fail ErrorCode.STREAM_CLOSED)
  else if departs.endsForWindows && start.type = 0x00 && start.length ≤ own.ours.maxFrameSize &&
    stack.begun.contains start.id &&
    (own.stream? start.id).any fun stream => stream.receiveWindow < (start.length : Int) then
    some (own.fail ErrorCode.FLOW_CONTROL_ERROR)
  -- And before the place, for a stream that nobody has opened.
  else if departs.endsForNoPadding && isPadded && start.length = 0 && start.id != 0 then
    some (own.fail ErrorCode.PROTOCOL_ERROR)
  else if departs.endsForSizes && isWrongSize then some (own.fail ErrorCode.FRAME_SIZE_ERROR)
  else none

/-- What a stack tells of a frame, by the events of the machine. -/
def Departures.tell (departs : Departures) (frame : Received) (event : Event) : Event :=
  match frame, event with
  | .ok (.rst_stream frame), .reset id code canRetry =>
    if departs.takesResetForEnd && frame.error_code = ErrorCode.NO_ERROR then .done id
    else .reset id (if departs.keepsCodes then frame.error_code else code) canRetry
  | .ok (.goaway frame), .leaving code last debug => .leaving (if departs.keepsCodes then frame.error_code else code) last debug
  | _, event => event

/-- A step of the machine with the stack in front of it. -/
def Stack.receive (isAuthoritative : Head → Bool) (stack : Stack) (frame : Received) : Stack × List Frame × List Event :=
  let own := stack.own
  if stack.departs.stopsWhenDone && own.block.isNone && (own.goaway.isSome || own.ending.isSome) && own.streams.all (·.state = .closed) then
    (stack, [], []) else
  let asUsual := own.receive isAuthoritative frame
  let isReady (id : Nat) : Bool := (own.stateOf id).1 matches .open | .halfClosedLocal | .reservedRemote
  let continuations := match own.block, frame with
    | some block, .ok (.continuation next) => if next.stream_identifier = block.id then stack.continuations + 1 else 0
    | some block, .error (_, start) => if start.type = 0x09 && start.id = block.id then stack.continuations + 1 else 0
    | _, _ => 0
  -- What comes first is settings too, before the machine has any.
  let isFirst : Bool := own.theirs.isNone && match frame with
    | .ok (.settings _) => false
    | .error (_, start) => start.type != 0x04
    | _ => true
  let (own, frames, events) := if own.isClosed || isFirst then asUsual
    else if stack.departs.mostContinuations.any (· < continuations) then own.fail ErrorCode.INTERNAL_ERROR
    else match own.block, frame with
    | some block, .ok (.continuation next) =>
      if next.stream_identifier = block.id && next.end_headers_flag && !block.isDropped then
        stack.takeBlock isAuthoritative { block with bytes := block.bytes ++ next.field_block_fragment }
      else asUsual
    | some _, _ => asUsual
    | none, .error (_, start) => (stack.lookAtWrong start).getD asUsual
    | none, .ok frame => (stack.look isAuthoritative frame).getD <| match frame with
      | .headers head =>
        if head.end_headers_flag && isReady head.stream_identifier then
          stack.takeBlock isAuthoritative {
            id := head.stream_identifier, isEnd := head.end_stream_flag, bytes := head.field_block_fragment,
              isDropped := false }
        else asUsual
      | .push_promise promise =>
        let promised := promise.promised_stream_id
        if promise.end_headers_flag && isReady promise.stream_identifier && own.ours.enablePush && promised % 2 = 0 &&
          own.lastPromised < promised then
          stack.takeBlock isAuthoritative {
            id := promise.stream_identifier, promised := some promised, bytes := promise.field_block_fragment,
              isDropped := false }
        else asUsual
      | _ => asUsual
  let heads := events.filterMap fun
    | .part id (.interim _ _) | .part id (.final _ _) => some id
    | _ => none
  let measured := events.filterMap fun
    | .part id (.final _ headers) => if headers.has "content-length" then some id else none
    | _ => none
  let pongs := (events.filter fun | .pong _ => true | _ => false).length
  ({ stack with own, begun := stack.begun ++ heads, measured := stack.measured ++ measured, pings := stack.pings - pongs
                continuations },
    frames, events.map (stack.departs.tell frame))

/-- With more bytes of the peer: as `Connection.received` reads them, or frame by frame with the stack in front of the
machine. -/
def Stack.received (isAuthoritative : Head → Bool) (stack : Stack) (bytes : Bytes) :
    (Stack × List Frame × List Event) × Bytes :=
  if stack.departs = {} then
    let ((own, frames, events), rest) := stack.own.received isAuthoritative bytes
    (({ stack with own }, frames, events), rest)
  else
  let skipped := stack.own.skipped
  let begun := { stack with own.skipped := skipped - bytes.size }
  let ((stack, frames, events), rest) := go (bytes.size / 9 + 1) (begun, [], []) (bytes.extract skipped bytes.size)
  ((stack, pongsFirst frames, events), rest)
where
  go : Nat → Stack × List Frame × List Event → Bytes → (Stack × List Frame × List Event) × Bytes
    | 0, now, bytes => (now, bytes)
    | fuel + 1, (stack, frames, events), bytes =>
      if stack.own.isClosed then ((stack, frames, events), .empty)
      else match readFrame stack.own.ours.maxFrameSize bytes with
        | none => ((stack, frames, events), bytes)
        | some (frame, size) =>
          let (stack, more, others) := { stack with own.skipped := size - bytes.size }.receive isAuthoritative frame
          go fuel (stack, frames ++ more, events ++ others) (bytes.extract size bytes.size)

/-- With a `PING` that has gone out. -/
def Stack.pinged (stack : Stack) : Stack :=
  { stack with pings := stack.pings + 1 }

end Net.Http2
