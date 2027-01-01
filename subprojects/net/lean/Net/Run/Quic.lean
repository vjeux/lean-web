import Net.Gen.Packets.QuicProtected
import Net.Quic.FrameRules
import Net.Quic.PacketNumber
import Net.Quic.Streams
import Net.Run.Read

/-!
# Streams of QUIC, asked line by line

`ask` is `quic`, and `do` is one of these. Frames are the bytes that they have in a packet, in hexadecimal digits, and streams have their numbers.

- `parameters` reads the `bytes` of the transport parameters of a server, or of a client when it says `isClients`, and writes them again; it says too what
  is `remembered` of them, and with the connection IDs of a handshake, `original`, `server` and `retry`, whether they are the right ones.
- `streams` begins the streams of an endpoint, `isServer` or not, with the bytes of its parameters, `ours`, and of those of its peer, `theirs`, and with
  `choices` by the names of `Net.Quic.StreamChoices`. `hear` has the parameters of the peer when they come later.
- `open` opens a stream, for one direction when it `isOneWay`; `write` has the `bytes` for the stream `id`, and whether that `isEnd`; `abort` and `stop` give
  up sending or reading with a `code`; `prioritize` has an `urgency`; `read` reads at most `most` bytes.
- `frames` takes the frames of the peer and says what the application gets to know, or the code of the error.
- `take` gives the next frame of at most `most` bytes, with its number. `raise` lets limits grow, at a time `now` with a round trip of `rtt`.
- `acked` and `lost` have the `numbers` of frames, and `remind` says again what keeps the endpoint back.
- `stream` shows the states of both parts of the stream `id`, as the text names them, and as HTTP/2 would.
- `rules` says of each frame in `bytes` in which packets it may be, and whether it has to be acknowledged, counts as on its way, only probes a path, and needs credit.
- `number` shortens the `number` of a packet whose sender knows that `acked` came, and finds it again for a receiver whose largest one is `largest`.
-/

namespace Net.Run

open Protocol (Json)
open Net.Quic

/-- What lasts: the streams of one endpoint, and the frames that went out. -/
structure QuicStreams where
  streams : Streams := {}
  out : List (Nat × Streams.Carried) := []
  next : Nat := 0

/-- Bytes in hexadecimal digits. -/
def digits (r : Json) (name : String) : Except String Bytes := r.get name Json.hex?

def digits? (r : Json) (name : String) : Except String (Option Bytes) := r.getD name (fun own => (Json.hex? own).map some) none

/-- The transport parameters under a name, none when they are not there. -/
def parametersFrom (r : Json) (name : String) (isServers : Bool) : Except String Parameters := do
  match Parameters.read isServers ((← digits? r name).getD .empty) with
  | .ok own => return own
  | .error code => throw s!"`{name}` has an error, {code}"

def parameters (r : Json) : Answer := do
  match Parameters.read (!(← flag r "isClients")) (← digits r "bytes") with
  | .error code => return .obj [("error", ofNat code)]
  | .ok own =>
    let shown (own : Parameters) : Json := ofOption .ofHex own.write
    let isRight ← match ← digits? r "original" with
      | none => pure Json.null
      | some original =>
        let ids : Parameters.Ids := { original, server := ← digits r "server", retry := ← digits? r "retry" }
        pure (ofOption ofNat (own.idFailure? ids))
    return .obj [("written", shown own), ("remembered", shown own.remembered), ("failure", isRight)]

def streamChoices (r : Json) : Except String StreamChoices := do
  let own : StreamChoices := {}
  let r ← r.getD "choices" some (.obj [])
  r.only ["compares", "defersReset", "mostWindow"]
  return {
    compares := ← flag r "compares" own.compares, defersReset := ← flag r "defersReset" own.defersReset
    mostWindow := ← r.getD "mostWindow" Json.nat? own.mostWindow }

def eventOf : StreamEvent → Json
  | .opened id => .arr [.str "opened", ofNat id]
  | .readable id => .arr [.str "readable", ofNat id]
  | .reset id code => .arr [.str "reset", ofNat id, ofNat code]
  | .stopped id code => .arr [.str "stopped", ofNat id, ofNat code]
  | .writable id => .arr [.str "writable", ofNat id]
  | .openable isOneWay => .arr [.str "openable", .bool isOneWay]
  | .finished id => .arr [.str "finished", ofNat id]

def eventsOf (all : List StreamEvent) : Json := .arr (all.map eventOf)

/-- Take frames, up to the first one that is an error. A frame that is about no stream asks for nothing here. -/
def takeFrames (own : Streams) (events : List StreamEvent) : List Frame → Except Nat (Streams × List StreamEvent)
  | [] => .ok (own, events)
  | frame :: rest =>
    match own.receive frame with
    | some (.ok (own, more)) => takeFrames own (events ++ more) rest
    | some (.error code) => .error code
    | none => takeFrames own events rest

def sendStateName : SendState → String
  | .ready => "Ready" | .send => "Send" | .dataSent => "Data Sent" | .resetSent => "Reset Sent" | .dataRecvd => "Data Recvd" | .resetRecvd => "Reset Recvd"

def receiveStateName : ReceiveState → String
  | .recv => "Recv" | .sizeKnown => "Size Known" | .dataRecvd => "Data Recvd" | .dataRead => "Data Read" | .resetRecvd => "Reset Recvd" | .resetRead => "Reset Read"

def streamOf (own : Streams) (id : Nat) : Json :=
  let bits := StreamKind.of id
  match own.stream? id with
  | none => .obj [("isClosed", .bool (own.wasOpened id))]
  | some stream =>
    let both := match stream.sending, stream.receiving with
      | some sending, some receiving => named (StreamState.of sending.state receiving.state stream.isUsed)
      | _, _ => .null
    .obj [("isServers", .bool bits.isServers), ("isOneWay", .bool bits.isOneWay),
      ("sending", ofOption (fun (one : Sending) => .str (sendStateName one.state)) stream.sending),
      ("receiving", ofOption (fun (one : Receiving) => .str (receiveStateName one.state)) stream.receiving), ("both", both),
      ("waiting", ofOption (fun (one : Receiving) => .arr (one.pieces.outOfOrder.map fun (place, bytes) => .arr [ofNat place, .ofHex bytes])) stream.receiving),
      ("size", ofOption (fun (one : Receiving) => ofNat one.pieces.size) stream.receiving),
      ("credit", ofOption (fun (one : Sending) => ofNat one.credit) stream.sending)]

/-- The kinds of packets, with the names of the text. -/
def packetKinds : List (String × PacketKind) := [("Initial", .initial), ("0-RTT", .zeroRtt), ("Handshake", .handshake), ("1-RTT", .oneRtt)]

/-- The rules about a frame. -/
def rulesOf (frame : Frame) : Json :=
  .obj [("packets", .arr ((packetKinds.filter fun (_, kind) => frame.isAllowed kind).map fun (name, _) => .str name)), ("isEliciting", .bool frame.isEliciting),
    ("isInFlight", .bool frame.isInFlight), ("isProbing", .bool frame.isProbing), ("isControlled", .bool frame.isControlled)]

/-- A number as it goes over the network, and as it is found again. -/
def packetNumber (r : Json) : Answer := do
  let number ← nat r "number"
  let some bytes := packetNumberSize number (← nat? r "acked") | return .null
  let short := number % 2 ^ (8 * bytes)
  return .obj [("bytes", .ofHex (Crypto.ofNatBE bytes short)), ("whole", ofNat (decodePacketNumber (← nat? r "largest") short bytes))]

/-- The answer to a question about streams of QUIC, and what is there behind it. -/
def askQuic (own : QuicStreams) (r : Json) : Except String (Json × QuicStreams) := do
  let with' (streams : Streams) (events : List StreamEvent := []) : Json × QuicStreams := (eventsOf events, { own with streams })
  match ← r.get "do" Json.str? with
  | "streams" =>
    let isServer ← flag r "isServer"
    let streams := Streams.start isServer (← parametersFrom r "ours" isServer) (← parametersFrom r "theirs" !isServer) (← streamChoices r)
    return (eventsOf [], { streams })
  | "hear" =>
    let (streams, events) := own.streams.hear (← parametersFrom r "theirs" !own.streams.isServer)
    return with' streams events
  | "open" =>
    let (id, streams) := own.streams.openNew (← flag r "isOneWay")
    return (ofOption ofNat id, { own with streams })
  | "write" =>
    let (bytes, isEnd) := (← digits r "bytes", ← flag r "isEnd")
    return with' (own.streams.onSending (← nat r "id") fun one => if isEnd then (one.write bytes).finish else one.write bytes)
  | "abort" =>
    let code ← nat r "code"
    return with' (own.streams.onSending (← nat r "id") (·.abort code))
  | "stop" => return with' (own.streams.stopReading (← nat r "id") (← nat r "code"))
  | "prioritize" => return with' (own.streams.prioritize (← nat r "id") (← nat r "urgency"))
  | "read" =>
    let ((bytes, isEnd), streams) := own.streams.read (← nat r "id") (← nat r "most")
    return (.obj [("bytes", .ofHex bytes), ("isEnd", .bool isEnd)], { own with streams })
  | "frames" =>
    let some payload := (PacketPayload.codec.parse (← digits r "bytes")).toOption | return (.obj [("error", ofNat ErrorCode.FRAME_ENCODING_ERROR)], own)
    match takeFrames own.streams [] payload.frame with
    | .ok (streams, events) => return with' streams events
    | .error code => return (.obj [("error", ofNat code)], own)
  | "take" =>
    match own.streams.take (← nat r "most") with
    | some (frame, carried, streams) =>
      return (.obj [("number", ofNat own.next), ("bytes", ofOption .ofHex (Frame.codec.write frame).toOption)],
        { streams, out := own.out ++ [(own.next, carried)], next := own.next + 1 })
    | none => return (.bool own.streams.hasFrames, own)
  | "raise" => return with' (own.streams.raise (← nat r "now") (← nat r "rtt"))
  | "acked" =>
    let numbers ← r.get "numbers" fun all => (Json.arr? all).bind (·.mapM Json.nat?)
    let (gone, out) := own.out.partition fun (number, _) => numbers.contains number
    let (streams, events) := gone.foldl (init := (own.streams, [])) fun (streams, events) (_, carried) =>
      let (streams, more) := streams.acked carried; (streams, events ++ more)
    return (eventsOf events, { own with streams, out })
  | "lost" =>
    let numbers ← r.get "numbers" fun all => (Json.arr? all).bind (·.mapM Json.nat?)
    let gone := own.out.filter fun (number, _) => numbers.contains number
    return with' (gone.foldl (fun streams (_, carried) => streams.lost carried) own.streams)
  | "remind" => return with' own.streams.remind
  | "stream" => return (streamOf own.streams (← nat r "id"), own)
  | "parameters" => return (← parameters r, own)
  | "number" => return (← packetNumber r, own)
  | "rules" =>
    let some payload := (PacketPayload.codec.parse (← digits r "bytes")).toOption | return (.obj [("error", ofNat ErrorCode.FRAME_ENCODING_ERROR)], own)
    return (.arr (payload.frame.map rulesOf), own)
  | other => throw s!"nothing to do for `{other}`"

end Net.Run
