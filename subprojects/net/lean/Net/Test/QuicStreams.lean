import Compression.Bytes
import Net.Gen.Registries.Quic
import Net.Quic.Streams

/-!
# Tests of the streams of QUIC

The states of a stream as both figures of RFC 9000, 3 have them, the limits, every error, and two endpoints that talk over a network that loses
packets, swaps them and brings some twice.
-/

namespace Net.Test.QuicStreams

open Net.Quic

/-! ## States -/

/-- spec 069 FR9: the states of both parts of a stream: every arrow of the two figures, and no other move (RFC 9000, 3.1; RFC 9000, 3.2). -/
theorem moves_of_streams :
    let sending : List SendState := [.ready, .send, .dataSent, .resetSent, .dataRecvd, .resetRecvd]
    let receiving : List ReceiveState := [.recv, .sizeKnown, .dataRecvd, .dataRead, .resetRecvd, .resetRead]
    sending.map (·.after .sendStream) = [some .send, some .send, some .dataSent, none, none, none] ∧
    sending.map (·.after .sendBlocked) = [some .send, some .send, none, none, none, none] ∧
    sending.map (·.after .sendFin) = [none, some .dataSent, some .dataSent, none, none, none] ∧
    sending.map (·.after .sendReset) = [some .resetSent, some .resetSent, some .resetSent, some .resetSent, none, none] ∧
    sending.map (·.after .allAcked) = [none, none, some .dataRecvd, some .dataRecvd, none, none] ∧
    sending.map (·.after .resetAcked) = [none, none, none, some .resetRecvd, none, none] ∧
    receiving.map (·.after .receiveFin) = [some .sizeKnown, some .sizeKnown, none, none, none, none] ∧
    receiving.map (·.after .allReceived) = [none, some .dataRecvd, none, none, none, none] ∧
    receiving.map (·.after .readAll) = [none, none, some .dataRead, none, none, none] ∧
    receiving.map (·.after .receiveReset) = [some .resetRecvd, some .resetRecvd, some .dataRecvd, none, none, none] ∧
    receiving.map (·.after .readReset) = [none, none, none, none, some .resetRead, none] := by
  decide +kernel

/-- The states of the sending part as the text writes them, and those of the receiving one. -/
def sendNames : List (String × SendState) :=
  [("Ready", .ready), ("Send", .send), ("Data Sent", .dataSent), ("Reset Sent", .resetSent), ("Data Recvd", .dataRecvd), ("Reset Recvd", .resetRecvd)]
def receiveNames : List (String × ReceiveState) :=
  [("Recv", .recv), ("Size Known", .sizeKnown), ("Data Recvd", .dataRecvd), ("Data Read", .dataRead), ("Reset Recvd", .resetRecvd), ("Reset Read", .resetRead)]
def compositeNames : List (String × StreamState) :=
  [("idle", .idle), ("open", .open), ("half-closed (remote)", .halfClosedRemote), ("half-closed (local)", .halfClosedLocal), ("closed", .closed)]

/-- spec 069 FR9: every line of the table that maps both states to one of HTTP/2's (RFC 9000, 3.4), with a stream that had no frame for the first one and one that
had for the others. The table has all 36 pairs of states, one of them twice. -/
def states_as_of_http2 : Bool :=
  let lines := compositeStates.flatMap fun (sending, receiving, both) =>
    (sending.splitOn " / ").flatMap fun one => (receiving.splitOn " / ").filterMap fun other => do
      return (← sendNames.lookup one, ← receiveNames.lookup ((other.splitOn " (").headD ""), ← compositeNames.lookup both)
  lines.length == 37 && lines.all fun (sending, receiving, both) => StreamState.of sending receiving (both != .idle) == both

#guard states_as_of_http2

/-! ## IDs -/

/-- spec 069 FR9: the types of streams as the table names them (RFC 9000, 2.1), and "a server that receives a unidirectional stream limit of 3 is permitted to open streams 3,
7, and 11, but not stream 15" (RFC 9000, 19.11). -/
theorem numbers_of_streams :
    streamTypes.map (fun (bits, name) => (StreamKind.of bits, name)) = [
      ({ isServers := false, isOneWay := false }, "Client-Initiated, Bidirectional"), ({ isServers := true, isOneWay := false }, "Server-Initiated, Bidirectional"),
      ({ isServers := false, isOneWay := true }, "Client-Initiated, Unidirectional"), ({ isServers := true, isOneWay := true }, "Server-Initiated, Unidirectional")] ∧
    (let server := Streams.start true {} { initial_max_streams_uni := 3 }
     let (a, server) := server.openNew true
     let (b, server) := server.openNew true
     let (c, server) := server.openNew true
     let (d, server) := server.openNew true
     [a, b, c, d] = [some 3, some 7, some 11, none] ∧ server.wantsUni ∧ (server.openNew false).1 = none) := by
  decide +kernel

/-! ## What a peer may not do -/

/-- The code of the error that some frames end in, one behind the other, or `none`. -/
def code? (own : Streams) : List Frame → Option Nat
  | [] => none
  | frame :: rest =>
    match own.receive frame with
    | some (.ok (own, _)) => code? own rest
    | some (.error code) => some code
    | none => code? own rest

/-- The streams behind some frames, and what the application was told. -/
def behind (own : Streams) (frames : List Frame) : Streams × List StreamEvent :=
  frames.foldl (init := (own, [])) fun (own, events) frame =>
    match own.receive frame with
    | some (.ok (own, more)) => (own, events ++ more)
    | _ => (own, events)

def data (id place : Nat) (bytes : Bytes) (fin : Bool := false) : Frame :=
  .stream { fin, stream_id := .of id, offset := some (.of place), stream_data := bytes }
def reset (id code size : Nat) : Frame :=
  .reset_stream { stream_id := .of id, application_protocol_error_code := .of code, final_size := .of size }
def stop (id code : Nat) : Frame :=
  .stop_sending { stream_id := .of id, application_protocol_error_code := .of code }
def limit (id most : Nat) : Frame :=
  .max_stream_data { stream_id := .of id, maximum_stream_data := .of most }
def blocked (id most : Nat) : Frame :=
  .stream_data_blocked { stream_id := .of id, maximum_stream_data := .of most }

/-- Some bytes, each another one. -/
def bytes (count : Nat) (first : Nat := 0) : Bytes :=
  ⟨((List.range count).map fun i => (first + i).toUInt8).toArray⟩

/-- What a client and its server allow each other here. -/
def both : Parameters :=
  { initial_max_data := 100, initial_max_stream_data_bidi_local := 40, initial_max_stream_data_bidi_remote := 50, initial_max_stream_data_uni := 60,
    initial_max_streams_bidi := 2, initial_max_streams_uni := 3 }

def client : Streams := .start false both both
def server : Streams := .start true both both

/-- A client that has opened a stream of each kind: 0 and 2. -/
def opened : Streams := ((client.openNew false).2.openNew true).2

/-- spec 069 FR9: who may send which frame on which stream. The client here has opened 0 and 2, and the peer may open 1, 5, 3, 7 and 11: on a stream in the other direction, and on
one of ours that is not there, every frame is an error of the state, and one of the peer's above its limit is an error of the limit (RFC 9000, 19.4; RFC 9000, 19.5; RFC 9000, 19.8;
RFC 9000, 19.10; RFC 9000, 19.13; RFC 9000, 4.6). -/
theorem streams_that_a_peer_may_use :
    let (state, count) := (some ErrorCode.STREAM_STATE_ERROR, some ErrorCode.STREAM_LIMIT_ERROR)
    let ids := [0, 4, 2, 6, 1, 5, 9, 3, 11, 15]
    let sent (frame : Nat → Frame) := ids.map fun id => code? opened [frame id]
    let sends := [none, state, state, state, none, none, count, none, none, count]
    let takes := [none, state, none, state, none, none, count, state, state, state]
    sent (data · 0 (bytes 3)) = sends ∧ sent (reset · 7 3) = sends ∧ sent (blocked · 3) = sends ∧ sent (stop · 7) = takes ∧ sent (limit · 99) = takes := by
  decide +kernel

/-- spec 069 FR9: how much a peer may send: on each kind of stream as the parameters say, and on all of them together; what it sends twice counts once, and what it only skipped counts
too. The size of a stream that it ends or resets counts as well, and a stream that is closed still does (RFC 9000, 4.1; RFC 9000, 4.5; RFC 9000, 19.9; RFC 9000, 19.10). -/
theorem bytes_that_a_peer_may_send :
    let flow := some ErrorCode.FLOW_CONTROL_ERROR
    [39, 40, 41].map (fun count => code? opened [data 0 0 (bytes count)]) = [none, none, flow] ∧
    [49, 50, 51].map (fun count => code? opened [data 1 0 (bytes count)]) = [none, none, flow] ∧
    [59, 60, 61].map (fun count => code? opened [data 3 0 (bytes count)]) = [none, none, flow] ∧
    [(39, 1), (40, 1), (40, 0), (41, 0)].map (fun (place, count) => code? opened [data 0 place (bytes count)]) = [none, flow, none, flow] ∧
    [(50, 0), (49, 1), (50, 1)].map (fun (last, more) => code? opened [data 1 0 (bytes 50), data 1 0 (bytes last), data 5 49 (bytes more)]) = [none, none, none] ∧
    [0, 1].map (fun more => code? opened [data 1 0 (bytes 50), data 5 49 (bytes 1), data 3 0 (bytes more)]) = [none, flow] ∧
    [40, 41].map (fun size => code? opened [data 3 0 (bytes 60), reset 1 7 size]) = [none, flow] ∧
    [40, 41].map (fun count => code? opened [reset 3 7 60, data 1 0 (bytes count)]) = [none, flow] ∧
    [60, 61].map (fun size => code? opened [reset 3 7 size]) = [none, flow] := by
  decide +kernel

/-- spec 069 FR9: the three ways in which the size of a stream can be wrong (RFC 9000, 20.1; RFC 9000, 4.5), each with a STREAM frame and with a RESET_STREAM, and that the same size again
is none of them. An offset that no stream can have is an error of its own (RFC 9000, 19.8). -/
theorem sizes_of_streams :
    let size := some ErrorCode.FINAL_SIZE_ERROR
    let ended := [data 1 0 (bytes 10) true]
    [data 1 10 (bytes 1), data 1 9 (bytes 1), data 1 10 (bytes 0) true, data 1 9 (bytes 0) true, data 1 11 (bytes 0) true, reset 1 7 10, reset 1 7 9, reset 1 7 11].map
      (fun next => code? opened (ended ++ [next])) = [size, none, none, size, size, none, size, size] ∧
    [data 1 5 (bytes 4) true, data 1 5 (bytes 5) true, reset 1 7 9, reset 1 7 10].map (fun next => code? opened [data 1 0 (bytes 10), next]) = [size, none, size, none] ∧
    [data 1 0 (bytes 10), data 1 0 (bytes 11), reset 1 8 10, reset 1 7 12].map (fun next => code? opened [reset 1 7 10, next]) = [none, size, none, size] ∧
    (let wide := Streams.start false { both with initial_max_data := mostNumber, initial_max_stream_data_bidi_remote := mostNumber }
     [(mostNumber, 0), (mostNumber - 1, 1), (mostNumber, 1)].map (fun (place, count) => code? wide [data 1 place (bytes count)]) =
       [none, none, some ErrorCode.FRAME_ENCODING_ERROR]) := by
  decide +kernel

/-- spec 069 FR9: counts of streams above 2^60 are refused (RFC 9000, 19.11; RFC 9000, 19.14), and the two frames that only tell of a limit ask for nothing. -/
theorem counts_of_streams :
    let wrong := some ErrorCode.FRAME_ENCODING_ERROR
    [(0x12, mostStreams), (0x12, mostStreams + 1), (0x13, mostStreams), (0x13, mostStreams + 1)].map
      (fun (type, count) => code? client [.max_streams { type, maximum_streams := .of count }]) = [none, wrong, none, wrong] ∧
    [(0x16, mostStreams), (0x16, mostStreams + 1), (0x17, mostStreams), (0x17, mostStreams + 1)].map
      (fun (type, count) => code? client [.streams_blocked { type, maximum_streams := .of count }]) = [none, wrong, none, wrong] ∧
    behind client [.data_blocked { maximum_data := 0 }, .streams_blocked { type := 0x16, maximum_streams := 0 }] = (client, []) ∧
    (client.receive (.ping {})).isNone := by
  decide +kernel

/-- spec 069 FR9: other bytes at a place that came before are an error only for who compares them, and "the offset is 0" when a frame has none (RFC 9000, 2.2; RFC 9000, 19.8). -/
theorem bytes_that_change :
    let strict := { opened with choices := { compares := true } }
    let other := [data 0 2 (bytes 4), data 0 4 (bytes 4 4), data 0 4 (bytes 4 5)]
    other.map (fun next => code? strict [data 0 2 (bytes 4 2), next]) = [some ErrorCode.PROTOCOL_VIOLATION, none, some ErrorCode.PROTOCOL_VIOLATION] ∧
    other.map (fun next => code? opened [data 0 2 (bytes 4 2), next]) = [none, none, none] ∧
    ((behind opened [data 0 2 (bytes 4 2), .stream { stream_id := 0, stream_data := bytes 3 }]).1.read 0 99).1 = (bytes 6, false) := by
  decide +kernel

/-! ## What goes out -/

/-- All frames that go out, each in at most this many bytes, and what stays. -/
def sent (own : Streams) (room : Nat) : (fuel : Nat) → List (Frame × Streams.Carried) × Streams
  | 0 => ([], own)
  | fuel + 1 =>
    match own.take room with
    | some (frame, carried, own) => let (rest, own) := sent own room fuel; ((frame, carried) :: rest, own)
    | none => ([], own)

def written (own : Streams) (id : Nat) (all : Bytes) (isEnd : Bool := true) : Streams :=
  own.onSending id fun one => if isEnd then (one.write all).finish else one.write all

/-- spec 069 FR9: data goes out as far as the limits of the stream and of the connection allow, in frames that have no more bytes than asked, and the end goes with the last of it. Who
is kept back says so once for each limit, and a limit that is no larger changes nothing (RFC 9000, 4.1; RFC 9000, 19.8; RFC 9000, 19.12; RFC 9000, 19.13). -/
def data_goes_out : Bool :=
    let frame (place : Option Nat) (bytes : Bytes) (fin : Bool) : Frame :=
      .stream { fin, stream_id := 0, offset := place.map .of, stream_data := bytes }
    let (first, own) := sent (written opened 0 (bytes 60)) 30 9
    let (second, own) := sent (behind own [limit 0 49, limit 0 50]).1 30 9
    let (third, own) := sent (behind own [limit 0 70]).1 30 9
    first.map (·.1) == [frame none (bytes 27) false, frame (some 27) (bytes 23 27) false, blocked 0 50] && second == [] &&
    third.map (·.1) == [frame (some 50) (bytes 10 50) true] && (sent (own.acked (.stream 0 0 60 true)).1 30 9).1 == [] &&
    (sent (written opened 0 .empty) 30 9).1.map (·.1) == [frame none .empty true] &&
    -- 50 of them go out on stream 0, and 50 on the other one, which could have 10 more.
    (let (first, own) := sent (written (written opened 0 (bytes 50)) 2 (bytes 60)) 99 9
     first.map (·.1) == [frame none (bytes 50) true, .stream { stream_id := 2, stream_data := bytes 50 }, .data_blocked { maximum_data := 100 }] &&
     (sent (behind own [.max_data { maximum_data := 99 }]).1 99 9).1 == [] &&
     (sent (behind own [.max_data { maximum_data := 105 }]).1 99 9).1.map (·.1) =
       [.stream { stream_id := 2, offset := some 50, stream_data := bytes 5 50 }, .data_blocked { maximum_data := 105 }])

#guard data_goes_out

/-- spec 069 FR9: what was lost goes out before new data, but for what came in another packet; what is acknowledged behind a loss does not go out again; and the stream is done once all
has come, the end too (RFC 9000, 13.3; RFC 9000, 3.1). -/
def lost_data_goes_out_again : Bool :=
    let (_, own) := sent (written opened 0 (bytes 40) false) 23 2
    let again := own.lost (.stream 0 0 20 false)
    let (first, next) := sent (written again 0 (bytes 5 40)) 99 9
    let part (own : Streams) := (own.stream? 0).bind (·.sending)
    first.map (·.1) == [data 0 0 (bytes 20), data 0 39 (bytes 6 39) true].map (fun
      | .stream frame => .stream { frame with offset := frame.offset.bind fun place => if place == 0 then none else some place }
      | other => other) &&
    (sent (again.acked (.stream 0 0 20 false)).1 99 9).1 == [(data 0 39 (bytes 1 39), .stream 0 39 40 false)] &&
    (let ended := (next.acked (.stream 0 0 20 false)).1.acked (.stream 0 20 39 false)
     (part ended.1).map (·.state) == some .dataSent && ended.2 == [] &&
     (let done := ended.1.acked (.stream 0 39 45 true); (part done.1).map (·.state) == some .dataRecvd && done.2 == [.finished 0]) &&
     (part (ended.1.acked (.stream 0 39 45 false)).1).map (·.state) == some .dataSent)

#guard lost_data_goes_out_again

/-- spec 069 FR9: who gives up sending says it with the bytes that went out, and the frame is the same when it goes out again; who is asked to stop answers with the code that it got, at once, or
when all has gone out only once something of it is lost, if it waits for that (RFC 9000, 3.5; RFC 9000, 13.3; RFC 9000, 19.4). -/
def streams_that_are_given_up : Bool :=
    let (_, own) := sent (written opened 0 (bytes 40) false) 23 1
    let given := own.onSending 0 (·.abort 9)
    let (first, gone) := sent given 99 9
    let all := (sent (written opened 0 (bytes 40)) 99 9).2
    let waiting := (behind { all with choices := { defersReset := true } } [stop 0 8]).1
    first == [(reset 0 9 20, .reset 0)] && (sent (gone.lost (.reset 0)) 99 9).1 == first && (sent (gone.lost (.stream 0 0 20 false)) 99 9).1 == [] &&
    (sent (written gone 0 (bytes 5)) 99 9).1 == [] && (gone.acked (.reset 0)).2 == [.finished 0] &&
    (behind own [stop 0 8, stop 0 7]).2 == [.stopped 0 8] && (sent (behind own [stop 0 8, stop 0 7]).1 99 9).1 == [(reset 0 8 20, .reset 0)] &&
    (sent (behind opened [stop 0 8]).1 99 9).1 == [(reset 0 8 0, .reset 0)] &&
    (sent (behind all [stop 0 8]).1 99 9).1 == [(reset 0 8 40, .reset 0)] && (sent waiting 99 9).1 == [] &&
    (sent (waiting.lost (.stream 0 0 40 true)) 99 9).1 == [(reset 0 8 40, .reset 0)] && (waiting.acked (.stream 0 0 40 true)).2 == [.finished 0]

#guard streams_that_are_given_up

/-- spec 069 FR9: who stops reading asks the peer to stop, again when that is lost, and not once all data or a RESET_STREAM has come; what still comes counts for the limits and is read by nobody
(RFC 9000, 3.5). -/
def streams_that_nobody_reads : Bool :=
    let (half, whole) := ((behind opened [data 1 0 (bytes 10)]).1, (behind opened [data 1 0 (bytes 10) true]).1)
    let (first, gone) := sent (half.stopReading 1 9) 99 9
    first == [(stop 1 9, .stop 1)] && (sent (gone.lost (.stop 1)) 99 9).1 == first && (sent (whole.stopReading 1 9) 99 9).1 == [] &&
    (sent ((behind gone [reset 1 9 30]).1.lost (.stop 1)) 99 9).1 == [] && (behind gone [reset 1 9 30]).2 == [] &&
    (let more := behind gone [data 1 10 (bytes 20 10)]; more.2 == [] && more.1.received == 30 && more.1.used == 30 && (more.1.read 1 99).1 == (.empty, false)) &&
    code? gone [data 1 10 (bytes 41)] == some ErrorCode.FLOW_CONTROL_ERROR

#guard streams_that_nobody_reads

/-- spec 069 FR9: what an application is told of its peer's streams: that one is there, and with it those below it, that there is something to read, and the end or the reset of one (RFC 9000, 2.1; RFC 9000, 2.4;
RFC 9000, 3.2). Data that has all come is read also when a RESET_STREAM comes behind it, and of a stream that was reset nothing is. -/
def streams_of_a_peer : Bool :=
    let first := behind opened [data 5 2 (bytes 2 2)]
    let second := behind first.1 [data 5 0 (bytes 2), data 5 4 .empty true]
    first.2 == [.opened 1, .opened 5] && (first.1.read 5 99).1 == (.empty, false) && second.2 == [.readable 5, .readable 5] &&
    (second.1.read 5 3).1 == (bytes 3, false) && ((second.1.read 5 3).2.read 5 3).1 == (bytes 1 3, true) &&
    (let late := behind second.1 [reset 5 9 4]; late.2 == [] && (late.1.read 5 99).1 == (bytes 4, true)) &&
    (let given := behind first.1 [reset 5 9 4, data 5 0 (bytes 2)]; given.2 == [.reset 5 9] && (given.1.read 5 99).1 == (.empty, false) && given.1.used == 4) &&
    (behind opened [stop 1 9]).2 == [.opened 1, .stopped 1 9] && (behind opened [blocked 3 0]).2 == [.opened 3]

#guard streams_of_a_peer

/-- spec 069 FR9: limits grow with what was read and with the streams that are closed, once half of what was left is gone, and not for a stream whose size is known; a window that is used up within two
round trips gets twice as large; and only the newest limit goes out again when it was lost (RFC 9000, 4.2; RFC 9000, 4.6; RFC 9000, 13.3). -/
def limits_that_grow : Bool :=
    let some' (count : Nat) (fin : Bool := false) := ((behind opened [data 1 0 (bytes 50) fin]).1.read 1 count).2
    let frames (own : Streams) := (sent own 99 9).1.map (·.1)
    frames ((some' 24).raise 0 10) == [] && frames ((some' 25).raise 0 10) == [limit 1 75] && frames ((some' 50).raise 0 10) == [.max_data { maximum_data := 150 }, limit 1 100] &&
    frames ((some' 50 true).raise 0 10) == [.max_data { maximum_data := 150 }] &&
    (let (_, own) := sent ((some' 50).raise 1000 10) 99 9
     let next := ((behind own [data 1 50 (bytes 50)]).1.read 1 50).2
     frames (next.raise 1019 10) == [.max_data { maximum_data := 300 }, limit 1 200] && frames (next.raise 1020 10) == [.max_data { maximum_data := 200 }, limit 1 150] &&
     frames (own.lost (.limit 150)) == [.max_data { maximum_data := 150 }] && frames (own.lost (.limit 100)) == []) &&
    (let closed := ((behind opened [data 3 0 (bytes 1) true, data 7 0 (bytes 1) true]).1.read 3 9).2
     frames (closed.raise 0 10) == [] && frames ((closed.read 7 9).2.raise 0 10) == [.max_streams { type := 0x13, maximum_streams := 5 }])

#guard limits_that_grow

/-! ## Transport parameters -/

/-- The bytes of some parameters that are written one after the other, by the numbers that they have. -/
def parameters (all : List (Nat × Bytes)) : Bytes :=
  ((TransportParameters.codec.write { transport_parameter := all.map fun (id, value) =>
    { transport_parameter_id := .of id, transport_parameter_value := value } }).toOption).getD .empty

open Compression (hex)

/-- spec 069 FR9: what an endpoint says is what its peer reads, and what it leaves out has its default. -/
def parameters_come_back : Bool :=
  let id (count : Nat) := some (bytes count 7)
  let all : Parameters := {
    original_destination_connection_id := id 8, max_idle_timeout := 30000, stateless_reset_token := id 16, max_udp_payload_size := 1472, initial_max_data := 1048576
    initial_max_stream_data_bidi_local := 1, initial_max_stream_data_bidi_remote := 2, initial_max_stream_data_uni := 3, initial_max_streams_bidi := 100
    initial_max_streams_uni := 103, ack_delay_exponent := 10, max_ack_delay := 20, disable_active_migration := true
    preferred_address := some { ipv4_address := bytes 4, ipv4_port := 443, ipv6_address := bytes 16, ipv6_port := 444, connection_id := bytes 5, stateless_reset_token :=
                                bytes 16 3 }
    active_connection_id_limit := 8, initial_source_connection_id := id 20, retry_source_connection_id := id 0, max_datagram_frame_size := 65535, grease_quic_bit := true
    version_information := some { chosen_version := 1, available_versions := [1, 0x6b3343cf] } }
  let read (written : Option Bytes) : Option Parameters := written.bind fun bytes => (Parameters.read true bytes).toOption
  read all.write = some all && ({} : Parameters).write = some .empty && (Parameters.read false .empty).toOption = some {} &&
  ({ all with max_ack_delay := 2 ^ 14 } : Parameters).write.isNone &&
  -- Another order, and one that means nothing; but none twice.
  read (all.write [{ transport_parameter_id := .of (31 * 7 + 27), transport_parameter_value := bytes 3 }] List.reverse) = some all &&
  (all.write [{ transport_parameter_id := 1, transport_parameter_value := bytes 1 }]).isNone

#guard parameters_come_back

/-- spec 069 FR9: every value that is not allowed is refused, and the nearest one that is allowed is taken (RFC 9000, 18.2; RFC 9000, 7.4; RFC 9000, 4.6; RFC 9287, 3). -/
def parameters_that_are_refused : Bool :=
  let is (isServers : Bool) (all : List (Nat × Bytes)) : Bool := (Parameters.read isServers (parameters all)) matches .ok _
  let address (count : UInt8) := bytes 24 ++ ⟨#[count]⟩ ++ bytes (count.toNat + 16)
  (Parameters.read true (parameters [(10, hex "15")]) matches .error 8) &&
  [(3, hex "44af"), (3, hex "44b0"), (10, hex "15"), (10, hex "14"), (11, hex "8000 4000"), (11, hex "7fff"), (14, hex "01"), (14, hex "02"),
    (8, hex "d000 0000 0000 0001"), (8, hex "d000 0000 0000 0000"), (9, hex "d000 0000 0000 0001"), (9, hex "d000 0000 0000 0000"),
    -- A number with a byte behind it or without its last one, a token of 15 or 17 bytes, a flag with a value, an ID of 21 bytes.
    (4, hex "01 00"), (4, hex "40"), (4, .empty), (2, bytes 15), (2, bytes 17), (2, bytes 16), (12, hex "00"), (12, .empty), (15, bytes 21), (15, bytes 20),
    (0x2ab2, hex "00"), (0x2ab2, .empty), (13, address 0), (13, address 1), (13, address 20), (13, address 21), (17, hex "0000 0001 00"),
    (17, hex "0000 0001")].map (fun one => is true [one]) =
    [false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, true, false, true, false, true,
      false, true, false, true, true, false, false, true] &&
  -- Those that only a server says, one twice, and an address of a server without connection IDs.
  [0, 2, 13, 16].map (fun id => is false [(id, if id = 13 then address 1 else bytes 16)]) = [false, false, false, false] &&
  [0, 2, 13, 16].map (fun id => is true [(id, if id = 13 then address 1 else bytes 16)]) = [true, true, true, true] &&
  !is true [(4, hex "01"), (4, hex "01")] && !is true [(13, address 1), (15, .empty)] && is true [(13, address 1), (15, bytes 1)] && is true [(27, bytes 9), (58, .empty)]

#guard parameters_that_are_refused

/-- spec 069 FR9: what each parameter says of new streams: the limits of a server count for the streams of its client and the other way round (RFC 9000, 18.2), and those of a resumed connection until the new ones
are there (RFC 9000, 7.4.1). -/
def parameters_and_streams : Bool :=
  let theirs : Parameters := { both with initial_max_stream_data_bidi_local := 1, initial_max_stream_data_bidi_remote := 2, initial_max_stream_data_uni := 3 }
  let limits (own : Streams) (ids : List Nat) := ids.map fun id => (((own.stream? id).bind (·.sending)).map (·.limit), ((own.stream? id).bind (·.receiving)).map (·.credit.limit))
  let first := ((Streams.start false both theirs).openNew false).2.openNew true
  let early := ((Streams.start false both theirs.remembered).openNew false).2
  limits (behind first.2 [data 1 0 (bytes 1), data 3 0 (bytes 1)]).1 [0, 2, 1, 3] =
    [(some 2, some 40), (some 3, none), (some 1, some 50), (none, some 60)] &&
  limits (early.hear { theirs with initial_max_stream_data_bidi_remote := 9, initial_max_streams_bidi := 1 }).1 [0] = [(some 9, some 40)] &&
  ((Streams.start false both).openNew false).1 = none && ((Streams.start false both).hear theirs).2 = [.openable false, .openable true] &&
  { theirs with ack_delay_exponent := 9, max_ack_delay := 9, initial_source_connection_id := some (bytes 1), original_destination_connection_id := some (bytes 1),
                retry_source_connection_id := some (bytes 1), stateless_reset_token := some (bytes 16) }.remembered = theirs

#guard parameters_and_streams

/-- spec 069 FR9: the connection IDs that a server has to say, in the two handshakes that the text draws (RFC 9000, 7.3), and each of the mistakes that it names. -/
theorem ids_of_a_handshake :
    let (s1, s2, s3) := (bytes 8 1, bytes 8 2, bytes 8 3)
    let plain : Parameters := { original_destination_connection_id := some s1, initial_source_connection_id := some s3 }
    let retried := { plain with retry_source_connection_id := some s2 }
    let (one, two) := (({ original := s1, server := s3 } : Parameters.Ids), ({ original := s1, server := s3, retry := some s2 } : Parameters.Ids))
    let wrong := some ErrorCode.TRANSPORT_PARAMETER_ERROR
    [plain.idFailure? one, retried.idFailure? two] = [none, none] ∧
    [plain.idFailure? two, retried.idFailure? one, { plain with original_destination_connection_id := none }.idFailure? one,
      { plain with initial_source_connection_id := none }.idFailure? one, { plain with original_destination_connection_id := some s2 }.idFailure? one,
      { plain with initial_source_connection_id := some s2 }.idFailure? one, { retried with retry_source_connection_id := some s1 }.idFailure? two] = List.replicate 7 wrong := by
  decide +kernel

end Net.Test.QuicStreams
