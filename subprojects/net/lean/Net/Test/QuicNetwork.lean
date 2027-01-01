import Net.Test.QuicStreams

/-!
# Two endpoints of QUIC's streams and a network

A client and a server that write, read, end, reset and stop streams at random, over a network that loses packets, swaps them, and is slow, so that packets are also taken as lost that come later. What is
checked is what the text promises whoever uses streams (RFC 9000, 2.2; RFC 9000, 4.4).
-/

namespace Net.Test.QuicNetwork

open Net.Quic Net.Test.QuicStreams

/-- Numbers that look random, each from the one before. -/
def step (state : Nat) : Nat :=
  (state * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A number below `count`, from the state that `step` gives. -/
def below (state count : Nat) : Nat :=
  state / 2 ^ 33 % max count 1

/-- A packet: its number, and its frames with what their sender has to know of them. -/
structure Packet where
  number : Nat
  frames : List (Frame × Streams.Carried)

/-- An endpoint and its application. -/
structure End where
  streams : Streams
  next : Nat := 0
  /-- The packets that went out and that are not acknowledged. -/
  out : List Packet := []
  /-- The numbers of those that came. -/
  seen : List Nat := []
  /-- What was written to each stream, and what was read of each. -/
  wrote : List (Nat × Bytes) := []
  read : List (Nat × Bytes) := []
  /-- The streams that it gave up, or that its peer did. -/
  cut : List Nat := []
  failed : Option Nat := none

def set (id : Nat) (bytes : Bytes) (all : List (Nat × Bytes)) : List (Nat × Bytes) :=
  (id, bytes) :: all.filter (·.1 ≠ id)

/-- Open a stream and write all of this to it. -/
def End.begin (own : End) (isOneWay : Bool) (data : Bytes) : End :=
  match own.streams.openNew isOneWay with
  | (some id, streams) => { own with streams := written streams id data, wrote := set id data own.wrote }
  | (none, streams) => { own with streams }

/-- Send a packet of at most this many bytes, when there is something to send. -/
def End.send (own : End) (room now : Nat) : Option (Packet × End) :=
  let (frames, streams) := fill (own.streams.raise now 10) room 20
  if frames.isEmpty then none
  else
    let packet := { number := own.next, frames }
    some (packet, { own with streams, next := own.next + 1, out := own.out ++ [packet] })
where
  fill (own : Streams) (room : Nat) : (fuel : Nat) → List (Frame × Streams.Carried) × Streams
    | 0 => ([], own)
    | fuel + 1 =>
      match own.take room with
      | some (frame, carried, own) =>
        let (rest, own) := fill own (room - ((Frame.codec.write frame).toOption.map (·.size)).getD room) fuel
        ((frame, carried) :: rest, own)
      | none => ([], own)

/-- Take a packet: the server answers each stream that the client opens, with the same bytes twice. -/
def End.receive (own : End) (packet : Packet) (answer : Nat → Bytes) : End :=
  if own.seen.contains packet.number then own else
  packet.frames.foldl (init := { own with seen := packet.number :: own.seen }) fun own (frame, _) =>
    match own.streams.receive frame with
    | some (.ok (streams, events)) =>
      events.foldl (init := { own with streams }) fun own event =>
        match event with
        | .opened id =>
          if (own.streams.stream? id).any (·.sending.isSome) then
            { own with streams := written own.streams id (answer id), wrote := set id (answer id) own.wrote }
          else own
        | .reset id _ | .stopped id _ => { own with cut := id :: own.cut }
        | _ => own
    | some (.error code) => { own with failed := some code }
    | none => { own with failed := some 0 }

/-- A packet of ours was acknowledged, or is taken as lost. -/
def End.hear (own : End) (number : Nat) (isLost : Bool) : End :=
  match own.out.find? (·.number = number) with
  | some packet =>
    if isLost then { own with streams := packet.frames.foldl (fun streams (_, carried) => streams.lost carried) own.streams }
    else { own with
      streams := packet.frames.foldl (fun streams (_, carried) => (streams.acked carried).1) own.streams, out := own.out.filter (·.number ≠ number) }
  | none => own

/-- Read at most this much of a stream. -/
def End.take (own : End) (id most : Nat) : End :=
  let ((bytes, _), streams) := own.streams.read id most
  { own with streams, read := set id (((own.read.lookup id).getD .empty) ++ bytes) own.read }

/-- Both, and the packets on their way from each. -/
structure Net where
  ends : End × End
  ways : List Packet × List Packet := ([], [])
  random : Nat

/-- What the server answers on a stream. -/
def answer (id : Nat) : Bytes :=
  bytes (37 * (id + 3)) id

/-- One event, picked by a number: who does it, and what. -/
def Net.step (own : Net) (now : Nat) : Net :=
  let random := QuicNetwork.step own.random
  let more := QuicNetwork.step random
  let isClient := below random 2 = 0
  let (here, there) := if isClient then own.ends else own.ends.swap
  let (out, back) := if isClient then own.ways else own.ways.swap
  let pick := below more 64
  let (here, there, out) := match below random 16 / 2 with
    | 0 | 1 =>
      match here.send (30 + below more 60) now with
      | some (packet, here) => (here, there, out ++ [packet])
      | none => (here, there, out)
    | 2 | 3 =>
      -- A packet comes, any of them, and its sender knows that at once or never.
      match out[pick % max out.length 1]? with
      | some packet =>
        let there := there.receive packet answer
        (if below more 7 = 0 then here else here.hear packet.number false, there, out.filter (·.number ≠ packet.number))
      | none => (here, there, out)
    | 4 => (here, there, out.eraseIdx (pick % max out.length 1))
    | 5 => match here.out[pick % max here.out.length 1]? with
      | some packet => (here.hear packet.number true, there, out)
      | none => (here, there, out)
    | 6 => (match here.streams.all[pick % max here.streams.all.length 1]? with
      | some stream => here.take stream.id (below more 90)
      | none => here, there, out)
    | _ => (if pick < 2 then
        match here.streams.all[below more 1000 % max here.streams.all.length 1]? with
        | some stream =>
          let streams := if pick = 0 then here.streams.onSending stream.id (·.abort 5) else here.streams.stopReading stream.id 6
          { here with streams, cut := stream.id :: here.cut }
        | none => here
      else here, there, out)
  { ends := if isClient then (here, there) else (there, here), ways := if isClient then (out, back) else (back, out), random := more }

/-- Let everything come to an end: all that is not acknowledged is taken as lost, and now each packet comes and is acknowledged, and all is read. -/
def Net.settle (own : Net) (now : Nat) : (rounds : Nat) → Net
  | 0 => own
  | rounds + 1 =>
    let (client, server) := own.ends
    let (client, server) := turn client server
    let (server, client) := turn server client
    { own with ends := (client, server) }.settle (now + 1000) rounds
where
  turn (here there : End) : End × End :=
    let here := here.out.foldl (fun here packet => here.hear packet.number true) { here with out := here.out }
    let here := here.streams.all.foldl (fun here stream => here.take stream.id 100000) here
    (List.range 40).foldl (init := (here, there)) fun (here, there) _ =>
      match here.send 90 now with
      | some (packet, here) => (here.hear packet.number false, there.receive packet answer)
      | none => (here, there)

/-- What both allow each other. -/
def limits : Parameters :=
  { initial_max_data := 300, initial_max_stream_data_bidi_local := 120, initial_max_stream_data_bidi_remote := 100, initial_max_stream_data_uni := 80,
    initial_max_streams_bidi := 4, initial_max_streams_uni := 3 }

/-- The connection behind so many events, from a number. -/
def run (seed events : Nat) : Net :=
  let client := [(false, 400), (true, 250), (false, 0), (false, 90), (true, 1)].foldl (init := ({ streams := .start false limits limits } : End))
    fun own (isOneWay, count) => own.begin isOneWay (bytes count (count / 7))
  let server := ({ streams := .start true limits limits } : End).begin true (bytes 333 5)
  let begun : Net := { ends := (client, server), random := seed }
  ((List.range events).foldl (init := begun) fun own i => own.step (100 * i)).settle 1000000 60

/-- Whether one endpoint has read what the other one wrote: all of it, or for a stream that somebody gave up the beginning. -/
def agrees (reader writer : End) : Bool :=
  writer.wrote.all fun (id, data) =>
    let got := (reader.read.lookup id).getD .empty
    if reader.cut.contains id || writer.cut.contains id then got == data.extract 0 got.size else got == data

/-- What has to hold in the end: nobody saw an error, all streams are closed and gone, each has read what the other wrote, and both count the same bytes for the limit of the connection. -/
def isGood (own : Net) : Bool :=
  let (client, server) := own.ends
  client.failed.isNone && server.failed.isNone && client.streams.all.isEmpty && server.streams.all.isEmpty && agrees client server && agrees server client &&
    client.streams.received == server.streams.allowed.used && server.streams.received == client.streams.allowed.used &&
    client.streams.used == client.streams.received && server.streams.used == server.streams.received

/-- spec 069 FR9: whatever a network does with the packets, in the end both have read what the other one wrote, "[e]ndpoints need to eventually agree on the amount of flow control credit that has been
consumed on every stream" (see RFC 9000, 4.4), and nothing is left of any stream. -/
def streams_over_a_network : Bool :=
  (List.range 60).all fun seed => isGood (run (seed * 7919 + 1) (seed * 9))

#guard streams_over_a_network

end Net.Test.QuicNetwork
