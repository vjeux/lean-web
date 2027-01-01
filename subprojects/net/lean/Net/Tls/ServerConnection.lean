import Net.Tls.Connection
import Net.Tls.Server

/-!
# A server's connection of TLS 1.3

The handshake (`Net.Tls.Server`) in records (`Net.Tls.Channel`): bytes of the transport come in, bytes for it go out, and data and
events are for whoever runs the server. What is its own is how early data are passed over that it does not take (RFC 9846, 4.3.10), and
how many of those that it takes may come.
-/

namespace Net.Tls13

open Crypto

/-- What whoever runs a server gets to know, and what it has to do. -/
inductive Event.OfServer where
  /-- Bytes of the application, and whether they are early data, which somebody may have sent twice. "[T]he server might wish to treat
  data received after the handshake is complete differently" is why it is said. -/
  | data (bytes : Bytes) (isEarly : Bool)
  /-- What the handshake says (`Output.OfServer`), but for the messages and the keys. -/
  | handshake (what : Output.OfServer)
  /-- The client sends no more (RFC 9846, 6.1). -/
  | ended
  /-- It cancels the handshake (RFC 9846, 6.1). -/
  | canceled
  /-- The connection is over by an alert of the client or, `isOurs`, by one of ours. -/
  | failed (isOurs : Bool) (alert : Tls.AlertDescription)
  /-- The client speaks an older version; these bytes are its ClientHello. -/
  | older (bytes : Bytes)
deriving DecidableEq

/-- A connection: its records in both directions, and the handshake. -/
structure ServerConnection extends Channel where
  server : Server
  /-- How many bytes of early data still may come. -/
  earlyLeft : Nat := 0
  /-- How many bytes of records still may be passed over that have early data which nobody takes. -/
  skipLeft : Nat := 0

/-- What a step gives: the connection, the bytes for the transport, and the events. -/
abbrev Outcome.OfServer := ServerConnection × Bytes × List Event.OfServer

/-- One step behind another. -/
def ServerConnection.andThen (first : Outcome.OfServer) (next : ServerConnection → Outcome.OfServer) : Outcome.OfServer :=
  let (own, bytes, events) := first
  if own.isOver then first else let (own, more, others) := next own; (own, bytes ++ more, events ++ others)

/-- With what a step of its records gives. -/
def ServerConnection.on (own : ServerConnection) (step : Channel × Bytes) : ServerConnection × Bytes :=
  ({ own with toChannel := step.1 }, step.2)

/-- The end with an error of ours (RFC 9846, 6.2), as that of a client (`Connection.fail`): its secrets go too. -/
def ServerConnection.fail (own : ServerConnection) (why : Failure) : Outcome.OfServer :=
  let (_, bytes) := own.toChannel.alert why
  ({ server := { service := own.server.service, stage := .failed }, isOver := true }, bytes, [.failed true why])

/-- How many bytes of cleartext a protected record has at most, for what we send and for what we get, by what the client asks for and
the answer to it: `record_size_limit` for each side what that one says, and `max_fragment_length` one length for both, with the type
and the padding in it (RFC 8449, 4; RFC 6066, 4; RFC 9846, 5.4). "Even if a larger record size limit is provided by a peer, an endpoint
MUST NOT send records larger than the protocol-defined limit" (RFC 8449, 4). -/
def Server.limits (own : Server) : Nat × Nat :=
  let most := largestContent + 1
  match own.greeting.recordLimit, own.greeting.fragmentLength with
  | some theirs, _ => (min theirs most, min (own.service.recordLimit.getD most) most)
  | none, some length => (min length most, min length most)
  | none, none => (most, most)

/-- Messages that go out one behind the other under the same keys as one. -/
def coalescedOfServer : List Output.OfServer → List Output.OfServer
  | [] => []
  | output :: more => match output, coalescedOfServer more with
    | .send level message, .send other next :: rest =>
      if level == other then .send level (message ++ next) :: rest else output :: .send other next :: rest
    | _, rest => output :: rest

/-- The pieces of a message that go out in a record each. What goes out before there are keys, the ServerHello above all, has none that is longer than a
`max_fragment_length` of the client that the server follows, though its answer comes behind that, in the EncryptedExtensions: "the client and server MUST
immediately begin fragmenting messages (including handshake messages)" (RFC 6066, 4), and a client that has asked for it may have no room for more. Under
keys `Channel.write` cuts a message, and there `record_size_limit` counts too, for "[u]nprotected messages are not subject to this limit" (RFC 8449, 4). -/
def ServerConnection.piecesOf (own : ServerConnection) (message : Bytes) : List Bytes :=
  if own.writes.isSome then [message] else fragments (own.server.greeting.fragmentLength.getD largestContent) message

/-- What the handshake asks for, one after the other. -/
def ServerConnection.perform (own : ServerConnection) (outputs : List Output.OfServer) : Outcome.OfServer :=
  (if own.choices.coalesces then coalescedOfServer outputs else outputs).foldl (fun now output => andThen now fun own =>
    match output with
    | .send _ message =>
      let written := do
        (own.piecesOf message).foldlM (fun (channel, out) piece => do
          let (channel, bytes) ← channel.write .handshake piece
          return (channel, out ++ bytes)) (← own.withRoomFor message.size)
      match written with
      | some (channel, bytes) => ({ own with toChannel := channel }, bytes, [])
      | none => own.fail .internal_error
    | .writeWith level suite secret => match own.writeWith level suite secret with
      | some channel => ({ own with toChannel := channel }, .empty, [])
      | none => own.fail .internal_error
    | .readWith level suite secret => match own.readWith level suite secret with
      | .ok channel => ({ own with toChannel := channel }, .empty, [])
      | .error why => own.fail why
    | .changeCipherSpec => (own, own.changeCipherSpec, [])
    | .accepted protocol extensions =>
      let (theirLimit, ourLimit) := own.server.limits
      ({ own with theirLimit, ourLimit }, .empty, [.handshake (.accepted protocol extensions)])
    | .early isTaken =>
      let most := (own.server.chosen.map (·.2.mostEarly)).getD 0
      ({ own with earlyLeft := if isTaken then most else 0, skipLeft := if isTaken then 0 else own.server.service.mostSkipped },
        .empty, [.handshake (.early isTaken)])
    | output => (own, .empty, [.handshake output])) (own, .empty, [])

/-- A step of the handshake. -/
def ServerConnection.follow (own : ServerConnection) : Step.OfServer → Outcome.OfServer
  | .ok (server, outputs) => { own with server }.perform outputs
  | .error why => own.fail why

/-! ## What comes in -/

/-- Handshake messages of a record, one after the other (`Channel.messages`). A `KeyUpdate` is for the records, and every other one for
the handshake. In the middle of an answer to a request no other message may come (RFC 9846, 4.7.2), so there it is refused. -/
def ServerConnection.takeHandshake (own : ServerConnection) (content : Bytes) : Outcome.OfServer :=
  match own.messages content own.server.service.mostMessage with
  | .error why => own.fail why
  | .ok (channel, messages) => messages.foldl (fun now (message, behind) => andThen now fun own =>
      let own := { own with pending := behind }
      if message[0]? == some Tls.HandshakeType.key_update.value.toUInt8 && own.server.stage == .connected then
        match (Handshake.codec own.server.hash.outputSize .X509).parse message with
        | .ok { variant := .key_update update, .. } => match own.takeUpdate update.request_update with
          | .ok channel => ({ own with toChannel := channel }, .empty, [])
          | .error why => own.fail why
        | _ => own.fail .decode_error
      else
        let (after, bytes, events) := own.follow (own.server.receive message ((own.reads.map (·.2.secret)).getD .empty))
        if after.server.stage == .older then ({ after with isOver := true }, bytes, events ++ [.older message])
        -- A second ClientHello ends what is passed over in front of it.
        else ({ after with skipLeft := if after.server.stage == .greeted then 0 else after.skipLeft }, bytes, events))
      ({ own with toChannel := channel }, .empty, [])

/-- What a record has, by its type, as for a client (`Connection.takeContent`): between the pieces of a handshake message no other record
may come (RFC 9846, 5.1), and data only under keys for them: those for early data, as many as the ticket was good for, "[a] server
receiving more than max_early_data_size bytes of 0-RTT data SHOULD terminate the connection with an "unexpected_message" alert" (RFC
9846, 4.7.1), and those behind the handshake. -/
def ServerConnection.takeContent (own : ServerConnection) (type : Tls.ContentType) (content : Bytes) : Outcome.OfServer :=
  let level := own.reads.map (·.1)
  if type != .handshake && !own.pending.isEmpty then own.fail .unexpected_message
  else if type == .handshake then own.takeHandshake content
  else if type == .alert then match alertOf content with
    | .error why => own.fail why
    | .ok .ended => ({ own with isReadClosed := true }, .empty, [.ended])
    | .ok .canceled => (own, .empty, [.canceled])
    | .ok (.failed why) =>
      ({ server := { service := own.server.service, stage := .failed }, isOver := true }, .empty, [.failed false why])
  else if type == .application_data && level == some .application then
    (own, .empty, if content.size = 0 then [] else [.data content false])
  else if type == .application_data && level == some .early then
    if own.earlyLeft < content.size then own.fail .unexpected_message
    else ({ own with earlyLeft := own.earlyLeft - content.size }, .empty, if content.size = 0 then [] else [.data content true])
  else own.fail .unexpected_message

/-- One record.

* A `change_cipher_spec` of the single byte 1 says nothing behind the ClientHello and before the client's `Finished` (RFC 9846, 5), and
  any other one is an unexpected message. To a server that has kept nothing of the first ClientHello "this will appear as if it were
  the first message to be received. Servers operating statelessly MUST ignore these records" (RFC 9846, 4.3.2).
* Early data that nobody takes are passed over, as many bytes as the server bears. Behind a HelloRetryRequest these are "all records with
  an external content type of "application_data"", and else it is "attempting to deprotect received records using the handshake traffic
  key, discarding records which fail deprotection (up to the configured max_early_data_size). Once a record is deprotected successfully,
  it is treated as the start of the client's second flight" (RFC 9846, 4.3.10).
* Before the client has sent anything under the handshake keys, an alert can come in the clear: "clients may send alerts that derive from
  post-ServerHello messages in the clear or with the early data keys" (RFC 9846, A.1).
* A record of early data that does not open ends the connection as any other one: "if the server fails to decrypt a 0-RTT record following
  an accepted "early_data" extension, it MUST terminate the connection with a "bad_record_mac" alert" (RFC 9846, 4.3.10). The limit for
  records came behind it, so it is not held to that. -/
def ServerConnection.takeRecord (own : ServerConnection) (record : RawRecord) : Outcome.OfServer :=
  if record.type == .change_cipher_spec then
    let isBefore := (own.server.stage matches .hello true | .early | .certificate | .verify | .finished) ||
      own.server.service.isStateless && own.server.stage == .hello false
    if record.body == ⟨#[1]⟩ && isBefore then (own, .empty, []) else own.fail .unexpected_message
  else match own.reads with
    | none =>
      if record.type == .application_data then
        if record.body.size ≤ own.skipLeft then ({ own with skipLeft := own.skipLeft - record.body.size }, .empty, [])
        else own.fail .unexpected_message
      else own.takeContent record.type record.body
    | some (level, direction) =>
      if record.type == .alert && level != .application && direction.sequence = 0 then own.takeContent .alert record.body
      else if record.type != .application_data then own.fail .unexpected_message
      else
        let limit := if level == .early then largestContent + 1 else own.ourLimit
        let opened := if limit ≤ largestContent && limit + 16 < record.body.size then .error .record_overflow
          else direction.unseal record limit
        match opened with
          | .error why =>
            -- One of early data is not held to the limit either.
            if (why == .bad_record_mac || why == .record_overflow) && record.body.size ≤ own.skipLeft then
              ({ own with skipLeft := own.skipLeft - record.body.size }, .empty, [])
            else own.fail why
          | .ok (direction, type, content) =>
            { own with reads := some (level, direction), skipLeft := 0 }.takeContent type content

/-- With more bytes of the transport. While the server waits for what there is for a ClientHello, or for what is said of a certificate,
what comes is kept; so it is behind a ClientHello of an older version, for whoever goes on with that. "Any data received after a closure
alert has been received MUST be ignored" (RFC 9846, 6.1). A record of a type that there is not ends the connection by its first byte,
and so does a ClientHello as SSL 2.0 had it: "Implementations are NOT RECOMMENDED to accept" one (RFC 9846, E.5), and nobody waits for
the rest of it. -/
def ServerConnection.received (own : ServerConnection) (bytes : Bytes) : Outcome.OfServer :=
  let all := own.buffer ++ bytes
  go (all.size + 1) ({ own with buffer := .empty }, .empty, []) all
where
  go : Nat → Outcome.OfServer → Bytes → Outcome.OfServer
    | 0, now, _ => now
    | fuel + 1, now, rest =>
      if now.1.server.stage matches .greeted | .waiting | .older then ({ now.1 with buffer := rest }, now.2.1, now.2.2)
      else if now.1.isOver || now.1.isReadClosed then now
      else if rest[0]?.any (fun type => type < 20 || 23 < type) then andThen now (·.fail .unexpected_message)
      else match readRecord (now.1.reads.isSome || 0 < now.1.skipLeft) now.1.choices.takesVersion rest with
        | none => ({ now.1 with buffer := rest }, now.2.1, now.2.2)
        | some (.error why, _) => andThen now (·.fail why)
        | some (.ok record, size) => go fuel (andThen now (·.takeRecord record)) (rest.extract size rest.size)

/-- The transport ended, and whether the client has said that it would (RFC 9846, 6.1). -/
def ServerConnection.transportEnded (own : ServerConnection) : ServerConnection × Bool :=
  ({ own with isOver := true }, own.isReadClosed)

/-! ## What whoever runs it says -/

/-- A connection from its beginning. -/
def ServerConnection.start (choices : RecordChoices) (service : Service) : Option ServerConnection :=
  if service.isValid && service.carrier == .records then some { choices, server := { service } } else none

/-- What there is for a ClientHello, and then what has come meanwhile: "servers MUST process the client's ClientHello and then
immediately send their flight of messages, rather than waiting for the client's EndOfEarlyData message" (RFC 9846, 4.3.11.3). `now` is the
time in milliseconds (`Server.answerAt`). -/
def ServerConnection.answer (own : ServerConnection) (stock : Stock) (chance : Chance.OfServer) (now : Nat) : Outcome.OfServer :=
  if own.isOver then (own, .empty, []) else andThen (own.follow (own.server.answerAt stock chance now)) (·.received .empty)

/-- What is said of the certificates of the client. -/
def ServerConnection.certified (own : ServerConnection) (said : Except Problem Subject) (now : Nat) : Outcome.OfServer :=
  if own.isOver then (own, .empty, []) else andThen (own.follow (own.server.certified said now)) (·.received .empty)

/-- The same of those that came behind the handshake (`Server.judge`). -/
def ServerConnection.judge (own : ServerConnection) (context : Bytes) (said : Except Problem Subject) (now : Nat) :
    Outcome.OfServer :=
  if own.isOver then (own, .empty, []) else own.follow (own.server.judge context said now)

/-- Bytes of the application: "Servers MAY send data after sending their first flight, but because the handshake is not yet complete, they
have no assurance of either the peer's identity or its liveness" (RFC 9846, 4.5.3). `none` before that. -/
def ServerConnection.send (own : ServerConnection) (bytes : Bytes) : Option (ServerConnection × Bytes) :=
  (own.toChannel.send bytes).map own.on

/-- New keys for what we write (`Channel.updateKeys`). Those of the client are asked for only behind its `Finished`. -/
def ServerConnection.updateKeys (own : ServerConnection) (asks : Bool) : Option (ServerConnection × Bytes) :=
  if asks && own.server.stage != .connected then none else (own.toChannel.updateKeys asks).map own.on

/-- A ticket goes out (`Server.ticket`). -/
def ServerConnection.ticket (own : ServerConnection) (identity : Bytes) (ageAdd lifetime : Nat) (mostEarly : Nat := 0)
    (others : List Tls.Extension := []) : Option Outcome.OfServer :=
  if own.isOver || own.isWriteClosed then none
  else (own.server.ticket identity ageAdd lifetime mostEarly others).map fun step => own.follow (.ok step)

/-- The tickets of a connection, as many as the server gives for one (`Service.tickets`): "Servers that issue tickets SHOULD offer at least
as many tickets as the number of connections that a client might use" (RFC 9846, C.4), and "[t]his type of ticket issuance" goes out
again on each connection, for "[s]ervers SHOULD issue new tickets with every connection". Each has an identity and a `ticket_age_add` of
its own, which come from outside. -/
def ServerConnection.giveTickets (own : ServerConnection) (chance : Nat → Bytes × Nat) (lifetime : Nat) (mostEarly : Nat := 0)
    (others : List Tls.Extension := []) : Outcome.OfServer :=
  (List.range own.server.service.tickets).foldl (fun now i => andThen now fun own =>
    (own.ticket (chance i).1 (chance i).2 lifetime mostEarly others).getD (own, .empty, [])) (own, .empty, [])

/-- A request for a certificate behind the handshake (`Server.request`). -/
def ServerConnection.request (own : ServerConnection) (wish : Wish) (context : Bytes) : Option Outcome.OfServer :=
  if own.isOver || own.isWriteClosed then none else (own.server.request wish context).map fun step => own.follow (.ok step)

/-- The end of what we send (`Channel.close`). -/
def ServerConnection.close (own : ServerConnection) : ServerConnection × Bytes :=
  own.on (own.toChannel.close (own.server.stage matches .hello _ | .greeted | .early | .certificate | .verify | .finished | .waiting))

end Net.Tls13
