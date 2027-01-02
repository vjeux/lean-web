import Net.Tls.Channel
import Net.Tls.Client

/-!
# A client's connection of TLS 1.3

The handshake (`Net.Tls.Client`) in records: bytes of the transport come in, bytes for it go out, and data and events are for
whoever asked. This is where records are taken apart and put together (RFC 9846, 5), alerts are sent and read (RFC 9846, 6), and
keys change (RFC 9846, 4.7.3).
-/

namespace Net.Tls13

open Crypto

/-- Whether the server's limit for records is one that a stack does not take, where a record of the version has at most `most`
bytes. -/
def RecordChoices.refusesLimit (own : RecordChoices) (most : Nat) (answered : List Tls.Extension) : Bool :=
  !own.takesLongLimit && ((extension? .record_size_limit answered).bind fun data =>
    (Tls.RecordSizeLimit.codec.parse data).toOption).any (most < ·)

/-- What whoever asked gets to know, and what it has to do. -/
inductive Event where
  /-- Bytes for the application. -/
  | data (bytes : Bytes)
  /-- What the handshake says (`Output`), but for the messages and the keys. -/
  | handshake (what : Output)
  /-- "Upon receiving such an alert, the TLS implementation SHOULD indicate end-of-data to the application" (RFC 9846, 6): the
  peer sends no more. -/
  | ended
  /-- The peer cancels the handshake: it "SHOULD continue to read data from the peer until a "close_notify" is received, though
  they MAY log or otherwise record them" (RFC 9846, 6.1). -/
  | canceled
  /-- An alert before the server has said its version, behind which the connection goes on (`Tls.heardFirst`). -/
  | warned (alert : Tls.AlertDescription)
  /-- The connection is over by an alert of the peer or, `isOurs`, by one of ours: "Upon receiving an error alert, the TLS
  implementation SHOULD indicate an error to the application" (RFC 9846, 6). -/
  | failed (isOurs : Bool) (alert : Tls.AlertDescription)
  /-- The server speaks an older version; these bytes begin with its ServerHello. -/
  | older (bytes : Bytes)
deriving DecidableEq

/-- A connection: its records in both directions, and the handshake. -/
structure Connection extends Channel where
  client : Client
  /-- How many bytes of early data still may go out: `max_early_data_size`, where "[o]nly Application Data payload (i.e.,
  plaintext but not padding or the inner content type byte) is counted" (RFC 9846, 4.7.1). -/
  earlyLeft : Nat := 0

/-- With what a step of its records gives. -/
def Connection.on (own : Connection) (step : Channel × Bytes) : Connection × Bytes :=
  ({ own with toChannel := step.1 }, step.2)

/-- What a step gives: the connection, the bytes for the transport, and the events. -/
abbrev Outcome := Connection × Bytes × List Event

/-- One step behind another. -/
def andThen (first : Outcome) (next : Connection → Outcome) : Outcome :=
  let (own, bytes, events) := first
  if own.isOver then first else let (own, more, others) := next own; (own, bytes ++ more, events ++ others)

/-! ## What goes out -/

/-- An alert as `Channel.alert` has it: "clients may send alerts that derive from post-ServerHello messages in the clear or with the
early data keys. If clients need to send such alerts, they SHOULD first rekey to the handshake keys if possible" (RFC 9846,
A.1). -/
def Connection.alert (own : Connection) (description : Tls.AlertDescription) : Connection × Bytes :=
  let secret := own.client.handshake.client
  let channel := match own.writes with
    | some (.early, _) => if secret.isEmpty then own.toChannel
        else (own.writeWith .handshake own.client.suite secret).getD { own.toChannel with writes := none }
    | _ => own.toChannel
  own.on (channel.alert description)

/-- The end with an error of ours: "it SHOULD send an appropriate fatal alert and MUST close the connection without sending or
receiving any additional data" (RFC 9846, 6.2). Its secrets go too: "Servers and clients MUST forget the secret values and keys
established in failed connections" (RFC 9846, 6). -/
def Connection.fail (own : Connection) (why : Failure) : Outcome :=
  let (_, bytes) := own.alert why
  ({ client := { offer := own.client.offer, chance := { random := .empty }, stage := .failed }, isOver := true }, bytes,
    [.failed true why])

/-- Messages that go out one behind the other under the same keys as one. -/
def coalesced : List Output → List Output
  | [] => []
  | output :: more => match output, coalesced more with
    | .send level message, .send other next :: rest =>
      if level == other then .send level (message ++ next) :: rest else output :: .send other next :: rest
    | _, rest => output :: rest

/-- What the handshake asks for, one after the other. -/
def Connection.perform (own : Connection) (outputs : List Output) : Outcome :=
  (if own.choices.coalesces then coalesced outputs else outputs).foldl (fun now output => andThen now fun own =>
    match output with
    | .send level message =>
      -- A second ClientHello goes out as it is, also where early data went before it; there are none behind it (RFC 9846,
      -- 4.2.2).
      let own := if level == .plain then
        { own with writes := none, earlyLeft := if own.client.hasEarly then own.earlyLeft else 0 } else own
      let version := if own.client.messages.length = 1 then own.choices.firstVersion else 0x0303
      match own.write .handshake message version with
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
      match recordLimits own.client.offer.others extensions with
      | .ok (theirLimit, ourLimit) =>
        ({ own with theirLimit, ourLimit }, .empty, [.handshake (.accepted protocol extensions)])
      | .error why => own.fail why
    | output => (own, .empty, [.handshake output])) (own, .empty, [])

/-- A step of the handshake. A limit that the stack does not take ends it (`RecordChoices.takesLongLimit`). -/
def Connection.follow (own : Connection) : Step → Outcome
  | .ok (client, outputs) =>
    let isRefused := outputs.any fun
      | .accepted _ extensions => own.choices.refusesLimit (largestContent + 1) extensions
      | _ => false
    if isRefused then own.fail .illegal_parameter else { own with client }.perform outputs
  | .error why => own.fail why

/-! ## Beginning -/

/-- A connection from its beginning, with the bytes of the first flight. -/
def Connection.of (choices : RecordChoices) (psks : List (PreShared × Nat)) (begun : Client × List Output) : Outcome :=
  let early := if begun.1.hasEarly then (psks.head?.map (·.1.mostEarly)).getD 0 else 0
  ({ client := begun.1, choices, earlyLeft := early } : Connection).perform begun.2

/-- A connection for an offer that keeps the rules (`Client.start`). Every byte of it is in records whose version is 0x0301 or
0x0303: "Implementations MUST NOT send any records with a version less than 0x0300", nor "an SSL version 2.0 compatible
CLIENT-HELLO" (RFC 9846, E.5). -/
def Connection.start (choices : RecordChoices) (offer : Offer) (chance : Chance) (psks : List (PreShared × Nat) :=
  []) (hasEarly : Bool := false)
    (now : Nat := 0) : Option Outcome :=
  if offer.carrier == .records && [0x0301, 0x0303].contains choices.firstVersion then
    (Client.start offer chance psks hasEarly now).map (Connection.of choices psks) else none

/-- New keys for what we write (`Channel.updateKeys`). -/
def Connection.updateKeys (own : Connection) (asks : Bool) : Option (Connection × Bytes) :=
  (own.toChannel.updateKeys asks).map own.on

/-! ## What comes in -/

/-- Whether a message is a HelloRequest of TLS 1.2 that a client passes over. Before the ServerHello nobody knows which version
the server speaks, and where TLS 1.2 is offered "[t]his message will be ignored by the client if the client is currently
negotiating a session" (RFC 5246, 7.4.1.1): behind a ClientHello "[a]ny handshake message returned by the server, except for a
HelloRequest, is treated as a fatal error" (RFC 5246, 7.4.1.2) but for the one that is due. It is in no transcript (RFC 5246,
7.4.1.1). TLS 1.3 has no such message. -/
def Client.ignores (own : Client) (message : Bytes) : Bool :=
  own.stage == .hello false && own.offer.versions.contains own.offer.carrier.version12 &&
    message == ⟨#[Tls.HandshakeType.hello_request.value.toUInt8, 0, 0, 0]⟩

/-- Handshake messages of a record, one after the other (`Channel.messages`). A `KeyUpdate` is for the records, and every other one
for the client. -/
def Connection.takeHandshake (own : Connection) (content : Bytes) (ages : List Nat) : Outcome :=
  match own.messages content own.client.offer.mostMessage with
  | .error why => own.fail why
  | .ok (channel, messages) => messages.foldl (fun now (message, behind) => andThen now fun own =>
      let own := { own with pending := behind }
      if own.client.ignores message then (own, .empty, [])
      else if message[0]? == some Tls.HandshakeType.key_update.value.toUInt8 && own.client.stage == .connected then
        match (Handshake.codec own.client.hash.outputSize .X509).parse message with
        | .ok { variant := .key_update update, .. } => match own.takeUpdate update.request_update with
          | .ok channel => ({ own with toChannel := channel }, .empty, [])
          | .error why => own.fail why
        | _ => own.fail .decode_error
      else
        let outcome := own.follow (own.client.receive message ages)
        let (after, bytes, events) := outcome
        if after.client.stage == .older then ({ after with isOver := true }, bytes, events ++ [.older message]) else outcome)
      ({ own with toChannel := channel }, .empty, [])

/-- The connection when an alert of the peer has ended it: "Servers and clients MUST forget the secret values and keys established in failed connections" (RFC 9846, 6). -/
def Connection.lost (own : Connection) : Connection :=
  { client := { offer := own.client.offer, chance := { random := .empty }, stage := .failed }, isOver := true }

/-- What one alert of the peer asks for (`Tls.heard`). "Upon receiving an error alert, the TLS implementation SHOULD indicate an error to the application and MUST NOT allow any further data to
be sent or received on the connection" (RFC 9846, 6). Behind a `close_notify` the other direction stays open, and nothing is answered: of TLS 1.2 no such one comes here (`Tls.heardFirst`). -/
def Connection.takeAlert (own : Connection) : Tls.Heard → Outcome
  | .refused why => own.fail why
  | .failed why => (own.lost, .empty, [.failed false why])
  | .ended _ isForgotten => ({ if isForgotten then own.lost else own with isReadClosed := true }, .empty, [.ended])
  | .warned what => match own.choices.goesOn own.warned with
    | some warned => ({ own with warned }, .empty, [if what == .user_canceled then .canceled else .warned what])
    | none => own.fail .unexpected_message

/-- The alerts of a record, one after the other. Until there is a ServerHello or a HelloRetryRequest nobody knows the version. -/
def Connection.takeAlerts (own : Connection) (content : Bytes) : Outcome :=
  let known : Tls.Known :=
    if own.client.stage == .hello false then .nothing (own.client.offer.versions.contains own.client.offer.carrier.version12) else .newer
  (own.choices.hears known content).foldl (fun now one => andThen now (·.takeAlert one)) (own, .empty, [])

/-- What a record has, by its type. Between the pieces of a handshake message no other record may come (RFC 9846, 5.1), and
application data only under their own keys: "Application Data messages are always protected" (RFC 9846, 5.1). -/
def Connection.takeContent (own : Connection) (type : Tls.ContentType) (content : Bytes) (ages : List Nat) : Outcome :=
  if type != .handshake && !own.pending.isEmpty then own.fail .unexpected_message
  else if type == .handshake then own.takeHandshake content ages
  else if type == .alert then own.takeAlerts content
  else if type == .application_data then
    if own.reads.any (·.1 == .application) then (own, .empty, if content.size = 0 then [] else [.data content])
      else own.fail .unexpected_message
  -- "If a TLS implementation receives an unexpected record type, it MUST terminate the connection with an "unexpected_message"
  -- alert" (RFC 9846, 5), and so for a protected `change_cipher_spec`.
  else own.fail .unexpected_message

/-- One record. A `change_cipher_spec` of the single byte 1 without protection says nothing: "at any time after the first
ClientHello message has been sent or received and before the peer's Finished message has been received" one "MUST simply drop it
without further processing", and any other one is an unexpected message (RFC 9846, 5). Once there are keys, all others are
protected. Where a lower limit was agreed, one that is longer than it with the 16 bytes of a tag is an overflow "without
decrypting the message" (RFC 6066, 4). -/
def Connection.takeRecord (own : Connection) (record : RawRecord) (ages : List Nat) : Outcome :=
  if record.type == .change_cipher_spec then
    let isBefore := own.client.stage matches .hello _ | .extensions | .certificate _ | .verify | .finished
    if record.body == ⟨#[1]⟩ && isBefore then (own, .empty, []) else own.fail .unexpected_message
  else match own.reads with
    | none => if record.type == .application_data then own.fail .unexpected_message
        else own.takeContent record.type record.body ages
    | some (level, direction) =>
      if record.type != .application_data then own.fail .unexpected_message
      else if own.ourLimit ≤ largestContent && own.ourLimit + 16 < record.body.size then own.fail .record_overflow
      else match direction.unseal record own.ourLimit with
        | .error why => own.fail why
        | .ok (direction, type, content) => { own with reads := some (level, direction), warned := if type == Tls.ContentType.alert || content.isEmpty then own.warned else 0 }.takeContent type content ages

/-- With more bytes of the transport. "Any data received after a closure alert has been received MUST be ignored" (RFC 9846,
6.1). While the client waits for what is said of the certificates, or for its own, what comes is kept: "[o]nce a side has sent
its Finished message and has received and validated the Finished message from its peer, it may begin to send and receive
Application Data over the connection" (RFC 9846, 4.5.3). What comes behind the ServerHello of an older version is kept too, for
whoever goes on with that. -/
def Connection.received (own : Connection) (bytes : Bytes) (ages : List Nat := []) : Outcome :=
  let all := own.buffer ++ bytes
  go (all.size + 1) ({ own with buffer := .empty }, .empty, []) all
where
  go : Nat → Outcome → Bytes → Outcome
    | 0, now, _ => now
    | fuel + 1, now, rest =>
      if now.1.client.stage == .answer || now.1.client.stage == .older then ({ now.1 with buffer := rest }, now.2.1, now.2.2)
      else if now.1.isOver || now.1.isReadClosed then now
      else match readRecord now.1.reads.isSome now.1.choices.takesVersion rest with
        | none => ({ now.1 with buffer := rest }, now.2.1, now.2.2)
        | some (.error why, _) => andThen now (·.fail why)
        | some (.ok record, size) => go fuel (andThen now (·.takeRecord record ages)) (rest.extract size rest.size)

/-- The transport ended. Without a `close_notify` the data may be cut off: "the TLS implementation MUST receive a "close_notify"
alert before indicating end-of-data to the application layer" (RFC 9846, 6.1), so whoever asked gets no `ended`. -/
def Connection.transportEnded (own : Connection) : Connection × Bool :=
  ({ own with isOver := true }, own.isReadClosed)

/-! ## Data -/

/-- Bytes of the application. They go under the keys for application data once the client has sent its `Finished`: "Application
Data MUST NOT be sent prior to sending the Finished message, except as specified in Section 2.3" (RFC 9846, 2), which are early
data, as many as the ticket is good for. For these keys do not change, so they end with them: "implementations MUST NOT exceed
the limits when sending early data" (RFC 9846, 5.5). `none` when nothing can be sent now. -/
def Connection.send (own : Connection) (bytes : Bytes) : Option (Connection × Bytes) := do
  match own.writes with
  | some (.early, direction) =>
    guard (!own.isOver && !own.isWriteClosed && own.client.hasEarly &&
      own.client.stage matches .hello _ | .extensions | .certificate _ | .verify | .finished)
    guard (bytes.size ≤ own.earlyLeft && direction.sequence + bytes.size / largestContent + 2 < direction.suite.mostRecords)
    let (own, out) := own.on (← own.write .application_data bytes)
    return ({ own with earlyLeft := own.earlyLeft - bytes.size }, out)
  | _ => (own.toChannel.send bytes).map own.on

/-- What somebody says of the server's certificates, and then what has come meanwhile. -/
def Connection.certified (own : Connection) (said : Except Problem Subject) : Outcome :=
  if own.isOver then (own, .empty, []) else andThen (own.follow (own.client.certified said)) (·.received .empty)

/-- The certificate for the request of the server, during the handshake. -/
def Connection.identified (own : Connection) (identity : Identity) : Outcome :=
  if own.isOver then (own, .empty, []) else andThen (own.follow (own.client.identified identity)) (·.received .empty)

/-- The answer to a request that came behind the handshake (`Client.answer`): "All of the client's messages for a given response
MUST appear consecutively on the wire with no intervening messages of other type or from other responses" (RFC 9846, 4.7.2). So
when it has more records than the keys are good for, new keys come before all of it (RFC 9846, 5.5), and its `Finished` is under
their secret; one that the longest limit has no room for ends the connection. Behind our own `close_notify` there is no answer, for
nothing goes out any more (RFC 9846, 6.1). -/
def Connection.answer (own : Connection) (request : CertificateRequest) (identity : Identity) : Outcome :=
  if own.isOver || own.isWriteClosed then (own, .empty, []) else
  let raw := writeMessage .certificate_request (.certificate_request request) own.client.hash.outputSize
  let under (own : Connection) : Option (Direction × Step) := match own.writes, raw with
    | some (.application, direction), some raw =>
      some (direction, own.client.answer request raw direction.secret identity)
    | _, _ => none
  match under own with
  | none => (own, .empty, [])
  | some (direction, step) =>
    let most := min largestContent (own.theirLimit - 1)
    let records := match step with
      | .ok (_, outputs) => ((if own.choices.coalesces then coalesced outputs else outputs).map fun
        | .send _ message => (message.size + most - 1) / most
        | _ => 0).sum
      | .error _ => 0
    -- One is left for a `KeyUpdate` behind it, as in `Direction.isSpent`.
    if direction.sequence + records < direction.suite.mostRecords then own.follow step
    else match own.updateKeys false with
      | none => own.fail .internal_error
      | some (own, out) => match under own with
        | none => (own, out, [])
        | some (_, step) => andThen (own, out, []) (·.follow step)

/-- The end of what we send (`Channel.close`). -/
def Connection.close (own : Connection) : Connection × Bytes :=
  own.on (own.toChannel.close (own.client.stage != .connected))

end Net.Tls13
