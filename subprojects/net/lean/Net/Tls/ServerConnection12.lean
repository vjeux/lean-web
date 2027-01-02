import Net.Tls.Channel12
import Net.Tls.Server12
import Net.Tls.ServerConnection

/-!
# A server's connection of TLS 1.2

The handshake (`Net.Tls.Server12`) in records (`Net.Tls.Channel12`), with alerts, and with other handshakes on the same connection, which the server
can ask for (RFC 5246, 7.4.1.1) and a client may begin where the stack lets it (RFC 5746, 3.7). It begins with the ClientHello of a client for
which `Net.Tls.Greeting` has chosen TLS 1.2.
-/

namespace Net.Tls12

open Crypto
open Net.Tls13 (Failure Subject Problem RawRecord RecordChoices largestContent)

/-- What whoever runs a server gets to know, and what it has to do. -/
inductive Event.OfServer where
  /-- Bytes of the application. -/
  | data (bytes : Bytes)
  /-- What the handshake says (`Output.OfServer`), but for the messages and the keys. -/
  | handshake (what : Output.OfServer)
  /-- The client does not want another handshake (RFC 5246, 7.2.2). -/
  | refused
  /-- An alert that is only a warning, as for a client. -/
  | warned (alert : Tls.AlertDescription)
  /-- The client has said `close_notify`, and the connection is over in the right way. -/
  | ended
  /-- The session with this ID is not to be used any more (RFC 5246, 7.2.2). -/
  | forget (id : Bytes)
  | failed (isOurs : Bool) (alert : Tls.AlertDescription)
deriving DecidableEq

/-- A connection: its records in both directions, and the handshake. -/
structure ServerConnection extends Channel where
  server : Server
  /-- What binds the next handshake to the last one, once there was one. -/
  binding : Option Binding := none
  /-- The server has asked for another handshake (`ServerConnection.askAgain`). -/
  isAsked : Bool := false
  /-- The ID of the session of this connection in the cache. -/
  session : Option Bytes := none
  /-- Whether the keys of this handshake encrypt before the MAC (`encryptsFirst`), and which way the last suite in CBC mode of this connection had (`staysFirst`). -/
  isFirst : Bool := false
  way : Option Bool := none

/-- What a step gives: the connection, the bytes for the transport, and the events. -/
abbrev Outcome.OfServer := ServerConnection × Bytes × List Event.OfServer

/-- One step behind another. -/
def ServerConnection.andThen (first : Outcome.OfServer) (next : ServerConnection → Outcome.OfServer) : Outcome.OfServer :=
  let (own, bytes, events) := first
  if own.isOver then first else let (own, more, others) := next own; (own, bytes ++ more, events ++ others)

/-- With what a step of its records gives. -/
def ServerConnection.on (own : ServerConnection) (step : Channel × Bytes) : ServerConnection × Bytes :=
  ({ own with toChannel := step.1 }, step.2)

/-- The connection when it has failed: its secrets go, and its session is forgotten: "any connection terminated with a fatal alert MUST NOT be
resumed" (RFC 5246, 7.2.2). One that only a ticket names cannot be: "failure to invalidate sessions does not pose a security risk" (RFC
5077, 5.1). -/
def ServerConnection.lost (own : ServerConnection) (isOurs : Bool) (why : Failure) (bytes : Bytes) : Outcome.OfServer :=
  ({ server := { service := own.server.service, choices := own.server.choices }, isOver := true }, bytes,
    own.session.toList.map .forget ++ [.failed isOurs why])

/-- The end with an error of ours (RFC 5246, 7.2.2). -/
def ServerConnection.fail (own : ServerConnection) (why : Failure) : Outcome.OfServer :=
  own.lost true why (own.toChannel.alert why).2

/-- Messages that go out one behind the other as one, as for a client (`coalesced`). -/
def coalescedOfServer : List Output.OfServer → List Output.OfServer
  | [] => []
  | output :: more => match output, coalescedOfServer more with
    | .send message, .send next :: rest => .send (message ++ next) :: rest
    | _, rest => output :: rest

/-- The length of fragments that this handshake has agreed on, or that of the session that goes on: "The negotiated length applies for the duration of the
session including session resumptions" (RFC 6066, 4). -/
def Server.fragment? (own : Server) : Option Nat :=
  match own.resumed with
  | some session => session.fragment
  | none => own.greeting.fragmentLength

/-- How many bytes of content a record has at most behind this handshake, for what we send and for what we get: by `record_size_limit`, by
`max_fragment_length`, or by both, where a session with such a length goes on in a connection with the other limit (RFC 8449, 4; RFC 6066, 4). -/
def Server.limits (own : Server) : Nat × Nat :=
  let most := min (own.fragment?.getD largestContent) largestContent
  own.greeting.recordLimit.elim (most, most) fun theirs => (min theirs most, min (own.service.recordLimit.getD most) most)

/-- What the handshake asks for, one after the other. Each ChangeCipherSpec brings the limits of this handshake with it (`Channel.writeWith`), and a length of
fragments counts from the ServerHello on, that one too (`Channel.atOnce`): a client that has asked for it may have no room for more. In another handshake of
the connection the client's data can be on their way that it has sent before it knows of that, so what comes is held to it behind the client's ChangeCipherSpec.
With the next keys the MAC goes as the ServerHello says it (RFC 7366, 3.1). [RFC 7366: 3.1/8, 9, 11] -/
def ServerConnection.perform (own : ServerConnection) (outputs : List Output.OfServer) : Outcome.OfServer :=
  (if own.records.coalesces then coalescedOfServer outputs else outputs).foldl (fun now output => andThen now fun own =>
    match output with
    | .send message => match own.writeMessage message with
      | some (channel, bytes) => ({ own with toChannel := channel }, bytes, [])
      | none => own.fail .internal_error
    | .writeWith suite keys => match own.writeWith suite { keys with encryptsFirst := own.isFirst } own.server.limits.1 with
      | some (channel, bytes) => ({ own with toChannel := channel }, bytes, [])
      | none => own.fail .internal_error
    | .readWith suite keys => match own.readWith suite { keys with encryptsFirst := own.isFirst } own.server.limits.2 with
      | some channel => ({ own with toChannel := channel }, .empty, [])
      | none => own.fail .internal_error
    | .accepted isResumed protocol extensions => match encryptsFirst (own.way == some true) own.server.choices.takesMacFirst own.server.suite extensions with
      | .error why => own.fail why
      | .ok isFirst =>
        let channel := own.atOnce own.server.fragment?
        ({ own with
            toChannel := { channel with ourLimit := if own.reads.isSome then own.ourLimit else channel.ourLimit }, isFirst
            way := if own.server.suite.isBlock then some isFirst else own.way
            session := if isResumed && !own.server.id.isEmpty then some own.server.id else own.session }, .empty,
          [.handshake (.accepted isResumed protocol extensions)])
    | .session session => ({ own with session := some session.id }, .empty, [.handshake (.session session)])
    | .complete => ({ own with binding := some own.server.binding, isAsked := false }, .empty, [.handshake .complete])
    | output => (own, .empty, [.handshake output])) (own, .empty, [])

/-- A step of the handshake. -/
def ServerConnection.follow (own : ServerConnection) : Step.OfServer → Outcome.OfServer
  | .ok (server, outputs) => { own with server }.perform outputs
  | .error why => own.fail why

/-! ## Another handshake -/

/-- Whether another handshake may be done: where the last one is bound to it (RFC 5746, 3.7), or the stack does without that (RFC 5746, 4.4): "Servers
SHOULD NOT allow clients to renegotiate without using this extension" (RFC 5746, 5); and not on a session that goes on with the older
master secret, where "renegotiation is no longer secure" (RFC 7627, 5.3). -/
def ServerConnection.canRenegotiate (own : ServerConnection) : Bool :=
  own.server.stage == .connected && own.binding.any (fun one => one.isSecure || own.server.choices.renegotiatesUnbound) &&
    (own.server.isExtended || own.server.resumed.isNone)

/-- Whether new keys are due (`Direction.isSpent`), for which the server asks for another handshake. -/
def ServerConnection.needsKeys (own : ServerConnection) : Bool :=
  own.writes.any (·.isSpent)

/-- A HelloRequest: "a simple notification that the client should begin the negotiation process anew" (RFC 5246, 7.4.1.1). It "MAY be sent by the server at
any time", but not before the first handshake is done: "Servers SHOULD NOT send a HelloRequest immediately upon the client's initial
connection. It is the client's job to send a ClientHello at that time"; nor twice: "After sending a HelloRequest, servers SHOULD NOT repeat
the request until the subsequent handshake negotiation is complete". `none` then. It is no part of any hash (RFC 5246, 7.4.1.1). "If the
server sends a HelloRequest but does not receive a ClientHello in response, it may close the connection with a fatal alert": who waits for
it says how long, and then `ServerConnection.giveUp`. -/
def ServerConnection.askAgain (own : ServerConnection) : Option (ServerConnection × Bytes) := do
  guard (!own.isOver && !own.isWriteClosed && !own.isAsked && own.canRenegotiate)
  let message ← (writeMessage .hello_request (.hello_request {})).toOption
  return { own with isAsked := true }.on (← own.write .handshake message)

/-- The client has not followed (`ServerConnection.askAgain`), and whoever waits for it does not go on without. -/
def ServerConnection.giveUp (own : ServerConnection) : Outcome.OfServer :=
  if own.isOver || !own.isAsked then (own, .empty, []) else own.fail .handshake_failure

/-! ## What comes in -/

/-- A handshake message. A ClientHello behind a handshake begins another one, if the server has asked for it or the stack lets a client do that, and else
gets the warning `no_renegotiation`: "Either of these would normally lead to renegotiation; when that is not appropriate, the recipient should respond with this alert" (RFC 5246, 7.2.2). -/
def ServerConnection.takeMessage (own : ServerConnection) (message : Bytes) : Outcome.OfServer :=
  if message[0]? == some Tls.HandshakeType.client_hello.value.toUInt8 && own.server.stage == .connected then
    if own.canRenegotiate && (own.isAsked || own.server.choices.renegotiates) then
      own.follow (own.server.again.receive message)
    else let (own, bytes) := own.on (own.alert .no_renegotiation); (own, bytes, [])
  else own.follow (own.server.receive message)

/-- Handshake messages of a record (`Channel.messages`). -/
def ServerConnection.takeHandshake (own : ServerConnection) (content : Bytes) : Outcome.OfServer :=
  match own.messages content own.server.service.mostMessage with
  | .error why => own.fail why
  | .ok (channel, messages) =>
    messages.foldl (fun now message => andThen now (·.takeMessage message)) ({ own with toChannel := channel }, .empty, [])

/-- What one alert of the client asks for, as at a client (`Connection.takeAlert`). With `no_renegotiation` it refuses what the server has asked for, and the connection goes on: "At that point,
the original requester can decide whether to proceed with the connection" (RFC 5246, 7.2.2). -/
def ServerConnection.takeAlert (own : ServerConnection) : Tls.Heard → Outcome.OfServer
  | .refused why => own.fail why
  | .failed why => own.lost false why .empty
  | .ended isAnswered isForgotten =>
    let (over, bytes) := own.on (own.toChannel.end_ isAnswered)
    if isForgotten then
      let (lost, _, events) := own.lost false .close_notify .empty
      ({ lost with isEnded := true }, bytes, events.filter (· matches .forget _) ++ [.ended])
    else (over, bytes, [.ended])
  | .warned what =>
    if what == .no_renegotiation && own.isAsked then ({ own with isAsked := false }, .empty, [.refused])
    else match own.records.goesOn own.warned with
      | some warned => ({ own with warned }, .empty, [.warned what])
      | none => own.fail .unexpected_message

/-- The alerts of a record, one after the other. -/
def ServerConnection.takeAlerts (own : ServerConnection) (content : Bytes) : Outcome.OfServer :=
  (own.records.hears .older content).foldl (fun now one => andThen now (·.takeAlert one)) (own, .empty, [])

/-- What a record has, by its type, as for a client (`Connection.takeContent`). Data come behind the first handshake, also between the messages of
another one, but not under new keys before the Finished that says that they are right. -/
def ServerConnection.takeContent (own : ServerConnection) (type : Tls.ContentType) (content : Bytes) : Outcome.OfServer :=
  if type == .handshake then own.takeHandshake content
  else if type == .alert then own.takeAlerts content
  else if type == .change_cipher_spec then
    if !own.pending.isEmpty || content.size = 0 then own.fail .unexpected_message
    else own.follow (own.server.takeChange content)
  else if type == .application_data then
    if own.binding.isNone || own.server.stage == .finished then own.fail .unexpected_message
    else (own, .empty, if content.size = 0 then [] else [.data content])
  else own.fail .unexpected_message

/-- One record (`Channel.take`). -/
def ServerConnection.takeRecord (own : ServerConnection) (record : RawRecord) : Outcome.OfServer :=
  match own.take record with
  | .error why => own.fail why
  | .ok (channel, content) =>
    { own with toChannel := { channel with warned := channel.warnedBehind record.type content } }.takeContent record.type content

/-- With more bytes of the transport. While the server waits for what there is for a ClientHello, for what is said of a certificate, or for a ticket, what
comes is kept. A record has the version that the stack takes there (`Tls13.RecordChoices.takesVersion`): that of a ClientHello says nothing,
"TLS servers compliant with this specification MUST accept any value {03,XX} as the record layer version number for ClientHello" (RFC 5246,
E.1). -/
def ServerConnection.received (own : ServerConnection) (bytes : Bytes) : Outcome.OfServer :=
  let all := own.buffer ++ bytes
  go (all.size + 1) ({ own with buffer := .empty }, .empty, []) all
where
  go : Nat → Outcome.OfServer → Bytes → Outcome.OfServer
    | 0, now, _ => now
    | fuel + 1, now, rest =>
      if now.1.isOver then now
      else if now.1.server.stage matches .greeted | .waiting | .ticket then ({ now.1 with buffer := rest }, now.2.1, now.2.2)
      else match readRecord now.1.reads.isSome (now.1.records.takesVersion now.1.reads.isSome) rest with
        | none => ({ now.1 with buffer := rest }, now.2.1, now.2.2)
        | some (.error why, _) => andThen now (·.fail why)
        | some (.ok record, size) => go fuel (andThen now (·.takeRecord record)) (rest.extract size rest.size)

/-! ## What whoever runs it says -/

/-- A step of the handshake, and then what has come meanwhile. -/
def ServerConnection.goOn (own : ServerConnection) (step : Step.OfServer) : Outcome.OfServer :=
  if own.isOver then (own, .empty, []) else andThen (own.follow step) (·.received .empty)

/-- Whether the server would answer `encrypt_then_mac` in this handshake. -/
def ServerConnection.answersFirst (own : ServerConnection) : Bool :=
  staysFirst own.way own.server.choices.encryptsFirst own.server.choices.upgradesMac

/-- What the server has for this ClientHello: none of its suites in CBC mode, where the MAC would go first and may not: for a client that doesn't ask for
`encrypt_then_mac` (`Choices.OfServer.takesMacFirst`), or not any more (`encryptsFirst`). They count as too weak then, so that a client without others
hears `insufficient_security`, which goes out "when a negotiation has failed specifically because the server requires ciphers more secure than those
supported by the client" (RFC 5246, 7.2.2). [RFC 7366: 3.1/9] -/
def ServerConnection.serviceFor (own : ServerConnection) : Tls13.Service :=
  let service := own.server.service
  let isBlock (number : Tls.CipherSuite) : Bool := (Suite.of number).any (·.isBlock)
  if own.answersFirst && own.server.greeting.has .encrypt_then_mac || own.server.choices.takesMacFirst && own.way != some true then service
  else { service with suites := service.suites.filter (!isBlock ·), weakSuites := service.weakSuites ++ service.suites.filter isBlock }

/-- What there is for a ClientHello. -/
def ServerConnection.answer (own : ServerConnection) (stock : Stock) (chance : Chance.OfServer) : Outcome.OfServer :=
  let server : Server := { own.server with service := own.serviceFor, choices := { own.server.choices with encryptsFirst := own.answersFirst } }
  own.goOn ((server.answer stock chance).map fun (server, outputs) =>
    ({ server with service := own.server.service, choices := own.server.choices }, outputs))

/-- What is said of the certificates of the client. -/
def ServerConnection.certified (own : ServerConnection) (said : Except Problem Subject) : Outcome.OfServer :=
  own.goOn (own.server.certified said)

/-- The ticket that was announced, empty where there is none (`Server.issue`). -/
def ServerConnection.issue (own : ServerConnection) (ticket : Bytes) (lifetime : Nat) : Outcome.OfServer :=
  own.goOn (own.server.issue ticket lifetime)

/-- Whether data may go out now: behind the first handshake (RFC 5246, 7.3), and in another one under the old keys until the server has said its
ChangeCipherSpec, and then only behind the client's Finished. -/
def ServerConnection.canSend (own : ServerConnection) : Bool :=
  !own.isOver && !own.isWriteClosed && own.binding.isSome &&
    !(own.server.resumed.isSome && own.server.stage matches .changeCipherSpec | .finished)

/-- Bytes of the application. `none` when nothing can be sent now. -/
def ServerConnection.send (own : ServerConnection) (bytes : Bytes) : Option (ServerConnection × Bytes) := do
  guard own.canSend
  return own.on (← own.write .application_data bytes)

/-- The end of what we send (`Channel.close`). -/
def ServerConnection.close (own : ServerConnection) : ServerConnection × Bytes :=
  own.on (own.toChannel.close own.binding.isNone)

/-- The transport ended, and whether the client has said that it would (RFC 5246, 7.2.1). -/
def ServerConnection.transportEnded (own : ServerConnection) : ServerConnection × Bool :=
  ({ own with isOver := true }, own.isEnded)

/-- The connection from the one of `Net.Tls.ServerConnection` that has found an older client: `message` is its ClientHello, and what has come behind it
is still to be read. -/
def ServerConnection.of (own : Tls13.ServerConnection) (message : Bytes) (choices : Choices.OfServer) (ivs : Nat → Bytes) :
    Outcome.OfServer :=
  let begun : ServerConnection :=
    { server := { service := own.server.service, choices }, records := own.choices, moreBlocks := choices.moreBlocks, ivs }
  let now := begun.takeMessage message
  let now := if own.pending.isEmpty then now else andThen now (·.takeHandshake own.pending)
  andThen now (·.received own.buffer)

end Net.Tls12
