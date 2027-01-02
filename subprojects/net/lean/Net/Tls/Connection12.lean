import Net.Tls.Channel12
import Net.Tls.Client12
import Net.Tls.Connection

/-!
# A client's connection of TLS 1.2

The handshake (`Net.Tls.Client12`) in records (`Net.Tls.Channel12`), with alerts (RFC 5246, 7.2), ChangeCipherSpec (RFC
5246, 7.1), and other handshakes on the same connection (RFC 5246, 7.4.1.1; RFC 5746). It begins where the client of
`Net.Tls.Connection` has found out that the server speaks TLS 1.2.
-/

namespace Net.Tls12

open Crypto
open Net.Tls13 (Failure Offer Subject Problem RawRecord RecordChoices parseAs largestContent)

/-- What whoever asked gets to know, and what it has to do. -/
inductive Event where
  /-- Bytes for the application. -/
  | data (bytes : Bytes)
  /-- What the handshake says (`Output`), but for the messages and the keys. -/
  | handshake (what : Output)
  /-- The server asks for another handshake, and the stack does such: "the client should send a ClientHello message when
  convenient" (RFC 5246, 7.4.1.1). -/
  | wantsHandshake
  /-- An alert that is only a warning: "generally the connection can continue normally" (RFC 5246, 7.2.2), and "TLS
  implementations are encouraged to make information available to application callers about warning- level alerts" (RFC 6066,
  3). -/
  | warned (alert : Tls.AlertDescription)
  /-- The server has said `close_notify`, and the connection is over in the right way. -/
  | ended
  /-- These sessions are not to be used any more: "Servers and clients MUST forget any session-identifiers, keys, and secrets
  associated with a failed connection" (RFC 5246, 7.2.2). -/
  | forget (sessions : List Session)
  /-- The connection is over by an alert of the server or, `isOurs`, by one of ours. -/
  | failed (isOurs : Bool) (alert : Tls.AlertDescription)
deriving DecidableEq

/-- A connection: its records in both directions, and the handshake. -/
structure Connection extends Channel where
  client : Client
  /-- Whether a HelloRequest of the server is followed: "TLS implementations SHOULD provide a mechanism to disable and enable
  renegotiation" (RFC 5746, 5). -/
  renegotiates : Bool := false
  /-- The ClientHello of another handshake is out, and this one waits for its ServerHello, with the session that was offered. -/
  greeting : Option (Tls13.Client × Option Session × Chance) := none
  /-- What binds the next handshake to the last one, once there was one. -/
  binding : Option Binding := none
  /-- Data may go out before the server's Finished (RFC 7918). -/
  isEarly : Bool := false
  /-- The sessions that this connection has used or given. -/
  sessions : List Session := []
  /-- Whether the keys of this handshake encrypt before the MAC (`encryptsFirst`), and which way the last suite in CBC mode of this connection had (`staysFirst`). -/
  isFirst : Bool := false
  way : Option Bool := none

/-- What a step gives: the connection, the bytes for the transport, and the events. -/
abbrev Outcome := Connection × Bytes × List Event

/-- One step behind another. -/
def andThen (first : Outcome) (next : Connection → Outcome) : Outcome :=
  let (own, bytes, events) := first
  if own.isOver then first else let (own, more, others) := next own; (own, bytes ++ more, events ++ others)

/-! ## What goes out -/

/-- With what a step of its records gives. -/
def Connection.on (own : Connection) (step : Channel × Bytes) : Connection × Bytes :=
  ({ own with toChannel := step.1 }, step.2)

/-- What a client does with the session that a ClientHello has offered, when the connection fails before its handshake is done:
"Servers and clients MUST forget any session-identifiers, keys, and secrets associated with a failed connection" (RFC 5246,
7.2.2). -/
def forgotten (session : Option Session) : List Event :=
  session.elim [] fun session => [.forget [session]]

/-- The connection when it has failed: "both parties immediately close the connection", and forget its sessions, "any connection
terminated with a fatal alert MUST NOT be resumed" (RFC 5246, 7.2.2). -/
def Connection.lost (own : Connection) (isOurs : Bool) (why : Failure) (bytes : Bytes) : Outcome :=
  let client := { own.client with master := .empty, reads := none, chance := {}, stage := .connected }
  ({ own with client, writes := none, reads := none, greeting := none, sessions := [], isOver := true }, bytes,
    (if own.sessions.isEmpty then [] else [.forget own.sessions]) ++ [.failed isOurs why])

/-- The end with an error of ours: "Whenever an implementation encounters a condition which is defined as a fatal alert, it MUST
send the appropriate alert prior to closing the connection" (RFC 5246, 7.2.2). -/
def Connection.fail (own : Connection) (why : Failure) : Outcome :=
  own.lost true why (own.toChannel.alert why).2

/-- Messages that go out one behind the other as one: they "MAY be coalesced into a single TLSPlaintext record" (RFC 5246,
6.2.1). -/
def coalesced : List Output → List Output
  | [] => []
  | output :: more => match output, coalesced more with
    | .send message, .send next :: rest => .send (message ++ next) :: rest
    | _, rest => output :: rest

/-- The limits of the records under the next keys. What was agreed on for a session is there for all connections with it (RFC
6066, 4). -/
def Connection.limits (own : Connection) : Nat × Nat :=
  let most := (own.client.resumed.bind (·.fragment)).getD largestContent
  (min own.nextLimits.1 most, min own.nextLimits.2 most)

/-- What the handshake asks for, one after the other. A length of fragments counts at once (`Channel.atOnce`), in what the client sends and in the messages
behind the ServerHello. What was agreed on for the MAC counts with the next keys: "all messages up to and including the CCS will use MAC-then-encrypt, and
then the message that follows will continue with encrypt-then-MAC" (RFC 7366, 3.1). [RFC 7366: 3.1/8, 9, 11] -/
def Connection.perform (own : Connection) (outputs : List Output) : Outcome :=
  (if own.records.coalesces then coalesced outputs else outputs).foldl (fun now output => andThen now fun own =>
    match output with
    | .send message => match own.writeMessage message with
      | some (channel, bytes) => ({ own with toChannel := channel }, bytes, [])
      | none => own.fail .internal_error
    | .writeWith suite keys => match own.writeWith suite { keys with encryptsFirst := own.isFirst } own.limits.1 with
      | some (channel, bytes) => ({ own with toChannel := channel }, bytes, [])
      | none => own.fail .internal_error
    | .readWith suite keys => match own.readWith suite { keys with encryptsFirst := own.isFirst } own.limits.2 with
      | some channel => ({ own with toChannel := channel }, .empty, [])
      | none => own.fail .internal_error
    | .accepted protocol extensions =>
      match recordLimits own.client.offer.others extensions, encryptsFirst (own.way == some true) own.client.choices.takesMacFirst own.client.suite extensions with
      | .ok nextLimits, .ok isFirst =>
        ({ own with
            toChannel := { own.atOnce own.client.fragment with nextLimits }, isFirst
            way := if own.client.suite.isBlock then some isFirst else own.way }, .empty,
          [.handshake (.accepted protocol extensions)])
      | .error why, _ | _, .error why => own.fail why
    | .falseStart => ({ own with isEarly := true }, .empty, [.handshake .falseStart])
    | .complete =>
      ({ own with binding := some own.client.binding, isEarly := false }, .empty, [.handshake .complete])
    | .session session => ({ own with sessions := session :: own.sessions }, .empty, [.handshake (.session session)])
    | output => (own, .empty, [.handshake output])) (own, .empty, [])

/-- A step of the handshake. A limit that the stack does not take ends it (`RecordChoices.takesLongLimit`). -/
def Connection.follow (own : Connection) : Step → Outcome
  | .ok (client, outputs) =>
    let isRefused := outputs.any fun
      | .accepted _ extensions => own.records.refusesLimit largestContent extensions
      | _ => false
    if isRefused then own.fail .illegal_parameter else { own with client }.perform outputs
  | .error why => own.fail why

/-! ## Another handshake -/

/-- Whether another handshake may be done: with a server that supports secure renegotiation, for "[i]t is RECOMMENDED that
clients refuse this renegotiation request" of others (RFC 5746, 4.2); and not on a resumed session without the extended master
secret: "the client MUST disable renegotiation" there (RFC 7627, 5.4). A stack can have none either once the client has said who
it is (RFC 5746, 5). -/
def Connection.canRenegotiate (own : Connection) : Bool :=
  own.client.stage == .connected && own.greeting.isNone && own.binding.any (·.isSecure) &&
    (own.client.isExtended || own.client.resumed.isNone) &&
    (own.client.choices.renegotiatesIdentified || (own.client.identity.map (·.chain)).getD [] = [])

/-- Whether the client should begin another handshake for new keys, where the server does one (`Direction.isSpent`). -/
def Connection.needsKeys (own : Connection) : Bool :=
  own.writes.any (·.isSpent)

/-- The offer for another handshake: TLS 1.2 only, "containing the saved client_verify_data. The SCSV MUST NOT be included" (RFC
5746, 3.5). -/
def renegotiationOffer (own : Offer) (binding : Binding) : Option Offer := do
  let bound ← Tls13.extensionOf .renegotiation_info Tls.RenegotiationInfo.codec { renegotiated_connection := binding.client }
  let others := own.others.map fun one => if one.extension_type == .renegotiation_info then bound else one
  return { own with
    versions := [own.carrier.version12], shares := [], isCompatible := false, isRenegotiation := true
    suites := own.suites.filter fun suite => suite != .TLS_EMPTY_RENEGOTIATION_INFO_SCSV && (Suite.of suite).isSome
    others := if others.contains bound then others else bound :: others }

/-- Another handshake begins: "The client can also send a ClientHello in response to a HelloRequest or on its own initiative in
order to renegotiate the security parameters in an existing connection" (RFC 5246, 7.4.1.2). It has what the first one had for
TLS 1.2 (`helloFor`), for "[i]n all handshakes, a client implementing this document MUST send the "extended_master_secret"
extension in its ClientHello" (RFC 7627, 5.2). The session that it offers is one of this connection from then on, so that it is
forgotten with the others where the connection fails (`Connection.lost`). `none` where none may be done. It asks for `encrypt_then_mac` where the connection
stays with that (`staysFirst`), and else not, whatever the offer has. -/
def Connection.renegotiate (own : Connection) (offer : Offer) (first : Tls13.Chance) (chance : Chance)
    (takesTickets : Bool := false) (session : Option Session := none) : Option Outcome := do
  guard (!own.isOver && !own.isWriteClosed && own.canRenegotiate)
  let (offer, id) ← helloFor { offer with isCompatible := false } takesTickets session first.session
  let offer := if staysFirst own.way own.client.choices.encryptsFirst own.client.choices.upgradesMac then askingFirst offer
    else { offer with others := offer.others.filter (·.extension_type != .encrypt_then_mac) }
  let (greeting, outputs) ← Tls13.Client.start (← renegotiationOffer offer (← own.binding)) { first with session := id }
  let hello ← outputs.findSome? fun | .send _ message => some message | _ => none
  let (own, bytes) := own.on (← own.write .handshake hello)
  
  let sessions := session.toList.filter (!own.sessions.contains ·) ++ own.sessions
  return ({ own with greeting := some (greeting, session, chance), sessions }, bytes, [])

/-! ## What comes in -/

/-- A handshake message. A HelloRequest behind a handshake asks for another one: "This message MAY be ignored by the client if
it does not wish to renegotiate a session, or the client may, if it wishes, respond with a no_renegotiation alert" (RFC 5246,
7.4.1.1), which here it does. -/
def Connection.takeMessage (own : Connection) (message : Bytes) : Outcome :=
  let isRequest := message[0]? == some Tls.HandshakeType.hello_request.value.toUInt8
  match own.greeting with
  | some (greeting, session, chance) =>
    if isRequest then own.follow (own.client.receive message)
    else match greeting.receive message with
      | .error why => own.fail why
      | .ok (after, _) => match Tls13.serverHelloOf message with
        | .ok hello => if after.stage == .older then
            { own with greeting := none }.follow (Client.start greeting.offer own.client.choices chance
              (greeting.messages ++ [message])
              hello greeting.chance.random greeting.chance.session session own.binding)
          else own.fail .protocol_version
        | .error why => own.fail why
  | none =>
    if isRequest && own.client.stage == .connected then
      if message.size != 4 then own.fail .decode_error
      else if own.renegotiates && own.canRenegotiate then (own, .empty, [.wantsHandshake])
      else let (own, bytes) := own.on (own.alert .no_renegotiation); (own, bytes, [])
    else own.follow (own.client.receive message)

/-- Handshake messages of a record (`Channel.messages`). -/
def Connection.takeHandshake (own : Connection) (content : Bytes) : Outcome :=
  match own.messages content own.client.offer.mostMessage with
  | .error why => own.fail why
  | .ok (channel, messages) =>
    messages.foldl (fun now message => andThen now (·.takeMessage message)) ({ own with toChannel := channel }, .empty, [])

/-- What one alert of the server asks for (`Tls.heard`). A fatal one ends the connection, and its sessions are forgotten (`Connection.lost`): also those of a `close_notify` with this level,
which is answered all the same. Behind a warning it goes on, but for a `no_renegotiation` in the middle of another handshake: that is one that this client "is not willing to accept", so that
"it SHOULD send a fatal alert to terminate the connection" (RFC 5246, 7.2.2). -/
def Connection.takeAlert (own : Connection) : Tls.Heard → Outcome
  | .refused why => own.fail why
  | .failed why => own.lost false why .empty
  | .ended isAnswered isForgotten =>
    let (own, bytes) := own.on (own.toChannel.end_ isAnswered)
    if isForgotten then
      let (own, _, events) := own.lost false .close_notify .empty
      (own, bytes, events.filter (· matches .forget _) ++ [.ended])
    else (own, bytes, [.ended])
  | .warned what =>
    if what == .no_renegotiation && own.greeting.isSome then own.fail .handshake_failure
    else match own.records.goesOn own.warned with
      | some warned => ({ own with warned }, .empty, [.warned what])
      | none => own.fail .unexpected_message

/-- The alerts of a record, one after the other. -/
def Connection.takeAlerts (own : Connection) (content : Bytes) : Outcome :=
  (own.records.hears .older content).foldl (fun now one => andThen now (·.takeAlert one)) (own, .empty, [])

/-- What a record has, by its type. "Data of different TLS record layer content types MAY be interleaved" (RFC 5246, 6.2.1), so
an alert or data can come between the pieces of a handshake message, but no ChangeCipherSpec, which would put them under two
keys. Application data come behind the first handshake, and "[r]ecipients MUST receive and process interleaved application layer
traffic during handshakes subsequent to the first one on a connection" (RFC 5246, 6.2.1), but not under new keys before the
Finished that says that they are right (RFC 5246, 7.4.9). -/
def Connection.takeContent (own : Connection) (type : Tls.ContentType) (content : Bytes) : Outcome :=
  if type == .handshake then own.takeHandshake content
  else if type == .alert then own.takeAlerts content
  else if type == .change_cipher_spec then
    if !own.pending.isEmpty || content.size = 0 then own.fail .unexpected_message
    else own.follow (own.client.takeChange content)
  else if type == .application_data then
    if own.binding.isNone || own.client.stage == .finished then own.fail .unexpected_message
    else (own, .empty, if content.size = 0 then [] else [.data content])
  -- "If a TLS implementation receives an unexpected record type, it MUST send an unexpected_message alert" (RFC 5246, 6).
  else own.fail .unexpected_message

/-- One record (`Channel.take`). -/
def Connection.takeRecord (own : Connection) (record : RawRecord) : Outcome :=
  match own.take record with
  | .error why => own.fail why
  | .ok (channel, content) =>
    { own with toChannel := { channel with warned := channel.warnedBehind record.type content } }.takeContent record.type content

/-- With more bytes of the transport. While the client waits for what is said of the certificates, or for its own, what comes is
kept. -/
def Connection.received (own : Connection) (bytes : Bytes) : Outcome :=
  let all := own.buffer ++ bytes
  go (all.size + 1) ({ own with buffer := .empty }, .empty, []) all
where
  go : Nat → Outcome → Bytes → Outcome
    | 0, now, _ => now
    | fuel + 1, now, rest =>
      if now.1.isOver then now
      else if now.1.client.stage == .answer then ({ now.1 with buffer := rest }, now.2.1, now.2.2)
      else match readRecord now.1.reads.isSome (now.1.records.takesVersion now.1.reads.isSome) rest with
        | none => ({ now.1 with buffer := rest }, now.2.1, now.2.2)
        | some (.error why, _) => andThen now (·.fail why)
        | some (.ok record, size) => go fuel (andThen now (·.takeRecord record)) (rest.extract size rest.size)

/-- What somebody says of the server's certificates, and then what has come meanwhile. -/
def Connection.certified (own : Connection) (said : Except Problem Subject) : Outcome :=
  if own.isOver then (own, .empty, []) else andThen (own.follow (own.client.certified said)) (·.received .empty)

/-- The certificate for the request of the server. -/
def Connection.identified (own : Connection) (identity : Identity) : Outcome :=
  if own.isOver then (own, .empty, []) else andThen (own.follow (own.client.identified identity)) (·.received .empty)

/-! ## Data and the end -/

/-- Whether data may go out now: "Application data MUST NOT be sent prior to the completion of the first handshake" (RFC 5246,
7.3), but for False Start. In another handshake "the communicating parties may continue to send data using the old CipherSpec"
(RFC 5246, 7.1) until the client has said its ChangeCipherSpec, and then only behind the server's Finished. -/
def Connection.canSend (own : Connection) : Bool :=
  !own.isOver && !own.isWriteClosed && (own.isEarly || own.binding.isSome &&
    ![.ticket, .changeCipherSpec, .finished].contains own.client.stage)

/-- Bytes of the application, in as many records as they need: "The messages are treated as transparent data to the record
layer" (RFC 5246, 10). No bytes are a record too (RFC 5246, 6.2.1). `none` when nothing can be sent now. -/
def Connection.send (own : Connection) (bytes : Bytes) : Option (Connection × Bytes) := do
  guard own.canSend
  return own.on (← own.write .application_data bytes)

/-- The end of what we send (`Channel.close`). -/
def Connection.close (own : Connection) : Connection × Bytes :=
  own.on (own.toChannel.close own.binding.isNone)

/-- The transport ended. Without a `close_notify` the data may be cut off: "The client and the server must share knowledge that
the connection is ending in order to avoid a truncation attack" (RFC 5246, 7.2.1), so whoever asked gets no `ended`. -/
def Connection.transportEnded (own : Connection) : Connection × Bool :=
  ({ own with isOver := true }, own.isEnded)

/-- The connection from the one of `Net.Tls.Connection` that has found an older server: `message` is its ServerHello, and what
has come behind that is still to be read. Where the ServerHello is wrong the connection has failed, and so has the session that
it was to go on with: "any connection terminated with a fatal alert MUST NOT be resumed" (RFC 5246, 7.2.2), and "[i]f the ticket
is accepted by the server but the handshake fails, the client SHOULD delete the ticket" (RFC 5077, 3.2). Nothing is protected
yet, so the alert is not either. -/
def Connection.of (own : Tls13.Connection) (message : Bytes) (choices : Choices) (chance : Chance) (ivs : Nat → Bytes)
    (session : Option Session := none) (renegotiates : Bool := false) : Outcome :=
  let first := own.client
  let sessions := session.elim [] ([·])
  let from_ (client : Client) : Connection :=
    { client, records := own.choices, moreBlocks := choices.moreBlocks, warned := own.warned, renegotiates, ivs, sessions }
  let started : Step := do
    Client.start first.offer choices chance (first.messages ++ [message]) (← Tls13.serverHelloOf message) first.chance.random
      first.chance.session session
  match started with
  | .error why => (from_ (Client.failed first.offer choices)).fail why
  | .ok (client, outputs) =>
    -- The rest of the record with the ServerHello, and then the records behind it.
    let now := (from_ client).follow (.ok (client, outputs))
    let now := if own.pending.isEmpty then now else andThen now (·.takeHandshake own.pending)
    andThen now (·.received own.buffer)

end Net.Tls12
