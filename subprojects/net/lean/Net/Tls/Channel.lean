import Net.Tls.Alerts

/-!
# The records of a connection in both directions

What a client and a server of TLS 1.3 do alike once there are keys: they cut what goes out into records, pad them, change keys
(RFC 9846, 4.7.3), and put the pieces of handshake messages together again (RFC 9846, 5.1). Who says what when is not here
(`Net.Tls.Connection`, `Net.Tls.ServerConnection`).
-/

namespace Net.Tls13

open Crypto

/-- Which keys a message or a record goes under (RFC 9846, 7.3). -/
inductive Level where
  /-- None yet. -/
  | plain
  /-- `client_early_traffic_secret`, for 0-RTT data and EndOfEarlyData (RFC 9846, 4.1). -/
  | early
  /-- `[sender]_handshake_traffic_secret`. -/
  | handshake
  /-- `[sender]_application_traffic_secret_N`. -/
  | application
deriving DecidableEq, Repr

/-- What a stack chooses about its records. -/
structure RecordChoices where
  /-- Which versions of a record are taken (`readRecord`). [RFC 8996: 4/10; 5/11] -/
  takesVersion : (isProtected : Bool) → ProtocolVersion → Bool := fun _ _ => true
  /-- "a record containing an initial ClientHello SHOULD have version 0x0301" (RFC 9846, 5.1), and it may have 0x0303. -/
  firstVersion : ProtocolVersion := 0x0301
  /-- How many zeros go behind the content of a protected record, by its type and its bytes: "implementations MAY choose to pad"
  (RFC 9846, 5.4). For handshake messages they "must use the provided record-padding mechanism during the handshake to avoid
  leaking information about the identities due to length" (RFC 9846, F.1), so here these fill 4,096 bytes with their type, or a
  multiple of that. What a browser does is for its profile. Under the keys for early data there are none: "clients SHOULD NOT
  depend on being able to send large quantities of padding in early data records" (RFC 9846, 4.7.1). -/
  padding : Tls.ContentType → Nat → Nat := fun type size => if type == .handshake then 4095 - size % 4096 else 0
  /-- Handshake messages that go out one behind the other under the same keys share their records: they "MAY be coalesced into a
  single TLSPlaintext record" (RFC 9846, 5.1). -/
  coalesces : Bool := true
  /-- Whether a `record_size_limit` of the server is taken that is longer than any record of the version: "A client MAY abort
  the handshake with an "illegal_parameter" alert if the record_size_limit extension includes a value greater than the maximum
  record size permitted by the negotiated protocol version and extensions" (RFC 8449, 4). -/
  takesLongLimit : Bool := true
  /-- What a record of alerts asks for: by the texts, or as a browser has it (`Net.Profile.Browsers`). -/
  hears : Tls.Known → Bytes → List Tls.Heard := Tls.heard
  /-- How many alerts one behind the other are taken behind which the connection goes on, if there is a limit: "If the receiving party decides not to proceed with the connection (e.g.,
  after having received a no_renegotiation alert that it is not willing to accept), it SHOULD send a fatal alert to terminate the connection" (RFC 5246, 7.2.2). -/
  mostWarnings : Option Nat := none

/-- The count with one more of them, and `none` where that is one too many. -/
def RecordChoices.goesOn (own : RecordChoices) (warned : Nat) : Option Nat :=
  if own.mostWarnings.any (· ≤ warned) then none else some (warned + 1)

/-- The records of one end of a connection. -/
structure Channel where
  choices : RecordChoices := {}
  /-- How we write and read now, and none before there are keys. -/
  writes : Option (Level × Direction) := none
  reads : Option (Level × Direction) := none
  /-- Bytes of the transport that are no whole record. -/
  buffer : Bytes := .empty
  /-- Handshake messages that are not whole: "Handshake messages MAY be coalesced into a single TLSPlaintext record or
  fragmented across several records" (RFC 9846, 5.1). -/
  pending : Bytes := .empty
  /-- How many alerts have come one behind the other behind which the connection went on (`RecordChoices.goesOn`). A record with something else in it ends their row. -/
  warned : Nat := 0
  /-- We have asked for new keys of the peer and have not got them. -/
  isWaitingForKeys : Bool := false
  /-- A `KeyUpdate` is owed "prior to sending its next Application Data record" (RFC 9846, 4.7.3). -/
  owesUpdate : Bool := false
  /-- How many bytes of cleartext, with their type and padding, a record has at most, for what we send and for what we get
  (`recordLimits`). -/
  theirLimit : Nat := largestContent + 1
  ourLimit : Nat := largestContent + 1
  /-- We have said `close_notify`, and the peer has. -/
  isWriteClosed : Bool := false
  isReadClosed : Bool := false
  isOver : Bool := false

/-! ## What goes out -/

/-- A record of this type, or as many as its bytes need, under the keys of now, with the padding that the stack chooses. `none`
when the keys are spent, which is after `mostRecords` records (RFC 9846, 5.5), and for a type that TLS 1.3 has not:
"Implementations MUST NOT send record types not defined in this document unless negotiated by some extension" (RFC 9846, 5). A
`change_cipher_spec` has no protection and does not come this way. Nothing goes out behind our `close_notify`: it says "that the
sender will not send any more messages on this connection" (RFC 9846, 6.1). -/
def Channel.write (own : Channel) (type : Tls.ContentType) (bytes : Bytes) (version : ProtocolVersion := 0x0303) :
    Option (Channel × Bytes) := do
  guard ([.handshake, .alert, .application_data].contains type)
  if own.isWriteClosed then return (own, .empty)
  match own.writes with
  | none => return (own, ← plainRecords type bytes version)
  | some (level, direction) =>
    let most := min largestContent (own.theirLimit - 1)
    let pieces := if bytes.size = 0 then [bytes] else fragments most bytes
    let (direction, out) ← pieces.foldlM (fun (direction, out) piece => do
      guard (direction.sequence < direction.suite.mostRecords)
      let room := own.theirLimit - 1 - piece.size
      let padding := if level == .early then 0 else own.choices.padding type piece.size
      let (direction, record) ← direction.seal type piece (min padding room) own.theirLimit
      return (direction, out ++ record)) (direction, .empty)
    return ({ own with writes := some (level, direction) }, out)

/-- The byte 1 in a record of type `change_cipher_spec`, for the compatibility mode (RFC 9846, E.4). -/
def Channel.changeCipherSpec (own : Channel) : Bytes :=
  if own.isWriteClosed then .empty else RawRecord.write { type := .change_cipher_spec, version := 0x0303, body := ⟨#[1]⟩ }

/-- An alert: `close_notify` and `user_canceled` are warnings, and "[a]ll the alerts listed in Section 6.2 MUST be sent with
AlertLevel=fatal" (RFC 9846, 6 and 6.1). It is a record of its own (RFC 9846, 5.1), "encrypted as specified by the current
connection state" (RFC 9846, 6). -/
def Channel.alert (own : Channel) (description : Tls.AlertDescription) : Channel × Bytes :=
  let level : Tls.AlertLevel := if [.close_notify, .user_canceled].contains description then .warning else .fatal
  ((Tls.Alert.codec.write { level, description }).toOption.bind (own.write .alert)).getD (own, .empty)

/-- The end of what we send: "Each party MUST send a "close_notify" alert before closing its write side of the connection,
unless it has already sent some error alert. This does not have any effect on its read side of the connection" (RFC 9846, 6.1).
In the middle of a handshake, `isEarly`, `user_canceled` goes before it. -/
def Channel.close (own : Channel) (isEarly : Bool) : Channel × Bytes :=
  if own.isOver || own.isWriteClosed then (own, .empty)
  else
    let (own, first) := if isEarly then own.alert .user_canceled else (own, .empty)
    let (own, last) := own.alert .close_notify
    ({ own with isWriteClosed := true }, first ++ last)

/-! ## New keys -/

/-- From here on we write under this secret. -/
def Channel.writeWith (own : Channel) (level : Level) (suite : Tls.CipherSuite) (secret : Bytes) : Option Channel := do
  let direction ← Direction.of (← Suite.of suite) secret
  return { own with writes := some (level, direction) }

/-- And from here on we read under this one: "Implementations MUST verify that all messages immediately preceding a key change
align with a record boundary; if not, then they MUST terminate the connection with an "unexpected_message" alert" (RFC 9846,
5.1). -/
def Channel.readWith (own : Channel) (level : Level) (suite : Tls.CipherSuite) (secret : Bytes) : Except Failure Channel :=
  if !own.pending.isEmpty then .error .unexpected_message
  else match (Suite.of suite).bind (Direction.of · secret) with
    | some direction => .ok { own with reads := some (level, direction) }
    | none => .error .internal_error

/-- New keys for what we write: "After sending a KeyUpdate message, the sender SHALL send all its traffic using the next
generation of keys", and it is under the old ones itself (RFC 9846, 4.7.3). One that we owe has "request_update set to
"update_not_requested"", so one that asks does not pay it. With `asks` the peer has to change its keys too, for which one asks
only once until they come. `none` before the handshake is complete, and when there were 2^48 - 1 of them already. -/
def Channel.updateKeys (own : Channel) (asks : Bool) : Option (Channel × Bytes) := do
  let some (.application, direction) := own.writes | none
  guard (!own.isOver && !own.isWriteClosed && direction.updates < 2 ^ 48 - 1 && !(asks && own.isWaitingForKeys))
  let update : KeyUpdate := { request_update := if asks then .update_requested else .update_not_requested }
  let message ← ((Handshake.codec 32 .X509).write { msg_type := .key_update, variant := .key_update update }).toOption
  let (own, bytes) ← own.write .handshake message
  let (_, direction) ← own.writes
  let next ← direction.next
  return ({ own with writes := some (.application, next), owesUpdate := own.owesUpdate && asks
                     isWaitingForKeys := own.isWaitingForKeys || asks }, bytes)

/-- New keys where those of now are not good for a message of `size` bytes and a `KeyUpdate` behind it: "Implementations MUST either close
the connection or do a key update as described in Section 4.7.3 prior to reaching these limits" (RFC 9846, 5.5). -/
def Channel.withRoomFor (own : Channel) (size : Nat) : Option (Channel × Bytes) :=
  let most := min largestContent (own.theirLimit - 1)
  let isShort := own.writes.any fun (level, direction) =>
    level == .application && direction.suite.mostRecords ≤ direction.sequence + (size + most - 1) / most
  if isShort then own.updateKeys false else some (own, .empty)

/-- A `KeyUpdate` of the peer: "Upon receiving a KeyUpdate, the receiver MUST update its receiving keys", and "all messages
immediately preceding a key change" end with their record (RFC 9846, 5.1). One that asks for ours is owed, but not when we have
changed them as often as one may (RFC 9846, 4.7.3). -/
def Channel.takeUpdate (own : Channel) (request : Tls.KeyUpdateRequest) : Except Failure Channel :=
  if !own.pending.isEmpty then .error .unexpected_message
  else if request != .update_not_requested && request != .update_requested then .error .illegal_parameter
  else match own.reads with
    | some (.application, direction) => match direction.next with
      | some next => .ok { own with
          reads := some (.application, next), isWaitingForKeys := false
          owesUpdate := own.owesUpdate || request == .update_requested }
      | none => .error .internal_error
    -- "Implementations that receive a KeyUpdate message prior to receiving a Finished message MUST terminate the connection
    -- with an "unexpected_message" alert" (RFC 9846, 4.7.3).
    | _ => .error .unexpected_message

/-- Bytes of the application under the keys for them. A `KeyUpdate` that is owed goes first, and one of our own before the keys
are spent (RFC 9846, 5.5). `none` when nothing can be sent now. No bytes are a record too: "Zero-length fragments of Application
Data […] MAY be sent, as they are potentially useful as a traffic analysis countermeasure" (RFC 9846, 5.1). -/
def Channel.send (own : Channel) (bytes : Bytes) : Option (Channel × Bytes) := do
  guard (!own.isOver && !own.isWriteClosed && own.writes.any (·.1 == .application))
  let (own, first) ← if own.owesUpdate then
    (own.updateKeys false).orElse fun _ => some ({ own with owesUpdate := false }, .empty) else some (own, .empty)
  let pieces := if bytes.size = 0 then [bytes] else fragments (min largestContent (own.theirLimit - 1)) bytes
  pieces.foldlM (fun (own, out) piece => do
    let (own, more) ← if own.writes.any (·.2.isSpent) then own.updateKeys false else some (own, .empty)
    let (own, record) ← own.write .application_data piece
    return (own, out ++ more ++ record)) (own, first)

/-! ## What comes in -/

/-- The handshake messages that are whole in these bytes, and what is left: 1 byte for the type, 3 for the length (RFC 9846, 4).
-/
def messagesOf (bytes : Bytes) : List Bytes × Bytes :=
  go bytes.size [] bytes
where
  go : Nat → List Bytes → Bytes → List Bytes × Bytes
    | 0, done, rest => (done.reverse, rest)
    | fuel + 1, done, rest =>
      let at_ (i : Nat) := (rest[i]?.getD 0).toNat
      let size := 4 + at_ 1 * 65536 + at_ 2 * 256 + at_ 3
      if rest.size < 4 || rest.size < size then (done.reverse, rest)
        else go fuel (rest.extract 0 size :: done) (rest.extract size rest.size)

/-- The messages that a handshake record completes, each with what stands behind it, for a key change has to end with its message;
and the channel with the piece that is left. "Implementations MUST NOT send zero-length fragments of Handshake types" (RFC 9846,
5.1), and one that comes "MUST terminate the connection with an "unexpected_message" alert" (RFC 9846, 5.4). A message of more
than `most` bytes is refused as soon as its length is there. -/
def Channel.messages (own : Channel) (content : Bytes) (most : Nat) : Except Failure (Channel × List (Bytes × Bytes)) := do
  if content.size = 0 then throw .unexpected_message
  let whole := own.pending ++ content
  let (messages, rest) := messagesOf whole
  let length := (rest.extract 1 4).foldl (fun all b => 256 * all + b.toNat) 0
  if 4 ≤ rest.size && most < length then throw .decode_error
  let (all, _) := messages.foldl (fun (all, at_) message =>
    (all ++ [(message, whole.extract (at_ + message.size) whole.size)], at_ + message.size)) ([], 0)
  return ({ own with pending := rest }, all)

end Net.Tls13
