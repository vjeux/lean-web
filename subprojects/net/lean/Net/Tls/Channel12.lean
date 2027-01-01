import Net.Tls.Channel
import Net.Tls.Records12

/-!
# The records of a connection of TLS 1.2 in both directions

What a client and a server do alike (RFC 5246, 6 and 7.1 and 7.2): they cut what goes out into records, change to the keys of a
handshake with a ChangeCipherSpec, put the pieces of handshake messages together again, and end a connection by alerts. Who says
what when is not here (`Net.Tls.Connection12`, `Net.Tls.ServerConnection12`).
-/

namespace Net.Tls12

open Crypto
open Net.Tls13 (Failure RawRecord RecordChoices largestContent)

/-- The records of one end of a connection. -/
structure Channel where
  records : RecordChoices := {}
  /-- How many blocks of padding a record has beyond those that it needs, in CBC mode: "Lengths longer than necessary might be
  desirable to frustrate attacks on a protocol that are based on analysis of the lengths of exchanged messages" (RFC 5246,
  6.2.3.2). -/
  moreBlocks : Nat := 0
  writes : Option Direction := none
  reads : Option Direction := none
  /-- The initialization vectors of the records that are written, one for each of the connection and not for each key: a vector "MUST be
  unpredictable" (RFC 5246, 6.2.3.2), and one that was there before is known to everybody who has seen it. -/
  ivs : Nat → Bytes := fun _ => .empty
  /-- How many of them were used. -/
  used : Nat := 0
  /-- Bytes of the transport that are no whole record. -/
  buffer : Bytes := .empty
  /-- The beginning of a handshake message that is not whole: "a single message MAY be fragmented across several records" (RFC
  5246, 6.2.1). -/
  pending : Bytes := .empty
  /-- How many bytes of content a record has at most, for what we send and for what we get, and those of the handshake that goes
  on: "Records are subject to the limits that were set in the handshake that produces the keys that are used to protect those
  records" (RFC 8449, 4). -/
  theirLimit : Nat := largestContent
  ourLimit : Nat := largestContent
  nextLimits : Nat × Nat := (largestContent, largestContent)
  isWriteClosed : Bool := false
  /-- The peer has said `close_notify`. -/
  isEnded : Bool := false
  isOver : Bool := false

/-! ## What goes out -/

/-- Records of this type under the keys of now. "TLS_NULL_WITH_NULL_NULL is specified and is the initial state of a TLS
connection during the first handshake on that channel" (RFC 5246, A.5). `none` when a direction is spent; then the connection
has to have other keys (RFC 5246, 6.1). A stack can have more padding than a record needs (`Channel.moreBlocks`), as far as
the limit of the other side lets it. -/
def Channel.write (own : Channel) (type : Tls.ContentType) (bytes : Bytes) : Option (Channel × Bytes) := do
  if own.isWriteClosed then return (own, .empty)
  match own.writes with
  | none => return (own, ← Tls13.plainRecords type bytes number)
  | some direction =>
    let pieces := if bytes.size = 0 then [bytes] else Tls13.fragments (min largestContent own.theirLimit) bytes
    let (direction, used, out) ← pieces.foldlM (fun (direction, used, out) piece => do
      let more := min own.moreBlocks (direction.suite.mostMore own.theirLimit piece.size)
      let (direction, record) ← direction.seal type piece (own.ivs used) more
      return (direction, used + 1, out ++ record)) (direction, own.used, .empty)
    return ({ own with writes := some direction, used }, out)

/-- An alert at its level: `close_notify`, `user_canceled` and `no_renegotiation` are warnings; for the others "[i]f the
implementation chooses to send an alert but intends to close the connection immediately afterwards, it MUST send that alert at
the fatal alert level" (RFC 5246, 7.2.2), as all here do. The three that only older versions had "MUST NOT be sent by compliant
implementations" (RFC 5246, 7.2.2). -/
def Channel.alert (own : Channel) (description : Tls.AlertDescription) : Channel × Bytes :=
  let isReserved := [.decryption_failed_RESERVED, .no_certificate_RESERVED, .export_restriction_RESERVED].contains description
  let description := if isReserved then .internal_error else description
  let level : Tls.AlertLevel :=
    if [.close_notify, .user_canceled, .no_renegotiation].contains description then .warning else .fatal
  ((Tls.Alert.codec.write { level, description }).toOption.bind (own.write .alert)).getD (own, .empty)

/-- The end of what we send: "Unless some other fatal alert has been transmitted, each party is required to send a close_notify
alert before closing the write side of the connection" (RFC 5246, 7.2.1). In the middle of the first handshake, `isEarly`,
`user_canceled` goes before it: it "should be followed by a close_notify" (RFC 5246, 7.2.2). -/
def Channel.close (own : Channel) (isEarly : Bool) : Channel × Bytes :=
  if own.isOver || own.isWriteClosed then (own, .empty)
  else
    let (own, first) := if isEarly then own.alert .user_canceled else (own, .empty)
    let (own, last) := own.alert .close_notify
    ({ own with isWriteClosed := true }, first ++ last)

/-- A length of fragments was agreed on, which counts for what is sent from here on, whatever its keys are: "Once a maximum fragment length other than 2^14 has
been successfully negotiated, the client and server MUST immediately begin fragmenting messages (including handshake messages) to ensure that no
fragment larger than the negotiated length is sent" (RFC 6066, 4). Where another one holds for the keys of now, the shorter one counts until they change.
Before there are keys this is the only limit: of `record_size_limit` it is said that "[u]nprotected messages are not subject to this limit" (RFC 8449, 4). -/
def Channel.atOnce (own : Channel) (length : Option Nat) : Channel :=
  length.elim own fun most => { own with theirLimit := min own.theirLimit most, ourLimit := min own.ourLimit most }

/-- A handshake message in records. Under keys `Channel.write` cuts it, and here it is cut where there are none yet (`Channel.atOnce`). -/
def Channel.writeMessage (own : Channel) (message : Bytes) : Option (Channel × Bytes) :=
  if own.writes.isSome then own.write .handshake message
  else (Tls13.fragments own.theirLimit message).foldlM (fun (own, out) piece => do
    let (own, record) ← own.write .handshake piece
    return (own, out ++ record)) (own, .empty)

/-- Whether a record that comes before there are keys has more than was agreed on: the "negotiated length limits the input that the record layer may process
without fragmentation" (RFC 6066, 4). Under keys `Channel.unprotect` finds it. -/
def Channel.isTooLong (own : Channel) (record : RawRecord) : Bool :=
  own.reads.isNone && own.ourLimit < record.body.size

/-! ## The keys of a handshake -/

/-- A ChangeCipherSpec goes out, and what comes behind it is under these keys: "Immediately after sending this message, the
sender MUST instruct the record layer to make the write pending state the write active state" (RFC 5246, 7.1). Its limit counts
from here on. -/
def Channel.writeWith (own : Channel) (suite : Tls.CipherSuite) (keys : Keys) (limit : Nat) : Option (Channel × Bytes) := do
  let suite ← Suite.of suite
  let (own, bytes) ← own.write .change_cipher_spec ⟨#[1]⟩
  return ({ own with writes := some { suite, keys }, theirLimit := limit }, bytes)

/-- The ChangeCipherSpec of the peer was right: its reception "causes the receiver to instruct the record layer to immediately
copy the read pending state into the read current state" (RFC 5246, 7.1). -/
def Channel.readWith (own : Channel) (suite : Tls.CipherSuite) (keys : Keys) (limit : Nat) : Option Channel := do
  return { own with reads := some { suite := ← Suite.of suite, keys }, ourLimit := limit }

/-! ## What comes in -/

/-- What one record has. Where a lower limit was agreed, one that is longer than any record with so many bytes is not decrypted:
"a TLS record-layer peer receiving a TLS record-layer message larger than 805 bytes MUST discard the message and send a
"record_overflow" alert, without decrypting the message" (RFC 6066, 4). Those 805 leave out the initialization vector that TLS
1.2 has in front of a record in CBC mode (RFC 5246, 6.2.3.2): with it there are 821, the 816 of `Suite.mostProtected` and the
header. -/
def Channel.unprotect (own : Channel) (record : RawRecord) : Except Failure (Channel × Bytes) :=
  match own.reads with
  | none => .ok (own, record.body)
  | some direction =>
    if own.ourLimit < largestContent && direction.suite.mostProtected own.ourLimit < record.body.size then .error .record_overflow
    else (direction.unseal record own.ourLimit).map fun (direction, content) => ({ own with reads := some direction }, content)

/-- The same with each way that a MAC can go: a record that `Direction.protectFirst` has made is opened by `Direction.unsealFirst`, and one that is too long
for that is not even looked at, as in `Channel.unprotect` (RFC 6066, 4). -/
def Channel.take (own : Channel) (record : RawRecord) : Except Failure (Channel × Bytes) :=
  if own.isTooLong record then .error .record_overflow
  else match own.reads.filter (·.keys.encryptsFirst) with
    | none => own.unprotect record
    | some direction =>
      if own.ourLimit < largestContent && direction.mostFirst own.ourLimit < record.body.size then .error .record_overflow
      else (direction.unsealFirst record own.ourLimit).map fun (direction, content) => ({ own with reads := some direction }, content)

/-- The handshake messages that a record completes, and the channel with the piece that is left. "Implementations MUST NOT send
zero-length fragments of Handshake, Alert, or ChangeCipherSpec content types" (RFC 5246, 6.2.1). One of more than `most` bytes is
refused as soon as its length is there. -/
def Channel.messages (own : Channel) (content : Bytes) (most : Nat) : Except Failure (Channel × List Bytes) := do
  if content.size = 0 then throw .unexpected_message
  let (messages, rest) := Tls13.messagesOf (own.pending ++ content)
  let length := (rest.extract 1 4).foldl (fun all b => 256 * all + b.toNat) 0
  if 4 ≤ rest.size && most < length then throw .decode_error
  return ({ own with pending := rest }, messages)

/-- The alerts that are "always fatal" whatever their level is (RFC 5246, 7.2.2; RFC 6066, 8). -/
def alwaysFatal : List Tls.AlertDescription :=
  [.unexpected_message, .bad_record_mac, .record_overflow, .decompression_failure, .handshake_failure, .illegal_parameter,
    .unknown_ca, .access_denied, .decode_error, .decrypt_error, .protocol_version, .insufficient_security, .internal_error,
    .unsupported_extension, .bad_certificate_status_response, .no_application_protocol]

/-- What an alert of the peer says. -/
inductive Alerted where
  /-- `close_notify` -/
  | ended
  /-- Only a warning: "generally the connection can continue normally" (RFC 5246, 7.2.2). -/
  | warned (what : Tls.AlertDescription)
  /-- "Upon transmission or receipt of a fatal alert message, both parties immediately close the connection" (RFC 5246, 7.2.2). -/
  | failed (why : Tls.AlertDescription)
deriving DecidableEq, Repr

/-- An alert of the peer, by its level, and by itself where it is fatal at any. -/
def alertOf (content : Bytes) : Except Failure Alerted :=
  match Tls.Alert.codec.parse content with
  | .error _ => .error (if content.size = 0 then .unexpected_message else .decode_error)
  | .ok alert =>
    if alert.level == .fatal || alert.level == .warning && alwaysFatal.contains alert.description then .ok (.failed alert.description)
    else if alert.level != .warning then .error .illegal_parameter
    else .ok (if alert.description == .close_notify then .ended else .warned alert.description)

/-- To `close_notify` "[t]he other party MUST respond with a close_notify alert of its own and close down the connection
immediately, discarding any pending writes" (RFC 5246, 7.2.1). -/
def Channel.end_ (own : Channel) : Channel × Bytes :=
  let (own, bytes) := own.alert .close_notify
  ({ own with isWriteClosed := true, isEnded := true, isOver := true }, bytes)

end Net.Tls12
