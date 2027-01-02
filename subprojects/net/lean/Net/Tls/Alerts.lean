import Net.Tls.Records

/-!
# What an alert asks of who gets it

For TLS 1.2 by RFC 5246 (6.2.1, 7.2, 7.2.1 and 7.2.2), for TLS 1.3 by RFC 9846 (5.1, 5.4, 6, 6.1 and 6.2), and before a server has said which of the two it speaks by both. `heard` gives for a
record of alerts what is to be done, one thing after the other; the connections do it. In five places all three browsers do otherwise than the texts, and here they are followed: each place
says so, and `DIFFERENCES.md`, "Network protocols", has an entry for it. What one of them alone does is in `Net.Profile.Browsers`.
-/

namespace Net.Tls13

/-- What an alert of the peer says. -/
inductive Alerted where
  /-- `close_notify` ends its direction only. -/
  | ended
  /-- `user_canceled` says nothing yet. -/
  | canceled
  /-- "[A]ll the alerts listed in Section 6.2 […] MUST be treated as error alerts when received regardless of the AlertLevel in the
  message. Unknown Alert types MUST be treated as error alerts" (RFC 9846, 6). -/
  | failed (why : Tls.AlertDescription)
deriving DecidableEq, Repr

/-- An alert of the peer: "a record with an Alert type MUST contain exactly one message" (RFC 9846, 5.1). -/
def alertOf (content : Bytes) : Except Failure Alerted :=
  if content.size = 0 then .error .unexpected_message
  else match Tls.Alert.codec.parse content with
    | .error _ => .error .decode_error
    | .ok alert => .ok (if alert.description == .close_notify then .ended
        else if alert.description == .user_canceled then .canceled else .failed alert.description)

end Net.Tls13

namespace Net.Tls

/-- What is to be done for an alert. -/
inductive Heard where
  /-- Nothing more comes, and the application is told so. `isAnswered`: in TLS 1.2 "[t]he other party MUST respond with a close_notify alert of its own and close down the connection
  immediately, discarding any pending writes" (RFC 5246, 7.2.1); in TLS 1.3 only the peer's direction is closed. `isForgotten`: the session may not be used for another connection. -/
  | ended (isAnswered isForgotten : Bool)
  /-- The connection goes on, and the application is told what came. -/
  | warned (what : AlertDescription)
  /-- The connection is over by the peer's alert, and its session with it. -/
  | failed (why : AlertDescription)
  /-- It is over by an alert of ours. -/
  | refused (why : AlertDescription)
deriving DecidableEq, Repr

/-- What is known of the version when an alert comes. -/
inductive Known where
  /-- No ServerHello was there: "a client that supports multiple versions of TLS may not know what version will be employed before it receives the ServerHello" (RFC 5246, 6.2.1).
  `canBeOlder`: TLS 1.2 was offered, by itself or beside TLS 1.3. -/
  | nothing (canBeOlder : Bool)
  | older
  | newer
deriving DecidableEq, Repr

/-- An alert of TLS 1.2, by its level.

* "Alert messages with a level of fatal result in the immediate termination of the connection" (RFC 5246, 7.2), whatever they say.
* "If an alert with a level of warning is sent and received, generally the connection can continue normally" (RFC 5246, 7.2.2). Of sixteen alerts the texts say that they are always fatal,
  and so they are for who sends them (`Tls12.Channel.alert`). All three browsers go on behind one of these that comes as a warning, and here they are followed.
* `close_notify` is answered at either level, and with the one of a fatal alert the session goes too: then "the session identifier MUST be invalidated" (RFC 5246, 7.2).
* A level that is none of the two is "an invalid enum", and gets `illegal_parameter` (RFC 9846, 6); RFC 5246 doesn't say which alert it gets. -/
def heardOfOlder (alert : Alert) : Heard :=
  if alert.level != .warning && alert.level != .fatal then .refused .illegal_parameter
  else if alert.description == .close_notify then .ended true (alert.level == .fatal)
  else if alert.level == .fatal then .failed alert.description
  else .warned alert.description

/-- The alerts of a record of TLS 1.2, one after the other: "multiple client messages of the same ContentType MAY be coalesced into a single TLSPlaintext record" (RFC 5246, 6.2.1). One
that is cut ends the connection with `decode_error`, for "the length of the message was incorrect" (RFC 5246, 7.2.2). By the text the rest of it could come in the next record, and no browser
waits for that: here they are followed. An empty record is none that somebody may send: "Implementations MUST NOT send zero-length fragments of Handshake, Alert, or ChangeCipherSpec content
types" (RFC 5246, 6.2.1). -/
def heardByOlder (content : Bytes) : List Heard :=
  if content.isEmpty then [.refused .unexpected_message]
  else (List.range ((content.size + 1) / 2)).map fun i =>
    match Alert.codec.parse (content.extract (2 * i) (2 * i + 2)) with
    | .ok alert => heardOfOlder alert
    | .error _ => .refused .decode_error

/-- The alert of a record of TLS 1.3 (`Tls13.alertOf`). "In TLS 1.3, the severity is implicit in the type of alert being sent, and the "level" field can safely be ignored" (RFC 9846, 6), but
all three browsers end the connection for a `user_canceled` with the level of a fatal alert: here they are followed. Behind any other one it is as the text has it: "Receiving implementations
SHOULD continue to read data from the peer until a "close_notify" is received, though they MAY log or otherwise record them" (RFC 9846, 6.1). -/
def heardByNewer (content : Bytes) : Heard :=
  match Tls13.alertOf content with
  | .error why => .refused why
  | .ok .ended => .ended false false
  | .ok .canceled => if content[0]? == some 2 then .failed .user_canceled else .warned .user_canceled
  | .ok (.failed why) => .failed why

/-- What alerts ask for that come before the ServerHello. All of TLS 1.3 that say an error "MUST be sent with AlertLevel=fatal" (RFC 9846, 6), so a warning is one of an older server where such
a server was offered a version, and the rules of TLS 1.2 do for both. All three browsers are followed in two things:

* A `close_notify` is not answered, which an older server could ask for (RFC 5246, 7.2.1).
* Where only TLS 1.3 was offered, an error is one at every level by the text, and they go on behind a warning there too. -/
def heardFirst (canBeOlder : Bool) (content : Bytes) : List Heard :=
  if canBeOlder then (heardByOlder content).map fun
    | .ended _ isForgotten => .ended false isForgotten
    | own => own
  else match heardByNewer content with
    | .failed why => if content[0]? == some 1 then [.warned why] else [.failed why]
    | own => [own]

/-- What a record of alerts asks for, by what is known. -/
def heard : Known → Bytes → List Heard
  | .nothing canBeOlder, content => heardFirst canBeOlder content
  | .older, content => heardByOlder content
  | .newer, content => [heardByNewer content]

end Net.Tls
