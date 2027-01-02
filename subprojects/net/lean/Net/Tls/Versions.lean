import Net.Tls.Connection12

/-!
# A connection of TLS, whichever version the server speaks

A client that can do TLS 1.3 and TLS 1.2 sends one ClientHello, and the ServerHello says which of the two the connection has:
"TLS 1.3 implementations willing to negotiate TLS 1.2 MUST behave in accordance with the requirements of [RFC5246] when
negotiating that version" (RFC 9846, 4.3.3). So a connection begins as one of `Net.Tls.Connection`, and becomes one of
`Net.Tls.Connection12` where the server is older. What the ClientHello has to have for TLS 1.2 is made here too.
-/

namespace Net.Tls

open Net.Tls13 (Failure Offer Subject Problem RecordChoices)

/-- What a client has for the case that the server speaks TLS 1.2. -/
structure Older where
  choices : Tls12.Choices := {}
  /-- What is random in what goes out behind the ServerHello, and the initialization vectors of the records. -/
  chance : Tls12.Chance := {}
  ivs : Nat → Bytes := fun _ => .empty
  /-- The session that the ClientHello offers. -/
  session : Option Tls12.Session := none
  renegotiates : Bool := false

/-- What a connection says, by its version. -/
inductive Event where
  | tls13 (own : Tls13.Event)
  | tls12 (own : Tls12.Event)
deriving DecidableEq

/-- A connection of either version. -/
inductive Connection where
  | tls13 (own : Tls13.Connection) (older : Older)
  | tls12 (own : Tls12.Connection)

/-- What a step gives: the connection, the bytes for the transport, and the events. -/
abbrev Outcome := Connection × Bytes × List Event

/-- A step of the first version, which becomes one of the second where the server is older: `Tls13.Event.older` has its
ServerHello. -/
def Connection.follow (older : Older) (outcome : Tls13.Outcome) : Outcome :=
  let (own, bytes, events) := outcome
  match events.findSome? fun | .older message => some message | _ => none with
  | none =>
    -- A connection that fails before it has done its handshake was to go on with the session that it has offered.
    let isDone := events.any fun | .handshake .complete => true | _ => false
    let isLost := own.client.stage == .failed
    (.tls13 own (if isDone || isLost then { older with session := none } else older), bytes,
      (if isLost && !isDone then (Tls12.forgotten older.session).map .tls12 else []) ++ events.map .tls13)
  | some message =>
    let (own, more, others) := Tls12.Connection.of own message older.choices older.chance older.ivs older.session
      older.renegotiates
    (.tls12 own, bytes ++ more, others.map .tls12)

/-- A step of the second one. -/
def Connection.old (outcome : Tls12.Outcome) : Outcome :=
  let (own, bytes, events) := outcome
  (.tls12 own, bytes, events.map .tls12)

/-- A connection from its beginning. What is for QUIC stands in no offer of it: "Endpoints MUST NOT send this extension in a TLS connection that does not use QUIC (such as the use of TLS with TCP defined in [TLS13])" (RFC 9001, 8.2), which are the transport
parameters. Nor does one begin with what nobody may offer (`Offer.refusal?`). Where the offer has suites of TLS 1.2 in CBC mode it asks for `encrypt_then_mac` (`Tls12.askingFirst`), if the stack wants that.
[RFC 7366: 2/2] -/
def Connection.start (records : RecordChoices) (offer : Offer) (chance : Tls13.Chance) (older : Older := {})
    (psks : List (Tls13.PreShared × Nat) := []) (hasEarly : Bool := false) (now : Nat := 0) : Option Outcome :=
  if offer.refusal?.isSome || offer.others.any (·.extension_type == .quic_transport_parameters) then none
  else
    let offer := if older.choices.encryptsFirst then Tls12.askingFirst offer else offer
    (Tls13.Connection.start records offer chance psks hasEarly now).map (Connection.follow older)

/-- With more bytes of the transport. -/
def Connection.received (own : Connection) (bytes : Bytes) (ages : List Nat := []) : Outcome :=
  match own with
  | .tls13 own older => Connection.follow older (own.received bytes ages)
  | .tls12 own => Connection.old (own.received bytes)

/-- What somebody says of the server's certificates. -/
def Connection.certified (own : Connection) (said : Except Problem Subject) : Outcome :=
  match own with
  | .tls13 own older => Connection.follow older (own.certified said)
  | .tls12 own => Connection.old (own.certified said)

/-- Bytes of the application. -/
def Connection.send (own : Connection) (bytes : Bytes) : Option (Connection × Bytes) :=
  match own with
  | .tls13 own older => (own.send bytes).map fun (own, out) => (.tls13 own older, out)
  | .tls12 own => (own.send bytes).map fun (own, out) => (.tls12 own, out)

/-- The end of what we send. -/
def Connection.close (own : Connection) : Connection × Bytes :=
  match own with
  | .tls13 own older => let (own, out) := own.close; (.tls13 own older, out)
  | .tls12 own => let (own, out) := own.close; (.tls12 own, out)

/-- The transport ended: whether the server has said before that it would. -/
def Connection.transportEnded (own : Connection) : Connection × Bool :=
  match own with
  | .tls13 own older => let (own, isWhole) := own.transportEnded; (.tls13 own older, isWhole)
  | .tls12 own => let (own, isWhole) := own.transportEnded; (.tls12 own, isWhole)

end Net.Tls
