import Net.Tls.ServerConnection12
import Net.Tls.Tickets

/-!
# A connection of a server of TLS, whichever version the client speaks

A server that can do TLS 1.3 and TLS 1.2 chooses one of them by the ClientHello (`Net.Tls13.Service.version`): "If a TLS server receives a
ClientHello containing a version number greater than the highest version supported by the server, it MUST reply according to the highest
version supported by the server", and one with "a version number smaller than the highest supported version" gets "the highest version supported by
the server that is not greater than ClientHello.client_version" (RFC 5246, E.1). So a connection begins as one of
`Net.Tls.ServerConnection`, and becomes one of `Net.Tls.ServerConnection12` where the client is older.
-/

namespace Net.Tls

open Net.Tls13 (Service Subject Problem RecordChoices)

/-- What a server has for the case that the client speaks TLS 1.2. -/
structure Older.OfServer where
  choices : Tls12.Choices.OfServer := {}
  /-- The initialization vectors of its records. -/
  ivs : Nat → Bytes := fun _ => .empty

/-- What a connection says, by its version. -/
inductive Event.OfServer where
  | tls13 (own : Tls13.Event.OfServer)
  | tls12 (own : Tls12.Event.OfServer)
deriving DecidableEq

/-- A connection of either version. -/
inductive ServerConnection where
  | tls13 (own : Tls13.ServerConnection) (older : Older.OfServer)
  | tls12 (own : Tls12.ServerConnection)

/-- What a step gives: the connection, the bytes for the transport, and the events. -/
abbrev Outcome.OfServer := ServerConnection × Bytes × List Event.OfServer

/-- A step of the first version, which becomes one of the second where the client is older: `Tls13.Event.OfServer.older` has its ClientHello. -/
def ServerConnection.follow (older : Older.OfServer) (outcome : Tls13.Outcome.OfServer) : Outcome.OfServer :=
  let (own, bytes, events) := outcome
  match events.findSome? fun | .older message => some message | _ => none with
  | none => (.tls13 own older, bytes, events.map .tls13)
  | some message =>
    let (own, more, others) := Tls12.ServerConnection.of own message older.choices older.ivs
    (.tls12 own, bytes ++ more, others.map .tls12)

/-- A step of the second one. -/
def ServerConnection.old (outcome : Tls12.Outcome.OfServer) : Outcome.OfServer :=
  let (own, bytes, events) := outcome
  (.tls12 own, bytes, events.map .tls12)

/-- A connection from its beginning. `none` for a server that has nothing that it can speak, or something that nobody may (`Service.isValid`). -/
def ServerConnection.start (records : RecordChoices) (service : Service) (older : Older.OfServer := {}) : Option ServerConnection :=
  (Tls13.ServerConnection.start records service).map (.tls13 · older)

/-- With more bytes of the transport. -/
def ServerConnection.received (own : ServerConnection) (bytes : Bytes) : Outcome.OfServer :=
  match own with
  | .tls13 own older => ServerConnection.follow older (own.received bytes)
  | .tls12 own => ServerConnection.old (own.received bytes)

/-- What somebody says of the client's certificates. -/
def ServerConnection.certified (own : ServerConnection) (said : Except Problem Subject) (now : Nat := 0) : Outcome.OfServer :=
  match own with
  | .tls13 own older => ServerConnection.follow older (own.certified said now)
  | .tls12 own => ServerConnection.old (own.certified said)

/-- Bytes of the application. -/
def ServerConnection.send (own : ServerConnection) (bytes : Bytes) : Option (ServerConnection × Bytes) :=
  match own with
  | .tls13 own older => (own.send bytes).map fun (own, out) => (.tls13 own older, out)
  | .tls12 own => (own.send bytes).map fun (own, out) => (.tls12 own, out)

/-- The end of what we send. -/
def ServerConnection.close (own : ServerConnection) : ServerConnection × Bytes :=
  match own with
  | .tls13 own older => let (own, out) := own.close; (.tls13 own older, out)
  | .tls12 own => let (own, out) := own.close; (.tls12 own, out)

/-- The transport ended: whether the client has said before that it would. -/
def ServerConnection.transportEnded (own : ServerConnection) : ServerConnection × Bool :=
  match own with
  | .tls13 own older => let (own, isWhole) := own.transportEnded; (.tls13 own older, isWhole)
  | .tls12 own => let (own, isWhole) := own.transportEnded; (.tls12 own, isWhole)

end Net.Tls
