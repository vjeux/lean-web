import Net.Http.Message
import Net.Http.Structured
import Net.Gen.Packets.Capsules

/-!
# The Capsule Protocol

What goes through a tunnel of HTTP behind its heads (RFC 9297, 3): values with a type and a length, one behind the other, for protocols that say that they use them. The bytes are those of the data stream (RFC 9297, 3.1): all that follows the heads in HTTP/1.1 (`Net.Http1.Event.tunnel`), and what stands in the `DATA`
frames of a stream in HTTP/2 and HTTP/3, which `Net.Http2.Part.content` has. In it datagrams can go too, where nothing below takes them (RFC 9297, 3.5).
-/

namespace Net.Http.Capsules

open Net.Http

/-- Whether a request opened a tunnel whose protocol has a name, so that it can carry capsules: in HTTP/1.1 with 101, and in all versions with a 2xx response to `CONNECT`: "in HTTP/2 and HTTP/3, it can only be used with the CONNECT method" (RFC 9297, 3.2). [RFC 9297: 3.2/19, 22] -/
def opens (version : Version) (method : Bytes) (status : Nat) : Bool := status = 101 && version.major ≤ 1 || 200 ≤ status && status < 300 && method == "CONNECT".toUTF8

/-- Whether a response says that its tunnel carries capsules, `.error` when it is malformed. The field is a Boolean, and any other value, as two lines make it, is no field; its parameters say nothing. Only a response that opens a tunnel has one: "The Capsule Protocol is not in use unless the response includes a 2xx
(Successful) or 101 (Switching Protocols) status code" (RFC 9297, 3.2). A tunnel has no content, so a response with fields that speak of some is malformed, and so is one whose status does. `isKnown` is for a protocol that always has capsules: then the field need not be there.
[RFC 9297: 3.2/19, 20, 24 to 26; 3.3/1; 3.4/1, 2, 4 to 6, 9] -/
def isUsed (version : Version) (method : Bytes) (status : Nat) (fields : Fields) (isKnown : Bool := false) : Except Unit Bool :=
  let lines (name : String) : List Bytes := (fields.filter fun own => sameName own.name name.toUTF8).map (·.value)
  let isSaid := Structured.readAs .item (fun | .item { bare := .boolean own, .. } => some own | _ => none) (lines "capsule-protocol") == some true
  if !(isSaid || isKnown) || !opens version method status then .ok false
  else if status = 204 || status = 205 || status = 206 || ["content-length", "content-type", "transfer-encoding"].any fun name => !(lines name).isEmpty then .error ()
  else .ok true

/-- The field that a request has whose tunnel is to carry capsules: "HTTP endpoints SHOULD send the Capsule-Protocol header field to simplify intermediary processing" (RFC 9297, 3.4). [RFC 9297: 3.4/5, 10] -/
def field : Field := { name := "capsule-protocol".toUTF8, value := "?1".toUTF8 }

/-- What comes of a stream of capsules: a datagram, or what one says whose type somebody knows. -/
inductive Item (α : Type) where
  | datagram (bytes : Bytes)
  | capsule (own : α)
  /-- A capsule whose value is not just what its type says that it has. Nobody reads on behind it, and the message is malformed. -/
  | malformed
deriving DecidableEq

/-- What a receiver takes. -/
structure Rules (α : Type) where
  /-- For a type of capsules that somebody here knows, but for the one of datagrams: how its value is read, all of it. "Each Capsule's payload MUST contain exactly the fields identified in its description" (RFC 9297, 3.3), so `none` for one with too many bytes, too few, or a length in it that does not fit, as `Codec.parse` says. [RFC 9297: 3.3/5 to 7] -/
  read : Nat → Option (Bytes → Option α) := fun _ => none
  /-- How long a datagram may be, and another value: what is longer goes as it comes, and nobody holds it. [RFC 9297: 3.5/20, 21] -/
  mostDatagram : Nat := 65535
  mostValue : Nat := 65536

/-- A stream of capsules as it has come so far: bytes that are no whole capsule, and how many still have to come of one that says nothing. -/
structure Reader where
  bytes : Bytes := .empty
  skipped : Nat := 0
deriving DecidableEq



/-- The next capsule of a stream, or nothing yet. One of a type that nobody knows is passed over, whatever its length: "Endpoints that receive a Capsule with an unknown Capsule Type MUST silently drop that Capsule and skip over it to parse the next Capsule" (RFC 9297, 3.2), and nobody waits for the end of one: "This approach SHOULD be avoided
because it can consume flow control in underlying layers, and that might lead to deadlocks" (RFC 9297, 3.2). [RFC 9297: 3.2/7, 9, 17, 28; 3.3/1, 5, 6; 3.5/2, 8, 20, 21] -/
def Reader.next {α : Type} (rules : Rules α) (own : Reader) : Option (Item α) × Reader :=
  let size := own.bytes.size
  if own.skipped != 0 then (none, { bytes := own.bytes.extract own.skipped size, skipped := own.skipped - size })
  else match (do let (type, pos) ← VarInt.at? own.bytes; let (length, pos) ← VarInt.at? own.bytes pos; some (type, length, pos) : Option (Nat × Nat × Nat)) with
    | none => (none, own)
    | some (type, length, pos) =>
      let read : Option (Bytes → Option (Item α)) := if type = 0 then some fun value => some (.datagram value) else (rules.read type).map fun read value => (read value).map .capsule
      match read.filter fun _ => length ≤ if type = 0 then rules.mostDatagram else rules.mostValue with
      | none => (none, { bytes := own.bytes.extract (pos + length) size, skipped := pos + length - size })
      | some read =>
        if size < pos + length then (none, own)
        else (some ((read (own.bytes.extract pos (pos + length))).getD .malformed), { bytes := own.bytes.extract (pos + length) size })

/-- Bytes of the stream, and what they bring. -/
def Reader.receive {α : Type} (rules : Rules α) (own : Reader) (bytes : Bytes) : List (Item α) × Reader :=
  let all := { own with bytes := own.bytes ++ bytes }
  let rec go : (fuel : Nat) → Reader → List (Item α) × Reader
    | 0, own => ([], own)
    | fuel + 1, own =>
      let (item, next) := own.next rules
      if next.bytes.size < own.bytes.size then let (items, last) := go fuel next; (item.toList ++ items, last) else ([], next)
  go (all.bytes.size + 1) all

/-- Whether the stream may end here: "If the receive side of a stream carrying Capsules is terminated cleanly […] and the last Capsule on the stream was truncated, this MUST be treated as if it were a malformed or incomplete message" (RFC 9297, 3.3). [RFC 9297: 3.3/1, 8] -/
def Reader.canEnd (own : Reader) : Bool := own.bytes.size = 0 && own.skipped = 0

/-- A capsule as it goes out on the stream. [RFC 9297: 3.2/7, 9] -/
def write (type : Nat) (value : Bytes) : Bytes := (Capsule.codec.write { capsule_type := .of type, capsule_value := value }).toOption.getD .empty

/-- A datagram as it goes out "on a stream using the Capsule Protocol" (RFC 9297, 3.5), so only where `isUsed` says that, and while the stream is open, for nothing else can be written to. [RFC 9297: 2/6, 9; 3.5/2, 8, 9] -/
def writeDatagram (bytes : Bytes) : Bytes := (DatagramCapsule.codec.write { http_datagram_payload := bytes }).toOption.getD .empty

end Net.Http.Capsules
