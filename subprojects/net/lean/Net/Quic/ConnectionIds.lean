import Crypto.Basic.Bytes
import Net.Gen.Packets.Quic
import Net.Gen.Registries.Quic
import Net.Quic.Ranges

/-!
# Connection IDs

"Each connection possesses a set of connection identifiers, or connection IDs, each of which can identify the connection. Connection IDs are independently selected by endpoints; each endpoint selects the connection IDs that its peer uses" (RFC 9000, 5.1). So there are two sets: `OwnIds` has those that we gave and that stand in
the packets that come, and `TheirIds` those of the peer, which stand in ours.
-/

namespace Net.Quic

/-- What an endpoint chooses about connection IDs. -/
structure IdChoices where
  /-- How many of its IDs the peer has at most, whatever it allows: "An endpoint MAY also limit the issuance of connection IDs to reduce the amount of per-path state it maintains, such as path validation status, as its peer might interact with it over as many paths as there are issued connection IDs" (RFC 9000, 5.1.1). -/
  most : Nat := 4
  /-- How many IDs it gives in a whole connection: "An endpoint MAY limit the total number of connection IDs issued for each connection to avoid the risk of running out of connection IDs; see Section 10.3.2" (RFC 9000, 5.1.1). -/
  mostInAll : Nat := 2 ^ 20
  /-- Whether an ID that comes twice with another number or token is an error, and a token that is there for another ID: "The same stateless reset token MUST NOT be used for multiple connection IDs. Endpoints are not required to compare new values against all previous values, but a duplicate value MAY be treated as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 10.3.2). "If an endpoint receives a NEW_CONNECTION_ID frame that repeats a previously issued connection ID with a different Stateless Reset Token field value or a different Sequence Number field value, or if a sequence number is used for different connection IDs, the
  endpoint MAY treat that receipt as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 19.15). -/
  refusesRepeats : Bool := true
  /-- Whether a peer may retire the ID to which its packet went: "The sequence number specified in a RETIRE_CONNECTION_ID frame MUST NOT refer to the Destination Connection ID field of the packet in which the frame is contained. The peer MAY treat this as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 19.16). -/
  refusesRetiringItself : Bool := true
deriving DecidableEq, Repr

/-! ## Ours -/

/-- One of our IDs. -/
structure OwnId where
  /-- "Each connection ID has an associated sequence number to assist in detecting when NEW_CONNECTION_ID or RETIRE_CONNECTION_ID frames refer to the same value" (RFC 9000, 5.1.1). -/
  sequence : Nat
  id : Bytes
  token : Bytes
  /-- Whether its frame has to go out, and whether a packet came with it. -/
  isOwed : Bool := true
  isUsed : Bool := false
deriving DecidableEq, Repr

/-- The IDs that we gave and that are not retired: "Connection IDs that are issued and not retired are considered active; any active connection ID is valid for use with the current connection at any time, in any packet type" (RFC 9000, 5.1.1). -/
structure OwnIds where
  choices : IdChoices := {}
  all : List OwnId
  /-- The number of the next one: "The sequence number on each newly issued connection ID MUST increase by 1" (RFC 9000, 5.1.1). -/
  next : Nat := 1
  /-- The smallest number that the peer may still use: "Such an endpoint can cause its peer to retire connection IDs by sending a NEW_CONNECTION_ID frame with an increased Retire Prior To field" (RFC 9000, 5.1.2). -/
  retirePriorTo : Nat := 0
  /-- "Endpoints advertise the number of active connection IDs they are willing to maintain using the active_connection_id_limit transport parameter" (RFC 9000, 5.1.1), here the peer's. -/
  limit : Nat := 2
deriving DecidableEq, Repr

namespace OwnIds

/-- From the first one: "The initial connection ID issued by an endpoint is sent in the Source Connection ID field of the long packet header (Section 17.2) during the handshake. The sequence number of the initial connection ID is 0" (RFC 9000, 5.1.1). -/
def start (id : Bytes) (choices : IdChoices := {}) : OwnIds :=
  { choices, all := [{ sequence := 0, id, token := .empty, isOwed := false }] }

/-- With the ID of the address that a server prefers, which its transport parameters have said: "If the preferred_address transport parameter is sent, the sequence number of the supplied connection ID is 1" (RFC 9000, 5.1.1). -/
def prefer (own : OwnIds) (address : PreferredAddress) : OwnIds :=
  { own with all := own.all ++ [{ sequence := 1, id := address.connection_id, token := address.stateless_reset_token, isOwed := false }], next := 2 }

/-- Whether a packet with this Destination Connection ID is ours: "When an endpoint issues a connection ID, it MUST accept packets that carry this connection ID for the duration of the connection or until its peer invalidates the connection ID via a RETIRE_CONNECTION_ID frame (Section 19.16)" (RFC 9000, 5.1.1). One that the peer should
retire is taken until it does: "The endpoint SHOULD continue to accept the previously issued connection IDs until they are retired by the peer" (RFC 9000, 5.1.2). -/
def has (own : OwnIds) (id : Bytes) : Bool :=
  own.all.any (·.id == id)

/-- Whether IDs of no byte are in use, so that there never is another one: "An endpoint that selects a zero-length connection ID during the handshake cannot issue a new connection ID. A zero-length Destination Connection ID field is used in all packets sent toward such an endpoint over any network path" (RFC 9000, 5.1.1). -/
def isEmpty (own : OwnIds) : Bool :=
  own.all.any (·.id.isEmpty)

/-- How many more the peer should have: "An endpoint SHOULD ensure that its peer has a sufficient number of available and unused connection IDs" and "An endpoint MUST NOT provide more connection IDs than the peer's limit" (RFC 9000, 5.1.1). "An endpoint SHOULD supply a new connection ID when the peer retires a connection ID" (RFC 9000,
5.1.1). "An endpoint MAY send connection IDs that temporarily exceed a peer's limit if the NEW_CONNECTION_ID frame also requires the retirement of any excess, by including a sufficiently large value in the Retire Prior To field" (RFC 9000, 5.1.1): those that it has to retire don't count.
[RFC 9000: 5.1/18; 5.1.1/21; 18.2/72; 19.16/3] -/
def missing (own : OwnIds) : Nat :=
  if own.isEmpty then 0 else min (min own.limit own.choices.most - (own.all.filter (own.retirePriorTo ≤ ·.sequence)).length) (own.choices.mostInAll - own.next)

/-- Another ID with its token, both from whoever makes them: "Connection IDs MUST NOT contain any information that can be used by an external observer (that is, one that does not cooperate with the issuer) to correlate them with other connection IDs for the same connection. As a trivial example, this means the same connection ID MUST NOT be
issued more than once on the same connection" (RFC 9000, 5.1), so one that is there already is refused. [RFC 9000: 1.2/18; 5.1/18; 9.5/3] -/
def issue (own : OwnIds) (id token : Bytes) : Option OwnIds := do
  guard (!own.isEmpty && 1 ≤ id.size && id.size ≤ 20 && token.size = 16 && !own.has id && !own.all.any (·.token == token))
  return { own with all := own.all ++ [{ sequence := own.next, id, token }], next := own.next + 1 }

/-- Let the peer retire all that it has: "Endpoints SHOULD NOT issue updates of the Retire Prior To field before receiving RETIRE_CONNECTION_ID frames that retire all connection IDs indicated by the previous Retire Prior To value" (RFC 9000, 5.1.2). -/
def replace (own : OwnIds) : OwnIds :=
  if own.isEmpty || own.all.any (·.sequence < own.retirePriorTo) then own else { own with retirePriorTo := own.next }

/-- The next frame that has to go out: "These connection IDs are supplied by the endpoint using the NEW_CONNECTION_ID frame (Section 19.15)" (RFC 9000, 5.1). "An endpoint MUST NOT send this frame if it currently requires that its peer send packets with a zero-length Destination Connection ID" (RFC 9000, 19.15): then none is ever issued. "The value in the
Retire Prior To field MUST be less than or equal to the value in the Sequence Number field" (RFC 9000, 19.15). [RFC 9000: 5.1.1/5; 10.3/9; 19.15/1; 19.16/4] -/
def takeNew (own : OwnIds) : Option (NewConnectionIdFrame × OwnIds) := do
  let one ← own.all.find? (·.isOwed)
  return ({ sequence_number := .of one.sequence, retire_prior_to := .of (min own.retirePriorTo one.sequence), connection_id := one.id, stateless_reset_token := one.token },
    { own with all := own.all.map fun other => if other.sequence = one.sequence then { other with isOwed := false } else other })

/-- The frame with this number was lost: "* New connection IDs are sent in NEW_CONNECTION_ID frames and retransmitted if the packet containing them is lost. Retransmissions of this frame carry the same sequence number value" (RFC 9000, 13.3). -/
def lost (own : OwnIds) (sequence : Nat) : OwnIds :=
  { own with all := own.all.map fun one => if one.sequence = sequence then { one with isOwed := true } else one }

/-- A packet came with this ID. -/
def use (own : OwnIds) (id : Bytes) : OwnIds :=
  { own with all := own.all.map fun one => if one.id == id then { one with isUsed := true } else one }

/-- A RETIRE_CONNECTION_ID frame came, in a packet to `to`, or the code of an error: "Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number greater than any previously sent to the peer MUST be treated as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 19.16), and "An endpoint that provides a zero-length connection ID MUST
treat receipt of a RETIRE_CONNECTION_ID frame as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 19.16). [RFC 9000: 19.16/3] -/
def retire (own : OwnIds) (sequence : Nat) (to : Bytes) : Except Nat OwnIds :=
  if own.isEmpty || own.next ≤ sequence then .error ErrorCode.PROTOCOL_VIOLATION
  else if own.choices.refusesRetiringItself && own.all.any (fun one => one.sequence = sequence && one.id == to) then .error ErrorCode.PROTOCOL_VIOLATION
  else .ok { own with all := own.all.filter (·.sequence ≠ sequence) }

end OwnIds

/-! ## Theirs -/

/-- One of the peer's IDs. -/
structure TheirId where
  sequence : Nat
  id : Bytes
  /-- The stateless reset token, if the peer has given one. -/
  token : Option Bytes := none
  /-- The path on which it is used: "As discussed in Section 9.5, endpoints limit the use of a connection ID to packets sent from a single local address to a single destination address" (RFC 9000, 5.1.2). -/
  path : Option Nat := none
deriving DecidableEq, Repr

/-- The IDs that the peer has given: "An endpoint maintains a set of connection IDs received from its peer, any of which it can use when sending packets" (RFC 9000, 5.1.2).
[RFC 9000: 10.3.1/2; RFC 9001: 9.2/10] -/
structure TheirIds where
  choices : IdChoices := {}
  all : List TheirId
  /-- All numbers below this one are retired: "Once a sender indicates a Retire Prior To value, smaller values sent in subsequent NEW_CONNECTION_ID frames have no effect. A receiver MUST ignore any Retire Prior To fields that do not increase the largest received Retire Prior To value" (RFC 9000, 19.15). -/
  retirePriorTo : Nat := 0
  /-- All numbers that were retired, and those of them whose frame was not acknowledged yet, with whether it has to go out. -/
  retired : Ranges := {}
  retiring : List (Nat × Bool) := []
  /-- Our own `active_connection_id_limit`. -/
  limit : Nat := 2
deriving DecidableEq, Repr

namespace TheirIds

/-- From the first one, which the peer has given in its first packet: "The connection ID that a client selects for the first Destination Connection ID field it sends and any connection ID provided by a Retry packet are not assigned sequence numbers" (RFC 9000, 5.1.1). -/
def start (id : Bytes) (limit : Nat) (token : Option Bytes := none) (choices : IdChoices := {}) : TheirIds :=
  { choices, all := [{ sequence := 0, id, token, path := some 0 }], limit }

/-- With the one of a server's preferred address: "If the preferred_address transport parameter is sent, the sequence number of the supplied connection ID is 1" (RFC 9000, 5.1.1), and erratum 6811 says that the first NEW_CONNECTION_ID frame has the number 2 then. "This includes the connection ID issued by the server via the
preferred_address transport parameter" (RFC 9000, 5.1.1): it can be used like all others, and "The connection ID provided in the preferred_address transport parameter is not specific to the addresses that are provided. This connection ID is provided to ensure that the client has a connection ID available for migration, but the client MAY use
this connection ID on any path" (RFC 9000, 9.6.3). [RFC 9000: 18.2/59] -/
def prefer (own : TheirIds) (address : PreferredAddress) : TheirIds :=
  { own with all := own.all ++ [{ sequence := 1, id := address.connection_id, token := some address.stateless_reset_token }] }

/-- With the token of the server's first one, which its transport parameters have: "Servers can also issue a stateless_reset_token transport parameter during the handshake that applies to the connection ID that it selected during the handshake" (see RFC 9000, 10.3). -/
def withToken (own : TheirIds) (token : Option Bytes) : TheirIds :=
  { own with all := own.all.map fun one => if one.sequence = 0 then { one with token := token <|> one.token } else one }

/-- Whether these 16 bytes, which came on a path, are the token of the ID that we use there, or have used and not retired: "The endpoint identifies a received datagram as a Stateless Reset by comparing the last 16 bytes of the datagram with all stateless reset tokens associated with the remote address on which the datagram was received" (RFC 9000, 10.3.1). "This includes Stateless Reset Token field values from NEW_CONNECTION_ID frames and the server's transport parameters but excludes stateless reset tokens associated with connection IDs that are either unused or retired" (RFC 9000, 10.3.1): "An endpoint MUST NOT check for any stateless reset tokens associated with connection IDs it has not used or for connection IDs that have been retired" (RFC 9000, 10.3.1). All of them are compared, whatever the first ones say: "When comparing a
datagram to stateless reset token values, endpoints MUST perform the comparison without leaking information about the value of the token. For example, performing this comparison in constant time protects the value of individual stateless reset tokens from information leakage through timing side channels" (RFC 9000, 10.3.1).
[RFC 9000: 19.16/5] -/
def isReset (own : TheirIds) (token : Bytes) (path : Nat) : Bool :=
  token.size = 16 && own.all.foldl (init := false) fun found one =>
    let differs := (one.token.getD (Crypto.zeros 16)).data.zip token.data |>.foldl (init := (0 : UInt8)) fun all (a, b) => all ||| (a ^^^ b)
    found || differs == 0 && (one.path == some path || one.id.isEmpty) && one.token.isSome

/-- Whether the peer uses IDs of no byte, which serve for every path: "A zero-length Destination Connection ID field is used in all packets sent toward such an endpoint over any network path" (RFC 9000, 5.1.1). -/
def isEmpty (own : TheirIds) : Bool :=
  own.all.any (·.id.isEmpty)

/-- The ID for the packets on a path. -/
def on (own : TheirIds) (path : Nat) : Option Bytes :=
  if own.isEmpty then some .empty else (own.all.find? (·.path = some path)).map (·.id)

/-- Stop using one and say so: "When the endpoint wishes to remove a connection ID from use, it sends a RETIRE_CONNECTION_ID frame to its peer. Sending a RETIRE_CONNECTION_ID frame indicates that the connection ID will not be used again and requests that the peer replace it with a new connection ID using a NEW_CONNECTION_ID frame" (RFC
9000, 5.1.2). "An endpoint MUST NOT forget a connection ID without retiring it" (see RFC 9000, 5.1.2). "An endpoint cannot send this frame if it was provided with a zero-length connection ID by its peer" (RFC 9000, 19.16).
[RFC 9000: 10.3/13; 19.16/2] -/
def retire (own : TheirIds) (sequence : Nat) : TheirIds :=
  if own.isEmpty || own.retired.has sequence then own
  else { own with all := own.all.filter (·.sequence ≠ sequence), retired := own.retired.add sequence (sequence + 1), retiring := own.retiring ++ [(sequence, true)] }

/-- Take an unused one for a path: "An endpoint can change the connection ID it uses for a peer to another available one at any time during the connection" (RFC 9000, 5.1.2). `none` when there is none. "Endpoints MAY retire connection IDs containing patterns known to be problematic without using them" (RFC 9000, 21.5.6), and none is known here.
[RFC 9000: 9.5/5, 6; 21.5.6/17] -/
def pick (own : TheirIds) (path : Nat) : Option TheirIds := do
  if own.isEmpty || (own.on path).isSome then return own
  let one ← own.all.find? (·.path.isNone)
  return { own with all := own.all.map fun other => if other.sequence = one.sequence then { other with path := some path } else other }

/-- With another ID on a path, when there is an unused one: "At any time, endpoints MAY change the Destination Connection ID they transmit with to a value that has not been used on another path" (RFC 9000, 9.5). The one before is retired. -/
def change (own : TheirIds) (path : Nat) : Option TheirIds := do
  let one ← own.all.find? (·.path.isNone)
  let before := own.all.filter (·.path = some path)
  return before.foldl (fun own one => own.retire one.sequence) { own with all := own.all.map fun other => if other.sequence = one.sequence then { other with path := some path } else if other.path = some path then { other with path := none } else other }

/-- Without a path, whose ID is retired: "Endpoints SHOULD retire connection IDs when they are no longer actively using either the local or destination address for which the connection ID was used" (RFC 9000, 5.1.2). -/
def leave (own : TheirIds) (path : Nat) : TheirIds :=
  (own.all.filter (·.path = some path)).foldl (fun own one => own.retire one.sequence) own

/-- A NEW_CONNECTION_ID frame came, or the code of an error:

* "An endpoint that is sending packets with a zero-length Destination Connection ID MUST treat receipt of a NEW_CONNECTION_ID frame as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 19.15).
* "Receiving a value in the Retire Prior To field that is greater than that in the Sequence Number field MUST be treated as a connection error of type FRAME_ENCODING_ERROR" (RFC 9000, 19.15).
* "Transmission errors, timeouts, and retransmissions might cause the same NEW_CONNECTION_ID frame to be received multiple times. Receipt of the same frame multiple times MUST NOT be treated as a connection error. A receiver can use the sequence number supplied in the NEW_CONNECTION_ID frame to handle receiving the same NEW_CONNECTION_ID
  frame multiple times" (RFC 9000, 19.15).
* "An endpoint that receives a NEW_CONNECTION_ID frame with a sequence number smaller than the Retire Prior To field of a previously received NEW_CONNECTION_ID frame MUST send a corresponding RETIRE_CONNECTION_ID frame that retires the newly received connection ID, unless it has already done so for that sequence number" (RFC 9000, 19.15).
* "Upon receipt of an increased Retire Prior To field, the peer MUST stop using the corresponding connection IDs and retire them with RETIRE_CONNECTION_ID frames before adding the newly provided connection ID to the set of active connection IDs. This ordering allows an endpoint to replace all active connection IDs without the possibility of a peer
  having no available connection IDs and without exceeding the limit the peer sets in the active_connection_id_limit transport parameter; see Section 18.2" (RFC 9000, 5.1.2). "The Retire Prior To field applies to connection IDs established during connection setup and the preferred_address transport parameter; see Section 5.1.2" (RFC 9000, 19.15).
  A path whose ID went gets the new one.
* "After processing a NEW_CONNECTION_ID frame and adding and retiring active connection IDs, if the number of active connection IDs exceeds the value advertised in its active_connection_id_limit transport parameter, an endpoint MUST close the connection with an error of type CONNECTION_ID_LIMIT_ERROR" (RFC 9000, 5.1.1).
* "An endpoint SHOULD limit the number of connection IDs it has retired locally for which RETIRE_CONNECTION_ID frames have not yet been acknowledged. An endpoint SHOULD allow for sending and tracking a number of RETIRE_CONNECTION_ID frames of at least twice the value of the active_connection_id_limit transport parameter" (RFC 9000, 5.1.2), and "it MAY
  choose to treat having connection IDs in need of retirement that exceed this limit as a connection error of type CONNECTION_ID_LIMIT_ERROR" (see RFC 9000, 5.1.2): here those that are three times as many, and so many gaps between the numbers.

[RFC 9000: 5.1.1/15; 19.15/7] -/
def hear (own : TheirIds) (frame : NewConnectionIdFrame) : Except Nat TheirIds := do
  let (sequence, prior) := (frame.sequence_number.value, frame.retire_prior_to.value)
  if own.isEmpty then throw ErrorCode.PROTOCOL_VIOLATION
  if sequence < prior then throw ErrorCode.FRAME_ENCODING_ERROR
  let known (one : TheirId) : Bool := one.sequence = sequence && one.id == frame.connection_id && one.token.all (· == frame.stateless_reset_token)
  let isOfAnother (one : TheirId) : Bool := one.sequence = sequence || one.id == frame.connection_id || one.token == some frame.stateless_reset_token
  if own.choices.refusesRepeats && own.all.any (fun one => isOfAnother one && !known one) then throw ErrorCode.PROTOCOL_VIOLATION
  let own :=
    if own.all.any (·.sequence = sequence) || own.retired.has sequence then own
    else if sequence < own.retirePriorTo then own.retire sequence
    else { own with all := own.all ++ [{ sequence, id := frame.connection_id, token := some frame.stateless_reset_token }] }
  let old := own.all.filter (·.sequence < prior)
  let own := old.foldl (fun own one => own.retire one.sequence) { own with retirePriorTo := max prior own.retirePriorTo }
  if own.limit < own.all.length || 3 * own.limit < max own.retiring.length own.retired.parts.length then throw ErrorCode.CONNECTION_ID_LIMIT_ERROR
  return old.foldl (fun own one => (one.path.bind own.pick).getD own) own

/-- The next number that has to be said to be retired. [RFC 9000: 19.16/1] -/
def takeRetired (own : TheirIds) : Option (Nat × TheirIds) := do
  let (sequence, _) ← own.retiring.find? (·.2)
  return (sequence, { own with retiring := own.retiring.map fun (other, isOwed) => (other, isOwed && other ≠ sequence) })

/-- The frame with this number was acknowledged, or lost: "Likewise, retired connection IDs are sent in RETIRE_CONNECTION_ID frames and retransmitted if the packet containing them is lost" (RFC 9000, 13.3). -/
def acked (own : TheirIds) (sequence : Nat) : TheirIds :=
  { own with retiring := own.retiring.filter (·.1 ≠ sequence) }

def lost (own : TheirIds) (sequence : Nat) : TheirIds :=
  { own with retiring := own.retiring.map fun (other, isOwed) => (other, isOwed || other = sequence) }

end TheirIds

end Net.Quic
