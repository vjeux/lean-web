import Net.Gen.Packets.Quic
import Net.Gen.Registries.Quic
import Net.Quic.RoundTrips

/-!
# Paths

"The use of a connection ID allows connections to survive changes to endpoint addresses (IP address and port), such as those caused by an endpoint migrating to a new network" (RFC 9000, 9). A path is a pair of addresses, and here a number that whoever has the sockets knows: "In path validation, endpoints test reachability between a specific local address and a specific peer
address, where an address is the 2-tuple of IP address and port" (RFC 9000, 8.2). `Path` has what is known of one of them: whether the peer can be reached there, how much may be sent, how large datagrams may be, and its spin bit. `Paths` has all of them, and which one is used.
-/

namespace Net.Quic

/-- The smallest size that a datagram has to have on every path: "QUIC MUST NOT be used if the network path cannot support a maximum datagram size of at least 1200 bytes" (RFC 9000, 14). "The datagram size refers to the total UDP payload size of a single UDP datagram carrying QUIC packets" (RFC 9000, 14). -/
def leastDatagram : Nat := 1200

/-- A datagram with a PATH_CHALLENGE and a PATH_RESPONSE and nothing else has no more bytes than these, whatever its connection ID is. -/
def leastProbe : Nat := 64

/-- What an endpoint chooses about its paths. [RFC 9000: 14.2/13] -/
structure PathChoices where
  /-- How large datagrams may become, when the peer and the path take them: "The maximum datagram size is defined as the largest size of UDP payload that can be sent across a network path using a single UDP datagram" (RFC 9000, 14). "An endpoint SHOULD use DPLPMTUD (Section 14.3) or PMTUD (Section 14.2.1) to determine whether the path to a destination will support a desired maximum datagram
  size without fragmentation. In the absence of these mechanisms, QUIC endpoints SHOULD NOT send datagrams larger than the smallest allowed maximum datagram size" (RFC 9000, 14.2), so with 1,200 here nobody looks for more. 1,452 is what an Ethernet has for IPv6. -/
  mostDatagram : Nat := 1452
  /-- How many probes of one size may be lost before it is too large. -/
  mostProbes : Nat := 3
  /-- Whether the spin bit is used at all: "The spin bit is an OPTIONAL feature of this version of QUIC. An endpoint that does not support this feature MUST disable it, as defined below" (RFC 9000, 17.4), and "Implementations MUST allow administrators of clients and servers to disable the spin bit either globally or on a per-connection basis" (RFC 9000, 17.4). -/
  spins : Bool := true
  /-- How long a path that was validated counts as one without another look, in microseconds: "An endpoint MAY skip validation of a peer address if that address has been seen recently" (RFC 9000, 9.3). -/
  trustedFor : Nat := 0
  /-- Whether a PATH_RESPONSE with data that nobody has sent is an error: "If the content of a PATH_RESPONSE frame does not match the content of a PATH_CHALLENGE frame previously sent by the endpoint, the endpoint MAY generate a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 19.18). One that comes late is none, so it isn't by itself. -/
  refusesWrongResponses : Bool := false
deriving DecidableEq, Repr

/-! ## How large a datagram may be -/

/-- The search for the largest datagram of a path: "DPLPMTUD [DPLPMTUD] relies on tracking loss or acknowledgment of QUIC packets that are carried in PMTU probes" (RFC 9000, 14.3). It halves what is between a size that came and one that didn't.
[RFC 9000: 14/12; 14.2/4] -/
structure SizeSearch where
  /-- What is known to come: "All QUIC packets that are not sent in a PMTU probe SHOULD be sized to fit within the maximum datagram size to avoid the datagram being fragmented or dropped [RFC8085]" (RFC 9000, 14.2). "Endpoints SHOULD set the initial value of BASE_PLPMTU (Section 5.1 of [DPLPMTUD]) to be consistent with QUIC's smallest allowed maximum datagram size. The MIN_PLPMTU is the same as the
  BASE_PLPMTU" (RFC 9000, 14.3). -/
  size : Nat := leastDatagram
  /-- Nothing above this is tried. -/
  most : Nat := leastDatagram
  /-- The size of the probe that is on its way, how many of that size were lost, and whether another one has to go out. -/
  probing : Option Nat := none
  lost : Nat := 0
deriving DecidableEq, Repr

namespace SizeSearch

/-- Begin to look: "A QUIC sender can therefore enter the DPLPMTUD BASE state (Section 5.2 of [DPLPMTUD]) when the QUIC connection handshake has been completed" (RFC 9000, 14.3.1). `theirs` is what the peer takes: "Enforcement of the max_udp_payload_size transport parameter (Section 18.2) might act as an additional limit on the maximum datagram size" (RFC 9000, 14). -/
def start (choices : PathChoices) (theirs : Nat) : SizeSearch :=
  { most := max leastDatagram (min choices.mostDatagram theirs) }

/-- The size of the next probe, when one has to go out. It is found once the rest is less than 8 bytes, and then it stays: "QUIC is an acknowledged PL; therefore, a QUIC sender does not implement a DPLPMTUD CONFIRMATION_TIMER while in the SEARCH_COMPLETE state; see Section 5.2 of [DPLPMTUD]" (RFC 9000, 14.3.2). The first probe has the largest size, for most paths take it. -/
def wanted (own : SizeSearch) : Option Nat :=
  if own.probing.isSome || own.most < own.size + 8 then none
  else some (if own.lost = 0 && own.size = leastDatagram then own.most else (own.size + own.most + 1) / 2)

/-- A probe went out, came, or was lost. "Loss of a QUIC packet that is carried in a PMTU probe is therefore not a reliable indication of congestion and SHOULD NOT trigger a congestion control reaction; see Item 7 in Section 3 of [DPLPMTUD]" (RFC 9000, 14.4), which is for whoever counts losses. -/
def sent (own : SizeSearch) (size : Nat) : SizeSearch :=
  { own with probing := some size }

def acked (own : SizeSearch) (size : Nat) : SizeSearch :=
  { own with size := max own.size size, probing := none, lost := 0 }

def gone (own : SizeSearch) (size mostProbes : Nat) : SizeSearch :=
  if own.lost + 1 < mostProbes then { own with probing := none, lost := own.lost + 1 } else { own with most := max own.size (size - 1), probing := none, lost := 1 }

/-- An ICMP message says that a packet was too large for the path, which takes `size`. What it quotes was looked at by whoever gives it here: "QUIC endpoints using PMTUD SHOULD validate ICMP messages to protect from packet injection as specified in [RFC8201] and Section 5.2 of [RFC8085]" (RFC 9000, 14.2.1), with `isQuoted`: "This validation SHOULD use the quoted packet supplied in the payload of an ICMP
message to associate the message with a corresponding transport connection (see Section 4.6.1 of [DPLPMTUD]). ICMP message validation MUST include matching IP addresses and UDP ports [RFC8085] and, when possible, connection IDs to an active QUIC session. The endpoint SHOULD ignore all ICMP messages that fail validation" (RFC 9000, 14.2.1). "An endpoint using DPLPMTUD requires the validation of any received ICMP PTB
message before using the PTB information, as defined in Section 4.6 of [DPLPMTUD]" (RFC 9000, 14.3.3).

"An endpoint MUST ignore an ICMP message that claims the PMTU has decreased below QUIC's smallest allowed maximum datagram size" (RFC 9000, 14.2.1), and "An endpoint MUST NOT increase the PMTU based on ICMP messages; see Item 6 in Section 3 of [DPLPMTUD]" (RFC 9000, 14.2.1). -/
def tooLarge (own : SizeSearch) (size : Nat) (isQuoted : Bool) : SizeSearch :=
  if !isQuoted || size < leastDatagram || own.most ≤ size then own
  else { own with most := size, size := min own.size size, probing := own.probing.filter (· ≤ size), lost := max own.lost 1 }

/-- Nothing has come back for so long that the path may have changed and lose all that is larger than it takes now: the search begins anew from the size that every path has to take. No text here says when, for DPLPMTUD is RFC 8899's; here it is after `mostProbes` probes of recovery in a row. -/
def doubt (own : SizeSearch) (most : Nat) : SizeSearch :=
  if own.size = leastDatagram then own else { most }

/-- spec 069 FR9: whatever comes back, packets never have less than 1,200 bytes, and no probe is larger than the peer and the choices allow. -/
theorem wanted_le (own : SizeSearch) (size : Nat) (is : own.wanted = some size) : own.size < size ∧ size ≤ own.most := by
  unfold wanted at is
  split at is
  · cases is
  · rename_i more
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at more
    cases is
    split <;> omega

end SizeSearch

/-! ## One path -/

/-- What became of the proof that the peer is there. -/
inductive Validation where
  /-- Nobody asks. -/
  | unknown
  /-- A PATH_CHALLENGE was sent, the first one at this time, and when the proof has failed: "Endpoints SHOULD abandon path validation based on a timer. When setting this timer, implementations are cautioned that the new path could have a longer round-trip time than the original. A value of three times the larger of the current PTO or the PTO for the new path (using kInitialRtt, as defined in
  [QUIC-RECOVERY]) is RECOMMENDED" (RFC 9000, 8.2.4). -/
  | waiting (until' : Nat)
  /-- The peer answered, at this time. -/
  | proved (at' : Nat)
  /-- "Path validation only fails when the endpoint attempting to validate the path abandons its attempt to validate the path" (RFC 9000, 8.2.4). "When an endpoint abandons path validation, it determines that the path is unusable" (RFC 9000, 8.2.4). -/
  | failed
deriving DecidableEq, Repr

/-- A PATH_CHALLENGE that went out: its data, the size of its datagram, and when. -/
structure Challenge where
  data : Bytes
  size : Nat
  sentAt : Nat
deriving DecidableEq, Repr

/-- What is known of a path. [RFC 9000: 14.2/12; 14.3/5] -/
structure Path where
  /-- Its number. The first one, that of the handshake, is 0. -/
  id : Nat
  validation : Validation := .unknown
  /-- The challenges that went out and nobody answered yet. -/
  challenges : List Challenge := []
  /-- When the next challenge has to go out, how many did, and how long the first one waits for its answer (`Path.prove`). -/
  challengeAt : Option Nat := none
  challenged : Nat := 0
  patience : Nat := (RoundTrips.start).probe
  /-- What the peer wants back. -/
  responses : List Bytes := []
  /-- How many bytes came from there, and how many went out: "This limit on the size of responses is known as the anti-amplification limit" (RFC 9000, 8). -/
  received : Nat := 0
  sent : Nat := 0
  /-- Whether that limit is gone. -/
  isFree : Bool := false
  /-- Whether datagrams of 1,200 bytes are known to come: "If an endpoint sends a PATH_CHALLENGE frame in a datagram that is not expanded to at least 1200 bytes and if the response to it validates the peer address, the path is validated but not the path MTU" (RFC 9000, 8.2.3). -/
  isWide : Bool := false
  sizes : SizeSearch := {}
  /-- The spin bit for what goes out, the highest number that came, and whether it is used: "If the spin bit is enabled for the connection, the endpoint maintains a spin value for each network path and sets the spin bit in the packet header to the currently stored value when a 1-RTT packet is sent on that path. The spin value is initialized to 0 in the endpoint for each network path. Each endpoint also
  remembers the highest packet number seen from its peer on each path" (RFC 9000, 17.4). -/
  spin : Bool := false
  highest : Option Nat := none
  spins : Bool := false
  /-- The bit of a path that doesn't spin: "It is RECOMMENDED that endpoints set the spin bit to a random value either chosen independently for each packet or chosen independently for each connection ID" (RFC 9000, 17.4). Each path has its own ID. -/
  still : Bool := false
  /-- Whether packets go here as soon as the peer has answered (`Paths.goal?`), and whether it is to an address that the server prefers. -/
  isGoal : Bool := false
  isPreferred : Bool := false
deriving DecidableEq, Repr

namespace Path

/-- How many bytes may still be sent there: "Therefore, after receiving packets from an address that is not yet validated, an endpoint MUST limit the amount of data it sends to the unvalidated address to three times the amount of data received from that address" (RFC 9000, 8). `none` is no limit: "As a result, the endpoint can now send more than three times the amount of data that has been received" (RFC 9000, 8.2.3),
and "Clients are only constrained by the congestion controller" (RFC 9000, 8.1). "Until a peer's address is deemed valid, an endpoint limits the amount of data it sends to that address; see Section 8" (RFC 9000, 9.3.1).
[RFC 9000: 9.3/6] -/
def room (own : Path) : Option Nat :=
  if own.isFree then none else some (3 * own.received - own.sent)

def hasRoom (own : Path) (bytes : Nat) : Bool :=
  own.room.all (bytes ≤ ·)

/-- A datagram came from there, or went out. -/
def came (own : Path) (bytes : Nat) : Path := { own with received := own.received + bytes }
def went (own : Path) (bytes : Nat) : Path := { own with sent := own.sent + bytes }

/-- The peer is known to be there: "If an endpoint skips validation of a peer address as described above, it does not need to limit its sending rate" (RFC 9000, 9.3.1). -/
def free (own : Path) (now : Nat) : Path :=
  { own with isFree := true, validation := .proved now, challengeAt := none }

/-- Begin to prove that the peer is there: "To initiate path validation, an endpoint sends a PATH_CHALLENGE frame containing an unpredictable payload on the path to be validated" (RFC 9000, 8.2.1). `probe` is the time of a probe on the path that is used: the proof fails after three times the larger one of that and the first of a new path.
[RFC 9000: 8.2/8] -/
def prove (own : Path) (probe now : Nat) : Path :=
  match own.validation with
  | .waiting _ => own
  | _ =>
    let patience := max probe (RoundTrips.start).probe
    { own with validation := .waiting (now + 3 * patience), challenges := [], challengeAt := some now, challenged := 0, patience }

/-- Another PATH_CHALLENGE with this data, in a datagram of so many bytes, and when to send the next one: "An endpoint MAY send multiple PATH_CHALLENGE frames to guard against packet loss" (RFC 9000, 8.2.1), "The endpoint MUST use unpredictable data in every PATH_CHALLENGE frame so that it can associate the peer's response with the corresponding PATH_CHALLENGE" (RFC 9000, 8.2.1), and "PATH_CHALLENGE
frames include a different payload each time they are sent" (RFC 9000, 13.3).

"An endpoint might set a separate timer when a PATH_CHALLENGE is sent, which is canceled if the corresponding PATH_RESPONSE is received. If the timer fires before the PATH_RESPONSE is received, the endpoint might send a new PATH_CHALLENGE and restart the timer for a longer period of time. This timer SHOULD be set as described in Section 6.2.1 of [QUIC-RECOVERY] and MUST NOT be more aggressive" (RFC 9000, 9.4): so it is
the time of a probe, as long as for the proof itself (`Path.prove`), and twice as long each time. "An endpoint SHOULD NOT probe a new path with packets containing a PATH_CHALLENGE frame more frequently than it would send an Initial packet" (RFC 9000, 8.2.1), which goes out again after the same time. -/
def challenge (own : Path) (data : Bytes) (size now : Nat) : Path :=
  { own with challenges := own.challenges ++ [{ data, size, sentAt := now }], challenged := own.challenged + 1, challengeAt := some (now + own.patience * 2 ^ own.challenged) }

/-- The peer wants an answer: "On receiving a PATH_CHALLENGE frame, an endpoint MUST respond by echoing the data contained in the PATH_CHALLENGE frame in a PATH_RESPONSE frame. An endpoint MUST NOT delay transmission of a packet containing a PATH_RESPONSE frame unless constrained by congestion control" (RFC 9000, 8.2.2). "A PATH_RESPONSE frame MUST be sent on the network path where the PATH_CHALLENGE frame was
received" (RFC 9000, 8.2.2), so the path has them. Nobody can make us keep more than 8. -/
def ask (own : Path) (data : Bytes) : Path :=
  if own.responses.length < 8 then { own with responses := own.responses ++ [data] } else own

/-- The next answer: "An endpoint MUST NOT send more than one PATH_RESPONSE frame in response to one PATH_CHALLENGE frame; see Section 13.3" (RFC 9000, 8.2.2), and "* Responses to path validation using PATH_RESPONSE frames are sent just once" (RFC 9000, 13.3). -/
def takeResponse (own : Path) : Option (Bytes × Path) :=
  match own.responses with
  | [] => none
  | data :: rest => some (data, { own with responses := rest })

/-- "PMTU probes" and frames that go out with 1,200 bytes need that much room: "An endpoint MUST expand datagrams that contain a PATH_CHALLENGE frame to at least the smallest allowed maximum datagram size of 1200 bytes, unless the anti-amplification limit for the path does not permit sending a datagram of this size" (RFC 9000, 8.2.1), and "However, an endpoint MUST NOT expand the datagram containing the
PATH_RESPONSE if the resulting data exceeds the anti-amplification limit" (RFC 9000, 8.2.2). [RFC 9000: 8.2.2/6] -/
def expandsTo (own : Path) : Nat :=
  if own.hasRoom leastDatagram then leastDatagram else 0

/-- A 1-RTT packet came there: "When a server receives a 1-RTT packet that increases the highest packet number seen by the server from the client on a given network path, it sets the spin value for that path to be equal to the spin bit in the received packet" (RFC 9000, 17.4), and "When a client receives a 1-RTT packet that increases the highest packet number seen by the client from the server on a given
network path, it sets the spin value for that path to the inverse of the spin bit in the received packet" (RFC 9000, 17.4). [RFC 9000: 17.4/2] -/
def turn (own : Path) (isServer : Bool) (number : Nat) (bit : Bool) : Path :=
  if own.highest.any (number ≤ ·) then own else { own with highest := some number, spin := if isServer then bit else !bit }

/-- The bit for a packet: "When the spin bit is disabled, endpoints MAY set the spin bit to any value and MUST ignore any incoming value" (RFC 9000, 17.4). -/
def spinBit (own : Path) : Bool :=
  if own.spins then own.spin else own.still

/-- Packets go out with another connection ID: "An endpoint resets the spin value for a network path to 0 when changing the connection ID being used on that network path" (RFC 9000, 17.4). -/
def rename (own : Path) : Path :=
  { own with spin := false }

end Path

/-! ## All of them -/

/-- The paths of a connection. -/
structure Paths where
  choices : PathChoices := {}
  isServer : Bool := false
  all : List Path
  /-- The one on which packets go out that do more than probe. -/
  active : Nat := 0
  /-- The one before it, until the peer is known to be on the new one. -/
  before : Option Nat := none
deriving DecidableEq, Repr

namespace Paths

/-- Only the path of the handshake. A client needs no proof of its server: "For the client, the value of the Destination Connection ID field in its first Initial packet allows it to validate the server address as a part of successfully processing any packet" (RFC 9000, 8.1), and nothing limits what it sends. `spins` comes from a random byte: "Even when the spin bit is not disabled by the administrator, endpoints MUST disable their use
of the spin bit for a random selection of at least one in every 16 network paths, or for one in every 16 connection IDs, in order to ensure that QUIC connections that disable the spin bit are commonly observed on the network" (RFC 9000, 17.4).
[RFC 9000: 17.4/9] -/
def start (choices : PathChoices) (isServer : Bool) (random : UInt8) : Paths :=
  { choices, isServer, all := [{ id := 0, isFree := !isServer, spins := choices.spins && random % 16 ≠ 0, still := 128 ≤ random }] }

def path? (own : Paths) (id : Nat) : Option Path :=
  own.all.find? (·.id = id)

/-- The path that is used. There always is one; what stands behind `getD` is for nobody. -/
def now (own : Paths) : Path :=
  (own.path? own.active).getD { id := own.active }

def update (own : Paths) (id : Nat) (next : Path → Path) : Paths :=
  { own with all := own.all.map fun path => if path.id = id then next path else path }

/-- With a path that is new. -/
def add (own : Paths) (id : Nat) (isFree : Bool) (random : UInt8) : Paths :=
  if (own.path? id).isSome then own else { own with all := own.all ++ [{ id, isFree, spins := own.choices.spins && random % 16 ≠ 0, still := 128 ≤ random }] }

/-- A PATH_RESPONSE came, on any path: "Path validation succeeds when a PATH_RESPONSE frame is received that contains the data that was sent in a previous PATH_CHALLENGE frame. A PATH_RESPONSE frame received on any network path validates the path on which the PATH_CHALLENGE was sent" (RFC 9000, 8.2.3). "This requirement MUST NOT be enforced by the endpoint that initiates path validation, as that would enable an attack on migration; see
Section 9.3.3" (RFC 9000, 8.2.2). Which path that proves, and how long the answer took, or the code of an error.

When its challenge had too few bytes, another one follows: "To ensure that the path MTU is large enough, the endpoint MUST perform a second path validation by sending a PATH_CHALLENGE frame in a datagram of at least 1200 bytes" (RFC 9000, 8.2.1), "However, the endpoint MUST initiate another path validation with an expanded datagram to verify that the path supports the required MTU" (RFC 9000, 8.2.3). By then it is known how long an answer takes there, and the second proof has the time of a probe that follows from that, where it is longer.
[RFC 9000: 8.2/3; 8.2.1/11; 8.2.4/6] -/
def respond (own : Paths) (data : Bytes) (probe now : Nat) : Except Nat (Option (Nat × Nat) × Paths) :=
  match own.all.findSome? fun path => (path.challenges.find? (·.data == data)).map (path, ·) with
  | none => if own.choices.refusesWrongResponses then .error ErrorCode.PROTOCOL_VIOLATION else .ok (none, own)
  | some (path, challenge) =>
    let isWide := path.isWide || leastDatagram ≤ challenge.size
    let proved := { path.free now with challenges := [], isWide }
    let took := now - challenge.sentAt
    .ok (some (path.id, took), own.update path.id fun _ => if isWide then proved else proved.prove (max probe (RoundTrips.start took).probe) now)

/-- The peer sends from another place now, `id`, and packets go there: "Receiving a packet from a new peer address containing a non-probing frame indicates that the peer has migrated to that address" (RFC 9000, 9.3). "If the recipient permits the migration, it MUST send subsequent packets to the new peer address and MUST initiate path validation (Section 8.2) to verify the peer's ownership of the address if validation is not already underway" (RFC 9000, 9.3).

* "An endpoint MUST perform path validation (Section 8.2) if it detects any change to a peer's address, unless it has previously validated that address" (RFC 9000, 9), and a proof counts for `trustedFor`.
* "In response to an apparent migration, endpoints MUST validate the previously active path using a PATH_CHALLENGE frame. This induces the sending of new packets on that path" (RFC 9000, 9.3.3).
* "After changing the address to which it sends non-probing packets, an endpoint can abandon any path validation for other addresses" (RFC 9000, 9.3), but for the place that it would go back to: "Primarily, this happens if a connection migration to a new path is initiated while a path validation on the old path is in progress" (RFC 9000, 8.2.4). Such a proof has not failed.

[RFC 9000: 8.2/1; 9.3.1/3; 9.3.2/6] -/
def follow (own : Paths) (id probe now : Nat) : Paths :=
  if own.active = id then own
  else
    let isTrusted := (own.path? id).any fun path => match path.validation with | .proved at' => now ≤ at' + own.choices.trustedFor | _ => false
    let before := if (own.path? own.active).any (·.isFree) then some own.active else own.before
    let isOther (path : Path) : Bool := path.id ≠ id && path.id ≠ own.active && before ≠ some path.id
    let given (path : Path) : Path := if isOther path && (path.validation matches .waiting _) then { path with validation := .unknown, challengeAt := none, challenges := [] } else path
    let own := { own with all := own.all.map given }
    let own := (own.update own.active (·.prove probe now)).update id fun path => if isTrusted then path.free now else path.prove probe now
    { own with active := id, before }

/-- The path to go to now, if there is one: a goal where the peer has answered. "As soon as path validation succeeds, the client SHOULD begin sending all future packets to the new server address using the new connection ID and discontinue use of the old server address" (RFC 9000, 9.6.1).

A client that moves to another network and has an address that its server prefers asks for both from there: "In this case, the client SHOULD perform path validation to both the original and preferred server address from the client's new address concurrently" (RFC 9000, 9.6.3). "If path validation of the server's preferred address succeeds, the client MUST abandon validation of the original address and migrate to using the server's preferred address. If path validation of the server's preferred address fails but validation of the server's original address succeeds, the client MAY migrate to its new address and
continue sending to the server's original address" (RFC 9000, 9.6.3): so the other one waits until this is known. -/
def goal? (own : Paths) : Option Nat :=
  let isProved (path : Path) : Bool := path.isGoal && path.validation matches .proved _
  match own.all.find? fun path => path.isPreferred && isProved path with
  | some path => some path.id
  | none =>
    if own.all.any fun path => path.isPreferred && path.isGoal && path.validation matches .waiting _ then none
    else (own.all.find? isProved).map (·.id)

/-- The goal is reached, and no other path is one any more, nor is asked for. -/
def reach (own : Paths) (id : Nat) : Paths :=
  let given (path : Path) : Path :=
    if path.id = id then { path with isGoal := false } else if path.isGoal then { path with isGoal := false, validation := .unknown, challengeAt := none, challenges := [] } else path
  { own with active := id, all := own.all.map given }

/-- What the time has done: which proofs have failed. "To protect the connection from failing due to such a spurious migration, an endpoint MUST revert to using the last validated peer address when validation of a new peer address fails" (RFC 9000, 9.3.2), also when nobody has answered there either: then the connection ends once it was idle for too long. `false` says that there is none: "If an endpoint has no state about the last validated peer address, it MUST close the connection silently by
discarding all connection state" (RFC 9000, 9.3.2); "When an endpoint has no validated path on which to send packets, it MAY discard connection state" (RFC 9000, 9). [RFC 9000: 9.1/2, 3; 9.6.1/6] -/
def expire (own : Paths) (now : Nat) : Bool × Paths :=
  let failed := own.all.filter fun path => match path.validation with | .waiting until' => until' ≤ now | _ => false
  let given (path : Path) : Path := if failed.any (·.id = path.id) then { path with validation := .failed, challengeAt := none, challenges := [] } else path
  let own := { own with all := own.all.map given }
  if failed.any (·.id = own.active) then
    match own.before with
    | some id => (true, { own.update id fun path => if path.validation = .failed then { path with validation := .unknown } else path with active := id, before := none })
    | none => (false, own)
  else (true, own)

/-- When something has to happen next. A challenge that has no room waits for what comes from there, and not for a time. -/
def deadline (own : Paths) : Option Nat :=
  (own.all.flatMap fun path => (path.challengeAt.filter fun _ => path.hasRoom leastProbe).toList ++ match path.validation with | .waiting until' => [until'] | _ => []).min?

end Paths

end Net.Quic
