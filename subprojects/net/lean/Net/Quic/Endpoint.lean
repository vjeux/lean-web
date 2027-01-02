import Crypto.Mac.Hmac
import Net.Gen.Packets.QuicInvariants
import Net.Quic.Connection

/-!
# An endpoint of QUIC

What stands beside its connections: which of them a datagram is for (RFC 9000, 5.2), what it answers when there is none, with the tokens of a stateless reset (RFC 9000, 10.3), and what a client keeps of the servers that it has spoken with.
-/

namespace Net.Quic

/-! ## Whose datagram -/

/-- What one socket has: each of its connections by a number, with the IDs by which the peer calls it, and the other end's address where these are empty. -/
structure Places where
  /-- How many bytes our connection IDs have on this socket, 0 when there are none. -/
  idSize : Nat := 8
  /-- The IDs of all connections. -/
  ids : List (Bytes × Nat) := []
  /-- For an empty ID the address of the peer stands for it: "If the Destination Connection ID is zero length and the addressing information in the packet matches the addressing information the endpoint uses to identify a connection with a zero-length connection ID, QUIC processes the packet as part of that connection" (RFC 9000, 5.2). -/
  addresses : List (Bytes × Nat) := []
  /-- The IDs of connections that are over, or that the peer has retired. They stay as long as the key for the tokens of resets is the same; with another one all of this begins anew. -/
  gone : List Bytes := []
deriving DecidableEq, Repr

namespace Places

/-- The connection that a datagram from this address is for: "Endpoints try to associate a packet with an existing connection. If the packet has a non-zero-length Destination Connection ID corresponding to an existing connection, QUIC processes that packet accordingly. Note that more than one connection ID can be associated with a connection; see Section 5.1" (RFC 9000, 5.2). The first packet says it for all of them, whatever version it has: "At the endpoint, the connection ID is used to identify the QUIC connection for which the packet is intended" (RFC 8999, 5.3).
"Clients that choose to receive zero-length connection IDs can use the local address and port to identify a connection. Packets that do not match an existing connection -- based on Destination Connection ID or, if this value is zero length, local IP address and port -- are discarded" (RFC 9000, 5.2.1).
[RFC 9000: 1.2/17; 5.1/15; 11/8] -/
def find (own : Places) (datagram address : Bytes) : Option Nat := do
  let (first, _) ← Outer.next datagram own.idSize
  if first.destination.isEmpty then own.addresses.lookup address else own.ids.lookup first.destination

/-- With an ID of a connection, or another one that it has retired. An address has one connection with empty IDs: "An endpoint MUST NOT use the same IP address and port for multiple concurrent connections with zero-length connection IDs, unless it is certain that those protocol features are not in use" (RFC 9000, 5.1). `none` says that this ID is taken.

An ID that a connection has had is for no other one, for its token comes from it and from a key (`resetToken`): "This method for choosing the stateless reset token means that the combination of connection ID and static key MUST NOT be used for another connection", and "A connection ID from a connection that is reset by revealing the stateless reset token MUST NOT be reused for new connections at nodes that share a static key" (RFC 9000, 10.3.2). -/
def add (own : Places) (id address : Bytes) (connection : Nat) : Option Places :=
  if id.isEmpty then
    if own.addresses.any (·.1 == address) then none else some { own with addresses := (address, connection) :: own.addresses }
  else if own.ids.any (·.1 == id) || own.gone.contains id || id.size ≠ own.idSize then none else some { own with ids := (id, connection) :: own.ids }

/-- Without an ID that the peer has retired. -/
def drop (own : Places) (id : Bytes) : Places :=
  { own with ids := own.ids.filter (·.1 != id), gone := id :: own.gone }

/-- Without a connection that is over. -/
def without (own : Places) (connection : Nat) : Places :=
  let (over, ids) := own.ids.partition (·.2 = connection)
  { own with ids, addresses := own.addresses.filter (·.2 ≠ connection), gone := over.map (·.1) ++ own.gone }

/-- Behind a step of a connection, without what it no longer takes: an ID that the peer has retired, for "[w]hen an endpoint issues a connection ID, it MUST accept packets that carry this connection ID for the duration of the connection or until its peer invalidates the connection ID via a RETIRE_CONNECTION_ID frame (Section 19.16)" (RFC 9000, 5.1.1); and all of them once the connection is over, whose closing or draining state has kept them until then. -/
def follow (own : Places) (number : Nat) (connection : Connection) : Places :=
  if connection.phase = .over then own.without number
  else (own.ids.filter fun (id, other) => other = number && !connection.takes id).foldl (fun own (id, _) => own.drop id) own

end Places

/-! ## Stateless resets -/

/-- The token of a connection ID: "A single static key can be used across all connections to the same endpoint by generating the proof using a pseudorandom function that takes a static key and the connection ID chosen by the endpoint (see Section 5.1) as input. An endpoint could use HMAC [RFC2104] (for example, HMAC(static_key, connection_id)) or the HMAC-based Key Derivation Function (HKDF) [RFC5869] (for example, using the static key as input keying material, with the connection ID as salt). The output of this function is truncated to 16 bytes to produce the
stateless reset token for that connection" (RFC 9000, 10.3.2). "The stateless reset token MUST be difficult to guess" (RFC 9000, 10.3.2), so the key has at least 32 bytes. "In addition, it cannot provide a zero-length connection ID" (RFC 9000, 10.3.2).
[RFC 9000: 10.3/6, 8] -/
def resetToken (key id : Bytes) : Option Bytes := do
  guard (32 ≤ key.size && !id.isEmpty)
  return (Crypto.hmac Crypto.Hash.sha256 key id).extract 0 16

/-- The answer to a packet of no connection: "An endpoint MAY send a Stateless Reset in response to receiving a packet that it cannot associate with an active connection" (RFC 9000, 10.3). Its connection ID has to have `idSize` bytes: "An endpoint that uses this design MUST either use the same connection ID length for all connections or encode the length of the connection ID such that it can be recovered without state" (RFC 9000, 10.3.2). `random` are as many random bytes as it has before its token.

* "Endpoints MUST send Stateless Resets formatted as a packet with a short header" (RFC 9000, 10.3), and "The remainder of the first byte and an arbitrary number of bytes following it are set to values that SHOULD be indistinguishable from random. The last 16 bytes of the datagram contain a stateless reset token" (RFC 9000, 10.3).
* It is smaller than what it answers: "An endpoint that sends a Stateless Reset in response to a packet that is 43 bytes or shorter SHOULD send a Stateless Reset that is one byte shorter than the packet it responds to" (RFC 9000, 10.3), and "An endpoint MUST ensure that every Stateless Reset that it sends is smaller than the packet that triggered it, unless it maintains state sufficient to prevent looping" (RFC 9000, 10.3.3). To a longer packet it has 42 bytes, so that "An endpoint MUST NOT send a Stateless Reset that is three times or more larger than the packet it receives to
  avoid being used for amplification" (RFC 9000, 10.3) holds as well.
* None goes out for a packet that is too short to have been one: "the Unpredictable Bits field needs to include at least 38 bits of data (or 5 bytes, less the two fixed bits)" (see RFC 9000, 10.3), which with the token makes 21 bytes.
* A long header gets none: "Because the stateless reset token is not available until connection establishment is complete or near completion, ignoring an unknown packet with a long header might be as effective as sending a Stateless Reset" (RFC 9000, 10.3).

A client whose connection is gone has closed its socket, as a rule, and sends none. [RFC 9000: 5.2/8; 9.3.2/9; 10.2/16; 12.3/20] -/
def statelessReset (key packet random : Bytes) (idSize : Nat) : Option Bytes := do
  let first ← packet[0]?
  guard (first &&& 0x80 = 0 && 1 + idSize ≤ packet.size)
  let size := min 42 (packet.size - 1)
  guard (21 ≤ size && size - 16 ≤ random.size)
  let token ← resetToken key (packet.extract 1 (1 + idSize))
  return Version.changeAt (random.extract 0 (size - 16)) 0 (fun first => (first &&& 0x3f) ||| 0x40) ++ token

/-! ## Other versions -/

/-- The answer of a server to a packet with a long header whose version it doesn't speak: "A QUIC endpoint that receives a packet with a long header and a version it either does not understand or does not support might send a Version Negotiation packet in response. Packets with a short header do not trigger version negotiation" (RFC 8999, 6).

* "An endpoint MUST NOT send a Version Negotiation packet in response to receiving a Version Negotiation packet" (RFC 9000, 6.1).
* "If a server receives a packet that indicates an unsupported version and if the packet is large enough to initiate a new connection for any supported version, the server SHOULD send a Version Negotiation packet as described in Section 6.1" (see RFC 9000, 5.2.2), with at least 1,200 bytes here.
* "The server MUST include the value from the Source Connection ID field of the packet it receives in the Destination Connection ID field. The value for Source Connection ID MUST be copied from the Destination Connection ID of the received packet, which is initially randomly selected by a client" (RFC 9000, 17.2.1), whatever their lengths are: "Version-specific rules for the connection ID therefore MUST NOT influence a decision about whether to send a Version Negotiation packet" (RFC 9000, 17.2.1).
* `reserved` are numbers that never are a version: "For instance, an endpoint could include a reserved version in a Version Negotiation packet; see Section 17.2.1" (RFC 9000, 6.3). "A Version Negotiation packet sets the high bit of the first byte" (see RFC 8999, 6), and "The remaining 7 bits, labeled "Unused", can be set to any value when sending and MUST be ignored on receipt" (RFC 8999, 6), for which `unused` is random: "where QUIC might be multiplexed with other protocols (see [RFC7983]), servers SHOULD set the most significant bit of this field (0x40) to 1" (see RFC 9000, 17.2.1).

[RFC 9000: 5.1/14; 15/9] -/
def negotiationFor (versions : List Version) (reserved : List Nat) (unused : UInt8) (datagram : Bytes) : Option Bytes := do
  guard (leastDatagram ≤ datagram.size)
  let packet ← (Invariants.LongHeaderPacket.codec.parse datagram).toOption
  guard (packet.version ≠ 0 && !versions.any (·.number = packet.version))
  let answer : VersionNegotiationPacket := {
    unused := (unused ||| 0x40).toNat % 128, destination_connection_id := packet.source_connection_id, source_connection_id := packet.destination_connection_id
    supported_version := versions.map (·.number) ++ reserved }
  (VersionNegotiationPacket.codec.write answer).toOption

/-! ## What a client remembers -/

/-- A token of a NEW_TOKEN frame. -/
structure KnownToken where
  token : Bytes
  /-- The servers that it is for, by their names: "A token received in a NEW_TOKEN frame is applicable to any server that the connection is considered authoritative for (e.g., server names included in the certificate)" (RFC 9000, 8.1.3); and the address where the connection was. -/
  servers : List Bytes
  address : Bytes
  version : Nat
  /-- When it came, in microseconds, and whether that server takes any QUIC Bit. -/
  came : Nat
  greases : Bool := false
deriving DecidableEq, Repr

/-- A ticket of TLS with what belongs to it, for the client that got it and for the server that gave it. -/
structure KnownTicket where
  ticket : Tls13.PreShared
  /-- The version of its connection: "After compatible version negotiation, any resulting session ticket maps to the negotiated version rather than the original one" (RFC 9369, 5). -/
  version : Nat
  /-- When it came or went out, in microseconds. -/
  came : Nat
  /-- What the server had said of itself there, which counts for early data (`Connection.Before.parameters`). -/
  parameters : Parameters := {}
deriving DecidableEq, Repr

/-- How old it is in milliseconds, as TLS counts that. -/
def KnownTicket.age (own : KnownTicket) (now : Nat) : Nat :=
  (now - own.came) / 1000

/-- Whether it is still good for a connection that begins with this version: "Servers MUST validate the originating version of any session ticket or token and not accept one issued from a different version" (RFC 9369, 5), and a client doesn't send such a one. Nor is one good whose keys began more than `most` milliseconds ago, as in `Tls13.takeTicket` and `Tls13.Known.isAlive`. -/
def KnownTicket.isFor (own : KnownTicket) (version : Version) (now : Nat) (most : Nat := 604800000) : Bool :=
  own.version = version.number && own.ticket.isAlive (own.age now) && now / 1000 - own.ticket.signedAt ≤ most

/-- What a client does with its tokens and tickets. [RFC 9000: 21.5.6/12] -/
structure MemoryChoices where
  /-- Whether a token goes only to the address that it came from: "Request forgery attacks that rely on the Token field can be avoided if clients send an empty Token field when the server address has changed from when the NEW_TOKEN frame was received" (RFC 9000, 21.5.2). "However, not including a Token field could adversely affect performance" (RFC 9000, 21.5.2). -/
  sameAddress : Bool := false
  most : Nat := 64
deriving DecidableEq, Repr

/-- The tokens and the tickets that a client has, the newest first. -/
structure Memory where
  choices : MemoryChoices := {}
  tokens : List KnownToken := []
  tickets : List KnownTicket := []
deriving DecidableEq, Repr

namespace Memory

/-- Keep a token: "Clients that want to break continuity of identity with a server can discard tokens provided using the NEW_TOKEN frame" (RFC 9000, 8.1.3), which is for whoever doesn't call this. "A client might receive multiple NEW_TOKEN frames that contain the same token value if packets containing the frame are incorrectly determined to be lost. Clients are responsible for discarding duplicate values, which might be used to link connection attempts; see Section 8.1.3" (RFC 9000, 19.7). One of a Retry packet never comes here: "The client MUST NOT use the
token provided in a Retry for future connections" (RFC 9000, 8.1.3). [RFC 9000: 8.1.3/26] -/
def keep (own : Memory) (one : KnownToken) : Memory :=
  if own.tokens.any (·.token == one.token) then own else { own with tokens := (one :: own.tokens).take own.choices.most }

/-- The token for a new connection, which is taken out: "For a client, this ambiguity means that sending the most recent unused token is most likely to be effective" (RFC 9000, 8.1.3), and "A client SHOULD NOT reuse a token from a NEW_TOKEN frame for different connection attempts" (RFC 9000, 8.1.3).

* It is one of this server: "A client MUST NOT include a token that is not applicable to the server that it is connecting to, unless the client has the knowledge that the server that issued the token and the server the client is connecting to are jointly managing the tokens. A client MAY use a token from any previous connection to that server" (RFC 9000, 8.1.3).
* It is for the version of the connection: "Clients MUST NOT use a session ticket or token from a QUIC version 1 connection to initiate a QUIC version 2 connection, and vice versa. When a connection includes compatible version negotiation, any issued server tokens are considered to originate from the negotiated version, not the original one" (RFC 9369, 5), and "Clients MAY use tokens obtained on one connection for any connection attempt using the same version" (RFC 9000, 8.1.3).

It says too whether the QUIC Bit may be 0 from the first packet on: "However, a client MUST NOT set the QUIC Bit to 0 unless the Initial packets it sends include a token provided by the server in a NEW_TOKEN frame (Section 19.7 of [QUIC]), received less than 604800 seconds (7 days) prior on a connection where the server also included the grease_quic_bit transport parameter" (RFC 9287, 3.1).
[RFC 9000: 8.1.3/41; RFC 9369: 5/1] -/
def take (own : Memory) (server address : Bytes) (version : Version) (now : Nat) : Option (Bytes × Bool) × Memory :=
  let isFor (one : KnownToken) : Bool := one.servers.contains server && one.version = version.number && (!own.choices.sameAddress || one.address == address)
  match own.tokens.find? isFor with
  | none => (none, own)
  | some one => (some (one.token, one.greases && now < one.came + 604800 * 1000000), { own with tokens := own.tokens.erase one })

def keepTicket (own : Memory) (one : KnownTicket) : Memory :=
  { own with tickets := (one :: own.tickets).take own.choices.most }

/-- The newest ticket for a connection to this server that begins with this version, which is taken out, for "Clients SHOULD NOT reuse tickets as that allows entities other than the server to correlate connections" (see RFC 9001, 4.5). Those whose time is over are forgotten, and so is a key whose server has signed more than `most` milliseconds ago, as in `Tls13.takeTicket`. -/
def takeTicket (own : Memory) (server : Option Bytes) (version : Version) (now : Nat) (most : Nat := 604800000) : Option KnownTicket × Memory :=
  let alive := own.tickets.filter fun one => one.ticket.isAlive (one.age now) && now / 1000 - one.ticket.signedAt ≤ most
  match alive.find? fun one => one.isFor version now most && one.ticket.isForServer server true false with
  | none => (none, { own with tickets := alive })
  | some one => (some one, { own with tickets := alive.erase one })

end Memory

/-- Whether a client may begin a connection to this address, by itself and for a page: "Endpoints MAY prevent connection attempts or migration to a loopback address. Endpoints SHOULD NOT allow connections or migration to a loopback address if the same service was previously available at a different interface or if the address was provided by a service at a non-loopback address" (RFC 9000, 21.5.6): `wasElsewhere` says that one of both is so. -/
def mayConnect (address : Bytes) (wasElsewhere : Bool) : Bool :=
  let isLoopback := if address.size = 16 then address == Crypto.ofNatBE 16 1 else address.size = 4 && address[0]? = some 127
  !(wasElsewhere && isLoopback)

/-- The label of an IPv6 flow: "Endpoints that send data using IPv6 SHOULD apply an IPv6 flow label in compliance with [RFC6437], unless the local API does not allow setting IPv6 flow labels. The flow label generation MUST be designed to minimize the chances of linkability with a previously used flow label, as a stable flow label would enable correlating activity on multiple paths; see Section 9.5" (RFC 9000, 9.7). "Including the Destination Connection ID field in addition to source and destination addresses when generating flow labels ensures that changes are synchronized with changes in
other observable identifiers. A cryptographic hash function that combines these inputs with a local secret is one way this might be implemented" (RFC 9000, 9.7). It has 20 bits, and never is 0, which would be none. -/
def flowLabel (secret source destination connectionId : Bytes) : Nat :=
  let length (own : Bytes) : Bytes := Crypto.ofNatBE 2 own.size
  let all := Crypto.hmac Crypto.Hash.sha256 secret (length source ++ source ++ length destination ++ destination ++ connectionId)
  max 1 (Crypto.toNatBE (all.extract 0 4) % 2 ^ 20)

end Net.Quic
