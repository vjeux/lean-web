import Net.Quic.Acks
import Net.Quic.ConnectionIds
import Net.Quic.Datagrams
import Net.Quic.Handshake
import Net.Quic.Paths
import Net.Quic.Recovery
import Net.Quic.Streams

/-!
# A connection of QUIC

What one end of a connection keeps. Each part is a machine of its own (DEC-20): the handshake, the streams, recovery, the numbers that came, the connection IDs of both ends and the paths. What a frame does to them is in `Net.Quic.Frames`, how datagrams are taken apart in `Net.Quic.Incoming`, how they are made in `Net.Quic.Assembly`, and what an
application does in `Net.Quic.Connection`. All times are in microseconds, and nothing here has a clock, a socket or random bytes: whoever runs a connection gives them.
-/

namespace Net.Quic

/-- What has to be known of a frame when its packet is acknowledged or lost: "QUIC packets that are determined to be lost are not retransmitted whole" (see RFC 9000, 13.3). -/
inductive Carried where
  | crypto (first last : Nat)
  /-- An ACK frame with this largest number. -/
  | ack (largest : Nat)
  | stream (own : Streams.Carried)
  | newId (sequence : Nat)
  | retired (sequence : Nat)
  | handshakeDone
  | token (own : Bytes)
  | datagram (id : Nat)
  /-- The packet asks whether the path takes so many bytes. -/
  | size (path bytes : Nat)
  /-- It was a 0-RTT packet. -/
  | early
deriving DecidableEq, Repr

/-- Why a connection is over: "An established QUIC connection can be terminated in one of three ways:" "* idle timeout (Section 10.1)", "* immediate close (Section 10.2)" and "* stateless reset (Section 10.3)" (RFC 9000, 10).
[RFC 9000: 10/2 to 4] -/
inductive Ending where
  /-- "the connection is silently closed and its state is discarded when it remains idle for longer than the minimum of the max_idle_timeout value advertised by both endpoints" (see RFC 9000, 10.1). -/
  | idle
  /-- We have ended it, with a code of QUIC or of the application. -/
  | ours (code : Nat) (isApplications : Bool) (reason : Bytes)
  /-- The peer has. -/
  | theirs (code : Nat) (isApplications : Bool) (reason : Bytes)
  /-- The peer knows nothing of it any more. -/
  | reset
  /-- "When an endpoint has no validated path on which to send packets, it MAY discard connection state" (RFC 9000, 9). -/
  | noPath
  /-- There is no version that both speak. -/
  | noVersion
  /-- The server wants another version: whoever began the connection begins again with it. -/
  | otherVersion (version : Version)
  /-- No number or no key is left for another packet. -/
  | spent
deriving DecidableEq, Repr

/-- Where a connection is. -/
inductive Phase where
  | running
  /-- "An endpoint enters the closing state after initiating an immediate close" (RFC 9000, 10.2.1), until this time. Nothing is left but what goes out again: "In the closing state, an endpoint retains only enough information to generate a packet containing a CONNECTION_CLOSE frame and to identify packets as belonging to the connection" (RFC 9000, 10.2.1), and "To minimize the state that an endpoint maintains for a closing connection,
  endpoints MAY send the exact same packet in response to any received packet" (RFC 9000, 10.2.1). `came` are the datagrams since then, and `next` the one that is answered: "An endpoint SHOULD limit the rate at which it generates packets in the closing state. For instance, an endpoint could wait for a progressively increasing number of received packets or amount of time before responding to received packets" (RFC 9000, 10.2.1). `owed` is the path on which it has to go out now. -/
  | closing (until' : Nat) (datagram : Bytes) (came next : Nat) (owed : Option Nat)
  /-- "The draining state is entered once an endpoint receives a CONNECTION_CLOSE frame, which indicates that its peer is closing or draining" (RFC 9000, 10.2.2). -/
  | draining (until' : Nat)
  /-- "Once its closing or draining state ends, an endpoint SHOULD discard all connection state" (RFC 9000, 10.2). -/
  | over
deriving DecidableEq, Repr

/-- What the application gets to know. -/
inductive ConnectionEvent where
  | handshake (own : HandshakeEvent)
  /-- "At the client, the handshake is considered confirmed when a HANDSHAKE_DONE frame is received" (RFC 9001, 4.1.2). -/
  | confirmed
  | stream (own : StreamEvent)
  /-- "When a QUIC endpoint receives a valid DATAGRAM frame, it SHOULD deliver the data to the application immediately, as long as it is able to process the frame and can store the contents in memory" (RFC 9221, 5). -/
  | datagram (data : Bytes)
  /-- What became of one of ours: "If a sender detects that a packet containing a specific DATAGRAM frame might have been lost, the implementation MAY notify the application that it believes the datagram was lost. Similarly, if a packet containing a DATAGRAM frame is acknowledged, the implementation MAY notify the sender application that the datagram was successfully transmitted and received" (RFC 9221, 5.2). -/
  | datagramEnded (id : Nat) (isThere : Bool)
  /-- A token for the next connection to this server. -/
  | token (own : Bytes)
  /-- What the server has said of itself, once that is authentic, for the next connection with one of its tickets. -/
  | parameters (own : Parameters)
  /-- The peer was found at the other end of a path, or not. -/
  | path (id : Nat) (isThere : Bool)
  /-- Packets go over this path from now on. -/
  | moved (path : Nat)
  | ended (why : Ending)
deriving DecidableEq

/-- What an endpoint chooses. [RFC 9000: 5.3/16; 10.1.2/4] -/
structure ConnectionChoices where
  handshake : HandshakeChoices := {}
  streams : StreamChoices := {}
  recovery : RecoveryChoices := {}
  acks : AckChoices := {}
  ids : IdChoices := {}
  paths : PathChoices := {}
  /-- The versions that it speaks, the best one first. -/
  versions : List Version := [.one]
  /-- How many packets wait for their keys: "The client MAY drop these packets, or it MAY buffer them in anticipation of later packets that allow it to compute the key" (RFC 9000, 5.2.1). -/
  mostStored : Nat := 32
  /-- Whether an acknowledged 1-RTT packet confirms the handshake: "Additionally, a client MAY consider the handshake to be confirmed when it receives an acknowledgment for a 1-RTT packet" (RFC 9001, 4.1.2). -/
  confirmsByAck : Bool := true
  /-- After how long without a packet a PING goes out, so that the connection stays: "An implementation of QUIC might provide applications with an option to defer an idle timeout" (RFC 9000, 10.1.2). -/
  keepsAlive : Option Nat := none
  /-- One number in so many is left out: "An endpoint MAY skip packet numbers when sending packets to detect this behavior" (RFC 9000, 21.4), which is a peer that acknowledges what it has not got. With 0 none is. -/
  skipsOneIn : Nat := 256
  /-- How many packets in a row may bring nothing new before the connection ends: "implementations SHOULD track cost of processing relative to progress and treat excessive quantities of any non-productive packets as indicative of an attack. Endpoints MAY respond to this condition with a connection error or by dropping packets" (see RFC 9000, 21.9). -/
  mostUseless : Nat := 10000
  /-- Whether the first handshake messages go out again, once, as soon as one sees that a packet is missing (`Connection.hurry`). -/
  hurries : Bool := true
  /-- Whether a client sets the QUIC Bit to random values for a server that takes that (RFC 9287, 3.1). -/
  greasesBit : Bool := true
  /-- How many datagrams of an application wait at most for the congestion controller: "The sender MUST either delay sending the frame until the controller allows it or drop the frame without sending it (at which point it MAY notify the application)" (RFC 9221, 5.4). -/
  mostDatagrams : Nat := 64
deriving DecidableEq, Repr

/-- A packet that waits for its keys, with its path, its mark and its time. -/
structure Stored where
  packet : Sealed
  path : Nat
  codepoint : Codepoint
  receivedAt : Nat
deriving DecidableEq, Repr

/-- A datagram of the application that waits: with its number, how urgent it is, beside the streams too, and until when it is worth sending: "Implementations can optionally support allowing the application to specify a sending expiration time beyond which a congestion-controlled DATAGRAM frame ought to be dropped without transmission" (RFC 9221, 5.4). -/
structure Waiting where
  id : Nat
  data : Bytes
  urgency : Nat := 3
  until' : Option Nat := none
deriving DecidableEq, Repr

/-- One end of a connection. [RFC 9000: 12.3/3] -/
structure Connection where
  choices : ConnectionChoices := {}
  phase : Phase := .running
  handshake : Handshake
  streams : Streams
  recovery : Recovery (List Carried)
  arrived : PerSpace Arrived := .same {}
  /-- The next number of each space: "Packet numbers in each space start at packet number 0. Subsequent packets sent in the same packet number space MUST increase the packet number by at least one" (RFC 9000, 12.3). -/
  numbers : PerSpace Nat := .same 0
  /-- The number that was left out last in each space. -/
  skipped : PerSpace (Option Nat) := .same none
  ours : OwnIds
  theirs : TheirIds
  paths : Paths
  /-- What we have said of ourselves, and what the peer has, once the handshake is complete. -/
  parameters : Parameters := {}
  theirParameters : Option Parameters := none
  /-- What the peer has said before its handshake was: "the value of transport parameters is not authenticated until the handshake completes, so any use of these parameters cannot depend on their authenticity" (see RFC 9001, 8.2). -/
  said : Option Bytes := none
  /-- The ID to which the first packet of the client went, and the one of a Retry packet. -/
  original : Bytes
  retrySource : Option Bytes := none
  /-- The ID that the peer's packets have to come from, once one of them was processed: "Once a client has received a valid Initial packet from the server, it MUST discard any subsequent packet it receives on that connection with a different Source Connection ID" (RFC 9000, 7.2). -/
  peerSource : Option Bytes := none
  /-- The token for Initial packets. -/
  token : Bytes := .empty
  /-- What a client has said of its versions, and whether it began again after a Version Negotiation packet. -/
  sentVersions : Option VersionInformation := none
  hasReacted : Bool := false
  isConfirmed : Bool := false
  /-- Whether the early data were refused, so that no acknowledgment of them may come. -/
  isEarlyRefused : Bool := false
  earlyNumbers : List Nat := []
  /-- Until when a server takes 0-RTT packets, once a 1-RTT packet has come (`withoutEarly`). -/
  earlyUntil : Option Nat := none
  /-- The lowest number of a 1-RTT packet. -/
  firstOneRtt : Option Nat := none
  stored : List Stored := []
  /-- When the connection was last active, and whether a packet went out since the last one came that has to be acknowledged (RFC 9000, 10.1). -/
  activeAt : Nat := 0
  hasAsked : Bool := false
  /-- How many probes each space owes. -/
  probes : PerSpace Nat := .same 0
  /-- Whether the application wants new keys, as soon as they may come. -/
  wantsKeys : Bool := false
  /-- Whether the first packet was sent again in a hurry (`ConnectionChoices.hurries`). -/
  hasHurried : Bool := false
  /-- Whether a PING was asked for. -/
  owesPing : Bool := false
  /-- A server's frames that go out once the handshake is complete. -/
  owesDone : Bool := false
  tokens : List Bytes := []
  /-- DATAGRAM frames that wait, and the number of the next one. -/
  datagrams : List Waiting := []
  nextDatagram : Nat := 0
  /-- How many packets were opened, how many did not open, and how many in a row brought nothing. -/
  opened : Nat := 0
  forgeries : Nat := 0
  useless : Nat := 0
  /-- How many packets went out since one that the peer has to acknowledge (RFC 9000, 13.2.4). -/
  quiet : Nat := 0
  /-- Whether the peer takes packets whose QUIC Bit is 0 (RFC 9287, 3). -/
  canGreaseBit : Bool := false

namespace Connection

def isServer (own : Connection) : Bool :=
  own.handshake.isServer

/-- Whether an ID is one of this end: one that we gave and that is not retired, and for a server also the one that the client chose for its first packets, and that of a Retry packet, which only packets with a long header go to. -/
def takes (own : Connection) (id : Bytes) : Bool :=
  own.ours.has id || own.isServer && (id == own.original || own.retrySource == some id)

/-- How long the peer's acknowledgments may take, and how its delays are written: "These delays are decoded from the ACK Delay field of ACK frames as described in Section 19.3 of [QUIC-TRANSPORT]" (RFC 9002, 5.3). -/
def theirExponent (own : Connection) : Nat :=
  (own.theirParameters.getD {}).ack_delay_exponent

/-- The time of a probe with the delay of the peer: what the texts call the current PTO. -/
def probeTime (own : Connection) : Nat :=
  own.recovery.rtt.probe + own.recovery.max_ack_delay

/-- Without the keys of 0-RTT packets, when their time is over: "After receiving a 1-RTT packet, servers MUST discard 0-RTT keys within a short time; the RECOMMENDED time period is three times the Probe Timeout (PTO, see [QUIC-RECOVERY])" (RFC 9001, 4.9.3), for "Servers MAY temporarily retain 0-RTT keys to allow decrypting reordered packets without requiring their contents to be retransmitted with 1-RTT keys" (RFC 9001, 4.9.3). -/
def withoutEarly (own : Connection) (now : Nat) : Connection :=
  if own.earlyUntil.any (· ≤ now) then { own with handshake := { own.handshake with early := none }, earlyUntil := none } else own

/-- After how long without a packet the connection ends, or `none` for never: "Each endpoint advertises a max_idle_timeout, but the effective value at an endpoint is computed as the minimum of the two advertised values (or the sole advertised value, if only one endpoint advertises a non-zero value)" (RFC 9000, 10.1), and "To avoid excessively small idle timeout periods, endpoints MUST increase the idle timeout period to be at least three times the
current Probe Timeout (PTO)" (RFC 9000, 10.1). [RFC 9000: 10.3/47] -/
def idleTime (own : Connection) : Option Nat :=
  let all := [own.parameters.max_idle_timeout, (own.theirParameters.getD {}).max_idle_timeout].filter (· ≠ 0)
  all.min?.map fun least => max (1000 * least) (3 * own.probeTime)

/-- The connection ends with an event, and nothing of it is left. -/
def finish (own : Connection) (why : Ending) : Connection × List ConnectionEvent :=
  if own.phase = .over then (own, []) else ({ own with phase := .over, stored := [], datagrams := [], streams := own.streams.close }, [.ended why])

end Connection

end Net.Quic
