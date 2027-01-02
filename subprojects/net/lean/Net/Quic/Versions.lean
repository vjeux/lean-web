import Compression.Bytes
import Net.Gen.Packets.Quic
import Net.Gen.Registries.Quic

/-!
# The versions of QUIC

Two of them are spoken here: version 1 (RFC 9000), and version 2 (RFC 9369), which has other numbers in the same places. "Except for a few differences, QUIC version 2 endpoints MUST implement the QUIC version 1 specification as described in [QUIC], [QUIC-TLS], and [QUIC-RECOVERY]" (RFC 9369, 3), so these differences are data,
`Version`, and all that reads and writes packets takes one.

How a client and a server find the version that both speak is here too (RFC 9368): "1) "incompatible", which requires a round trip and is applicable to all versions, and 2) "compatible", which allows saving the round trip but only applies when the versions are compatible (see Section 2.2)" (see RFC 9368, 2).
-/

namespace Net.Quic

/-- "Error negotiating version" (see RFC 9368, 10.2): "For QUIC version 1, version negotiation errors are signaled using a transport error of type VERSION_NEGOTIATION_ERROR (see Section 10.2)" (RFC 9368, 4). -/
def ErrorCode.VERSION_NEGOTIATION_ERROR : Nat := 0x11

/-- What a version has for itself. [RFC 9001: 9.6/8] -/
structure Version where
  /-- In the Version field of each long header: "This version of the specification is identified by the number 0x00000001" (RFC 9000, 15), and for version 2 "The Version field of long headers is 0x6b3343cf" (RFC 9369, 3.1). -/
  number : Nat
  /-- How much larger the types of long headers are than those of version 1, and behind 3 comes 0: "All version 2 Long Header packet types are different. The Type field values are:" (RFC 9369, 3.2) 1 for Initial, 2 for 0-RTT, 3 for Handshake and 0 for Retry packets, each one more than in version 1. -/
  shift : UInt8 := 0
  /-- What the keys of Initial packets are made with: `initial_salt = 0x38762cf7f55934b34d179ae6a4c80cadccbb7f0a` (RFC 9001, 5.2), and for version 2 "initial_salt = 0x0dede3def700a6db819381be6e269dcbf9bd2ed9" (RFC 9369, 3.3.1). "Future versions of QUIC SHOULD generate a new salt value, thus ensuring that the keys are different for each version
  of QUIC" (see RFC 9001, 5.2). -/
  initialSalt : Bytes
  /-- How the labels begin that keys are derived with. "This version of QUIC uses the string "quic"" (RFC 9001, 9.6), and "The labels used in [QUIC-TLS] to derive packet protection keys (Section 5.1), header protection keys (Section 5.4), Retry Integrity Tag keys (Section 5.8), and key updates (Section 6.1) change from "quic key" to
  "quicv2 key", from "quic iv" to "quicv2 iv", from "quic hp" to "quicv2 hp", and from "quic ku" to "quicv2 ku" to meet the guidance for new versions in Section 9.6 of that document" (RFC 9369, 3.3.2). -/
  label : String
  /-- The key and the nonce for the tag of a Retry packet. In version 1 "The secret key, K, is 128 bits equal to 0xbe0c690b9f66575a1d766b54e368c84e" and "The nonce, N, is 96 bits equal to 0x461599d35d632bf2239825bb" (see RFC 9001, 5.8); in version 2 "secret = 0xc4dd2484d681aefa4ff4d69c2c20299984a765a5d3c31982f38fc74162155e9f
  key = 0x8fb4b01b56ac48e260fbcbcead7ccc92 nonce = 0xd86969bc2d7c6d9990efb04a", and "The key and nonce are derived from this secret with the labels "quicv2 key" and "quicv2 iv", respectively" (RFC 9369, 3.3.3). -/
  retryKey : Bytes
  retryNonce : Bytes
deriving DecidableEq, Repr

namespace Version

/-- [RFC 9000: 7/3] -/
def one : Version where
  number := 0x00000001
  initialSalt := Compression.hex "3876 2cf7 f559 34b3 4d17 9ae6 a4c8 0cad ccbb 7f0a"
  label := "quic"
  retryKey := Compression.hex "be0c 690b 9f66 575a 1d76 6b54 e368 c84e"
  retryNonce := Compression.hex "4615 99d3 5d63 2bf2 2398 25bb"

/-- [RFC 9369: 3.2/3 to 6] -/
def two : Version where
  number := 0x6b3343cf
  shift := 1
  initialSalt := Compression.hex "0ded e3de f700 a6db 8193 81be 6e26 9dcb f9bd 2ed9"
  label := "quicv2"
  retryKey := Compression.hex "8fb4 b01b 56ac 48e2 60fb cbce ad7c cc92"
  retryNonce := Compression.hex "d869 69bc 2d7c 6d99 90ef b04a"

/-- Those that are spoken here. -/
def all : List Version := [one, two]

/-- The version with a number: "The Version field contains a 4-byte identifier. This value can be used by endpoints to identify a QUIC version" (RFC 8999, 5.4). -/
def of? (number : Nat) : Option Version :=
  all.find? (·.number = number)

/-- Whether a number never is a version: "Versions that follow the pattern 0x?a?a?a?a are reserved for use in forcing version negotiation to be exercised -- that is, any version number where the low four bits of all bytes is 1010 (in binary)" (RFC 9000, 15).
[RFC 9000: 15/10] -/
def isReserved (number : Nat) : Bool :=
  number &&& 0x0f0f0f0f = 0x0a0a0a0a

/-- One of them, made from 4 random bytes: "Some version numbers (0x?a?a?a?a, as defined in Section 15) are reserved for inclusion in fields that contain version numbers. Endpoints MAY add reserved versions to any field where unknown or unsupported versions are ignored to test that a peer correctly ignores the value" (RFC 9000, 6.3). -/
def reserved (random : Nat) : Nat :=
  (random &&& 0xf0f0f0f0) ||| 0x0a0a0a0a

/-- The first byte of a long header with the type that version 1 has for the same packet, and back again: only these two bits are different. -/
def plain (own : Version) (first : UInt8) : UInt8 :=
  let type : UInt8 := (first / 16 - own.shift) % 4
  first - first / 16 % 4 * 16 + type * 16

/-- [RFC 9369: 3.2/3 to 6] -/
def coded (own : Version) (first : UInt8) : UInt8 :=
  let type : UInt8 := (first / 16 + own.shift) % 4
  first - first / 16 % 4 * 16 + type * 16

/-- Bytes with another one at a place, made from the one that is there, as `plain` and `coded` make one. Where there is no such place nothing changes. -/
def changeAt (bytes : Bytes) (place : Nat) (change : UInt8 → UInt8) : Bytes :=
  if h : place < bytes.size then bytes.set place (change bytes[place]) else bytes

/-- spec 069 FR9: nothing is lost by that, for both versions and every first byte. -/
theorem plain_coded {own : Version} (is : own ∈ all) (first : UInt8) : own.plain (own.coded first) = first ∧ own.coded (own.plain first) = first := by
  have each : ∀ own ∈ all, ∀ n < 256, own.plain (own.coded (UInt8.ofNat n)) = UInt8.ofNat n ∧ own.coded (own.plain (UInt8.ofNat n)) = UInt8.ofNat n := by decide +kernel
  have := each own is first.toNat first.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

/-! ## Which one is used -/

/-- Whether the first packets of a connection in one version can be read as those of another one: "version 2 meets the definition in [QUIC-VN] of a compatible version with version 1, and version 1 is compatible with version 2" (see RFC 9369, 4). "When a new version of QUIC is defined, it is assumed to not be compatible with any other version unless otherwise
specified" and "Implementations MUST NOT assume compatibility between versions unless explicitly specified" (RFC 9368, 2.2), so others are not. -/
def isCompatible (own other : Version) : Bool :=
  all.contains own && all.contains other

/-- The version to begin with, for who knows nothing of the server: "When the client picks its Original Version, it SHOULD try to avoid incompatible version negotiation to save a round trip. Therefore, the client SHOULD pick an Original Version to maximize the combined probability that both:" (RFC 9368, 2.5) the server knows it, and the one that the client prefers can follow. "Without additional information, this could mean selecting the oldest version that the client supports while advertising newer compatible versions in the client's first flight" (RFC 9368, 2.5). -/
def firstOf (versions : List Version) : Version :=
  if versions.contains one then one else versions.headD one

/-- What a client says of versions in its handshake: the one that its first packet has, and "When sent by a client, the Available Versions field lists all the versions that this first flight is compatible with, ordered by descending preference. Note that the version in the Chosen Version field MUST be included in this list to allow the
client to communicate the Chosen Version's preference" (RFC 9368, 3). `versions` are those that it wants, the best one first. "Note also that the client can disable compatible version negotiation by only including the Chosen Version in the Available Versions field of the Version Information (see Section 3)" (RFC 9368, 2.3). `reserved` are numbers that never
are a version: "Clients and servers MAY both include versions following the pattern 0x?a?a?a?a in their Available Versions list. Those versions are reserved to exercise version negotiation (see Section 15 of [QUIC]) and will never be selected when choosing a version to use" (RFC 9368, 3).
[RFC 9000: 15/9] -/
def information (original : Version) (versions : List Version) (reserved : List Nat := []) : VersionInformation :=
  let others := versions.filter fun own => own = original || original.isCompatible own
  { chosen_version := original.number, available_versions := reserved ++ (if others.contains original then others else others ++ [original]).map (·.number) }

/-- The best version of a client that a list has: "Upon receiving the Version Negotiation packet, the client SHALL search for a version it supports in the list provided by the server. If it doesn't find one, it SHALL abort the connection attempt. Otherwise, it SHALL select a mutually supported version and send a new first flight with that version -- this
version is now the Negotiated Version" (RFC 9368, 2.1). -/
def pick? (versions : List Version) (offered : List Nat) : Option Version :=
  versions.find? fun own => offered.contains own.number

/-- What a client does about a Version Negotiation packet. -/
inductive Answer where
  /-- It goes on as if the packet had not come. -/
  | ignore
  /-- It begins again with this version. -/
  | again (version : Version)
  /-- There is no version that both speak: "A client that supports only this version of QUIC MUST abandon the current connection attempt if it receives a Version Negotiation packet, with the following two exceptions" (RFC 9000, 6.2), and these are the ones that are ignored. -/
  | abandon
deriving DecidableEq, Repr

/-- A Version Negotiation packet came in answer to packets of the version `original`, which went to the connection ID `destination` from `source`.

* "A client MUST discard any Version Negotiation packet if it has received and successfully processed any other packet, including an earlier Version Negotiation packet" (RFC 9000, 6.2), `isFirst`: "A client that makes a connection attempt based on information received from a Version Negotiation packet MUST ignore any Version Negotiation packets it receives in response to
  that connection attempt" (RFC 9368, 4).
* "A client MUST discard a Version Negotiation packet that lists the QUIC version selected by the client" (RFC 9000, 6.2): "Clients MUST ignore any received Version Negotiation packets that contain the Original Version" (RFC 9368, 4). "Clients will ignore a Version Negotiation packet if it contains the Original Version attempted by the client, as required by Section 4"
  (RFC 9368, 2.1).
* "The client also ignores a Version Negotiation packet that contains incorrect connection ID fields, as required by Section 6 of [QUIC-INVARIANTS]" (RFC 9368, 2.1): "An endpoint MUST include the value from the Source Connection ID field of the packet it receives in the Destination Connection ID field. The value for the Source Connection ID field MUST be copied from the
  Destination Connection ID field of the received packet, which is initially randomly selected by a client" (RFC 8999, 6).
* "An endpoint MUST ignore a packet that contains no Supported Version fields or contains a truncated Supported Version value" (RFC 8999, 6): one that is cut is no such packet for `VersionNegotiationPacket.codec`.

[RFC 9000: 5.1/14; 17.2.1/9] -/
def answer (versions : List Version) (original : Version) (isFirst : Bool) (destination source : Bytes) (packet : VersionNegotiationPacket) : Answer :=
  let offered := packet.supported_version
  if !isFirst || offered.isEmpty || offered.contains original.number || packet.destination_connection_id != source || packet.source_connection_id != destination then .ignore
  else match pick? versions offered with
    | some version => .again version
    | none => .abandon

/-- Whether what the server says of versions in its handshake is right, or the code of an error: "this data is authenticated", which a Version Negotiation packet is not. `sent` is what the client said, `version` the version that is used, and `hasReacted` whether that was chosen after a Version Negotiation packet, from `versions`.

* "Clients MUST NOT complete the handshake if they are reacting to a Version Negotiation packet and the Version Information is missing, but MAY do so otherwise" (RFC 9368, 4): "If a client has reacted to a Version Negotiation packet and the server's Version Information was missing, the client MUST close the connection with a version negotiation error" (RFC 9368, 4). But
  for version 1 that is older than all of this: "if a client is starting a QUIC version 1 connection in response to a received Version Negotiation packet and the version_information transport parameter is missing from the server's transport parameters, then the client SHALL proceed as if the server's transport parameters contained a version_information transport
  parameter with a Chosen Version set to 0x00000001 and an Available Version list containing exactly one version set to 0x00000001" (see RFC 9368, 8).
* "If a client receives Version Information where the server's Chosen Version was not sent by the client as part of its Available Versions, the client MUST close the connection with a version negotiation error" (RFC 9368, 4).
* "clients MUST validate that the server's Chosen Version is equal to the Negotiated Version; if they do not match, the client MUST close the connection with a version negotiation error" (see RFC 9368, 4).
* "If the client received and acted on a Version Negotiation packet, the client MUST validate the server's Available Versions field. The Available Versions field is validated by confirming that the client would have attempted the same version with knowledge of the versions the server supports. That is, the client would have selected the same version if it received a
  Version Negotiation packet that listed the versions in the server's Available Versions field, plus the Negotiated Version. If the client would have selected a different version, the client MUST close the connection with a version negotiation error. In particular, if the client reacted to a Version Negotiation packet and the server's Available Versions field is empty,
  the client MUST close the connection with a version negotiation error" (RFC 9368, 4).

[RFC 8999: 7/6; RFC 9368: 4/42; 8/3] -/
def failure? (versions : List Version) (sent : VersionInformation) (version : Version) (hasReacted : Bool) (theirs : Option VersionInformation) : Option Nat :=
  let assumed : Option VersionInformation := if hasReacted && version = one then some { chosen_version := 1, available_versions := [1] } else none
  match theirs <|> assumed with
  | none => if hasReacted then some ErrorCode.VERSION_NEGOTIATION_ERROR else none
  | some own =>
    let isSame := sent.available_versions.contains own.chosen_version && own.chosen_version = version.number
    let isBest := !hasReacted || !own.available_versions.isEmpty && pick? versions (own.available_versions ++ [version.number]) = some version
    if isSame && isBest then none else some ErrorCode.VERSION_NEGOTIATION_ERROR

end Version

end Net.Quic
