import Net.Gen.Registries.Quic
import Net.Quic.Protection

/-!
# New keys during a connection

The keys of 1-RTT packets change while a connection lasts (RFC 9001, 6): "This mechanism replaces the key update mechanism of TLS, which relies on KeyUpdate messages sent using 1-RTT encryption keys" (RFC 9001, 6). One bit of each packet says under which keys it is: "The Key Phase bit is
initially set to 0 for the first set of 1-RTT packets and toggled to signal each subsequent key update" (RFC 9001, 6). "Endpoints maintain separate read and write secrets for packet protection" (RFC 9001, 6.1).
-/

namespace Net.Quic

/-- What an endpoint chooses about its keys. -/
structure KeyChoices where
  /-- After how many packets new keys come, if that is before the limit of the algorithm: "An endpoint MUST initiate a key update (Section 6) prior to exceeding any limit set for the AEAD that is in use" (RFC 9001, 5.3). -/
  updateAfter : Nat := 2 ^ 22
  /-- Whether two updates of the peer without an acknowledgment of ours between them are an error: "If an endpoint detects a second update before it has sent any packets with updated keys containing an acknowledgment for the packet that initiated the key update, it indicates that its peer has updated keys
  twice without awaiting confirmation. An endpoint MAY treat such consecutive key updates as a connection error of type KEY_UPDATE_ERROR" (RFC 9001, 6.2). -/
  refusesHaste : Bool := true
  /-- "An endpoint that receives an acknowledgment that is carried in a packet protected with old keys where any acknowledged packet was protected with newer keys MAY treat that as a connection error of type KEY_UPDATE_ERROR" (RFC 9001, 6.2). -/
  refusesOldAcks : Bool := true
deriving DecidableEq, Repr

/-- The keys of 1-RTT packets in both directions. -/
structure KeyPhases where
  choices : KeyChoices := {}
  /-- What we write with, and how often these keys were changed: "An endpoint never sends packets that are protected with old keys. Only the current keys are used. Keys used for protecting packets can be discarded immediately after switching to newer keys" (RFC 9001, 6.4). -/
  write : PacketKeys
  writePhase : Nat := 0
  /-- How many packets they have protected: "Endpoints MUST count the number of encrypted packets for each set of keys" (RFC 9001, 6.6). -/
  written : Nat := 0
  /-- The lowest number that they have protected, and when a packet of theirs was acknowledged: "This can be implemented by tracking the lowest packet number sent with each key phase and the highest acknowledged packet number in the 1-RTT space: once the latter is higher than or equal to the former, another key
  update can be initiated" (RFC 9001, 6.1). -/
  lowestWritten : Option Nat := none
  ackedAt : Option Nat := none
  /-- What we read with: the keys of now and the next ones. "For this reason, endpoints MUST be able to retain two sets of packet protection keys for receiving packets: the current and the next" (RFC 9001, 6.3). "Endpoints are generally expected to have current and next receive packet protection keys available"
  (RFC 9001, 6.3), so that "receipt of packets will not create timing signals that leak the value of the Key Phase" (see RFC 9001, 9.5). -/
  read : PacketKeys
  next : PacketKeys
  readPhase : Nat := 0
  /-- The ones before, until a time: "An endpoint SHOULD retain old keys for some time after unprotecting a packet sent using the new keys" (RFC 9001, 6.1), and "An endpoint SHOULD retain old read keys for no more than three times the PTO after having received a packet protected using the new keys. After this period,
  old read keys and their corresponding secrets SHOULD be discarded" (RFC 9001, 6.5). -/
  previous : Option (PacketKeys × Nat) := none
  /-- The lowest and the highest number that came under the keys of now. -/
  lowestRead : Option Nat := none
  highestRead : Option Nat := none
  /-- The packet with which the peer began to change its keys, until we have acknowledged it; none when the peer only followed us: "By acknowledging the packet that triggered the key update in a packet protected with the updated keys, the endpoint signals that the key update is complete" (RFC 9001, 6.2). -/
  owed : Option Nat := none

namespace KeyPhases

/-- From the two secrets that TLS gives. [RFC 9001: 5.1/3; 9.5/9] -/
def start (choices : KeyChoices) (suite : PacketSuite) (write read : Bytes) : Option KeyPhases := do
  let read ← PacketKeys.of suite read
  return { choices, write := ← PacketKeys.of suite write, read, next := ← read.next }

/-- The bit of the packets that we write: "The endpoint toggles the value of the Key Phase bit and uses the updated key and IV to protect all subsequent packets" (RFC 9001, 6.1). [RFC 9001: 6/2, 14] -/
def bit (own : KeyPhases) : Bool :=
  own.writePhase % 2 = 1

/-! ## Writing -/

/-- Whether the keys may protect no other packet: "If the total number of encrypted packets with the same key exceeds the confidentiality limit for the selected AEAD, the endpoint MUST stop using those keys" (RFC 9001, 6.6). "If a key update is not possible or integrity limits are reached, the endpoint MUST stop using the
connection and only send stateless resets in response to receiving packets" (RFC 9001, 6.6). [RFC 9001: 5.3/19] -/
def isSpent (own : KeyPhases) : Bool :=
  own.write.suite.mostPackets ≤ own.written

/-- Whether the last packet that these keys may protect comes next, and no new ones can be had: "It is RECOMMENDED that endpoints immediately close the connection with a connection error of type AEAD_LIMIT_REACHED before reaching a state where key updates are not possible" (RFC 9001, 6.6). -/
def isNearlySpent (own : KeyPhases) : Bool :=
  own.write.suite.mostPackets ≤ own.written + 2

/-- We write with the next keys from here on: "An endpoint initiates a key update by updating its packet protection write secret and using that to protect new packets" (RFC 9001, 6.1).
[RFC 9001: 6/15] -/
def turn (own : KeyPhases) : Option KeyPhases := do
  return { own with write := ← own.write.next, writePhase := own.writePhase + 1, written := 0, lowestWritten := none, ackedAt := none }

/-- Whether we may begin with new keys now: "An endpoint MUST NOT initiate a key update prior to having confirmed the handshake (Section 4.1.2). An endpoint MUST NOT initiate a subsequent key update unless it has received an acknowledgment for a packet that was sent protected with keys from the current key phase" (RFC
9001, 6.1), which here holds for the first one too, for "A peer is permitted to initiate a key update after receiving an acknowledgment of a packet in the current key phase" (RFC 9001, 6.2). When there is time, one waits for longer: "Endpoints SHOULD wait three times the PTO before initiating a key update after receiving an
acknowledgment that confirms that the previous key update was received" (RFC 9001, 6.5), which the first one doesn't have; `isUrgent` says that there is no time. [RFC 9001: 6/15, 16; 6.5/13] -/
def canTurn (own : KeyPhases) (isConfirmed isUrgent : Bool) (probe now : Nat) : Bool :=
  isConfirmed && own.readPhase = own.writePhase && own.ackedAt.any fun time => isUrgent || own.writePhase = 0 || time + 3 * probe ≤ now

/-- New keys when they are due: "Endpoints MUST initiate a key update before sending more protected packets than the confidentiality limit for the selected AEAD permits" (RFC 9001, 6.6). "Once the handshake is confirmed (see Section 4.1.2), an endpoint MAY initiate a key update" (RFC 9001, 6) at any time, which `isWanted`
asks for. -/
def renew (own : KeyPhases) (isConfirmed isWanted : Bool) (probe now : Nat) : KeyPhases :=
  let most := own.write.suite.mostPackets
  let isDue := isWanted || min own.choices.updateAfter (most / 2) ≤ own.written
  if isDue && own.canTurn isConfirmed (3 * most / 4 ≤ own.written) probe now then own.turn.getD own else own

/-- A packet with this number went out. `acked` is the largest number that it acknowledges. [RFC 9001: 6.6/7] -/
def wrote (own : KeyPhases) (number : Nat) (acked : Option Nat) : KeyPhases :=
  { own with
    written := own.written + 1, lowestWritten := own.lowestWritten <|> some number
    owed := own.owed.filter fun owed => !acked.any (owed ≤ ·) }

/-- An acknowledgment came in a packet of this phase, whose largest number is `acked`; an error when that packet should have had newer keys. -/
def hear (own : KeyPhases) (phase acked now : Nat) : Except Nat KeyPhases :=
  if !own.lowestWritten.any (· ≤ acked) then .ok own
  else if phase < own.writePhase && own.choices.refusesOldAcks then .error ErrorCode.KEY_UPDATE_ERROR
  else .ok { own with ackedAt := own.ackedAt <|> some now }

/-- Without the keys of the phase before, when their time is over. -/
def prune (own : KeyPhases) (now : Nat) : KeyPhases :=
  { own with previous := own.previous.filter (now < ·.2) }

/-! ## Reading -/

/-- What became of a packet. -/
inductive Opened where
  /-- Its frames, the phase of its keys, and the keys behind it. -/
  | frames (payload : Bytes) (phase : Nat) (own : KeyPhases)
  /-- It is none of the peer's: "a packet that appears to trigger a key update but cannot be unprotected successfully MUST be discarded" (see RFC 9001, 5.5), with the keys as they were. -/
  | forged
  /-- The peer did something that it may not, KEY_UPDATE_ERROR: "The KEY_UPDATE_ERROR error code (0x0e) is used to signal errors related to key updates" (RFC 9001, 6.7). -/
  | wrong

/-- Open a packet with a bit and a whole number. Which keys it has say both together: "As packets protected with keys from the next key phase use the same Key Phase value as those protected with keys from the previous key phase, it is necessary to distinguish between the two if packets protected with old keys are to be
processed. This can be done using packet numbers. A recovered packet number that is lower than any packet number from the current key phase uses the previous packet protection keys; a recovered packet number that is higher than any packet number from the current key phase requires the use of the next packet protection keys"
(RFC 9001, 6.5).

* Under the next keys the peer has changed its own: "If a packet is successfully processed using the next key and IV, then the peer has initiated a key update. The endpoint MUST update its send keys to the corresponding key phase in response, as described in Section 6.1. Sending keys MUST be updated before sending an
  acknowledgment for the packet that was received with updated keys" (RFC 9001, 6.2). "The endpoint that initiates a key update also updates the keys that it uses for receiving packets" (RFC 9001, 6.1): who began has written with them already. "An endpoint MUST retain old keys until it has successfully unprotected a packet sent
  using the new keys" (RFC 9001, 6.1), and here for three times the time of a probe more.
* A packet that doesn't open is tried under one other key, whatever its bit says, so that time tells nothing of the bit: "Endpoints responding to an apparent key update MUST NOT generate a timing side-channel signal that might indicate that the Key Phase bit was invalid (see Section 9.5)" (RFC 9001, 6.3), and "Some care is
  necessary to ensure that any process for selecting between previous, current, and next packet protection keys does not expose a timing side channel that might reveal which keys were used to remove packet protection" (RFC 9001, 6.5). When that one opens it, the keys are in a wrong order: "Packets with higher packet numbers MUST be
  protected with either the same or newer packet protection keys than packets with lower packet numbers. An endpoint that successfully removes protection with old keys when newer keys were used for packets with lower packet numbers MUST treat this as a connection error of type KEY_UPDATE_ERROR" (RFC 9001, 6.4).
* "Once an endpoint successfully receives a packet with a given packet number, it MUST discard all packets in the same packet number space with higher packet numbers if they cannot be successfully unprotected with either the same key, or -- if there is a key update -- a subsequent packet protection key; see Section 6" (RFC 9001,
  5.5).
* There are always three sets of keys for reading, and the next one is made at once. Another endpoint could wait or have two: "For a short period after a key update completes, up to the PTO, endpoints MAY defer generation of the next set of receive packet protection keys" (RFC 9001, 6.3), and
  "Alternatively, endpoints can retain only two sets of packet protection keys, swapping previous for next after enough time has passed to allow for reordering in the network" (RFC 9001, 6.5). "These updated keys MAY replace the previous keys at that time" (RFC 9001, 6.5), which would be for those with two.

[RFC 9001: 6/2, 4 to 6, 15; 6.2/2, 3, 10; 6.3/7, 9; 6.5/2, 8, 11; 9.5/8, 9] -/
def take (own : KeyPhases) (header : Header) (bit : Bool) (number : Nat) (packet : Bytes) (probe now : Nat) : Opened :=
  let previous := (own.previous.filter (now < ·.2)).map (·.1)
  let isNow := bit = (own.readPhase % 2 = 1)
  let isBefore := own.lowestRead.any (number < ·)
  -- The keys that it should have, and the other ones to try.
  let (first, second) := if isNow then (own.read, previous) else if isBefore then (previous.getD own.next, previous.map fun _ => own.next) else (own.next, previous)
  match first.unseal header number packet with
  | none => if (second.bind (·.unseal header number packet)).isSome then .wrong else .forged
  | some payload =>
    if isNow then
      .frames payload own.readPhase { own with lowestRead := some (min number (own.lowestRead.getD number)), highestRead := some (max number (own.highestRead.getD 0)) }
    else if isBefore then if previous.isSome then .frames payload (own.readPhase - 1) own else .wrong
    else
      -- Whether the peer begins with new keys, or follows us.
      let isTheirs := own.writePhase = own.readPhase
      if own.highestRead.any (number < ·) || own.choices.refusesHaste && isTheirs && own.owed.isSome then .wrong
      else match if isTheirs then own.turn else some own, own.next.next with
      | some turned, some next =>
        .frames payload (own.readPhase + 1) { turned with
          read := own.next, next, readPhase := own.readPhase + 1, previous := some (own.read, now + 3 * probe), lowestRead := some number, highestRead := some number, owed := if isTheirs then some number else none }
      | _, _ => .forged

end KeyPhases

end Net.Quic
