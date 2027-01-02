import Net.Gen.Tls.Dtls12
import Net.Tls.Records12
import Net.Tls.Window

/-!
# The records of DTLS 1.2

RFC 6347, 4.1: the records of `Net.Tls.Records12` in datagrams, which get lost, change places and come twice. So each record says
its number itself, and one that is wrong ends no connection, for anybody can send a datagram.
-/

namespace Net.Dtls12

open Net.Tls13 (Failure RawRecord largestContent)

/-- The version that stands in a record: "DTLS version 1.2, which uses the version { 254, 253 }" (RFC 6347, 4.1). -/
def number : Tls13.ProtocolVersion := 0xfefd

/-- "A counter value that is incremented on every cipher state change" (RFC 6347, 4.1). -/
abbrev Epoch := Fin (2 ^ 16)

/-- The number of a record in its epoch. -/
abbrev Sequence := Fin (2 ^ 48)

/-- The number of a record in its MAC and in its nonce: "the 64-bit value formed by concatenating the epoch and the sequence
number in the order they appear on the wire" (RFC 6347, 4.1.2.1), as also for ChaCha20 "the 64-bit seq_num is the 16-bit epoch
concatenated with the 48-bit sequence_number" (RFC 7905, 2). -/
def numberOf (epoch : Epoch) (sequence : Sequence) : Nat :=
  epoch * 2 ^ 48 + sequence

/-- A record of a datagram. -/
structure Record where
  raw : RawRecord
  epoch : Epoch
  sequence : Sequence
deriving DecidableEq, Repr

/-- How many bytes stand in front of what a record has: those of TLS 1.2 with `epoch` and `sequence_number` (RFC 6347, 4.1). -/
def headerSize : Nat := 13

/-- The bytes of a record. -/
def Record.write (own : Record) : Option Bytes :=
  (DTLSPlaintext.codec.write {
    type := own.raw.type, version := { major := own.raw.version / 256, minor := own.raw.version % 256 }, epoch := own.epoch
    sequence_number := own.sequence, fragment := own.raw.body }).toOption

/-- The records of a datagram: "Multiple DTLS records may be placed in a single datagram. They are simply encoded consecutively",
where "the first byte of the datagram payload must be the beginning of a record. Records may not span datagrams" (RFC 6347,
4.1.1). What is no whole record at the end is left out without a word, as all that is wrong: "invalid records SHOULD be silently
discarded, thus preserving the association" (RFC 6347, 4.1.2.7). -/
def recordsOf (datagram : Bytes) : List Record :=
  go datagram.size 0
where
  go : Nat → Nat → List Record
    | 0, _ => []
    | fuel + 1, pos => match DTLSPlaintext.codec.read datagram pos with
      | .error _ => []
      | .ok (own, next) =>
        { raw := { type := own.type, version := 256 * own.version.major + own.version.minor, body := own.fragment }
          epoch := Fin.ofNat _ own.epoch, sequence := Fin.ofNat _ own.sequence_number } :: go fuel next

/-! ## Reading -/

/-- How many records that do not open a key bears: "the number of records that are allowed to fail authentication", which "[f]or
all AES-GCM cipher suites recommended for DTLS 1.2 […] is 2^28" (RFC 9325, 4.4). For ChaCha20 with Poly1305 it is 2^36 (RFC 9147,
4.5.3). A MAC beside a cipher has no such number in these texts. -/
def mostFailures (own : Tls12.Suite) : Option Nat :=
  match own.protection with
  | .aead _ _ explicit => some (if explicit = 0 then 2 ^ 36 else 2 ^ 28)
  | .block .. => none

/-- How the records of one epoch are read. -/
structure Reads where
  epoch : Epoch := 0
  /-- None in the first epoch: before a ChangeCipherSpec there are no keys. -/
  direction : Option Tls12.Direction := none
  window : Dtls.Window := {}
  /-- How many records did not open. -/
  failures : Nat := 0

/-- What becomes of a record. -/
inductive Read where
  | content (type : Tls.ContentType) (bytes : Bytes)
  /-- It is thrown away, and nobody hears of it. -/
  | discarded
  /-- The connection ends with this alert. -/
  | failed (why : Failure)
deriving DecidableEq, Repr

/-- What a record has. One of another epoch is none of these; one that has come already is thrown away, which "SHOULD be the
first check applied to a packet after it has been matched to a session" (RFC 6347, 4.1.2.6); then comes its protection, with the
number that it says itself. "In general, DTLS implementations SHOULD silently discard records with bad MACs or that are otherwise
invalid" (RFC 6347, 4.1.2.1), such as one that is too long. So `record_overflow` is only said of what somebody with the keys has
written: "implementations SHOULD NOT generate record_overflow alerts unless the packet passes message authentication" (RFC 6066,
4). And "[w]hen a receiver has reached IL, the implementation SHOULD close the connection" (RFC 9325, 4.4), for which it "MUST
generate a bad_record_mac alert with level fatal" (RFC 6347, 4.1.2.1). `limit` is how long a content may be. Where a MAC is that of what is encrypted
it is the same: "For DTLS, the record MUST be discarded, and a fatal bad_record_mac MAY be generated" (RFC 7366, 3), and its number is that of the epoch
and the record too (RFC 7366, 3). [RFC 7366: 3/10] -/
def Reads.take (own : Reads) (record : Record) (takesVersion : Tls13.ProtocolVersion → Bool := (· = number)) (limit : Nat :=
    largestContent) : Reads × Read :=
  let size := record.raw.body.size
  if record.epoch != own.epoch || !own.window.isNew record.sequence || !takesVersion record.raw.version then (own, .discarded)
  else match own.direction with
    | none =>
      if largestContent < size then (own, .discarded)
      else ({ own with window := own.window.add record.sequence }, .content record.raw.type record.raw.body)
    | some direction =>
      let isFull := (mostFailures direction.suite).any (· ≤ own.failures + 1)
      match { direction with sequence := numberOf record.epoch record.sequence }.openAny record.raw limit with
      | .ok (_, content) => ({ own with window := own.window.add record.sequence }, .content record.raw.type content)
      | .error .record_overflow => (own, .failed .record_overflow)
      | .error _ => ({ own with failures := own.failures + 1 }, if isFull then .failed .bad_record_mac else .discarded)

/-! ## Writing -/

/-- How records are written: "Sequence numbers are maintained separately for each epoch, with each sequence_number initially
being 0 for each epoch" (RFC 6347, 4.1). -/
structure Writes where
  epoch : Epoch := 0
  direction : Option Tls12.Direction := none
  /-- The number of the next record. -/
  next : Nat := 0

/-- With other keys, in the next epoch: it "is incremented each time a ChangeCipherSpec message is sent" (RFC 6347, 4.1). `none`
when there is none: "implementations MUST NOT allow the epoch to wrap, but instead MUST establish a new association" (RFC 6347,
4.1). -/
def Writes.change (own : Writes) (direction : Tls12.Direction) : Option Writes :=
  if h : own.epoch.val + 1 < 2 ^ 16 then some { epoch := ⟨own.epoch + 1, h⟩, direction := some direction } else none

/-- The next record with this content, as `Net.Tls12.Direction.seal` makes one. `none` when its number would wrap: "implementations
MUST either abandon an association or rehandshake prior to allowing the sequence number to wrap" (RFC 6347, 4.1). [RFC 7366: 3/10, 16] -/
def Writes.seal (own : Writes) (type : Tls.ContentType) (content iv : Bytes) (version : Tls13.ProtocolVersion := number) :
    Option (Writes × Bytes) := do
  if h : own.next < 2 ^ 48 then
    let sequence : Sequence := ⟨own.next, h⟩
    let body ← match own.direction.map ({ · with sequence := numberOf own.epoch sequence }) with
      | none => if content.size ≤ largestContent && type != .application_data then some content else none
      | some direction => direction.protect type content iv 0 version
    let record : Record := { raw := { type, version, body }, epoch := own.epoch, sequence }
    return ({ own with next := own.next + 1 }, ← record.write)
  else none

/-- How many bytes a record has whose content has so many: "The DTLS record layer SHOULD allow the upper layer protocol to
discover the amount of record expansion expected by the DTLS processing" (RFC 6347, 4.1.1.1). -/
def Writes.sizeOf (own : Writes) (content : Nat) : Nat :=
  headerSize + match own.direction with
    | none => content
    | some direction => match direction.suite.protection with
      | .aead withKey _ explicit => explicit + content + ((withKey direction.keys.key).map (·.tagSize)).getD 0
      | .block _ mac =>
        let (inside, behind) := if direction.keys.encryptsFirst then (0, mac.outputSize) else (mac.outputSize, 0)
        Tls12.blockSize + (content + inside + Tls12.blockSize) / Tls12.blockSize * Tls12.blockSize + behind

/-- How many bytes of content the next record can have in a datagram of so many bytes: "Each DTLS record MUST fit within a
single datagram", and clients "SHOULD attempt to size records so that they fit within any PMTU estimates" (RFC 6347, 4.1.1).
`limit` is what the peer takes in a record, by an extension or 2^14, which is another matter: "The record size limit does not
affect PMTU discovery and SHOULD be set independently" (RFC 8449, 4). -/
def Writes.room (own : Writes) (datagram limit : Nat) : Nat :=
  let left := datagram - own.sizeOf 0
  if datagram < own.sizeOf 0 then 0
  else match own.direction with
    | none => min limit left
    | some direction => min limit (match direction.suite.protection with
      -- Whole blocks, and what the last one of a record without content has as its padding.
      | .block _ mac =>
        let inside := if direction.keys.encryptsFirst then 0 else mac.outputSize
        left / Tls12.blockSize * Tls12.blockSize + Tls12.blockSize - 1 - inside % Tls12.blockSize
      | .aead .. => left)

/-- Whether the keys are spent, for as many records as in TLS 1.2 (`Net.Tls12.Direction.isSpent`), or all numbers of the epoch
are gone. -/
def Writes.isSpent (own : Writes) : Bool :=
  min (2 ^ 48) ((own.direction.map (·.suite.mostRecords)).getD (2 ^ 48)) ≤ own.next

end Net.Dtls12
