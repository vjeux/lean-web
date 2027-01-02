import Net.Tls.Hello
import Net.Tls.Keys12

/-!
# The records of TLS 1.2

RFC 5246, 6.2: a record has its content with a MAC, encrypted, or is what an AEAD makes of it. A direction has its keys and the
number of its next record, as in TLS 1.3 (`Net.Tls.Records`), whose records look the same from outside. Compression is always
null, "an identity operation" (RFC 5246, 6.2.2), so a `TLSCompressed` is the `TLSPlaintext`.
-/

namespace Net.Tls12

open Crypto
open Net.Tls13 (Failure RawRecord recordHeader largestContent)

/-- The number of TLS 1.2, "which uses the version { 3, 3 }" (RFC 5246, 6.2.1). -/
def number : Tls13.ProtocolVersion := 0x0303

/-- The most bytes of a `TLSCiphertext`: "The length MUST NOT exceed 2^14 + 2048" (RFC 5246, 6.2.3). -/
def largestEncrypted : Nat := 2 ^ 14 + 2048

/-- How many bytes a block has. -/
def blockSize : Nat := 16

/-- The record that some bytes begin with, and how many bytes it has; `none` when it is not whole yet. One that is too long is
an overflow, "a length more than 2^14+2048 bytes" (RFC 5246, 7.2.2), or 2^14 before there are keys (RFC 5246, 6.2.1). Its
version is that of the connection; what a stack does with another one is its choice, `takesVersion`. -/
def readRecord (isProtected : Bool) (takesVersion : Tls13.ProtocolVersion → Bool) (bytes : Bytes) :
    Option (Except Failure RawRecord × Nat) := do
  guard (5 ≤ bytes.size)
  let at_ (i : Nat) := (bytes[i]?.getD 0).toNat
  let version := at_ 1 * 256 + at_ 2
  let length := at_ 3 * 256 + at_ 4
  if (if isProtected then largestEncrypted else largestContent) < length then return (.error .record_overflow, 5 + length)
  if !takesVersion version then return (.error .protocol_version, 5 + length)
  guard (5 + length ≤ bytes.size)
  return (.ok { type := ⟨at_ 0⟩, version, body := bytes.extract 5 (5 + length) }, 5 + length)

/-- One direction under its keys. "Each connection state contains a sequence number, which is maintained separately for read and
write states", "set to zero whenever a connection state is made the active state" (RFC 5246, 6.1). -/
structure Direction where
  suite : Suite
  keys : Keys
  /-- The number of the next record. -/
  sequence : Nat := 0

/-- What a MAC and an AEAD know of a record beside its content: `seq_num + TLSCompressed.type + TLSCompressed.version +
TLSCompressed.length` (RFC 5246, 6.2.3.1 and 6.2.3.3), where the length is that of the content: "The MAC of the record also
includes a sequence number so that missing, extra, or repeated messages are detectable" (RFC 5246, 6.2.3). -/
def Direction.about (own : Direction) (type : Tls.ContentType) (version : Tls13.ProtocolVersion) (length : Nat) : Bytes :=
  ofNatBE 8 own.sequence ++ recordHeader type version length

/-- The nonce of a record. Where a part of it stands in the record it is what the key block gives with that part behind it, as
`GCMNonce` has it (RFC 5288, 3); else "[t]he padded sequence number is XORed with the client_write_IV (when the client is
sending) or server_write_IV (when the server is sending)" (RFC 7905, 2). -/
def Direction.nonce (own : Direction) (explicit : Bytes) : Bytes :=
  if explicit.size = 0 then Tls13.nonceOf own.keys.iv own.sequence else own.keys.iv ++ explicit

/-- `MAC(MAC_write_key, seq_num + TLSCompressed.type + TLSCompressed.version + TLSCompressed.length + TLSCompressed.fragment)`
(RFC 5246, 6.2.3.1). -/
def Direction.mac (own : Direction) (hash : Hash) (type : Tls.ContentType) (version : Tls13.ProtocolVersion) (content : Bytes) :
    Bytes :=
  hmac hash own.keys.mac (own.about type version content.size ++ content)

/-- How many bytes of padding go behind a content and its MAC, before the byte that says how many: the fewest that fill the
block, and `more` whole blocks as far as they fit, for "[t]he padding MAY be any length up to 255 bytes, as long as it results
in the TLSCiphertext.length being an integral multiple of the block length" (RFC 5246, 6.2.3.2). -/
def paddingFor (size more : Nat) : Nat :=
  let least := blockSize - 1 - size % blockSize
  least + blockSize * min more ((255 - least) / blockSize)

/-- The MAC of RFC 7366 over what is encrypted, with the initialization vector in front of it: "This calculation is identical to the existing one, with
the exception that the MAC calculation is run over the payload ciphertext (the TLSCipherText PDU) rather than the plaintext (the TLSCompressed
PDU)" (RFC 7366, 3). The length in it is that of these bytes, and not the one in the header of the record, which counts the MAC too (erratum 4212). [RFC 7366: 3/9] -/
def Direction.macOfEncrypted (own : Direction) (hash : Hash) (type : Tls.ContentType) (version : Tls13.ProtocolVersion) (encrypted : Bytes) : Bytes :=
  hmac hash own.keys.mac (own.about type version encrypted.size ++ encrypted)

/-- What the next record has in CBC mode where the content is encrypted first: `encrypt( data || pad ) || MAC`, "with the MAC covering the entire packet
up to the start of the MAC value", and "[t]he final MAC value is then appended to the encrypted data and padding" (RFC 7366, 3). Vector and padding are
as in `Direction.protect`. An AEAD never has it: "It does not apply to GenericStreamCiphers or to GenericAEADCiphers" (RFC 7366, 3). [RFC 7366: 3/4, 11, 14, 16] -/
def Direction.protectFirst (own : Direction) (type : Tls.ContentType) (content iv : Bytes) (more : Nat) (version : Tls13.ProtocolVersion) :
    Option Bytes := do
  let .block withKey hash := own.suite.protection | none
  guard (iv.size = blockSize)
  let padding := paddingFor content.size more
  let encrypted := iv ++ (← Cbc.encrypt (← withKey own.keys.key) (Block.read iv 0) (content ++ ⟨Array.replicate (padding + 1) padding.toUInt8⟩))
  return encrypted ++ own.macOfEncrypted hash type version encrypted

/-- What the next record with this content has behind its header, protected. With an AEAD the explicit part of the nonce is the
number of the record: "The nonce_explicit MAY be the 64-bit sequence number", so it is another one for each (RFC 5288, 3). In
CBC mode `iv` is its initialization vector, which "SHOULD be chosen at random, and MUST be unpredictable", and "[e]ach uint8 in
the padding data vector MUST be filled with the padding length value" (RFC 5246, 6.2.3.2). `none` for a content that is too
long, for an empty one that is no application data: "Implementations MUST NOT send zero-length fragments of Handshake, Alert, or
ChangeCipherSpec content types" (RFC 5246, 6.2.1), and when the number of the record would wrap: "Sequence numbers do not wrap"
(RFC 5246, 6.1). [RFC 7366: 3/2] -/
def Direction.protect (own : Direction) (type : Tls.ContentType) (content iv : Bytes) (more : Nat := 0) (version :
    Tls13.ProtocolVersion := number) : Option Bytes := do
  guard (content.size ≤ largestContent && own.sequence < 2 ^ 64 && (content.size != 0 || type == .application_data))
  if own.keys.encryptsFirst then return ← own.protectFirst type content iv more version
  match own.suite.protection with
    | .aead withKey _ explicit =>
      let part := if explicit = 0 then .empty else ofNatBE explicit own.sequence
      let encrypted ← (← withKey own.keys.key).encrypt (own.nonce part) content (own.about type version content.size)
      pure (part ++ encrypted)
    | .block withKey hash =>
      guard (iv.size = blockSize)
      let inside := content ++ own.mac hash type version content
      let padding := paddingFor inside.size more
      let padded := inside ++ ⟨Array.replicate (padding + 1) padding.toUInt8⟩
      pure (iv ++ (← Cbc.encrypt (← withKey own.keys.key) (Block.read iv 0) padded))

/-- That record, and the direction behind it. [RFC 7366: 3/14] -/
def Direction.seal (own : Direction) (type : Tls.ContentType) (content iv : Bytes) (more : Nat := 0) (version :
    Tls13.ProtocolVersion := number) : Option (Direction × Bytes) := do
  let body ← own.protect type content iv more version
  return ({ own with sequence := own.sequence + 1 }, recordHeader type version body.size ++ body)

/-- How many blocks of padding more than it needs a record with `size` bytes of content may have in CBC mode, where the other
side takes at most `limit`: "An endpoint MUST NOT add padding to records that would cause the protected record to exceed the
size of a protected record that contains the maximum amount of plaintext and the minimum permitted amount of padding" (RFC 8449,
4.1), which counts "[w]hen a limit lower than the protocol-defined limit is advertised" (RFC 8449, 4.1). Else the 255 bytes of
`paddingFor` are the end. The MAC is in these blocks, or behind them (`Direction.protectFirst`), and the fewer blocks of both ways count. -/
def Suite.mostMore (own : Suite) (limit size : Nat) : Nat :=
  match own.protection with
  | .aead .. => 0
  | .block _ hash =>
    if limit < largestContent then
      min ((limit + hash.outputSize) / blockSize - (size + hash.outputSize) / blockSize) (limit / blockSize - size / blockSize)
    else 256 / blockSize

/-- How many bytes a protected record has at most behind its header, when its content has at most `limit`: "if the negotiated
length is 2^9=512, then, when using currently defined cipher suites […] and null compression, the record-layer output can be at
most 805 bytes: 5 bytes of headers, 512 bytes of application data, 256 bytes of padding, and 32 bytes of MAC" (RFC 6066, 4). In
CBC mode that is in whole blocks here, behind the initialization vector that TLS 1.2 has in front (RFC 5246, 6.2.3.2); an AEAD
has the explicit part of its nonce and a tag of 16 bytes. -/
def Suite.mostProtected (own : Suite) (limit : Nat) : Nat :=
  match own.protection with
  | .aead _ _ explicit => explicit + limit + 16
  | .block _ hash => blockSize + (limit + hash.outputSize + 256) / blockSize * blockSize

/-- What a protected record has. "If the decryption fails, a fatal bad_record_mac alert MUST be generated" (RFC 5246, 6.2.3.3),
and so for all that is wrong in CBC mode: the receiver "MUST use the bad_record_mac alert to indicate padding errors", and the
MAC is compared also where the padding is wrong: "if the pad appears to be incorrect, the implementation might assume a
zero-length pad and then compute the MAC" (RFC 5246, 6.2.3.2). More than `limit` bytes of content are an overflow, which is 2^14
(RFC 5246, 6.2.1) or our `record_size_limit` (RFC 8449, 4). -/
def Direction.unseal (own : Direction) (record : RawRecord) (limit : Nat := largestContent) :
    Except Failure (Direction × Bytes) := do
  let opened : Option Bytes := do
    guard (own.sequence < 2 ^ 64)
    match own.suite.protection with
    | .aead withKey _ explicit =>
      let algorithm ← withKey own.keys.key
      guard (explicit + algorithm.tagSize ≤ record.body.size)
      algorithm.decrypt (own.nonce (record.body.extract 0 explicit)) (record.body.extract explicit record.body.size)
        (own.about record.type record.version (record.body.size - explicit - algorithm.tagSize))
    | .block withKey hash =>
      let encrypted := record.body.extract blockSize record.body.size
      guard (hash.outputSize < encrypted.size)
      let padded ← Cbc.decrypt (← withKey own.keys.key) (Block.read record.body 0) encrypted
      -- "The padding length MUST be such that the total size of the GenericBlockCipher structure is a multiple of the cipher's
      -- block length. Legal values range from zero to 255, inclusive" (RFC 5246, 6.2.3.2).
      let said := (padded[padded.size - 1]?.getD 0).toNat
      let hasPadding := said + 1 + hash.outputSize ≤ padded.size &&
        (padded.extract (padded.size - said - 1) padded.size).data.all (·.toNat = said)
      let inside := padded.extract 0 (padded.size - 1 - if hasPadding then said else 0)
      let content := inside.extract 0 (inside.size - hash.outputSize)
      let isRight := own.mac hash record.type record.version content == inside.extract content.size inside.size
      guard (hasPadding && isRight)
      pure content
  let some content := opened | throw .bad_record_mac
  if min limit largestContent < content.size then throw .record_overflow
  return ({ own with sequence := own.sequence + 1 }, content)

/-- What a record has that `Direction.protectFirst` has made: "Decryption reverses this processing. The MAC SHALL be evaluated before any further
processing such as decryption is performed, and if the MAC verification fails, then processing SHALL terminate immediately. For TLS, a fatal
bad_record_mac MUST be generated" (RFC 7366, 3). Who has the right MAC has the keys, so that padding that is wrong behind it says nothing to anybody
else; it is the same alert (RFC 5246, 6.2.3.2). -/
def Direction.unsealFirst (own : Direction) (record : RawRecord) (limit : Nat := largestContent) : Except Failure (Direction × Bytes) := do
  let .block withKey hash := own.suite.protection | throw .internal_error
  let size := record.body.size - hash.outputSize
  let encrypted := record.body.extract 0 size
  -- A vector and one block at least.
  if 2 ^ 64 ≤ own.sequence || size < 2 * blockSize ||
      own.macOfEncrypted hash record.type record.version encrypted != record.body.extract size record.body.size then throw .bad_record_mac
  let opened : Option Bytes := do
    let padded ← Cbc.decrypt (← withKey own.keys.key) (Block.read encrypted 0) (encrypted.extract blockSize size)
    let said := (padded[padded.size - 1]?.getD 0).toNat
    guard (said + 1 ≤ padded.size && (padded.extract (padded.size - said - 1) padded.size).data.all (·.toNat = said))
    return padded.extract 0 (padded.size - said - 1)
  let some content := opened | throw .bad_record_mac
  if min limit largestContent < content.size then throw .record_overflow
  return ({ own with sequence := own.sequence + 1 }, content)

/-! That it opens is a theorem. -/

/-- A byte can say how much padding there is. -/
theorem paddingFor_le (size more : Nat) : paddingFor size more ≤ 255 := by
  simp only [paddingFor, blockSize]
  have : min more ((255 - (16 - 1 - size % 16)) / 16) ≤ (255 - (16 - 1 - size % 16)) / 16 := Nat.min_le_right ..
  omega

/-- In CBC mode nothing gets longer. -/
theorem size_encrypted {cipher : BlockCipher} {iv : Block} {plaintext ciphertext : ByteArray} (h : Cbc.encrypt cipher iv plaintext = some ciphertext) :
    ciphertext.size = plaintext.size ∧ plaintext.size % 16 = 0 := by
  unfold Cbc.encrypt at h
  split at h
  · next whole =>
    obtain rfl := Option.some.inj h
    have size := Cbc.div_mul_size (B := Block) whole
    exact ⟨by simpa using size, whole⟩
  · simp at h

theorem size_replicate (n : Nat) (b : UInt8) : (⟨Array.replicate n b⟩ : ByteArray).size = n := by
  simp [← ByteArray.size_data]

/-- What stands behind a content is its padding: the last byte says how many bytes there are before it, and each of them says so too. -/
theorem padding_read (content : ByteArray) {n : Nat} (h : n ≤ 255) {padded : ByteArray} (is : padded = content ++ ⟨Array.replicate (n + 1) n.toUInt8⟩) :
    (padded[padded.size - 1]?.getD 0).toNat = n ∧ padded.size = content.size + (n + 1) ∧
      (padded.extract (padded.size - n - 1) padded.size).data.all (·.toNat = n) = true ∧ padded.extract 0 (padded.size - n - 1) = content := by
  have size : padded.size = content.size + (n + 1) := by rw [is, ByteArray.size_append, size_replicate]
  have number : n.toUInt8.toNat = n := by simp [UInt8.toNat_ofNat']; omega
  have start : padded.size - n - 1 = content.size := by omega
  have behind : padded.extract content.size padded.size = ⟨Array.replicate (n + 1) n.toUInt8⟩ := by
    rw [is, ByteArray.extract_append_eq_right rfl (by simp)]
  refine ⟨?_, size, ?_, ?_⟩
  · have less : padded.size - 1 < padded.size := by omega
    rw [getElem?_pos padded _ less, Option.getD_some]
    have : padded[padded.size - 1]'less = n.toUInt8 := by
      subst is
      rw [ByteArray.getElem_append_right (by omega)]
      simp [ByteArray.getElem_eq_getElem_data]
    rw [this, number]
  · rw [start, behind]
    simp only [Array.all_eq_true]
    intro i less
    simpa using number
  · rw [start, is, ByteArray.extract_append_eq_left rfl]

/-- spec 069 FR10: what one end encrypts first the other one opens: every content that a record can have, with any vector and any padding (RFC 7366, 3). -/
theorem Direction.unsealFirst_protectFirst {own : Direction} {type : Tls.ContentType} {content iv body : Bytes} {more : Nat} {version : Tls13.ProtocolVersion}
    {limit : Nat} (h : own.protectFirst type content iv more version = some body) (isOpen : own.sequence < 2 ^ 64) (fits : content.size ≤ min limit largestContent) :
    own.unsealFirst { type, version, body } limit = .ok ({ own with sequence := own.sequence + 1 }, content) := by
  unfold Direction.protectFirst at h
  split at h
  · next withKey hash protection =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, vector, cipher, hasCipher, encrypted, isEncrypted, h⟩ := h
    have vector : iv.size = 16 := by
      unfold guard at vector
      split at vector
      · next is => exact is
      · simp at vector
    obtain rfl := Option.some.inj h
    have ⟨same, whole⟩ := size_encrypted isEncrypted
    have least : 16 ≤ encrypted.size := by
      rw [same]; rw [ByteArray.size_append, size_replicate] at whole ⊢; omega
    have size : ((iv ++ encrypted) ++ own.macOfEncrypted hash type version (iv ++ encrypted)).size - hash.outputSize = (iv ++ encrypted).size := by
      simp [Direction.macOfEncrypted]
    have first : Block.read (iv ++ encrypted) 0 = Block.read iv 0 := Block.read_append_left (by omega)
    have rest : (iv ++ encrypted).extract 16 (iv ++ encrypted).size = encrypted := ByteArray.extract_append_eq_right vector.symm (by simp)
    have ⟨last, length, all, back⟩ := padding_read content (paddingFor_le content.size more) rfl
    have decrypted := Cbc.decrypt_encrypt isEncrypted
    have whole : ((iv ++ encrypted) ++ own.macOfEncrypted hash type version (iv ++ encrypted)).extract 0 (iv ++ encrypted).size = iv ++ encrypted :=
      ByteArray.extract_append_eq_left rfl
    have behind : ((iv ++ encrypted) ++ own.macOfEncrypted hash type version (iv ++ encrypted)).extract (iv ++ encrypted).size
        ((iv ++ encrypted) ++ own.macOfEncrypted hash type version (iv ++ encrypted)).size = own.macOfEncrypted hash type version (iv ++ encrypted) :=
      ByteArray.extract_append_eq_right rfl (by simp)
    unfold Direction.unsealFirst
    simp only [protection, size, whole, behind, first, blockSize, rest, hasCipher, decrypted, Option.bind_eq_bind, Option.bind_some, last, all, back]
    simp [Nat.not_le.mpr isOpen, guard, length, Nat.not_lt.mpr fits, bind, Except.bind, pure, Except.pure]
    omega
  · simp at h

/-- A record, opened in the way that was agreed on. -/
def Direction.openAny (own : Direction) (record : RawRecord) (limit : Nat := largestContent) : Except Failure (Direction × Bytes) :=
  if own.keys.encryptsFirst then own.unsealFirst record limit else own.unseal record limit

/-- How many bytes a record of `Direction.protectFirst` has at most behind its header, when its content has at most `limit`, as in
`Suite.mostProtected`: a vector, the content with 256 bytes of padding in whole blocks, and the MAC. -/
def Direction.mostFirst (own : Direction) (limit : Nat) : Nat :=
  blockSize + (limit + 256) / blockSize * blockSize + own.suite.protection.macKeySize

/-! ## Which way the MAC goes -/

/-- Whether a suite has a cipher in CBC mode with a MAC beside it: "this only applies to standard block ciphers that have distinct encrypt and MAC operations"
(RFC 7366, 3). [RFC 7366: 3/19] -/
def Suite.isBlock (own : Suite) : Bool :=
  match own.protection with | .block .. => true | .aead .. => false

/-- Whether the next keys encrypt first, by the extensions of the ServerHello. "The client and server MUST NOT use encrypt-then-MAC unless both sides have
successfully exchanged encrypt_then_mac extensions", and "the "extension_data" field of this extension SHALL be empty" (RFC 7366, 2). With an AEAD
the extension says nothing, whoever sends it there.

`had` says that there was encryption first in an earlier handshake of the connection, also with an AEAD between them: "implementations MUST NOT
renegotiate a downgrade from encrypt-then-MAC to MAC-then-encrypt" (RFC 7366, 3.1), which its table has as an error. Whether the newer way
may follow on the older one is asked before (`staysFirst`). And without `takesMacFirst` no suite in CBC mode is used at all where the other side
doesn't say the extension (RFC 9325, 4.2). [RFC 7366: 3/19; 3.1/9] -/
def encryptsFirst (had takesMacFirst : Bool) (suite : Suite) (extensions : List Tls.Extension) : Except Failure Bool := do
  let isSaid ← match extensions.find? (·.extension_type == .encrypt_then_mac) with
    | none => pure false
    | some one => if one.extension_data.isEmpty then pure true else throw .decode_error
  if !suite.isBlock then return false
  if !isSaid && (had || !takesMacFirst) then throw .handshake_failure
  return isSaid

/-- Whether one end asks for encryption first, or answers it, in the next handshake of a connection, where its stack wants that or not, and `way` says which way
the MAC went with the suites in CBC mode before, if there was one. "Implementations SHOULD retain the current session state across all rehandshakes
for that session. (In other words, if the mechanism for the current session is X, then the renegotiated session should also use X.)" From the older way
to the newer one only a stack goes that has `upgrades`: "Although implementations SHOULD NOT change the state during a rehandshake, if they wish to be
more flexible, then the following rules apply", of which the second is "Upgrade to Encrypt-then-MAC". The others "can (as a client) not request a
mechanism change and (as a server) deny the mechanism change" (RFC 7366, 3.1). [RFC 7366: 3.1/10] -/
def staysFirst (way : Option Bool) (wants upgrades : Bool) : Bool :=
  match way with
  | none => wants
  | some true => true
  | some false => wants && upgrades

/-- How many records one key may protect: "it is RECOMMENDED that the same limit of 2^24.5 records is used for both versions"
with AES-GCM (RFC 9325, 4.4), and for all others "it must renegotiate instead" of wrapping a sequence number (RFC 5246, 6.1). -/
def Suite.mostRecords (own : Suite) : Nat :=
  match own.protection with
  | .aead _ _ explicit => if explicit = 0 then 2 ^ 64 - 1 else 23726566
  | .block .. => 2 ^ 64 - 1

/-- Whether the keys of a direction are spent, so that the connection has to have others: "When a sender is approaching CL, the
implementation SHOULD initiate a new handshake […] to rotate the session key" (RFC 9325, 4.4), and none goes out behind the last
number: "Sequence numbers do not wrap" (RFC 5246, 6.1). -/
def Direction.isSpent (own : Direction) : Bool :=
  own.suite.mostRecords ≤ own.sequence

/-- How many bytes of content a protected record has at most, for what we send and for what we get, by the extensions of both
hellos: `record_size_limit`, where "the limit covers all input to compression and encryption" in TLS 1.2 (RFC 8449, 4), or
`max_fragment_length`, which is "the maximum value of TLSPlaintext.length" (RFC 6066, 4), and else 2^14. -/
def recordLimits (asked answered : List Tls.Extension) : Except Failure (Nat × Nat) := do
  let (theirs, ours) ← Tls13.recordLimits asked answered
  return (min theirs largestContent, min ours largestContent)

end Net.Tls12
