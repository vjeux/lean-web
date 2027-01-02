import Compression.Bytes
import Net.Gen.Packets.Quic
import Net.Gen.Packets.QuicProtected
import Net.Quic.PacketNumber
import Net.Quic.Versions
import Net.Tls.Records

/-!
# The protection of packets

What makes a packet unreadable for everybody else (RFC 9001, 5): its frames are encrypted under a key of its level, and then the bits of its header that nobody has to see are masked with a sample of that. "As with TLS over TCP, QUIC protects packets with
keys derived from the TLS handshake, using the AEAD algorithm [AEAD] negotiated by TLS" (RFC 9001, 5).

* "* Version Negotiation packets have no cryptographic protection" (RFC 9001, 5).
* "* Retry packets use AEAD_AES_128_GCM to provide protection against accidental modification and to limit the entities that can produce a valid Retry; see Section 5.8" (RFC 9001, 5): `retryTag`.
* "* Initial packets use AEAD_AES_128_GCM with keys derived from the Destination Connection ID field of the first Initial packet sent by the client; see Section 5.2" (RFC 9001, 5): `InitialKeys`.
* "* All other packets have strong cryptographic protections for confidentiality and integrity, using keys and algorithms negotiated by TLS" (RFC 9001, 5).
-/

namespace Net.Quic

open Crypto

/-! ## A header under its mask -/

/-- A header that ends with the number of its packet: its first byte, what is between that and the number, and the bytes of the number. -/
structure Header where
  first : UInt8
  middle : Bytes
  number : Bytes
deriving DecidableEq

namespace Header

/-- "The associated data, A, for the AEAD is the contents of the QUIC header, starting from the first byte of either the short or long header, up to and including the unprotected packet number" (RFC 9001, 5.3). -/
def bytes (own : Header) : Bytes :=
  ByteArray.empty.push own.first ++ own.middle ++ own.number

/-- Which bits of the first byte are masked: "This protection applies to the least significant bits of the first byte, plus the Packet Number field. The four least significant bits of the first byte are protected for packets with long headers; the five least
significant bits of the first byte are protected for packets with short headers. For both header forms, this covers the reserved bits and the Packet Number Length field; the Key Phase bit is also protected for packets with a short header" (RFC 9001, 5.4).
[RFC 9000: 17.2/40, 46; 17.2.2/6; 17.2.3/2; 17.2.4/2; 17.3.1/12, 18, 21; RFC 9001: 5.4.1/10] -/
def bits (first : UInt8) : UInt8 :=
  if first &&& 0x80 = 0x80 then 0x0f else 0x1f

/-- With a mask of 5 bytes put on it, or taken off (RFC 9001, 5.4.1): "The output of this algorithm is a 5-byte mask that is applied to the protected header fields using exclusive OR. The least significant bits of the first byte of the packet are masked by the least
significant bits of the first mask byte, and the packet number is masked with the remaining bytes. Any unused bytes of mask that might result from a shorter packet number encoding are unused."
[RFC 9000: 17.2/49; 17.3.1/25; RFC 9001: 5.4/1; 5.4.1/10, 11; 9.4/4] -/
def masked (own : Header) (mask : Bytes) : Header :=
  { own with first := own.first ^^^ (mask[0]! &&& bits own.first), number := xor own.number (mask.extract 1 5) }

/-- How many bytes the number has, by the first byte without its mask: `pn_length = (packet[0] & 0x03) + 1` (RFC 9001, 5.4.1). [RFC 9000: 17.2/45, 50; 17.3.1/20, 26; RFC 9001: 5.4.1/10] -/
def numberSize (first : UInt8) : Nat :=
  (first &&& 3).toNat + 1

/-- The header of a packet whose number begins at `offset`, without its mask: "Removing header protection only differs in the order in which the packet number length (pn_length) is determined (here "^" is used to represent exclusive OR)" (RFC 9001, 5.4.1). -/
def unmasked (packet : Bytes) (offset : Nat) (mask : Bytes) : Header :=
  let first := packet[0]! ^^^ (mask[0]! &&& bits packet[0]!)
  { first, middle := packet.extract 1 offset, number := xor (packet.extract offset (offset + numberSize first)) (mask.extract 1 5) }

theorem size_bytes (own : Header) : own.bytes.size = 1 + own.middle.size + own.number.size := by
  simp [bytes, ByteArray.size_append]

theorem and_xor (a b c : UInt8) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply UInt8.toBitVec_inj.mp
  ext i hi
  simp
  grind

/-- Which bits are masked is said by one that is not. -/
theorem bits_masked (first mask : UInt8) : bits (first ^^^ (mask &&& bits first)) = bits first := by
  have small : (mask &&& bits first) &&& 0x80 = 0 := by
    unfold bits
    split <;> rw [UInt8.and_assoc] <;> simp
  have high : (first ^^^ (mask &&& bits first)) &&& 0x80 = first &&& 0x80 := by rw [and_xor, small, UInt8.xor_zero]
  show (if (first ^^^ (mask &&& bits first)) &&& 0x80 = 0x80 then (0x0f : UInt8) else 0x1f) = if first &&& 0x80 = 0x80 then 0x0f else 0x1f
  simp only [high]

theorem first_unmasked (first mask : UInt8) : first ^^^ (mask &&& bits first) ^^^ (mask &&& bits (first ^^^ (mask &&& bits first))) = first := by
  rw [bits_masked, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- spec 069 FR9: a mask that was put on a header comes off it, and what stands behind the header says nothing about it (RFC 9001, 5.4.1). -/
theorem unmasked_masked (own : Header) (rest mask : Bytes) (size : own.number.size = numberSize own.first) (long : 5 ≤ mask.size) :
    unmasked ((own.masked mask).bytes ++ rest) (1 + own.middle.size) mask = own := by
  obtain ⟨first, middle, number⟩ := own
  have small : number.size ≤ 4 := by
    have : (first &&& 3).toNat ≤ 3 := by rw [UInt8.toNat_and]; exact Nat.and_le_right
    simp only [numberSize] at size
    omega
  have sizes : (xor number (mask.extract 1 5)).size = number.size := by rw [size_xor, ByteArray.size_extract]; omega
  have head : ((Header.masked ⟨first, middle, number⟩ mask).bytes ++ rest)[0]! = first ^^^ (mask[0]! &&& bits first) := by
    simp only [Header.masked, bytes, ByteArray.append_assoc]
    rw [getElem!_append_left (by simp)]
    rfl
  have inside (i j : Nat) : ((Header.masked ⟨first, middle, number⟩ mask).bytes ++ rest).extract (1 + i) (1 + j) = (middle ++ (xor number (mask.extract 1 5) ++ rest)).extract i j := by
    simp only [Header.masked, bytes, ByteArray.append_assoc]
    exact ByteArray.extract_append_size_add' (by simp)
  have between : ((Header.masked ⟨first, middle, number⟩ mask).bytes ++ rest).extract 1 (1 + middle.size) = middle := by
    rw [inside 0 middle.size]
    exact ByteArray.extract_append_eq_left rfl
  have last : ((Header.masked ⟨first, middle, number⟩ mask).bytes ++ rest).extract (1 + middle.size) (1 + middle.size + number.size) = xor number (mask.extract 1 5) := by
    have here := inside (middle.size + 0) (middle.size + number.size)
    rw [Nat.add_zero] at here
    rw [Nat.add_assoc, here]
    have behind := ByteArray.extract_append_size_add (a := middle) (b := xor number (mask.extract 1 5) ++ rest) (i := 0) (j := number.size)
    rw [Nat.add_zero] at behind
    rw [behind]
    exact ByteArray.extract_append_eq_left sizes.symm
  simp only [unmasked, head, first_unmasked, ← size, between, last]
  rw [xor_xor_self (by rw [ByteArray.size_extract]; omega)]

end Header

/-! ## Algorithms -/

/-- What belongs to a cipher suite in QUIC: "The Authenticated Encryption with Associated Data (AEAD) function (see [AEAD]) used for QUIC packet protection is the AEAD that is negotiated for use with the TLS connection" (RFC 9001, 5.3).
[RFC 9001: 5.3/19; 6.6/6 to 8] -/
structure PacketSuite extends Tls13.Suite where
  /-- How the labels begin with which its keys are derived (`Version.label`). -/
  label : String := "quic"
  /-- What masks a header, from a key and a sample of 16 bytes, `header_protection(hp_key, sample)`, its first 5 bytes: "Specific header protection functions are defined based on the selected cipher suite; see Section 5.4.3 and Section 5.4.4" (RFC 9001, 5.4.1). -/
  mask : (key sample : Bytes) → Option Bytes
  /-- How many packets one key may protect: "For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the confidentiality limit is 2^23 encrypted packets; see Appendix B.1. For AEAD_CHACHA20_POLY1305, the confidentiality limit is greater than the number of possible packets (2^62) and so can be
  disregarded" (RFC 9001, 6.6). "Endpoints that limit the size of packets MAY use higher confidentiality and integrity limits; see Appendix B for details" (RFC 9001, 6.6), and nobody here does. -/
  mostPackets : Nat
  /-- How many packets may fail to open in a whole connection: "For AEAD_AES_128_GCM and AEAD_AES_256_GCM, the integrity limit is 2^52 invalid packets; see Appendix B.1. For AEAD_CHACHA20_POLY1305, the integrity limit is 2^36 invalid packets; see [AEBounds]" (RFC 9001, 6.6). -/
  mostForgeries : Nat

/-- "AEAD_AES_128_GCM and AEAD_AES_128_CCM use 128-bit AES in Electronic Codebook (ECB) mode. AEAD_AES_256_GCM uses 256-bit AES in ECB mode" (RFC 9001, 5.4.3). "This algorithm samples 16 bytes from the packet ciphertext. This value is used as the input to AES-ECB" (RFC 9001, 5.4.3):
`mask = AES-ECB(hp_key, sample)`. [RFC 9001: 5.4.3/8] -/
def aesMask (key sample : Bytes) : Option Bytes := do
  guard (sample.size = 16)
  let cipher ← Aes.withKey key
  return (cipher.encrypt (.read sample 0)).bytes

/-- "When AEAD_CHACHA20_POLY1305 is in use, header protection uses the raw ChaCha20 function as defined in Section 2.4 of [CHACHA]. This uses a 256-bit key and 16 bytes sampled from the packet protection output. The first 4 bytes of the sampled ciphertext are the block counter. A ChaCha20
implementation could take a 32-bit integer in place of a byte sequence, in which case, the byte sequence is interpreted as a little-endian value. The remaining 12 bytes are used as the nonce" (RFC 9001, 5.4.4). "The encryption mask is produced by invoking ChaCha20 to protect 5 zero bytes" (RFC 9001,
5.4.4): `mask = ChaCha20(hp_key, counter, nonce, {0,0,0,0,0})`. -/
def chaCha20Mask (key sample : Bytes) : Option Bytes := do
  guard (sample.size = 16)
  ChaCha20.apply key (toNatLE (sample.extract 0 4)) (sample.extract 4 16) (zeros 5)

/-- The suites that QUIC has here: "QUIC can use any of the cipher suites defined in [TLS13] with the exception of TLS_AES_128_CCM_8_SHA256. A cipher suite MUST NOT be negotiated unless a header protection scheme is defined for the cipher suite" (RFC 9001, 5.3). "These cipher suites have a 16-byte
authentication tag and produce an output 16 bytes larger than their input" (RFC 9001, 5.3).

For both limits of CCM the text has 2^21.5, which is 2,965,820.8: "For AEAD_AES_128_CCM, the confidentiality limit is 2^21.5 encrypted packets; see Appendix B.2" and "For AEAD_AES_128_CCM, the integrity limit is 2^21.5 invalid packets; see Appendix B.2" (RFC 9001, 6.6).
[RFC 9001: 5.4.1/3; 5.4.2/7] -/
def PacketSuite.of (suite : Tls.CipherSuite) (version : Version := .one) : Option PacketSuite := do
  let own ← Tls13.Suite.of suite .quic
  let label := version.label
  match suite with
  | .TLS_AES_128_GCM_SHA256 | .TLS_AES_256_GCM_SHA384 => some { own with label, mask := aesMask, mostPackets := 2 ^ 23, mostForgeries := 2 ^ 52 }
  | .TLS_CHACHA20_POLY1305_SHA256 => some { own with label, mask := chaCha20Mask, mostPackets := 2 ^ 62, mostForgeries := 2 ^ 36 }
  | .TLS_AES_128_CCM_SHA256 => some { own with label, mask := aesMask, mostPackets := 2965820, mostForgeries := 2965820 }
  | _ => none

/-! ## Keys -/

/-- The keys of one direction and one level (RFC 9001, 5.1): "QUIC derives packet protection keys in the same way that TLS derives record protection keys. Each encryption level has separate secret values for protection of packets sent in each direction" (RFC 9001, 5.1). -/
structure PacketKeys where
  suite : PacketSuite
  secret : Bytes
  key : Bytes
  iv : Bytes
  /-- "The same header protection key is used for the duration of the connection, with the value not changing after a key update (see Section 6). This allows header protection to be used to protect the key phase" (RFC 9001, 5.4). -/
  headerKey : Bytes

/-- "The keys used for packet protection are computed from the TLS secrets using the KDF provided by TLS. In TLS 1.3, the HKDF-Expand-Label function described in Section 7.1 of [TLS13] is used with the hash function from the negotiated cipher suite. All uses of HKDF-Expand-Label in QUIC use a zero-length
Context" (RFC 9001, 5.1). "The current encryption level secret and the label "quic key" are input to the KDF to produce the AEAD key; the label "quic iv" is used to derive the Initialization Vector (IV); see Section 5.3. The header protection key uses the "quic hp" label; see Section 5.4. Using these labels
provides key separation between QUIC and TLS; see Section 9.6" (RFC 9001, 5.1).

"Both "quic key" and "quic hp" are used to produce keys, so the Length provided to HKDF-Expand-Label along with these labels is determined by the size of keys in the AEAD or header protection algorithm. The Length provided with "quic iv" is the minimum length of the AEAD nonce or 8 bytes if that is
larger; see [AEAD]" (RFC 9001, 5.1). [RFC 9000: 7/11; 12.1/10; RFC 9001: 5.1/3; 5.3/12; 5.4/1, 2; 9.6/4; A.5/3] -/
def PacketKeys.of (suite : PacketSuite) (secret : Bytes) : Option PacketKeys := do
  let derive (label : String) (length : Nat) := Tls13.expandLabel suite.hash secret (suite.label ++ label) .empty length
  return { suite, secret, key := ← derive " key" suite.keySize, iv := ← derive " iv" suite.ivSize, headerKey := ← derive " hp" suite.keySize }

/-- The next generation (RFC 9001, 6.1): "The endpoint creates a new write secret from the existing write secret as performed in Section 7.2 of [TLS13]. This uses the KDF function provided by TLS with a label of "quic ku". The corresponding key and IV are created from that secret as defined in Section 5.1. The
header protection key is not updated" (RFC 9001, 6.1): `secret_<n+1> = HKDF-Expand-Label(secret_<n>, "quic ku", "", Hash.length)`. [RFC 9001: A.5/3] -/
def PacketKeys.next (own : PacketKeys) : Option PacketKeys := do
  let secret ← Tls13.expandLabel own.suite.hash own.secret (own.suite.label ++ " ku") .empty own.suite.hash.outputSize
  return { (← PacketKeys.of own.suite secret) with headerKey := own.headerKey }



/-- The secrets of Initial packets, of the client and of the server (RFC 9001, 5.2): "Initial packets apply the packet protection process, but use a secret derived from the Destination Connection ID field from the client's first Initial packet. This secret is determined by using HKDF-Extract (see Section 2.2 of [HKDF])
with a salt of 0x38762cf7f55934b34d179ae6a4c80cadccbb7f0a and the input keying material (IKM) of the Destination Connection ID field. This produces an intermediate pseudorandom key (PRK) that is used to derive two separate secrets for sending and receiving" (RFC 9001, 5.2).

`initial_secret = HKDF-Extract(initial_salt, client_dst_connection_id)`, `client_initial_secret = HKDF-Expand-Label(initial_secret, "client in", "", Hash.length)` and `server_initial_secret = HKDF-Expand-Label(initial_secret, "server in", "", Hash.length)`. "The hash function for HKDF when deriving initial secrets and
keys is SHA-256 [SHA]" (RFC 9001, 5.2), and "The HKDF-Expand-Label function defined in TLS 1.3 MUST be used for Initial packets even where the TLS versions offered do not include TLS 1.3" (RFC 9001, 5.2).
[RFC 9001: 5.1/4, 15; 5.2/4, 5, 8 to 10; 9.6/8] -/
def initialSecrets (connectionId : Bytes) (version : Version := .one) : Option (Bytes × Bytes) := do
  let hash := Tls13.Carrier.quic.kdf .sha256
  let secret := Hkdf.extract hash.toHash version.initialSalt connectionId
  return (← Tls13.expandLabel hash secret "client in" .empty 32, ← Tls13.expandLabel hash secret "server in" .empty 32)

/-- The keys of Initial packets, of the client and of the server: "* Initial packets use AEAD_AES_128_GCM with keys derived from the Destination Connection ID field of the first Initial packet sent by the client; see Section 5.2" (RFC 9001, 5). "Prior to TLS selecting a cipher suite, AES header protection is used (Section 5.4.3),
matching the AEAD_AES_128_GCM packet protection" (RFC 9001, 5.4.1). "The secrets used for constructing subsequent Initial packets change when a server sends a Retry packet to use the connection ID value selected by the server. The secrets do not change when a client changes the Destination Connection ID it uses in response to an
Initial packet from the server" (RFC 9001, 5.2): whoever makes them has the ID for that. [RFC 9000: 12.1/5; 17.2.2/12; RFC 9001: 5/8] -/
def initialKeys (connectionId : Bytes) (version : Version := .one) : Option (PacketKeys × PacketKeys) := do
  let suite ← PacketSuite.of .TLS_AES_128_GCM_SHA256 version
  let (client, server) ← initialSecrets connectionId version
  return (← PacketKeys.of suite client, ← PacketKeys.of suite server)

/-! ## One packet -/

/-- The nonce of a packet: "The nonce, N, is formed by combining the packet protection IV with the packet number. The 62 bits of the reconstructed QUIC packet number in network byte order are left-padded with zeros to the size of the IV. The exclusive OR of the padded packet number and the IV forms the AEAD nonce" (RFC 9001,
5.3). [RFC 9000: 12.3/1] -/
def PacketKeys.nonce (own : PacketKeys) (number : Nat) : Bytes :=
  xor own.iv (ofNatBE own.iv.size number)

/-- The sample of a packet whose number begins at `offset`: "The sample of ciphertext is taken starting from an offset of 4 bytes after the start of the Packet Number field. That is, in sampling packet ciphertext for header protection, the Packet Number field is assumed to be 4 bytes long (its maximum possible encoded length)" (RFC
9001, 5.4.2): `sample_offset = pn_offset + 4` and `sample = packet[sample_offset..sample_offset+sample_length]`. "The same number of bytes are always sampled, but an allowance needs to be made for the removal of protection by a receiving endpoint, which will not know the length of the Packet Number field" (RFC 9001, 5.4.2). `none` when it is
not there: "An endpoint MUST discard packets that are not long enough to contain a complete sample" (RFC 9001, 5.4.2). [RFC 9001: 5.4.2/10, 11] -/
def sampleAt (packet : Bytes) (offset : Nat) : Option Bytes :=
  if offset + 20 ≤ packet.size then some (packet.extract (offset + 4) (offset + 20)) else none

/-- Protect a packet with its whole number: "When constructing packets, the AEAD function is applied prior to applying header protection; see Section 5.4. The unprotected packet header is part of the associated data (A)" (RFC 9001, 5.3). "The input plaintext, P, for the AEAD is the payload of the QUIC packet, as described in
[QUIC-TRANSPORT]. The output ciphertext, C, of the AEAD is transmitted in place of P" (RFC 9001, 5.3). "Header protection is applied after packet protection is applied (see Section 5.3). The ciphertext of the packet is sampled and used as input to an encryption algorithm" (RFC 9001, 5.4.1).
[RFC 9001: 5/8; 5.4/2; 5.4.1/9; 5.4.2/1; 9.4/3] -/
def PacketKeys.seal (own : PacketKeys) (header : Header) (number : Nat) (payload : Bytes) : Option Bytes := do
  guard (header.number.size = Header.numberSize header.first)
  let algorithm ← own.suite.aead own.key
  let sealed ← algorithm.encrypt (own.nonce number) payload header.bytes
  let sample ← sampleAt (header.bytes ++ sealed) (1 + header.middle.size)
  let mask ← own.suite.mask own.headerKey sample
  guard (5 ≤ mask.size)
  return (header.masked mask).bytes ++ sealed

/-- Take the mask off a packet whose number begins at `offset`: "When processing packets, an endpoint first removes the header protection" (RFC 9001, 5.3). [RFC 9001: 5.4.1/9] -/
def PacketKeys.unmask (own : PacketKeys) (packet : Bytes) (offset : Nat) : Option Header := do
  let sample ← sampleAt packet offset
  let mask ← own.suite.mask own.headerKey sample
  guard (5 ≤ mask.size)
  return .unmasked packet offset mask

/-- And then its frames, with the whole number. `none` when somebody else made it, or it was changed on its way: "the header is transitively authenticated using packet protection; the entire packet header is part of the authenticated additional data" (see RFC 9001, 9.4). -/
def PacketKeys.unseal (own : PacketKeys) (header : Header) (number : Nat) (packet : Bytes) : Option Bytes := do
  let algorithm ← own.suite.aead own.key
  algorithm.decrypt (own.nonce number) (packet.extract header.bytes.size packet.size) header.bytes

/-- The sample begins behind the number, so that it is the same with a mask and without one. -/
theorem sample_behind {first second sealed : Bytes} {offset : Nat} (same : first.size = second.size) (small : second.size ≤ offset + 4) :
    sampleAt (first ++ sealed) offset = sampleAt (second ++ sealed) offset := by
  have behind (front : Bytes) (le : front.size ≤ offset + 4) :
      (front ++ sealed).extract (offset + 4) (offset + 20) = sealed.extract (offset + 4 - front.size) (offset + 20 - front.size) := by
    have none : front.extract (offset + 4) (offset + 20) = .empty := ByteArray.size_eq_zero_iff.mp (by rw [ByteArray.size_extract]; omega)
    rw [ByteArray.extract_append, none, ByteArray.empty_append]
  unfold sampleAt
  rw [behind first (by omega), behind second small, ByteArray.size_append, ByteArray.size_append, same]

/-- What `seal` has found when it gives a packet. -/
theorem seal_parts {own : PacketKeys} {header : Header} {number : Nat} {payload packet : Bytes} (is : own.seal header number payload = some packet) :
    header.number.size = Header.numberSize header.first ∧ ∃ algorithm sealed sample mask, own.suite.aead own.key = some algorithm ∧ algorithm.encrypt (own.nonce number) payload header.bytes = some sealed ∧
      sampleAt (header.bytes ++ sealed) (1 + header.middle.size) = some sample ∧ own.suite.mask own.headerKey sample = some mask ∧ 5 ≤ mask.size ∧ packet = (header.masked mask).bytes ++ sealed := by
  simp only [PacketKeys.seal, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at is
  obtain ⟨_, size, algorithm, isIt, sealed, encrypted, sample, sampled, mask, masked, _, long, made⟩ := is
  refine ⟨?_, algorithm, sealed, sample, mask, isIt, encrypted, sampled, masked, ?_, (Option.some.inj made).symm⟩
  · split at size
    · assumption
    · cases size
  · split at long
    · assumption
    · cases long

/-- spec 069 FR9: what is sealed opens, to the same header and the same frames, for whoever has the keys and finds the whole number (RFC 9001, 5.3; RFC 9001, 5.4). -/
theorem unseal_seal {own : PacketKeys} {header : Header} {number : Nat} {payload packet : Bytes} (is : own.seal header number payload = some packet) :
    own.unmask packet (1 + header.middle.size) = some header ∧ own.unseal header number packet = some payload := by
  obtain ⟨size, algorithm, sealed, sample, mask, isIt, encrypted, sampled, masked, long, made⟩ := seal_parts is
  have number4 : header.number.size ≤ 4 := by
    have : (header.first &&& 3).toNat ≤ 3 := by rw [UInt8.toNat_and]; exact Nat.and_le_right
    rw [size, Header.numberSize]
    omega
  have same : (header.masked mask).bytes.size = header.bytes.size := by
    have : (xor header.number (mask.extract 1 5)).size = header.number.size := by rw [size_xor, ByteArray.size_extract]; omega
    rw [Header.size_bytes, Header.size_bytes]
    show 1 + header.middle.size + (xor header.number (mask.extract 1 5)).size = _
    rw [this]
  have small : header.bytes.size ≤ 1 + header.middle.size + 4 := by rw [Header.size_bytes]; omega
  constructor
  · have again : sampleAt packet (1 + header.middle.size) = some sample := by rw [made, sample_behind same small, sampled]
    simp only [PacketKeys.unmask, again, masked, Option.bind_eq_bind, Option.bind_some, guard, long, ite_true, Option.pure_def]
    rw [made, Header.unmasked_masked header sealed mask size long]
  · have rest : packet.extract header.bytes.size packet.size = sealed := by
      rw [made]
      exact ByteArray.extract_append_eq_right same.symm (by rw [ByteArray.size_append])
    simp only [PacketKeys.unseal, isIt, Option.bind_eq_bind, Option.bind_some, rest]
    exact algorithm.decrypt_encrypt encrypted

/-! ## Retry packets -/



/-- The tag of a Retry packet, for a client whose first Initial packet had this Destination Connection ID (RFC 9001, 5.8): "The Retry Integrity Tag is a 128-bit field that is computed as the output of AEAD_AES_128_GCM used with the following inputs:" the key and the nonce of the version, and

* "* The plaintext, P, is empty" (RFC 9001, 5.8);
* "* The associated data, A, is the contents of the Retry Pseudo-Packet, as illustrated in Figure 8:" (RFC 9001, 5.8), which has the ID with its length in front: "The Retry Pseudo-Packet is not sent over the wire. It is computed by taking the transmitted Retry packet, removing the Retry Integrity Tag, and prepending the two following
  fields:" (RFC 9001, 5.8). It stands there as it went over the network, so with the type of the version.

[RFC 9000: 12.1/4; RFC 9001: 5.4/8; 5.8/7] -/
def retryTag (originalId : Bytes) (packet : RetryPacket) (version : Version := .one) : Option Bytes := do
  let pseudo ← (Protected.RetryPseudoPacket.codec.write {
    original_destination_connection_id := originalId, fixed_bit := packet.fixed_bit, unused := packet.unused, version := packet.version
    destination_connection_id := packet.destination_connection_id, source_connection_id := packet.source_connection_id, retry_token := packet.retry_token }).toOption
  (← Tls13.aesGcm version.retryKey).encrypt version.retryNonce .empty (Version.changeAt pseudo (1 + originalId.size) version.coded)

/-- Whether a Retry packet answers an Initial packet with this ID: "Retry packets (see Section 17.2.5 of [QUIC-TRANSPORT]) carry a Retry Integrity Tag that provides two properties: it allows the discarding of packets that have accidentally been corrupted by the network, and only an entity that observes an Initial packet can send a valid Retry
packet" (RFC 9001, 5.8). [RFC 9000: 12.1/4] -/
def isRetryOf (originalId : Bytes) (packet : RetryPacket) (version : Version := .one) : Bool :=
  retryTag originalId packet version == some packet.retry_integrity_tag

end Net.Quic
