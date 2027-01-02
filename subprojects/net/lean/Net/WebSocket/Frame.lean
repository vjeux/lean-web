import Net.Wire.Bits

/-!
# Frames of WebSocket

"In the WebSocket Protocol, data is transmitted using a sequence of frames" (RFC 6455, 5.1). Here is how one is written and read
(RFC 6455, 5.2): a head of two bytes, the rest of a length that is longer, the key of a masked frame, and the payload. The head is
a codec, so what is written is read back, and no other bytes are read as it; `Frame.read` takes one from the front of what is there.
-/

namespace Net.WebSocket

/-- The opcode of a frame: "Defines the interpretation of the "Payload data"" (RFC 6455, 5.2). The ones that are missing here are
reserved: 3 to 7 "for further non-control frames" and 11 to 15 "for further control frames". [RFC 6455: 5.2/15 to 17, 19 to 26, 65 to 68;
5.5/2, 3; 5.6/2, 3; 5.5.1/1; 5.5.2/1; 5.5.3/1] -/
inductive Opcode where
  | continuation | text | binary | close | ping | pong
deriving DecidableEq, Repr

/-- Its four bits. -/
def Opcode.number : Opcode → Nat
  | .continuation => 0
  | .text => 1
  | .binary => 2
  | .close => 8
  | .ping => 9
  | .pong => 10

def Opcode.of? (n : Nat) : Option Opcode :=
  [Opcode.continuation, .text, .binary, .close, .ping, .pong].find? (·.number = n)

/-- "Control frames are identified by opcodes where the most significant bit of the opcode is 1" (RFC 6455, 5.5), and "[d]ata frames
(e.g., non-control frames) are identified by opcodes where the most significant bit of the opcode is 0" (RFC 6455, 5.6).
[RFC 6455: 5.5/1; 5.6/1] -/
def Opcode.isControl (own : Opcode) : Bool := 8 ≤ own.number

/-- The first two bytes of a frame, and what belongs to them: `FIN`, the three reserved bits, the opcode, whether the payload is masked,
how long it is, and the key.

"FIN: 1 bit Indicates that this is the final fragment in a message. The first fragment MAY also be the final fragment" (RFC 6455, 5.2).
[RFC 6455: 5.2/7 to 12, 27, 28, 31, 39, 40, 60 to 64, 69 to 73] -/
structure Head where
  isFinal : Bool
  rsv1 : Bool := false
  rsv2 : Bool := false
  rsv3 : Bool := false
  opcode : Nat
  /-- "The payload length is the length of the "Extension data" + the length of the "Application data"" (RFC 6455, 5.2), without the key:
  the length "does NOT include the length of the masking key" (RFC 6455, 5.3). [RFC 6455: 5.2/32, 37; 5.3/14, 15] -/
  length : Nat
  /-- The four bytes of the key, for a frame that is masked. "This field is present if the mask bit is set to 1 and is absent if the mask
  bit is set to 0" (RFC 6455, 5.2). [RFC 6455: 5.2/29, 41; 5.3/1, 2] -/
  mask : Option Bytes := none
deriving DecidableEq, Repr

/-- The two bytes: FIN, RSV1 to RSV3, the opcode, MASK, and seven bits of the length. -/
private def first : Codec (Bool × Bool × Bool × Bool × Nat × Bool × Nat) :=
  (Bits.flag.and <| Bits.flag.and <| Bits.flag.and <| Bits.flag.and <| (Bits.number 4).and <| Bits.flag.and (Bits.number 7)).on (Codec.number 2)

/-- The length behind seven bits of it: "if 0-125, that is the payload length. If 126, the following 2 bytes interpreted as a 16-bit
unsigned integer are the payload length. If 127, the following 8 bytes interpreted as a 64-bit unsigned integer (the most significant bit
MUST be 0) are the payload length. Multibyte length quantities are expressed in network byte order. Note that in all cases, the minimal
number of bytes MUST be used to encode the length" (RFC 6455, 5.2). [RFC 6455: 5.2/31 to 36, 70 to 72] -/
private def rest (short : Nat) : Codec (Option Nat) :=
  if short < 126 then Codec.when false (Codec.number 2)
  else if short = 126 then Codec.when true ((Codec.number 2).only (126 ≤ ·) .value)
  else Codec.when true ((Codec.number 8).only (fun n => 2 ^ 16 ≤ n && n < 2 ^ 63) .value)

/-- The seven bits for a length, and what stands behind them. -/
private def split (length : Nat) : Nat × Option Nat :=
  if length < 126 then (length, none) else if length < 2 ^ 16 then (126, some length) else (127, some length)

/-- How a head is written. -/
def Head.codec : Codec Head :=
  ((first.called "the first two bytes").and fun (_, _, _, _, _, isMasked, short) =>
    ((rest short).called "the length").and fun _ => (Codec.when isMasked (Codec.bytes 4)).called "the masking key").without
    (fun ((isFinal, rsv1, rsv2, rsv3, opcode, _, short), long, mask) =>
      { isFinal, rsv1, rsv2, rsv3, opcode, length := long.getD short, mask })
    (fun own => let (short, long) := split own.length
      ((own.isFinal, own.rsv1, own.rsv2, own.rsv3, own.opcode, own.mask.isSome, short), long, own.mask))
    (fun ((_, _, _, _, _, isMasked, short), long, _) => (isMasked, short, long))
    (fun ((isFinal, rsv1, rsv2, rsv3, opcode, isMasked, short), long, mask) h => by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨⟨trivial, trivial, trivial, trivial, trivial, h.1, h.2.1⟩, h.2.2, trivial⟩)
    (fun own => by
      obtain ⟨isFinal, rsv1, rsv2, rsv3, opcode, length, mask⟩ := own
      simp only [split]
      split
      · rfl
      · split <;> rfl)

/-- Masked data from data, and data from masked data: "Octet i of the transformed data ("transformed-octet-i") is the XOR of octet i of the
original data ("original-octet-i") with octet at index i modulo 4 of the masking key ("masking-key-octet-j")", and "[t]he same algorithm
applies regardless of the direction of the translation" (RFC 6455, 5.3). "The masking does not affect the length of the "Payload data"."
[RFC 6455: 5.3/3, 9 to 13] -/
def masked (key data : Bytes) : Bytes :=
  ⟨data.data.mapIdx fun i b => b ^^^ key[i % 4]!⟩

/-- A frame: its head without what follows from the rest, and its payload without the mask. `mask` is the key that it was sent with. -/
structure Frame where
  isFinal : Bool := true
  rsv1 : Bool := false
  rsv2 : Bool := false
  rsv3 : Bool := false
  opcode : Nat
  /-- "The "Payload data" is defined as "Extension data" concatenated with "Application data"" (RFC 6455, 5.2). How long the first is,
  the extension says: "The "Extension data" is 0 bytes unless an extension has been negotiated" (RFC 6455, 5.2).
  [RFC 6455: 5.2/43 to 46, 48 to 51, 74 to 78] -/
  payload : Bytes := .empty
  mask : Option Bytes := none
deriving DecidableEq, Repr

/-- Its bytes. None for one that cannot be written: an opcode of more than four bits, a key of another length than four, or a payload whose
length has more than 63 bits. The frames that the text shows are written so, and read by `Frame.read`. [RFC 6455: 5.7/1 to 14] -/
def Frame.write? (own : Frame) : Option Bytes :=
  let head : Head := { own with length := own.payload.size }
  match Head.codec.write head with
  | .ok bytes => some (bytes ++ own.mask.elim own.payload (masked · own.payload))
  | .error _ => none

/-- What is at the beginning of some bytes. -/
inductive Read where
  /-- The frame is not all there; its head, where that is. -/
  | more (head : Option Head)
  /-- No frame begins so: a length that is not in its shortest form, or one whose first bit is set. -/
  | wrong
  | frame (own : Frame) (rest : Bytes)
deriving DecidableEq, Repr

/-- The first frame of some bytes, and those behind it. A head that is wrong is found as soon as it is there, before its payload.
[RFC 6455: 5.7/1 to 14] -/
def Frame.read (bytes : Bytes) : Read :=
  match Head.codec.read bytes 0 with
  | .error fault => if fault.wrong matches .short then .more none else .wrong
  | .ok (head, pos) =>
    if bytes.size < pos + head.length then .more (some head)
    else
      let payload := bytes.extract pos (pos + head.length)
      .frame { head with payload := head.mask.elim payload (masked · payload) } (bytes.extract (pos + head.length) bytes.size)

/-! ## What is written is read back -/

theorem masked_size (key data : Bytes) : (masked key data).size = data.size :=
  Array.size_mapIdx

/-- What was masked is there again when it is masked once more. -/
theorem masked_masked (key data : Bytes) : masked key (masked key data) = data := by
  apply ByteArray.ext
  apply Array.ext
  · simp [masked]
  · intro i _ _
    simp [masked, UInt8.xor_assoc]

/-- spec 069 FR2, FR14: a frame that somebody writes is the one that is read, whatever bytes stand behind it. -/
theorem read_write {own : Frame} {bytes : Bytes} (h : own.write? = some bytes) (after : Bytes) :
    Frame.read (bytes ++ after) = .frame own after := by
  unfold Frame.write? at h
  simp only at h
  split at h
  · rename_i head wrote
    cases h
    have read := Head.codec.read_write wrote .empty ((own.mask.elim own.payload (masked · own.payload)) ++ after)
    rw [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add] at read
    have size : (own.mask.elim own.payload (masked · own.payload)).size = own.payload.size := by
      cases own.mask with
      | none => rfl
      | some key => exact masked_size key own.payload
    have again : ∀ body : Bytes, body = own.mask.elim own.payload (masked · own.payload) →
        own.mask.elim body (masked · body) = own.payload := by
      intro body h
      subst h
      cases own.mask with
      | none => rfl
      | some key => exact masked_masked key own.payload
    unfold Frame.read
    rw [ByteArray.append_assoc, read]
    simp only [ByteArray.size_append, size]
    rw [ite_eq_right (by omega)]
    congr 1
    · have : (head ++ (own.mask.elim own.payload (masked · own.payload) ++ after)).extract head.size (head.size + own.payload.size) =
          own.mask.elim own.payload (masked · own.payload) := by
        rw [← size, ← ByteArray.append_assoc]
        exact extract_middle ..
      simp only [this, again _ rfl]
    · rw [← ByteArray.append_assoc, show head.size + own.payload.size = (head ++ own.mask.elim own.payload (masked · own.payload)).size by
        rw [ByteArray.size_append, size]]
      have := extract_middle (head ++ own.mask.elim own.payload (masked · own.payload)) after .empty
      rw [ByteArray.append_empty, ← ByteArray.size_append] at this
      simpa only [ByteArray.size_append, Nat.add_assoc, size] using this
  · cases h

end Net.WebSocket
