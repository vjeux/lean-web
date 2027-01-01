import Compression.Deflate.Messages
import Compression.Deflate.Search

/-!
# What may be sent as a compressed message (RFC 7692 §7.2.1)

"An endpoint uses the following algorithm to compress a message. 1. Compress all the octets of the payload of the message using
DEFLATE. 2. If the resulting data does not end with an empty DEFLATE block with no compression (the "BTYPE" bits are set to 00),
append an empty DEFLATE block with no compression to the tail end. 3. Remove 4 octets (that are 0x00 0x00 0xff 0xff) from the
tail end. After this step, the last octet of the compressed data contains (possibly part of) the DEFLATE header bits with the
"BTYPE" bits set to 00" (§7.2.1). How the first step is done is a choice (`Compression.Deflate.Compress`), so `Compressed` says
which payloads there are for a message, and `sent_messages_are_read` that every one of them is read as that message.
-/

namespace Compression.Deflate

open Reader Format

/-- The blocks of a message. "When using DEFLATE in the first step above:" (§7.2.1)

* "An endpoint MAY use multiple DEFLATE blocks to compress one message." (§7.2.1) "Two or more DEFLATE blocks may be used in one
  message" (§7.2.3.5).
* "An endpoint MAY use DEFLATE blocks of any type." (§7.2.1) "A DEFLATE block with no compression may be used" (§7.2.3.3).
* "An endpoint MAY use both DEFLATE blocks with the "BFINAL" bit set to 0 and DEFLATE blocks with the "BFINAL" bit set to 1"
  (§7.2.1). "On platforms on which the flush method using an empty DEFLATE block with no compression is not available, implementors
  can choose to flush data using DEFLATE blocks with "BFINAL" set to 1" (§7.2.3.4). -/
inductive MessageBlocks (rules : Rules) (reaches : (length distance : Nat) → Bool) (window : ByteArray) :
    (pos : Nat) → (out : ByteArray) → List Bool → (out' : ByteArray) → Prop where
  | nil {pos out} : MessageBlocks rules reaches window pos out [] out
  | more {pos out bits out₁ bits' out'} : Block rules reaches window pos out false bits out₁ →
    MessageBlocks rules reaches window (pos + bits.length) out₁ bits' out' →
    MessageBlocks rules reaches window pos out (bits ++ bits') out'
  /-- "When any DEFLATE block with the "BFINAL" bit set to 1 doesn't end at a byte boundary, an endpoint MUST add minimal padding
  bits of 0 to make it end at a byte boundary. The next DEFLATE block follows the padded data if any" (§7.2.1). -/
  | last {pos out bits out₁ padding bits' out'} : Block rules reaches window pos out true bits out₁ →
    pos + bits.length + padding = 8 * ((pos + bits.length + 7) / 8) →
    MessageBlocks rules reaches window (pos + bits.length + padding) out₁ bits' out' →
    MessageBlocks rules reaches window pos out (bits ++ List.replicate padding false ++ bits') out'

/-- What a payload may be for a message. "If the "agreed parameters" contain the "client_max_window_bits" extension parameter with
a value of w, the client MUST NOT use an LZ77 sliding window longer than the w-th power of 2 bytes to compress messages to send",
"If the "agreed parameters" contain the "server_max_window_bits" extension parameter with a value of w, the server MUST NOT use an
LZ77 sliding window longer than the w-th power of 2 bytes to compress messages to send", and in any case "An endpoint MUST NOT use
an LZ77 sliding window longer than 32,768 bytes to compress messages to send" (§7.2.1): no copy reaches farther back than the
window of the agreement. "Note that even if the client has included in its offer the "client_max_window_bits" extension parameter
with a value smaller than one in the "agreed parameters", the client MAY use an LZ77 sliding window with any size to compress
messages to send as long as the size conforms to the "agreed parameters". The client-to- server "client_max_window_bits" extension
parameter is just a hint for the server to build an extension negotiation response" (§7.2.1), and "the client MUST use an LZ77
sliding window of a size that conforms the "agreed parameters" to compress messages to send" (§7.2.2).

`first` is what the first step gives, and what stands behind it is the block that ends every message, without its last four
octets. After blocks of which the last one has BFINAL it is there too: "This octet is necessary to allow the payload to be
decompressed in the same manner as messages flushed using DEFLATE blocks with "BFINAL" unset" (§7.2.3.4). A message is a compressed
one whatever its blocks are: "Note that the RSV1 bit is set for this message (only on the first fragment if the message is
fragmented) because the RSV1 bit is set when DEFLATE is applied to the message, including the case when only DEFLATE blocks with no
compression are used" (§7.2.3.3), which is for spec 069's frames. -/
def Compressed (rules : Rules) (agreement : Agreement) (window input payload : ByteArray) : Prop :=
  ∃ (first : List Bool) (last : Bool) (fill : List Bool),
    MessageBlocks rules agreement.reaches window 0 .empty first input ∧
    first.length + Gen.Deflate.headerBits + fill.length = 8 * ((first.length + Gen.Deflate.headerBits + 7) / 8) ∧
    payload = pack (first ++ headerOf last 0 ++ fill)

/-- What one side may send for some messages, one after the other. "If the "agreed parameters" contain the
"client_no_context_takeover" extension parameter, the client MUST start compressing each new message with an empty LZ77 sliding
window. Otherwise, the client MAY take over the LZ77 sliding window used to build the last compressed message." "If the "agreed
parameters" contain the "server_no_context_takeover" extension parameter, the server MUST start compressing each new message with
an empty LZ77 sliding window. Otherwise, the server MAY take over the LZ77 sliding window used to build the last compressed
message" (§7.2.1). Who does not take it over writes no copy from it, which is one of the choices here. "Note that even if the
client has included the "client_no_context_takeover" extension parameter in its offer, the client MAY take over the LZ77 sliding
window used to build the last compressed message if the "agreed parameters" don't contain the "client_no_context_takeover"
extension parameter. The client-to- server "client_no_context_takeover" extension parameter is just a hint for the server to build
an extension negotiation response" (§7.2.1). -/
inductive CompressedAll (rules : Rules) (agreement : Agreement) : (window : ByteArray) → (inputs payloads : List ByteArray) →
    Prop where
  | nil {window} : CompressedAll rules agreement window [] []
  | cons {window input payload inputs payloads} : Compressed rules agreement window input payload →
    CompressedAll rules agreement (agreement.next window input) inputs payloads →
    CompressedAll rules agreement window (input :: inputs) (payload :: payloads)

/-! ## They are read as what was meant -/

variable {rules : Rules} {reaches : (length distance : Nat) → Bool} {window : ByteArray}

/-- An element that is not the last one of a stream is the same in a message. -/
theorem goes_in_message {pos : Nat} {out out' : ByteArray} {s s' : State} {bits : List Bool}
    (h : Goes (formatWithin reaches rules window) pos out s bits out' s') :
    Goes (blocks reaches rules window) pos out s bits out' s' := by
  induction h with
  | here => exact .here
  | step hn _ ih => exact .step (finds_map hn (finds_pure _ _)) ih

theorem MessageBlocks.goes {pos : Nat} {out out' : ByteArray} {bits : List Bool}
    (h : MessageBlocks rules reaches window pos out bits out') :
    Goes (blocks reaches rules window) pos out .header bits out' .header := by
  induction h with
  | nil => exact .here
  | more hb _ ih =>
    obtain ⟨bits₁, out₁, s, bits₂, p, rfl, hg, rfl, hf⟩ := hb.goes
    replace hg := Goes.into (F := written reaches rules window) (G := formatWithin reaches rules window) (fun h => Finds.of_holding h)
      (fun _ => rfl) hg
    replace hf := hf.of_holding
    exact ((goes_in_message hg).trans (.one (finds_map hf (finds_pure _ _)))).trans ih
  | @last pos out bits out₁ padding bits' out' hb hp _ ih =>
    obtain ⟨bits₁, out₁, s, bits₂, p, rfl, hg, rfl, hf⟩ := hb.goes
    replace hg := Goes.into (F := written reaches rules window) (G := formatWithin reaches rules window) (fun h => Finds.of_holding h)
      (fun _ => rfl) hg
    replace hf := hf.of_holding
    have ends : Finds ((blocks reaches rules window).next s out₁) (pos + bits₁.length) (bits₂ ++ List.replicate padding false)
        (.more p .header) := by
      refine finds_bind hf (finds_map (finds_align ?_) (finds_pure _ _))
      rw [List.length_append] at hp
      rw [List.length_replicate, Nat.add_assoc pos, hp]
    have := (goes_in_message hg).trans (.one ends)
    rw [← List.append_assoc] at this
    refine this.trans ?_
    rw [List.length_append, List.length_replicate, ← Nat.add_assoc]
    exact ih

/-- Blocks after each other. -/
theorem MessageBlocks.append {pos : Nat} {out out₁ out' : ByteArray} {bits bits' : List Bool}
    (h : MessageBlocks rules reaches window pos out bits out₁)
    (h' : MessageBlocks rules reaches window (pos + bits.length) out₁ bits' out') :
    MessageBlocks rules reaches window pos out (bits ++ bits') out' := by
  induction h with
  | nil => exact h'
  | more hb _ ih =>
    rw [List.length_append, ← Nat.add_assoc] at h'
    rw [List.append_assoc]
    exact .more hb (ih h')
  | last hb hp _ ih =>
    rw [List.length_append, List.length_append, List.length_replicate, ← Nat.add_assoc, ← Nat.add_assoc] at h'
    rw [List.append_assoc]
    exact .last hb hp (ih h')

/-- The bits of LEN and NLEN of a block without any bytes are the four octets. -/
theorem tail_bits : pack (numberBits 32 (0 + 2 ^ 16 * (65535 - 0))) = tail := by decide +kernel

/-- spec 062 FR3, FR12: every payload that may be sent for a message is read as that message. -/
theorem compressed_messages_decode {agreement : Agreement} {input payload : ByteArray}
    (h : Compressed rules agreement window input payload) :
    message payload {} rules agreement window = ⟨input, payload.size + 4, .done⟩ := by
  obtain ⟨first, last, fill, hb, hf, rfl⟩ := h
  have h3 : Gen.Deflate.headerBits = 3 := rfl
  have length : (first ++ headerOf last 0 ++ fill).length = 8 * ((first.length + Gen.Deflate.headerBits + 7) / 8) := by
    rw [List.length_append, List.length_append, headerOf, numberBits_length, hf]
  -- With the four octets the last block is whole.
  have whole : pack (first ++ headerOf last 0 ++ fill) ++ tail =
      pack (first ++ headerOf last 0 ++ fill ++ numberBits 32 (0 + 2 ^ 16 * (65535 - 0))) := by
    rw [pack_append (a := first ++ headerOf last 0 ++ fill) (by omega), tail_bits]
  have empty : Block rules agreement.reaches window (0 + first.length) input last
      (headerOf last 0 ++ fill ++ numberBits 32 (0 + 2 ^ 16 * (65535 - 0)) ++ bytesBits .empty) (input ++ .empty) :=
    .stored (bytes := .empty) (by decide) (by rw [Nat.zero_add]; exact hf)
  rw [show bytesBits .empty = [] from rfl, List.append_nil, ByteArray.append_empty] at empty
  have all : MessageBlocks rules agreement.reaches window 0 .empty
      (first ++ headerOf last 0 ++ fill ++ numberBits 32 (0 + 2 ^ 16 * (65535 - 0))) input := by
    have ends : MessageBlocks rules agreement.reaches window (0 + first.length) input
        (headerOf last 0 ++ fill ++ numberBits 32 (0 + 2 ^ 16 * (65535 - 0))) input := by
      cases last with
      | false => have := MessageBlocks.more empty .nil; rwa [List.append_nil] at this
      | true =>
        have := MessageBlocks.last (padding := 0) empty (by
          rw [List.length_append, List.length_append, headerOf, numberBits_length, numberBits_length]; omega) .nil
        rwa [List.append_nil, List.replicate_zero, List.append_nil] at this
    have := hb.append ends
    simp only [← List.append_assoc] at this
    exact this
  have size : (first ++ headerOf last 0 ++ fill ++ numberBits 32 (0 + 2 ^ 16 * (65535 - 0))).length % 8 = 0 := by
    rw [List.length_append, length, numberBits_length]; omega
  unfold message
  rw [whole, decodeAll_of_goes (lawful_blocks agreement.reaches rules window) all.goes rfl (by
    rw [List.length_append, numberBits_length]; omega) size ?_]
  · congr 1
    rw [pack_append (a := first ++ headerOf last 0 ++ fill) (by omega), tail_bits, ByteArray.size_append]
    rfl
  · show Reader.bind _ _ _ _ = _
    unfold Reader.bind
    have : (nextWithin agreement.reaches rules window 0 .header input) (pack (first ++ headerOf last 0 ++ fill ++
        numberBits 32 (0 + 2 ^ 16 * (65535 - 0)))) (8 * (pack (first ++ headerOf last 0 ++ fill ++
        numberBits 32 (0 + 2 ^ 16 * (65535 - 0)))).size) = .needsInput := by
      show Reader.bind (number Gen.Deflate.headerBits) _ _ _ = _
      unfold Reader.bind number
      rw [ite_eq_right (by omega)]
    rw [this]

/-- spec 062 FR3, FR12: whatever one side sends for some messages, the other side reads these messages. -/
theorem sent_messages_are_read {agreement : Agreement} {inputs payloads : List ByteArray}
    (h : CompressedAll rules agreement window inputs payloads) :
    (messages {} rules agreement window payloads).map (fun d => (d.output, d.ended)) = inputs.map (·, .done) := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [messages_cons, compressed_messages_decode h]
    exact congrArg _ ih

/-- The payload for the bits that the first step gives, with the block that the second step appends. There may be none before it:
"Suppose that an endpoint is sending data of unknown size. The endpoint may encounter the end-of-data signal from the data source
when its buffer for uncompressed data is empty. In such a case, the endpoint just needs to send the last fragment with the FIN bit
set to 1 and the payload set to the DEFLATE block(s), which contains 0 bytes of data. If the compression library being used doesn't
generate any data when its buffer is empty, an empty uncompressed DEFLATE block can be built and used for this purpose as follows:"
(§7.2.3.6) the octet 0, which is `payloadOf []`. -/
def payloadOf (first : List Bool) : ByteArray := pack (first ++ headerOf false 0)

/-- spec 062 FR3, FR12: that is one of the payloads that there are. -/
theorem compressed_payloadOf {agreement : Agreement} {first : List Bool} {input : ByteArray}
    (h : MessageBlocks rules agreement.reaches window 0 .empty first input) :
    Compressed rules agreement window input (payloadOf first) := by
  have h3 : Gen.Deflate.headerBits = 3 := rfl
  refine ⟨first, false, List.replicate (8 * ((first.length + Gen.Deflate.headerBits + 7) / 8) - (first.length +
    Gen.Deflate.headerBits)) false, h, by rw [List.length_replicate]; omega, ?_⟩
  unfold payloadOf
  rw [pack_zeros _ _ (by rw [List.length_append, headerOf, numberBits_length]; omega)]

/-- The bits of a message in one block with the fixed codes, whose copies are what the algorithm of RFC 1951 §4 finds in the message itself:
no copy leaves the window that was agreed on. -/
def Agreement.blockOf (a : Agreement) (effort : Effort) (input : ByteArray) : List Bool :=
  headerOf false 1 ++ (search a.reaches effort input input.size 0 {}).flatMap fixedBits ++ fixedLiteralBits Gen.Deflate.endOfBlock

/-- A payload for a message, with that block. "Otherwise, the client MAY take over the LZ77 sliding window used to build the last compressed
message." (§7.2.1) This compressor does not: its messages are read whatever the agreement says of takeover. -/
def Agreement.compress (a : Agreement) (input : ByteArray)
    (effort : Effort := { chain := 32, lazy := 16, good := 8, insert := 258 }) : ByteArray :=
  payloadOf (a.blockOf effort input)

/-- spec 062 FR3, FR12: that is one of the payloads that there are for the message, after any window. -/
theorem compressed_compress (rules : Rules) (a : Agreement) (effort : Effort) (window input : ByteArray) :
    Compressed rules a window input (a.compress input effort) := by
  have block : Block rules a.reaches window 0 .empty false (a.blockOf effort input) input := searched_block rules _ effort window input 0 false
  generalize hb : a.blockOf effort input = bits at block
  have more : MessageBlocks rules a.reaches window 0 .empty (bits ++ []) input := .more block .nil
  rw [List.append_nil] at more
  have := compressed_payloadOf more
  rw [← hb] at this
  exact this

/-- spec 062 FR4, FR12: messages that are compressed one by one are read as what was meant, by whoever keeps the window and by whoever forgets
it. -/
theorem compress_is_read (rules : Rules) (a : Agreement) (effort : Effort) (inputs : List ByteArray) (window : ByteArray) :
    (messages {} rules a window (inputs.map (a.compress · effort))).map (fun d => (d.output, d.ended)) = inputs.map (·, .done) := by
  have : CompressedAll rules a window inputs (inputs.map (a.compress · effort)) := by
    induction inputs generalizing window with
    | nil => exact .nil
    | cons input inputs ih => exact .cons (compressed_compress rules a effort window input) (ih _)
  exact sent_messages_are_read this

/-! ## Notes for implementations (§7.3) -/

/-- The bits of a block without bytes, from a place on: "On most common software development platforms, the DEFLATE compression library
provides a method for aligning compressed data to byte boundaries using an empty DEFLATE block with no compression. For example, zlib
[zlib] does this when "Z_SYNC_FLUSH" is passed to the deflate function" (§7.3). -/
def alignment (pos : Nat) : List Bool :=
  let head := pos + Gen.Deflate.headerBits
  headerOf false 0 ++ List.replicate (8 * ((head + 7) / 8) - head) false ++ numberBits 32 (2 ^ 16 * 65535)

/-- spec 062 FR3, FR12: that is a block which adds nothing, and ends where a byte does, wherever it begins. -/
theorem alignment_aligns (rules : Rules) (reaches : (length distance : Nat) → Bool) (window out : ByteArray) (pos : Nat) :
    Block rules reaches window pos out false (alignment pos) out ∧ (pos + (alignment pos).length) % 8 = 0 := by
  have h3 : Gen.Deflate.headerBits = 3 := rfl
  constructor
  · have := Block.stored (rules := rules) (reaches := reaches) (history := window) (pos := pos) (out := out) (last := false)
      (bytes := .empty) (fill := List.replicate (8 * ((pos + 3 + 7) / 8) - (pos + 3)) false) (by decide)
      (by rw [List.length_replicate, h3]; omega)
    rw [show bytesBits .empty = [] from rfl, List.append_nil, ByteArray.append_empty] at this
    exact this
  · unfold alignment
    dsimp only
    rw [List.length_append, List.length_append, headerOf, numberBits_length, numberBits_length, List.length_replicate, h3]
    omega

/-- spec 062 FR12: without its last four octets what is written up to such a block is the payload that `payloadOf` gives: the second and
the third step of §7.2.1 are done by who flushes and takes them off. -/
theorem aligned_payload (first : List Bool) : pack (first ++ alignment first.length) = payloadOf first ++ tail := by
  have h3 : Gen.Deflate.headerBits = 3 := rfl
  have length : (first ++ headerOf false 0).length = first.length + 3 := by rw [List.length_append, headerOf, numberBits_length, h3]
  unfold alignment payloadOf
  dsimp only
  rw [h3, ← List.append_assoc, ← List.append_assoc, pack_append (by rw [List.length_append, length, List.length_replicate]; omega),
    pack_zeros _ _ (by rw [length]; omega)]
  exact congrArg _ tail_bits

/-- Whether an agreement has a window of the size that is recommended: "To obtain a useful compression ratio, an LZ77 sliding window size of
1,024 or more is RECOMMENDED" (§7.3).

Whether a message is compressed at all is a choice too: "If a side disallows context takeover, its endpoint can easily figure out whether or
not a certain message will be shorter if compressed. Otherwise, it's not easy to know whether future messages will benefit from having a
certain message compressed. Implementors may employ some heuristics to determine this" (§7.3). -/
def Agreement.isRecommended (a : Agreement) : Bool := Gen.Deflate.Messages.recommendedWindow ≤ a.window

/-- spec 062 FR12: these are the ones with a value of 10 or more. -/
theorem recommended_iff (a : Agreement) : a.isRecommended = true ↔ 10 ≤ a.windowBits := by
  unfold Agreement.isRecommended Agreement.window
  rw [decide_eq_true_eq, show Gen.Deflate.Messages.recommendedWindow = 2 ^ 10 from rfl]
  exact Nat.pow_le_pow_iff_right (by decide)

end Compression.Deflate
