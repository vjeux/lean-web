import Compression.Allowed
import Compression.Zstd.Laws

/-!
# What a compressor may write in Zstandard (RFC 8878 §3)

"Unless otherwise indicated below, a compliant compressor must produce data sets that conform to the specifications presented
here. However, it does not need to support all options" (§3): `Compresses` holds between an input and the bits of a frame for it,
made of any elements that this library reads as such, and of what the text asks of compressors alone. Which of these frames one
writes is its choice, and so is what it supports.
-/

namespace Compression.Zstd

open Reader Format

/-! ## What the text asks of compressors alone -/

/-- The codes of `count` sequences: that of each literals length, of each offset and of each match length (`runSequences`). -/
def codesFrom (t : Tables) (stream : ByteArray) : (count pos : Nat) → States → List (Nat × Nat × Nat)
  | 0, _, _ => []
  | count + 1, pos, s =>
    let l := t.literalsLengths.cells[s.literalsLength]!
    let o := t.offsets.cells[s.offset]!
    let m := t.matchLengths.cells[s.matchLength]!
    let extra := o.symbol + Gen.Zstd.matchLengthCodes[m.symbol]!.2 + Gen.Zstd.literalsLengthCodes[l.symbol]!.2
    (l.symbol, o.symbol, m.symbol) :: match updateStates l o m stream (pos - extra) with
      | some (s, pos) => codesFrom t stream count pos s
      | none => []

/-- Whether a block has a use for each table that it describes: "This mode must not be used when only one symbol is present; RLE_Mode
should be used instead (although any other mode will work)" (§3.1.1.3.2.1). So when a symbol type has FSE_Compressed_Mode, two of the
sequences have different codes of that type. A decoder sees only that the table has two symbols (`Rules.symbols`). -/
def tablesAreNeeded (c : Context) (before : Entropy) (block : ByteArray) : Bool :=
  let needed : Except Error Bool := do
    let literals ← literalsSection c.rules c.most c.room before.tree block
    let some header ← readSequencesHeader c.rules block literals.used before.tables | return true
    let modes := block[(← readCount block literals.used).2]!.toNat
    let stream := block.extract header.start block.size
    let some last := lastBit? stream | return true
    let some (states, pos) := readStates header.tables stream last | return true
    let codes := codesFrom header.tables stream header.count pos states
    let isNeeded (field : Field) (codes : List Nat) : Bool :=
      Gen.Zstd.CompressionMode.of (field.of modes) ≠ .fse_Compressed_Mode || codes.any (· ≠ codes.headD 0)
    return isNeeded Gen.Zstd.Literal_Lengths_Mode (codes.map (·.1)) && isNeeded Gen.Zstd.Offsets_Mode (codes.map (·.2.1)) &&
      isNeeded Gen.Zstd.Match_Lengths_Mode (codes.map (·.2.2))
  -- What is no block is refused by the decoder.
  needed.toOption.getD true

/-- Whether a compressor may write an element of a frame with these bits. Two things are for compressors alone, which a decompressor takes
all the same: the bit of Frame_Header_Descriptor that has no meaning yet, "An encoder compliant with this specification must set this bit
to zero" (§3.1.1.1.1.3), and `tablesAreNeeded`. -/
def isWritable (rules : Rules) (dictionary : Dictionary) : State → (out : ByteArray) → (bits : List Bool) → Bool
  | .start, _, bits =>
    -- The descriptor is the byte after the magic number of a Zstandard frame.
    bytesFrom (pack bits) 0 Gen.Zstd.magicBytes ≠ Gen.Zstd.Magic_Number ||
      Gen.Zstd.unused.of (bytesFrom (pack bits) Gen.Zstd.magicBytes 1) = 0
  | .compressed f e _ _, out, bits => tablesAreNeeded (f.context rules dictionary e.history out) e (pack bits)
  | _, _, _ => true

/-- The frames that a compressor may write, as a format of their own. -/
def written (rules : Rules) (dictionary : Dictionary) : Format State Error :=
  (format rules dictionary).holding (isWritable rules dictionary) .distribution

/-- What a compressor may write for an input as one frame. What the text has is this with `Rules.standard`: what the decoder takes, and of
that only `written`. `CompressesInPublic` asks for one thing more.

These are recommendations. "If the compressed block is larger than the uncompressed one, sending the uncompressed block (i.e., a
Raw_Block) is recommended instead" (§3.1.1.2.4): `store` sends nothing else, and says how large a frame gets at most then. For data
with the media type of §7.1: "To ensure compatibility with the future specification of use of dictionaries with zstd payloads,
especially with MIME, content encoded with the media type registered here should not use a dictionary. The exception to this
requirement might be a private dictionary negotiation, suggested above, which is not part of this specification" (§6), so
`dictionary` is `.none` for it.

And these are rules for who uses a compressor: "Any data-compression method involves the reduction of redundancy in the data.
Zstandard is no exception, and the usual precautions apply. One should never compress a message whose content must remain secret
with a message generated by a third party. Such a compression can be used to guess the content of the secret message through
analysis of entropy reduction. This was demonstrated in the Compression Ratio Info-leak Made Easy (CRIME) attack [CRIME], for
example" (§8). "Compression can be optimized by training a dictionary on a variety of related content payloads" (§8). -/
def Compresses (rules : Rules) (dictionary : Dictionary) (input : ByteArray) (bits : List Bool) : Prop :=
  (written rules dictionary).Elements input bits

/-- Dictionary_ID of the frame that some bytes begin with, which is 0 when the frame has none (§3.1.1.1.3). -/
def dictionaryIdOf? (data : ByteArray) : Option Nat :=
  match (do if ← readMagic then return some (← readFrameHeader).dictionary else return none : Reader Error (Option Nat)) data 0 with
  | .ok id _ => id
  | _ => none

/-- What a compressor may write as a frame that anybody can get: "for public distribution of compressed frames, the following ranges are
reserved and shall not be used" (§5), which `isReservedId` has. No identifier is registered, so there is no exception. -/
structure CompressesInPublic (rules : Rules) (dictionary : Dictionary) (input : ByteArray) (bits : List Bool) : Prop where
  compresses : Compresses rules dictionary input bits
  isFree : ∀ id, dictionaryIdOf? (pack bits) = some id → id = 0 ∨ isReservedId id = false

/-- Whether a frame names no dictionary with a reserved identifier. -/
def isForThePublic (frame : ByteArray) : Bool := (dictionaryIdOf? frame).all fun id => id = 0 || !isReservedId id

/-- What a compressor may write as a file: "Zstandard compressed data is made up of one or more frames" (§3.1). A skippable frame is one,
and gives nothing. -/
def CompressesFile (rules : Rules) (dictionary : Dictionary) : (input data : ByteArray) → Prop :=
  InSeries fun input frame => ∃ bits, Compresses rules dictionary input bits ∧ frame = pack bits

/-- Such a file, none of whose frames asks for a window of more than `n` bytes. -/
def CompressesWithin (rules : Rules) (dictionary : Dictionary) (n : Nat) : (input data : ByteArray) → Prop :=
  InSeries fun input frame => ∃ bits, Compresses rules dictionary input bits ∧ (format rules dictionary).asked (pack bits) ≤ n ∧
    frame = pack bits

/-- What a compressor may write for a body with the content coding `Gen.Zstd.coding`, so that every decoder can read it: "and
encoders MUST NOT generate frames requiring a Window_Size larger than 8 MB (see Section 5.1)" (RFC 9659 §3): no frame asks for a
larger window than `codingLimits` has. -/
def CompressesForCoding (rules : Rules) : (input body : ByteArray) → Prop := CompressesWithin rules .none Gen.Zstd.mostCodingWindow

variable {rules : Rules} {dictionary : Dictionary}

/-- spec 062 FR3, FR4: whatever a compressor writes for an input decodes to it, and uses all that it wrote. -/
theorem compressed_frames_decode {input : ByteArray} {bits : List Bool} (h : Compresses rules dictionary input bits) :
    decode (pack bits) {} rules dictionary = ⟨input, (pack bits).size, .done⟩ :=
  h.of_holding.allows (lawful rules dictionary)

theorem lawful_written : (written rules dictionary).Lawful where
  steady s out := (steady_holding (moves_next rules dictionary s out).1 _ _).settled
  budget hp h := (lawful rules dictionary).budget hp (holding_ok.1 h).1

/-- spec 062 FR3: and `written` takes it, so whether some bytes are such a frame can be tried. -/
theorem compressed_frames_are_written {input : ByteArray} {bits : List Bool} (h : Compresses rules dictionary input bits) :
    (written rules dictionary).decode (pack bits) = ⟨input, (pack bits).size, .done⟩ := h.allows lawful_written

/-- spec 062 FR3: and it takes no others, so some bytes are a frame that a compressor may write for an input exactly when `written` decodes them to it. -/
theorem written_iff_compresses {input frame : ByteArray} :
    (written rules dictionary).decode frame = ⟨input, frame.size, .done⟩ ↔ ∃ bits, Compresses rules dictionary input bits ∧ frame = pack bits :=
  allows_iff_pack lawful_written (fun s out => steady_holding (moves_next rules dictionary s out).1 _ _)
    fun s out _ _ _ _ h => whole_next rules dictionary s out _ _ _ _ (holding_ok.1 h).1

/-- spec 062 FR3, FR9: the same for frames that anybody can get. -/
theorem written_iff_compresses_in_public {input frame : ByteArray} :
    (written rules dictionary).decode frame = ⟨input, frame.size, .done⟩ ∧ isForThePublic frame = true ↔ ∃ bits, CompressesInPublic rules dictionary input bits ∧ frame = pack bits := by
  have free (frame : ByteArray) : isForThePublic frame = true ↔ ∀ id, dictionaryIdOf? frame = some id → id = 0 ∨ isReservedId id = false := by
    unfold isForThePublic
    cases dictionaryIdOf? frame with
    | none => simp
    | some id => simp
  rw [written_iff_compresses, free]
  constructor
  · rintro ⟨⟨bits, h, rfl⟩, hf⟩
    exact ⟨bits, ⟨h, hf⟩, rfl⟩
  · rintro ⟨bits, ⟨h, hf⟩, rfl⟩
    exact ⟨⟨bits, h, rfl⟩, hf⟩

/-- spec 062 FR3: and there are no other frames for it, but for what is asked of compressors alone. -/
theorem frames_are_compressed {input stream : ByteArray} :
    decode stream {} rules dictionary = ⟨input, stream.size, .done⟩ ↔
      ∃ bits, (format rules dictionary).Elements input bits ∧ HasBits stream 0 bits ∧ stream.size = (bits.length + 7) / 8 :=
  allows_iff (lawful rules dictionary) fun s out => (moves_next rules dictionary s out).1

/-- spec 062 FR3, FR4: a file of such frames decodes to all of its input. -/
theorem compressed_files_decode {input data : ByteArray} (h : CompressesFile rules dictionary input data) :
    decodeFrames data {} rules dictionary = ⟨input, data.size, .done⟩ :=
  (h.decodes (lawful rules dictionary) (lawful_frames rules dictionary) (repeats rules dictionary)
    fun ⟨_, h, hb⟩ => hb ▸ compressed_frames_decode h).1

/-- spec 062 FR2, FR3, FR4: with a limit of the window that none of its frames goes over, it decodes to its input all the same. -/
theorem compressed_within_decodes {n : Nat} {input data : ByteArray} (h : CompressesWithin rules dictionary n input data) :
    decodeFrames data { window := some n } rules dictionary = ⟨input, data.size, .done⟩ := by
  have all := (h.decodes (lawful rules dictionary) (lawful_frames rules dictionary) (repeats rules dictionary)
    fun ⟨_, h, _, hb⟩ => hb ▸ compressed_frames_decode h).1
  have obeys := zstd_files_obey { window := some n } rules dictionary
  refine (obeys.same (data := data) fun l hl => ?_).symm.trans all
  cases l with
  | output => exact nomatch (obeys.output hl).1
  | ratio => obtain ⟨_, hr, _⟩ := obeys.ratio hl; cases hr
  | window =>
    obtain ⟨_, hn, ha⟩ := obeys.window.1 hl
    cases hn
    exact h.asks (lawful rules dictionary) (repeats rules dictionary)
      (fun ⟨_, h, hw, hb⟩ => hb ▸ ⟨compressed_frames_decode h, hw⟩) ha

/-- spec 062 FR3, FR4: whatever a compressor may write for a body with the content coding `zstd` is read by every decoder that has
the window which they all have to have. -/
theorem compressed_bodies_decode {input body : ByteArray} (h : CompressesForCoding rules input body) :
    decodeFrames body codingLimits rules = ⟨input, body.size, .done⟩ := compressed_within_decodes h

/-! ## A compressor that only stores -/

/-- Block_Header of a Raw_Block. -/
def rawHeader (isLast : Bool) (size : Nat) : List Bool := numberBits 24 (isLast.toNat + 2 ^ 3 * size)

/-- The bits of a frame up to its first block: the magic number, a Frame_Header_Descriptor of zeros, by which there is no size, no
checksum and no Dictionary_ID, and a Window_Descriptor for 128 KB, which is as much as a block can have. -/
def storedHead : List Bool := numberBits 32 Gen.Zstd.Magic_Number ++ (numberBits 8 0 ++ numberBits 8 56)

/-- The bits of Raw_Blocks for an input, each with as many bytes as one can have but the last of them, and none of them the last
block of the frame. -/
def storeBits : (blocks : Nat) → (input : ByteArray) → List Bool
  | 0, _ => []
  | n + 1, input =>
    let one := input.extract 0 131072
    rawHeader false one.size ++ bytesBits one ++ storeBits n (input.extract 131072 input.size)

/-- The bits of a frame that stores an input, with an empty block at the end. -/
def storedBits (input : ByteArray) : List Bool :=
  storedHead ++ storeBits ((input.size + 131071) / 131072) input ++ rawHeader true 0

/-- The frame that stores an input. -/
def store (input : ByteArray) : ByteArray := pack (storedBits input)

/-- What the header of the frame says. -/
def storedFrame : Frame := ⟨{ window := 131072, size := none, dictionary := 0, hasChecksum := false }, 0⟩

theorem finds_magic (pos : Nat) : Finds readMagic pos (numberBits 32 Gen.Zstd.Magic_Number) true := by
  have parts : numberBits 32 Gen.Zstd.Magic_Number =
      numberBits 8 0x28 ++ (numberBits 8 0xB5 ++ (numberBits 8 0x2F ++ numberBits 8 0xFD)) := by decide +kernel
  -- What a byte of the number leaves possible.
  have byte (i b : Nat) (possible : Bool × Bool) (hb : b < 2 ^ 8) (pos : Nat) {is1 is2 : Bool}
      (h1 : (possible.1 && b = Gen.Zstd.Magic_Number / 256 ^ i % 256) = is1)
      (h2 : (possible.2 && b / (if i = 0 then 16 else 1) = Gen.Zstd.skippableMagic / 256 ^ i % 256 / (if i = 0 then 16 else 1)) = is2)
      (h : is1 = true) : Finds (magicByte i possible) pos (numberBits 8 b) (is1, is2) := by
    unfold magicByte
    refine finds_map (finds_number hb pos) ?_
    dsimp only
    rw [h1, h2, h]
    exact finds_pure _ _
  rw [parts]
  unfold readMagic
  refine finds_bind (byte 0 0x28 (true, true) (is2 := false) (by decide) _ (by decide +kernel) (by decide +kernel) rfl) ?_
  refine finds_bind (byte 1 0xB5 (true, false) (is2 := false) (by decide) _ (by decide +kernel) (by decide +kernel) rfl) ?_
  refine finds_bind (byte 2 0x2F (true, false) (is2 := false) (by decide) _ (by decide +kernel) (by decide +kernel) rfl) ?_
  exact finds_map (byte 3 0xFD (true, false) (is2 := false) (by decide) _ (by decide +kernel) (by decide +kernel) rfl) (finds_pure _ _)

/-- What the decoder finds a compressor may write, when that is nothing which only the decoder takes. -/
theorem finds_written {s : State} {out : ByteArray} {pos : Nat} {bits : List Bool} {e : Next State}
    (h : Finds (next rules dictionary s out) pos bits e) (hb : isWritable rules dictionary s out bits = true) :
    Finds ((written rules dictionary).next s out) pos bits e := finds_holding h hb

theorem goes_storedHead : Goes (written rules dictionary) 0 .empty .start storedHead .empty (.block storedFrame dictionary.entropy) := by
  refine .one (p := .nothing) (finds_written ?_ ?_)
  case refine_2 =>
    show (bytesFrom (pack storedHead) 0 Gen.Zstd.magicBytes ≠ Gen.Zstd.Magic_Number ||
      Gen.Zstd.unused.of (bytesFrom (pack storedHead) Gen.Zstd.magicBytes 1) = 0) = true
    decide +kernel
  unfold next storedHead
  refine finds_bind (finds_magic 0) ?_
  rw [ite_eq_left rfl]
  refine finds_map (a := storedFrame.header) ?_ ?_
  · unfold readFrameHeader
    refine finds_bind (finds_number (by decide) _) ?_
    dsimp only
    rw [show decide (Gen.Zstd.Single_Segment_Flag.of 0 = 1) = false from by decide +kernel]
    refine finds_map (a := some (windowSize 56)) (finds_map (finds_number (by decide) _) (finds_pure _ _)) ?_
    refine finds_bind (bits := numberBits 0 0) (a := 0) (finds_number (n := 0) (by decide) _) ?_
    refine finds_bind (bits := []) (a := none) ?_ ?_
    · unfold readContentSize
      rw [show Gen.Zstd.Frame_Content_Size_Flag.of 0 = 0 from by decide +kernel]
      exact finds_pure _ _
    · rw [ite_eq_right (by decide +kernel)]
      have : Header.mk ((some (windowSize 56)).getD ((none : Option Nat).getD 0)) none 0
          (decide (Gen.Zstd.Content_Checksum_Flag.of 0 = 1)) = storedFrame.header := by decide +kernel
      rw [this]
      exact finds_pure _ _
  · rw [ite_eq_right (by intro h; exact h.1 rfl)]
    exact finds_pure _ _

/-- The header of a Raw_Block says whether it is the last one, and its size. -/
theorem raw_header (isLast : Bool) {size : Nat} (h : size ≤ 131072) :
    isLast.toNat + 2 ^ 3 * size < 2 ^ 24 ∧ (Gen.Zstd.Last_Block.of (isLast.toNat + 2 ^ 3 * size) = 1 ↔ isLast = true) ∧
      Gen.Zstd.Block_Type.of (isLast.toNat + 2 ^ 3 * size) = 0 ∧ Gen.Zstd.Block_Size.of (isLast.toNat + 2 ^ 3 * size) = size := by
  have hb : isLast.toNat ≤ 1 := by cases isLast <;> decide
  refine ⟨by omega, ?_, ?_, ?_⟩
  · show (_ >>> 0) % (1 <<< 1) = 1 ↔ _
    rw [Nat.shiftRight_zero, Nat.one_shiftLeft, show (isLast.toNat + 2 ^ 3 * size) % 2 ^ 1 = isLast.toNat by omega]
    cases isLast <;> decide
  · show (_ >>> 1) % (1 <<< 2) = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]
    omega
  · show (_ >>> 3) % (1 <<< 21) = size
    rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]
    omega

theorem finds_rawHeader (isLast : Bool) {size : Nat} (h : size ≤ 131072) (e : Entropy) (out : ByteArray) (pos : Nat) :
    Finds ((written rules dictionary).next (.block storedFrame e) out) pos (rawHeader isLast size)
      (if size = 0 then if isLast then .last .nothing else .more .nothing (.block storedFrame e)
        else .more .nothing (.raw storedFrame (storedFrame.wrote rules rules.rawPiece size e) isLast (size - 1))) := by
  have ⟨h1, h2, h3, h4⟩ := raw_header isLast h
  have hl : decide (Gen.Zstd.Last_Block.of (isLast.toNat + 2 ^ 3 * size) = 1) = isLast := by
    cases isLast
    · exact decide_eq_false (fun h => Bool.false_ne_true (h2.1 h))
    · exact decide_eq_true (h2.2 rfl)
  refine finds_written ?_ rfl
  show Finds (readBlockHeader rules storedFrame e _) _ _ _
  unfold readBlockHeader
  refine finds_map (finds_number (n := 24) h1 pos) ?_
  dsimp only
  rw [hl, h3, h4]
  cases size with
  | zero => cases rules.skipsEmpty <;> cases isLast <;> exact finds_pure _ _
  | succ more =>
    show Finds (if rules.holdsBlocks ∧ storedFrame.header.most < more + 1 then _ else _) _ _ _
    have : ¬ storedFrame.header.most < more + 1 := by
      show ¬ min 131072 Gen.Zstd.mostBlock < more + 1
      rw [show Gen.Zstd.mostBlock = 131072 from rfl]
      omega
    rw [ite_eq_right fun h => this h.2]
    exact finds_pure _ _

theorem wrote_nothing (rules : Rules) (f : Frame) (piece : Nat) (e : Entropy) : f.wrote rules piece 0 e = e := by unfold Frame.wrote; split <;> rfl

/-- A Raw_Block that is not the last one. -/
theorem goes_raw {bytes : ByteArray} (h : bytes.size ≤ 131072) (e : Entropy) (out : ByteArray) (pos : Nat) :
    Goes (written rules dictionary) pos out (.block storedFrame e) (rawHeader false bytes.size ++ bytesBits bytes) (out ++ bytes)
      (.block storedFrame (storedFrame.wrote rules rules.rawPiece bytes.size e)) := by
  have head := finds_rawHeader (rules := rules) (dictionary := dictionary) false h e out pos
  by_cases h0 : bytes.size = 0
  · have : bytes = .empty := ByteArray.ext (Array.eq_empty_of_size_eq_zero h0)
    subst this
    rw [bytesBits_empty, List.append_nil, ByteArray.append_empty, show ByteArray.empty.size = 0 from rfl, wrote_nothing]
    exact .one (p := .nothing) head
  · rw [ite_eq_right h0] at head
    refine .step head ?_
    refine goes_all_bytes (F := written rules dictionary) (.raw storedFrame (storedFrame.wrote rules rules.rawPiece bytes.size e) false)
      (.block storedFrame (storedFrame.wrote rules rules.rawPiece bytes.size e))
      (fun more b out pos => ?_) (fun _ => rfl) (bytes := bytes) (by omega) out _
    by_cases hb : b < 2 ^ 8
    · refine .inl ?_
      refine finds_written ?_ rfl
      unfold next
      refine finds_map (finds_number hb pos) ?_
      dsimp only
      rw [show storedFrame.header.room rules.buffer = none from rfl, Option.any_none, ite_eq_right Bool.false_ne_true]
      cases more <;> exact finds_pure _ _
    · exact .inr hb

theorem goes_storeBits (n : Nat) : ∀ (e : Entropy) (input out : ByteArray) (pos : Nat), input.size ≤ 131072 * n →
    ∃ e', Goes (written rules dictionary) pos out (.block storedFrame e) (storeBits n input) (out ++ input) (.block storedFrame e') := by
  induction n with
  | zero =>
    intro e input out pos h
    have : input = .empty := ByteArray.ext (Array.eq_empty_of_size_eq_zero (show input.size = 0 by omega))
    subst this
    rw [ByteArray.append_empty]
    exact ⟨e, .here⟩
  | succ n ih =>
    intro e input out pos h
    have whole : input.extract 0 131072 ++ input.extract 131072 input.size = input := by
      rw [ByteArray.extract_append_extract, Nat.zero_min]
      apply ByteArray.ext
      rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
      show input.size ≤ max 131072 input.size
      omega
    have first := goes_raw (rules := rules) (dictionary := dictionary) (bytes := input.extract 0 131072)
      (by rw [ByteArray.size_extract]; omega) e out pos
    have ⟨e', rest⟩ := ih (storedFrame.wrote rules rules.rawPiece (input.extract 0 131072).size e) (input.extract 131072 input.size)
      (out ++ input.extract 0 131072) (pos + (rawHeader false (input.extract 0 131072).size ++ bytesBits (input.extract 0 131072)).length)
      (by rw [ByteArray.size_extract]; omega)
    rw [ByteArray.append_assoc, whole] at rest
    exact ⟨e', first.trans rest⟩

theorem storeBits_length (n : Nat) : ∀ input : ByteArray, input.size ≤ 131072 * n →
    (storeBits n input).length = 8 * (input.size + 3 * n) := by
  induction n with
  | zero => intro input h; show 0 = _; omega
  | succ n ih =>
    intro input h
    rw [storeBits]
    dsimp only
    rw [List.length_append, List.length_append, rawHeader, numberBits_length, bytesBits_length, ih _ (by
      rw [ByteArray.size_extract]; omega), ByteArray.size_extract, ByteArray.size_extract]
    omega

/-- spec 062 FR3: what `store` writes is one of the frames that a compressor may write. -/
theorem stored_compresses (input : ByteArray) : Compresses rules dictionary input (storedBits input) := by
  have h : input.size ≤ 131072 * ((input.size + 131071) / 131072) := by omega
  have ⟨_, stored⟩ := goes_storeBits (rules := rules) (dictionary := dictionary) _ dictionary.entropy input .empty (0 + storedHead.length) h
  have go := (goes_storedHead (rules := rules) (dictionary := dictionary)).trans stored
  rw [ByteArray.empty_append] at go
  exact ⟨_, _, _, _, .nothing, go, finds_rawHeader true (by omega) _ _ _, rfl, rfl⟩

/-- spec 062 FR3, FR4: what is stored decodes to what it was, and a frame has no more than 9 bytes, and 3 for each 128 KB that it
begins, beside its input. -/
theorem stored_frames_decode (input : ByteArray) :
    decode (store input) {} rules dictionary = ⟨input, (store input).size, .done⟩ ∧
      (store input).size = input.size + 9 + 3 * ((input.size + 131071) / 131072) := by
  refine ⟨compressed_frames_decode (stored_compresses input), ?_⟩
  unfold store storedBits
  rw [pack_size, List.length_append, List.length_append, storeBits_length _ _ (by omega), rawHeader, numberBits_length,
    show storedHead.length = 48 by decide +kernel]
  omega

end Compression.Zstd
