import Images.Png.Decode
import Images.Png.Encode
import Images.Png.ReferenceLaws

/-!
# A decoder reads what an encoder writes (PNG 3 §4.6, §13, §15.3)

First that the chunks of a file are taken one after the other, then what each of them does to a reading, and then that the whole image comes back.
-/

namespace Images.Png

open Images.Gen.Png
open Raster (Layout)

/-! ## Chunks one after the other -/

/-- What some chunks do to a reading that takes all of them, and none is the last one. `n` chunks came before. -/
inductive Adds : Reading → Nat → List Chunk → Reading → Prop
  | nil {r : Reading} {n : Nat} : Adds r n [] r
  | cons {r r' r'' : Reading} {n : Nat} {c : Chunk} {cs : List Chunk} : Chunk.layout.fits c ∧ c.chunkData.size ≤ mostLength → r.add n c = .ok r' → r'.types.getLast? ≠ some (some .IEND) →
      Adds r' (n + 1) cs r'' → Adds r n (c :: cs) r''

theorem Adds.append {r r' r'' : Reading} {n : Nat} {a b : List Chunk} (h : Adds r n a r') (h' : Adds r' (n + a.length) b r'') : Adds r n (a ++ b) r'' := by
  induction h with
  | nil => exact h'
  | cons h1 h2 h3 _ ih => exact .cons h1 h2 h3 (ih (by rw [List.length_cons] at h'; rw [show _ + 1 + _ = _ + (_ + 1) from Nat.add_right_comm .. |>.trans (Nat.add_assoc ..)]; exact h'))

theorem Adds.one {r r' : Reading} {n : Nat} {c : Chunk} (h1 : Chunk.layout.fits c ∧ c.chunkData.size ≤ mostLength) (h2 : r.add n c = .ok r') (h3 : r'.types.getLast? ≠ some (some .IEND)) :
    Adds r n [c] r' := .cons h1 h2 h3 .nil

/-- A chunk that stands in a file is read there. -/
theorem read_chunk {c : Chunk} (h : Chunk.layout.fits c) (before after : ByteArray) :
    Chunk.layout.read (before ++ Chunk.layout.write c ++ after) before.size (before ++ Chunk.layout.write c ++ after).size =
      some (c, before.size + (Chunk.layout.write c).size) :=
  Chunk.layout.read_write h before after _ (by simp only [ByteArray.size_append]; omega) (Nat.le_refl _) nofun

/-- Its length is not too large. -/
theorem length_chunk {c : Chunk} (h : Chunk.layout.fits c ∧ c.chunkData.size ≤ mostLength) (before after : ByteArray) :
    let file := before ++ Chunk.layout.write c ++ after
    (decide (before.size + 4 ≤ file.size) && decide (mostLength < Raster.bigEndian file before.size 4)) = false := by
  dsimp only
  have hs : c.chunkData.size < 256 ^ 4 := Nat.lt_of_le_of_lt h.2 (by decide)
  have : Raster.bigEndian (before ++ Chunk.layout.write c ++ after) before.size 4 = c.chunkData.size := by
    show Raster.bigEndian (before ++ (Raster.bigEndianBytes 4 c.chunkData.size ++ _) ++ after) before.size 4 = _
    simp only [ByteArray.append_assoc]
    rw [← ByteArray.append_assoc]
    exact Raster.bigEndian_append hs before _
  rw [this, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
  exact .inr (Nat.not_lt.2 h.2)

theorem readChunks_adds {r r' : Reading} {n : Nat} {cs : List Chunk} (h : Adds r n cs r') (fuel : Nat) (before after : ByteArray) :
    readChunks (before ++ Layout.writeAll Chunk.layout cs ++ after) (fuel + cs.length) before.size n r =
      readChunks (before ++ Layout.writeAll Chunk.layout cs ++ after) fuel (before.size + (Layout.writeAll Chunk.layout cs).size) (n + cs.length) r' := by
  induction h generalizing before with
  | nil => simp only [List.length_nil, Layout.writeAll, ByteArray.size_empty, Nat.add_zero]
  | @cons r r' r'' n c cs h1 h2 h3 _ ih =>
    have hr := read_chunk h1.1 before (Layout.writeAll Chunk.layout cs ++ after)
    have hl := length_chunk h1 before (Layout.writeAll Chunk.layout cs ++ after)
    have hi := ih (before ++ Chunk.layout.write c)
    simp only [← ByteArray.append_assoc] at hr hl hi
    rw [List.length_cons, ← Nat.add_assoc, readChunks, Layout.writeAll, ← ByteArray.append_assoc, hl, hr]
    simp only [h2, h3, Bool.false_eq_true, ite_false]
    rw [ByteArray.size_append] at hi
    rw [hi, ByteArray.size_append]
    congr 1 <;> omega

/-- The last chunk of a file. -/
theorem readChunks_last {r r' : Reading} {n : Nat} {c : Chunk} (h1 : Chunk.layout.fits c ∧ c.chunkData.size ≤ mostLength) (h2 : r.add n c = .ok r') (h3 : r'.types.getLast? = some (some .IEND))
    (fuel : Nat) (before : ByteArray) : readChunks (before ++ Chunk.layout.write c) (fuel + 1) before.size n r = (r', .atEnd) := by
  have hr := read_chunk h1.1 before .empty
  have hl := length_chunk h1 before .empty
  rw [ByteArray.append_empty] at hr hl
  rw [readChunks, hl, hr]
  simp only [h2, h3, Bool.false_eq_true, ite_true, ByteArray.size_append, Nat.lt_irrefl, ite_false]

theorem length_le_size (cs : List Chunk) : cs.length ≤ (Layout.writeAll Chunk.layout cs).size := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have : 0 < (Chunk.layout.write c).size := by
      show 0 < (Raster.bigEndianBytes 4 _ ++ _).size
      rw [ByteArray.size_append, Raster.size_bigEndianBytes]
      omega
    rw [List.length_cons, Layout.writeAll, ByteArray.size_append]
    omega

theorem writeAll_append (a b : List Chunk) : Layout.writeAll Chunk.layout (a ++ b) = Layout.writeAll Chunk.layout a ++ Layout.writeAll Chunk.layout b := by
  induction a with
  | nil => rw [List.nil_append, Layout.writeAll, ByteArray.empty_append]
  | cons c a ih => rw [List.cons_append, Layout.writeAll, ih, Layout.writeAll, ByteArray.append_assoc]

/-- A file whose chunks a reading takes, up to the last one. -/
theorem read_datastream {r r' : Reading} {cs : List Chunk} {c : Chunk} (h : Adds {} 0 cs r) (h1 : Chunk.layout.fits c ∧ c.chunkData.size ≤ mostLength) (h2 : r.add cs.length c = .ok r')
    (h3 : r'.types.getLast? = some (some .IEND)) : read (datastream.write (cs ++ [c]).toArray) = (r'.atLast, .atEnd) := by
  have hw : datastream.write (cs ++ [c]).toArray = signature ++ Layout.writeAll Chunk.layout cs ++ Chunk.layout.write c := by
    show signature ++ Layout.writeArray Chunk.layout (cs ++ [c]).toArray = _
    rw [Layout.writeArray_eq, ByteArray.append_assoc, show (cs ++ [c]).toArray.toList = cs ++ [c] from rfl, writeAll_append]
    simp only [Layout.writeAll, ByteArray.append_empty]
  rw [hw]
  have hs : (signature ++ Layout.writeAll Chunk.layout cs ++ Chunk.layout.write c).extract 0 signature.size = signature := by
    rw [ByteArray.append_assoc, ByteArray.extract_append_eq_left rfl]
  unfold read
  rw [ite_eq_left hs]
  have hl := length_le_size cs
  have := readChunks_adds h ((signature ++ Layout.writeAll Chunk.layout cs ++ Chunk.layout.write c).size + 1 - cs.length) signature (Chunk.layout.write c)
  rw [Nat.sub_add_cancel (by simp only [ByteArray.size_append]; omega), Nat.zero_add] at this
  rw [this]
  obtain ⟨fuel, hf⟩ : ∃ fuel, (signature ++ Layout.writeAll Chunk.layout cs ++ Chunk.layout.write c).size + 1 - cs.length = fuel + 1 :=
    ⟨(signature ++ Layout.writeAll Chunk.layout cs ++ Chunk.layout.write c).size - cs.length, by simp only [ByteArray.size_append]; omega⟩
  have last := readChunks_last h1 h2 h3 fuel (signature ++ Layout.writeAll Chunk.layout cs)
  rw [ByteArray.size_append] at last
  rw [hf, last]
  rfl

/-! ## One chunk of an encoder -/

theorem letters_of_types : ∀ type : ChunkType, (type.bytes.toList.all fun byte => ofChunkType.any fun (first, last) => first ≤ byte.toNat && byte.toNat ≤ last) = true ∧
    reservedBit type.bytes = false := by
  intro type
  cases type <;> decide +kernel

theorem wrongsOfChunk_chunkOf (type : ChunkType) {data : ByteArray} (h : data.size ≤ mostLength) : wrongsOfChunk (chunkOf type.bytes data) = [] := by
  obtain ⟨h1, h2⟩ := letters_of_types type
  unfold wrongsOfChunk chunkOf
  dsimp only
  rw [h1, h2, ite_eq_right (Nat.not_lt.2 h)]
  simp only [ite_true]
  rfl

/-- A chunk of an encoder that has its place, whose data fit and have nothing wrong, is kept. -/
theorem add_chunkWith {r : Reading} {n ct : Nat} {data : ChunkData} {known : Known} (h1 : n = 0 → typeOf data = .IHDR)
    (h2 : hasPlace r.types (typeOf data) = true)
    (h3 : ChunkData.layout (typeOf data) (r.known.elim 0 (·.header.colorType)) = ChunkData.layout (typeOf data) ct)
    (h4 : (ChunkData.layout (typeOf data) ct).fits data) (h5 : ((ChunkData.layout (typeOf data) ct).write data).size ≤ mostLength)
    (h6 : r.known.getD { header := headerIn data } = known) (h7 : wrongs known data = [])
    (h8 : typeOf data = .IDAT → known.hasColors = true) (h9 : typeOf data ≠ .sPLT) :
    r.add n (chunkWith ct data) = .ok (r.keep (typeOf data) data) := by
  have ho : (ChunkData.layout (typeOf data) ct).of ((ChunkData.layout (typeOf data) ct).write data) = some data := (Layout.of_iff _).2 ⟨h4, rfl⟩
  unfold Reading.add chunkWith
  rw [wrongsOfChunk_chunkOf _ h5]
  unfold chunkOf
  dsimp only
  rw [(ChunkType.of?_iff _ _).2 rfl]
  have h1' : (decide (n = 0) && typeOf data != .IHDR) = false := by
    by_cases hn : n = 0
    · rw [h1 hn]; simp
    · simp [hn]
  have h2' : (decide (typeOf data = .fcTL) && !true) = false := Bool.and_false _
  simp only [List.contains_nil, Bool.false_and, Bool.false_eq_true, ite_false, List.foldl_nil, h1', h2, h2']
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, h3, ho, h6, h7, List.map_nil, List.any_nil, Array.append_empty]
  cases data <;> first | rfl | (exact absurd rfl h9) | skip
  simp only [h8 rfl, ite_true]

theorem size_bytes (type : ChunkType) : type.bytes.size = 4 := by cases type <;> rfl

theorem fits_chunkOf (type : ChunkType) {data : ByteArray} (h : data.size ≤ mostLength) :
    Chunk.layout.fits (chunkOf type.bytes data) = true ∧ (chunkOf type.bytes data).chunkData.size ≤ mostLength := by
  refine ⟨?_, h⟩
  show (decide (data.size < 256 ^ 4) && (decide (type.bytes.size = 4) && (decide (data.size = data.size) && decide (crcOf type.bytes data < 256 ^ 4)))) = true
  have h1 : data.size < 256 ^ 4 := Nat.lt_of_le_of_lt h (by decide)
  have h2 : crcOf type.bytes data < 256 ^ 4 := UInt32.toNat_lt _
  rw [decide_eq_true h1, decide_eq_true (size_bytes type), decide_eq_true rfl, decide_eq_true h2]
  rfl

/-! ## The chunks before the image data -/

/-- A reading that has these chunks so far, and no image data. -/
def Reading.having (known : Known) (chunks : List ChunkData) (types : List (Option ChunkType)) : Reading :=
  { known := some known, chunks := chunks.toArray, types }

/-- A type that is new is remembered. -/
theorem remember_new {types : List (Option ChunkType)} {type : Option ChunkType} (h : types.contains type = false) : remember types type = types ++ [type] := by
  unfold remember
  rw [h]
  rfl

/-- A chunk that is no image data, no header, no palette and no suggested one. -/
theorem adds_other {known : Known} {chunks : List ChunkData} {types : List (Option ChunkType)} {n : Nat} {data : ChunkData} (hn : n ≠ 0)
    (ht : typeOf data = .sBIT ∨ typeOf data = .tRNS) (hp : hasPlace types (typeOf data) = true ∧ types.contains (some (typeOf data)) = false)
    (hf : (ChunkData.layout (typeOf data) known.header.colorType).fits data) (hs : ((ChunkData.layout (typeOf data) known.header.colorType).write data).size ≤ mostLength)
    (hw : wrongs known data = []) :
    Adds (.having known chunks types) n [chunkWith known.header.colorType data] (.having known (chunks ++ [data]) (types ++ [some (typeOf data)])) := by
  have hadd := add_chunkWith (r := .having known chunks types) (n := n) (ct := known.header.colorType) (data := data) (known := known) (fun h => absurd h hn) hp.1 rfl hf hs rfl hw
  refine .one (fits_chunkOf _ hs) ((hadd ?_ ?_).trans ?_) ?_
  · rcases ht with h | h <;> rw [h] <;> nofun
  · rcases ht with h | h <;> rw [h] <;> nofun
  · cases data <;> first | (rcases ht with h | h <;> cases h) | skip
    all_goals simp only [Reading.keep, Reading.closed, Reading.learn, Reading.having, List.push_toArray, remember_new hp.2]
  · show (types ++ [some (typeOf data)]).getLast? ≠ _
    rw [List.getLast?_concat]
    rcases ht with h | h <;> rw [h] <;> nofun

/-- What a header of an image has to say. -/
structure Header.IsValid (h : Header) : Prop where
  width : 0 < h.width ∧ h.width ≤ mostInteger
  height : 0 < h.height ∧ h.height ≤ mostInteger
  depth : h.bitDepth ∈ h.type.bitDepths

theorem of?_colorType (type : ImageType) : ImageType.of? type.colorType = some type := (ImageType.of?_iff _ _).2 rfl

theorem wrongs_header {h : Header} (hv : h.IsValid) (known : Known) : wrongs known (.IHDR h.data) = [] := by
  obtain ⟨⟨w1, w2⟩, ⟨h1, h2⟩, hd⟩ := hv
  show ofIHDR h.data = []
  unfold ofIHDR Header.data
  dsimp only
  rw [of?_colorType]
  have hc : h.type.bitDepths.contains h.bitDepth = true := by rw [List.contains_eq_mem]; exact decide_eq_true hd
  have a1 : [h.width, h.height].any (mostInteger < ·) = false := by
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
    exact ⟨w2, h2⟩
  have a2 : (h.width == 0 || h.height == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨by omega, by omega⟩
  have a3 : decide (1 < if h.interlaced = true then 1 else 0) = false := by cases h.interlaced <;> rfl
  dsimp only
  rw [integers, a1, a2, a3, hc]
  rfl

theorem headerOf_data {h : Header} (hv : h.IsValid) : headerOf h.data = some h := by
  have hw : ofIHDR h.data = [] := wrongs_header hv { header := h.data }
  unfold headerOf
  rw [ite_eq_left hw]
  show (ImageType.of? h.type.colorType).map _ = _
  rw [of?_colorType]
  obtain ⟨w, he, t, d, i⟩ := h
  cases i <;> rfl

theorem depth_le {h : Header} (hv : h.IsValid) : h.bitDepth ≤ 16 := by
  have hd := hv.depth
  cases ht : h.type <;> rw [ht] at hd <;> simp only [ImageType.bitDepths, List.mem_cons, List.not_mem_nil, or_false] at hd <;> omega

theorem adds_header {h : Header} (hv : h.IsValid) (ct : Nat) :
    Adds {} 0 [chunkWith ct (.IHDR h.data)] (.having { header := h.data } [.IHDR h.data] [some .IHDR]) := by
  have hs : ((ChunkData.layout .IHDR ct).write (.IHDR h.data)).size ≤ mostLength := by
    show (Raster.bigEndianBytes 4 _ ++ (Raster.bigEndianBytes 4 _ ++ (Raster.bigEndianBytes 1 _ ++ (Raster.bigEndianBytes 1 _ ++
      (Raster.bigEndianBytes 1 _ ++ (Raster.bigEndianBytes 1 _ ++ Raster.bigEndianBytes 1 _)))))).size ≤ _
    simp only [ByteArray.size_append, Raster.size_bigEndianBytes]
    decide
  have hf : (ChunkData.layout .IHDR ct).fits (.IHDR h.data) = true := by
    obtain ⟨⟨w1, w2⟩, ⟨h1, h2⟩, hd⟩ := id hv
    have hm : mostInteger < 256 ^ 4 := by decide
    show (decide (h.width < 256 ^ 4) && (decide (h.height < 256 ^ 4) && (decide (h.bitDepth < 256 ^ 1) && (decide (h.type.colorType < 256 ^ 1) &&
      (decide (0 < 256 ^ 1) && (decide (0 < 256 ^ 1) && decide ((if h.interlaced = true then 1 else 0) < 256 ^ 1))))))) = true
    have a1 : h.width < 256 ^ 4 := Nat.lt_of_le_of_lt w2 hm
    have a2 : h.height < 256 ^ 4 := Nat.lt_of_le_of_lt h2 hm
    have a3 : h.bitDepth < 256 ^ 1 := Nat.lt_of_le_of_lt (depth_le hv) (by decide)
    have a4 : h.type.colorType < 256 ^ 1 := by cases h.type <;> decide
    have a5 : (if h.interlaced = true then 1 else 0) < 256 ^ 1 := by cases h.interlaced <;> decide
    rw [decide_eq_true a1, decide_eq_true a2, decide_eq_true a3, decide_eq_true a4, decide_eq_true a5]
    rfl
  have hadd := add_chunkWith (r := {}) (n := 0) (ct := ct) (data := .IHDR h.data) (known := { header := h.data }) (fun _ => rfl)
    (show hasPlace [] .IHDR = true by decide) rfl hf hs rfl (wrongs_header hv _) nofun nofun
  exact .one (fits_chunkOf _ hs) (hadd.trans rfl) nofun

/-! ## The palette, and what is transparent -/

/-- What a palette of an image has to be, by the type of the image. -/
structure Image.HasPalette (image : Image) : Prop where
  size : match image.header.type with
    | .indexedColor => 0 < image.palette.size ∧ image.palette.size ≤ 2 ^ image.header.bitDepth
    | .truecolor | .truecolorWithAlpha => image.palette.size ≤ 256
    | _ => image.palette.size = 0
  entries : ∀ entry ∈ image.palette, entry.red < 256 ∧ entry.green < 256 ∧ entry.blue < 256

theorem size_writeAll {α : Type} (l : Layout .own α) {n : Nat} (xs : List α) (h : ∀ x ∈ xs, (l.write x).size = n) : (Layout.writeAll l xs).size = n * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Layout.writeAll, ByteArray.size_append, h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.mul_succ]
    omega

theorem adds_palette {image : Image} (hv : image.header.IsValid) (hp : image.HasPalette) (he : image.palette.isEmpty = false) {chunks : List ChunkData}
    {types : List (Option ChunkType)} {n : Nat} (hn : n ≠ 0) (ht : hasPlace types .PLTE = true ∧ types.contains (some .PLTE) = false) :
    Adds (.having { header := image.header.data } chunks types) n [chunkWith image.header.type.colorType (.PLTE ⟨image.palette⟩)]
      (.having { header := image.header.data, colors := image.palette.size } (chunks ++ [.PLTE ⟨image.palette⟩]) (types ++ [some .PLTE])) := by
  have hsize : image.palette.size ≠ 0 := by
    intro h
    rw [Array.isEmpty, h] at he
    cases he
  have h256 : image.palette.size ≤ 256 := by
    have := hp.size
    have hd := hv.depth
    cases h : image.header.type <;> rw [h] at this hd <;> dsimp only at this <;> try omega
    simp only [ImageType.bitDepths, List.mem_cons, List.not_mem_nil, or_false] at hd
    refine Nat.le_trans this.2 ?_
    rcases hd with hd | hd | hd | hd <;> rw [hd] <;> decide
  have hw : ((ChunkData.layout .PLTE image.header.type.colorType).write (.PLTE ⟨image.palette⟩)).size = 3 * image.palette.size := by
    show (Layout.writeArray PLTE.Entry.layout image.palette).size = _
    rw [Layout.writeArray_eq, size_writeAll (n := 3)]
    · rfl
    · intro x _
      show (Raster.bigEndianBytes 1 _ ++ (Raster.bigEndianBytes 1 _ ++ Raster.bigEndianBytes 1 _)).size = 3
      simp only [ByteArray.size_append, Raster.size_bigEndianBytes]
  have hs : ((ChunkData.layout .PLTE image.header.type.colorType).write (.PLTE ⟨image.palette⟩)).size ≤ mostLength := by
    rw [hw]
    exact Nat.le_trans (Nat.mul_le_mul_left 3 h256) (by decide)
  have hf : (ChunkData.layout .PLTE image.header.type.colorType).fits (.PLTE ⟨image.palette⟩) = true := by
    show (image.palette.all fun x => (decide (x.red < 256 ^ 1) && (decide (x.green < 256 ^ 1) && decide (x.blue < 256 ^ 1))) &&
      decide (0 < (PLTE.Entry.layout.write x).size)) = true
    rw [Array.all_eq_true_iff_forall_mem]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hp.entries x hx
    have : 0 < (PLTE.Entry.layout.write x).size := by
      show 0 < (Raster.bigEndianBytes 1 _ ++ _).size
      rw [ByteArray.size_append, Raster.size_bigEndianBytes]
      omega
    rw [decide_eq_true this, decide_eq_true (show x.red < 256 ^ 1 from h1), decide_eq_true (show x.green < 256 ^ 1 from h2),
      decide_eq_true (show x.blue < 256 ^ 1 from h3)]
    rfl
  have hwrong : wrongs { header := image.header.data } (.PLTE ⟨image.palette⟩) = [] := by
    have a1 : (image.palette.size == 0 || decide (256 < image.palette.size)) = false := by
      rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨hsize, by omega⟩
    have ht : Known.type? { header := image.header.data } = some image.header.type := of?_colorType _
    have hg : image.header.type ≠ .greyscale ∧ image.header.type ≠ .greyscaleWithAlpha := by
      have := hp.size
      constructor <;> intro h <;> rw [h] at this <;> exact hsize this
    have hi : image.header.type = .indexedColor → image.palette.size ≤ 2 ^ image.header.bitDepth := by
      intro h
      have := hp.size
      rw [h] at this
      exact this.2
    show wrongIf (image.palette.size == 0 || decide (256 < image.palette.size)) _ ++ wrongIf (decide (_ = some ImageType.greyscale) || decide (_ = some ImageType.greyscaleWithAlpha)) _ ++
      wrongIf (decide (_ = some ImageType.indexedColor) && decide (2 ^ image.header.bitDepth < image.palette.size)) _ = []
    rw [a1, ht]
    have a2 : (decide (some image.header.type = some ImageType.greyscale) || decide (some image.header.type = some ImageType.greyscaleWithAlpha)) = false := by
      simp only [Option.some.injEq, hg.1, hg.2, decide_false, Bool.or_self]
    have a3 : (decide (some image.header.type = some ImageType.indexedColor) && decide (2 ^ image.header.bitDepth < image.palette.size)) = false := by
      by_cases h : image.header.type = .indexedColor
      · have := hi h
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact .inr (by omega)
      · simp only [Option.some.injEq, h, decide_false, Bool.false_and]
    rw [a2, a3]
    rfl
  have hadd := add_chunkWith (r := .having { header := image.header.data } chunks types) (n := n) (ct := image.header.type.colorType) (data := .PLTE ⟨image.palette⟩)
    (known := { header := image.header.data }) (fun h => absurd h hn) ht.1 rfl hf hs rfl hwrong nofun nofun
  refine .one (fits_chunkOf _ hs) (hadd.trans ?_) ?_
  · show Except.ok ((Reading.having { header := image.header.data } chunks types).keep .PLTE (.PLTE ⟨image.palette⟩)) = _
    simp only [Reading.keep, Reading.closed, Reading.learn, Reading.having, List.push_toArray, Option.map_some, remember_new ht.2]
  · show (types ++ [some ChunkType.PLTE]).getLast? ≠ _
    rw [List.getLast?_concat]
    nofun

/-! ## The image data -/

/-- Some data one after the other. -/
def joined (parts : List ByteArray) : ByteArray := parts.foldl (· ++ ·) .empty

theorem foldl_append (parts : List ByteArray) (data : ByteArray) : parts.foldl (· ++ ·) data = data ++ joined parts := by
  unfold joined
  induction parts generalizing data with
  | nil => exact ByteArray.append_empty.symm
  | cons part parts ih => rw [List.foldl_cons, ih, List.foldl_cons, ih (.empty ++ part), ByteArray.empty_append, ByteArray.append_assoc]

theorem joined_cons (part : ByteArray) (parts : List ByteArray) : joined (part :: parts) = part ++ joined parts := by
  rw [joined, List.foldl_cons, foldl_append, ByteArray.empty_append]

theorem size_split {size : Nat} {data : ByteArray} : ∀ part ∈ split size data, part.size ≤ mostLength := by
  intro part hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  rw [ByteArray.size_extract]
  have : (if size = 0 then mostLength else min size mostLength) ≤ mostLength := by split <;> omega
  generalize (if size = 0 then mostLength else min size mostLength) = s at this
  rw [Nat.succ_mul]
  omega

theorem split_ne_nil {size : Nat} {data : ByteArray} : split size data ≠ [] := by
  intro h
  have := congrArg List.length h
  unfold split at this
  rw [List.length_map, List.length_range, List.length_nil] at this
  omega

theorem joined_split (size : Nat) (data : ByteArray) : joined (split size data) = data := by
  have hs : 0 < (if size = 0 then mostLength else min size mostLength) := by
    have : 0 < mostLength := by decide
    split <;> omega
  unfold split
  dsimp only
  generalize (if size = 0 then mostLength else min size mostLength) = s at hs
  have parts (k : Nat) : joined ((List.range k).map fun i => data.extract (i * s) (min data.size ((i + 1) * s))) = data.extract 0 (min data.size (k * s)) := by
    induction k with
    | zero => rw [Nat.zero_mul, Nat.min_zero, ByteArray.extract_same]; rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, joined, List.foldl_append]
      show joined _ ++ _ = _
      rw [ih]
      by_cases hk : k * s ≤ data.size
      · rw [Nat.min_eq_right hk]
        exact (ByteArray.extract_eq_extract_append_extract _ (Nat.zero_le _) (by rw [Nat.succ_mul]; omega)).symm
      · have h1 : data.extract (k * s) (min data.size ((k + 1) * s)) = .empty := ByteArray.extract_eq_empty_iff.2 (by omega)
        dsimp only
        rw [h1, ByteArray.append_empty, Nat.min_eq_left (by omega), Nat.min_eq_left (by rw [Nat.succ_mul]; omega)]
  rw [parts]
  have : data.size ≤ max 1 ((data.size + s - 1) / s) * s := by
    have h1 := Nat.div_add_mod (data.size + s - 1) s
    have h2 := Nat.mod_lt (data.size + s - 1) hs
    have h3 : (data.size + s - 1) / s * s ≤ max 1 ((data.size + s - 1) / s) * s := Nat.mul_le_mul_right _ (Nat.le_max_right ..)
    rw [Nat.mul_comm] at h1
    omega
  rw [Nat.min_eq_left this, ByteArray.extract_zero_size]

theorem fits_IDAT (ct : Nat) (part : ByteArray) : (ChunkData.layout .IDAT ct).fits (.IDAT ⟨part⟩) = true := rfl

theorem write_IDAT (ct : Nat) (part : ByteArray) : (ChunkData.layout .IDAT ct).write (.IDAT ⟨part⟩) = part := rfl

/-- A reading in the middle of its image data. -/
def Reading.within (known : Known) (chunks : List ChunkData) (data : ByteArray) (types : List (Option ChunkType)) : Reading :=
  { known := some known, chunks := chunks.toArray, imageData := some data, types := types ++ [some .IDAT] }

/-- The chunks with image data behind others: they are one in the reading. -/
theorem adds_parts {known : Known} {chunks : List ChunkData} {types : List (Option ChunkType)} (ct : Nat) (hk : known.hasColors = true)
    (ht : hasPlace (types ++ [some .IDAT]) .IDAT = true) (parts : List ByteArray) (hs : ∀ part ∈ parts, part.size ≤ mostLength) (data : ByteArray) {n : Nat} (hn : n ≠ 0) :
    Adds (.within known chunks data types) n (parts.map fun part => chunkWith ct (.IDAT ⟨part⟩)) (.within known chunks (data ++ joined parts) types) := by
  induction parts generalizing data n with
  | nil => rw [show joined [] = .empty from rfl, ByteArray.append_empty]; exact .nil
  | cons part parts ih =>
    have h1 : part.size ≤ mostLength := hs _ (List.mem_cons_self ..)
    have hadd := add_chunkWith (r := .within known chunks data types) (n := n) (ct := ct) (data := .IDAT ⟨part⟩)
      (known := known) (fun h => absurd h hn) ht rfl (fits_IDAT ct part) h1 rfl rfl
      (fun _ => hk) nofun
    refine .cons (fits_chunkOf _ h1) (hadd.trans rfl) ?_ ?_
    · show (types ++ [some ChunkType.IDAT]).getLast? ≠ _
      rw [List.getLast?_concat]
      nofun
    · have : data ++ joined (part :: parts) = (data ++ part) ++ joined parts := by
        rw [joined_cons, ByteArray.append_assoc]
      rw [this]
      exact ih (fun p hp => hs p (List.mem_cons_of_mem _ hp)) _ (Nat.succ_ne_zero _)

/-- The first of them, too. -/
theorem adds_data {known : Known} {chunks : List ChunkData} {types : List (Option ChunkType)} (ct : Nat) (hk : known.hasColors = true)
    (h1 : hasPlace types .IDAT = true ∧ types.contains (some .IDAT) = false) (h2 : hasPlace (types ++ [some .IDAT]) .IDAT = true) (size : Nat) (data : ByteArray) {n : Nat} (hn : n ≠ 0) :
    Adds (.having known chunks types) n ((split size data).map fun part => chunkWith ct (.IDAT ⟨part⟩)) (.within known chunks data types) := by
  have hs := size_split (size := size) (data := data)
  have hj := joined_split size data
  cases hp : split size data with
  | nil => exact absurd hp split_ne_nil
  | cons part parts =>
    rw [hp] at hs hj
    have hsize : part.size ≤ mostLength := hs _ (List.mem_cons_self ..)
    have hadd := add_chunkWith (r := .having known chunks types) (n := n) (ct := ct) (data := .IDAT ⟨part⟩) (known := known) (fun h => absurd h hn) h1.1 rfl (fits_IDAT ct part)
      hsize rfl rfl (fun _ => hk) nofun
    have hkeep : (Reading.having known chunks types).keep .IDAT (.IDAT ⟨part⟩) = .within known chunks part types := by
      simp only [Reading.keep, Reading.having, Reading.within, remember_new h1.2]
    refine .cons (fits_chunkOf _ hsize) (hadd.trans (congrArg _ hkeep)) ?_ ?_
    · show (types ++ [some ChunkType.IDAT]).getLast? ≠ _
      rw [List.getLast?_concat]
      nofun
    · have := adds_parts (chunks := chunks) ct hk h2 parts (fun p hp => hs p (List.mem_cons_of_mem _ hp)) part (Nat.succ_ne_zero n)
      rw [← joined_cons, hj] at this
      exact this

/-! ## The whole image -/

/-- An image whose parts say nothing wrong: what a datastream can have. -/
structure Image.IsValid (image : Image) : Prop where
  header : image.header.IsValid
  palette : image.HasPalette
  transparency : ∀ data, image.transparency = some data → (tRNS.layout image.header.type.colorType).fits data = true ∧
    wrongs { header := image.header.data, colors := image.palette.size } (.tRNS data) = []
  scanlines : image.scanlines.size = image.header.size

/-- Whether something makes zlib datastreams of all data. -/
def MakesZlib (compress : ByteArray → ByteArray) : Prop := ∀ data : ByteArray,
  let r := Compression.Zlib.decode (compress data) { output := some data.size }
  r.output = data ∧ r.used = (compress data).size ∧ r.ended = .done

/-- The depths that an encoder writes down with an image. -/
def Image.AllowsDepths (image : Image) (depths : sBIT) : Prop :=
  (sBIT.layout image.header.type.colorType).fits depths = true ∧ wrongs { header := image.header.data } (.sBIT depths) = []

theorem size_filterPasses {types : Nat → FilterType} {pixelBytes : Nat} {data : ByteArray} (passes : List Reduced) (n : Nat) (out : ByteArray) :
    (filterPasses types pixelBytes data passes n out).size = out.size + (passes.map fun r => r.rows * (r.rowBytes + 1)).sum := by
  induction passes generalizing n out with
  | nil => rfl
  | cons r rest ih => rw [filterPasses, ih, size_filterRows, List.map_cons, List.sum_cons]; omega

theorem Header.size_filter (h : Header) (types : Nat → FilterType) (data : ByteArray) : (h.filter types data).size = h.filteredSize :=
  (size_filterPasses _ _ _).trans (Nat.zero_add _)

theorem bitsPerPixel_pos {h : Header} (hv : h.IsValid) : 0 < h.bitsPerPixel := by
  have hc := channels_pos h
  have hd : 0 < h.bitDepth := by
    have := isDepth_of_mem (type := h.type) (d := h.bitDepth) (by rw [List.contains_eq_mem]; exact decide_eq_true hv.depth)
    unfold IsDepth at this
    omega
  exact Nat.mul_pos hd hc

/-- The image data that an encoder writes give the scanlines. -/
theorem Header.decompress_compress {h : Header} (hv : h.IsValid) {compress : ByteArray → ByteArray} (hc : MakesZlib compress) (types : Nat → FilterType) {scanlines : ByteArray}
    (hs : scanlines.size = h.size) : h.decompress (compress (h.filter types scanlines)) = (scanlines, true, []) := by
  obtain ⟨h1, h2, h3⟩ := hc (h.filter types scanlines)
  rw [Header.size_filter] at h1 h2 h3
  unfold Header.decompress
  dsimp only
  rw [h1, h2, h3, h.reconstruct_filter types hs (bitsPerPixel_pos hv)]
  dsimp only
  rw [ite_eq_right (Nat.lt_irrefl _)]

/-- The chunks before the image data. -/
def Image.before (image : Image) (depths : Option sBIT) : List ChunkData :=
  [.IHDR image.header.data] ++ (depths.map ChunkData.sBIT).toList ++ (if image.palette.isEmpty then [] else [.PLTE ⟨image.palette⟩]) ++
    (image.transparency.map ChunkData.tRNS).toList

/-- The types of such chunks, by which ones there are. -/
def typesBefore (depths palette transparency : Bool) : List (Option ChunkType) :=
  [some .IHDR] ++ (if depths then [some .sBIT] else []) ++ (if palette then [some .PLTE] else []) ++ (if transparency then [some .tRNS] else [])

theorem places_before : (hasPlace (typesBefore false false false) .sBIT = true ∧ (typesBefore false false false).contains (some .sBIT) = false) ∧
    (∀ a, hasPlace (typesBefore a false false) .PLTE = true ∧ (typesBefore a false false).contains (some .PLTE) = false) ∧
    (∀ a b, hasPlace (typesBefore a b false) .tRNS = true ∧ (typesBefore a b false).contains (some .tRNS) = false) ∧
    (∀ a b c, hasPlace (typesBefore a b c) .IDAT = true ∧ (typesBefore a b c).contains (some .IDAT) = false) ∧
    (∀ a b c, hasPlace (typesBefore a b c ++ [some .IDAT]) .IDAT = true) ∧
    ∀ a b c, hasPlace (typesBefore a b c ++ [some .IDAT]) .IEND = true ∧ (typesBefore a b c ++ [some ChunkType.IDAT]).contains (some .IEND) = false := by
  decide

theorem typesBefore_tRNS (a b : Bool) : typesBefore a b true = typesBefore a b false ++ [some .tRNS] := by cases a <;> cases b <;> rfl

theorem size_sBIT {ct : Nat} {x : sBIT} (h : (sBIT.layout ct).fits x = true) : ((sBIT.layout ct).write x).size ≤ mostLength := by
  have small {n : Nat} (h : n ≤ 4) : n ≤ mostLength := Nat.le_trans h (by decide)
  unfold sBIT.layout at h ⊢
  split at h <;> cases x <;> first | cases h | refine small ?_
  · show (Raster.bigEndianBytes 1 _).size ≤ 4
    rw [Raster.size_bigEndianBytes]; decide
  · show (Raster.bigEndianBytes 1 _ ++ (Raster.bigEndianBytes 1 _ ++ Raster.bigEndianBytes 1 _)).size ≤ 4
    simp only [ByteArray.size_append, Raster.size_bigEndianBytes]; decide
  · show (Raster.bigEndianBytes 1 _ ++ (Raster.bigEndianBytes 1 _ ++ Raster.bigEndianBytes 1 _)).size ≤ 4
    simp only [ByteArray.size_append, Raster.size_bigEndianBytes]; decide
  · show (Raster.bigEndianBytes 1 _ ++ Raster.bigEndianBytes 1 _).size ≤ 4
    simp only [ByteArray.size_append, Raster.size_bigEndianBytes]; decide
  · show (Raster.bigEndianBytes 1 _ ++ (Raster.bigEndianBytes 1 _ ++ (Raster.bigEndianBytes 1 _ ++ Raster.bigEndianBytes 1 _))).size ≤ 4
    simp only [ByteArray.size_append, Raster.size_bigEndianBytes]; decide

theorem size_tRNS {ct : Nat} {x : tRNS} (h : (tRNS.layout ct).fits x = true) (hs : ∀ alphas, x = .colorType3 alphas → alphas.size ≤ 256) :
    ((tRNS.layout ct).write x).size ≤ mostLength := by
  have small {n : Nat} (h : n ≤ 256) : n ≤ mostLength := Nat.le_trans h (by decide)
  unfold tRNS.layout at h ⊢
  split at h <;> cases x <;> first | cases h | refine small ?_
  · show (Raster.bigEndianBytes 2 _).size ≤ 256
    rw [Raster.size_bigEndianBytes]; decide
  · show (Raster.bigEndianBytes 2 _ ++ (Raster.bigEndianBytes 2 _ ++ Raster.bigEndianBytes 2 _)).size ≤ 256
    simp only [ByteArray.size_append, Raster.size_bigEndianBytes]; decide
  · next alphas =>
    show (Layout.writeArray (Layout.number 1) alphas).size ≤ 256
    rw [Layout.writeArray_eq, size_writeAll (n := 1) _ _ fun x _ => Raster.size_bigEndianBytes .., Nat.one_mul]
    exact hs alphas rfl

theorem palette_le {image : Image} (hv : image.IsValid) : image.palette.size ≤ 256 := by
  have := hv.palette.size
  have hd := hv.header.depth
  cases h : image.header.type <;> rw [h] at this hd <;> dsimp only at this <;> try omega
  simp only [ImageType.bitDepths, List.mem_cons, List.not_mem_nil, or_false] at hd
  refine Nat.le_trans this.2 ?_
  rcases hd with hd | hd | hd | hd <;> rw [hd] <;> decide

theorem adds_before {image : Image} (hv : image.IsValid) {depths : Option sBIT} (hd : ∀ d, depths = some d → image.AllowsDepths d) :
    Adds {} 0 ((image.before depths).map (chunkWith image.header.type.colorType))
      (.having { header := image.header.data, colors := image.palette.size } (image.before depths) (typesBefore depths.isSome (!image.palette.isEmpty) image.transparency.isSome)) := by
  obtain ⟨p1, p2, p3, -⟩ := places_before
  unfold Image.before
  simp only [List.map_append]
  -- The depths.
  have h1 : Adds (.having { header := image.header.data } [.IHDR image.header.data] (typesBefore false false false)) 1
      ((depths.map ChunkData.sBIT).toList.map (chunkWith image.header.type.colorType))
      (.having { header := image.header.data } ([.IHDR image.header.data] ++ (depths.map ChunkData.sBIT).toList) (typesBefore depths.isSome false false)) := by
    cases hs : depths with
    | none => exact .nil
    | some x =>
      obtain ⟨hf, hw⟩ := hd x hs
      exact adds_other (data := .sBIT x) Nat.one_ne_zero (.inl rfl) p1 hf (size_sBIT hf) hw
  -- The palette.
  have h2 (n : Nat) (hn : n ≠ 0) (chunks : List ChunkData) : Adds (.having { header := image.header.data } chunks (typesBefore depths.isSome false false)) n
      ((if image.palette.isEmpty then [] else [ChunkData.PLTE ⟨image.palette⟩]).map (chunkWith image.header.type.colorType))
      (.having { header := image.header.data, colors := image.palette.size } (chunks ++ if image.palette.isEmpty then [] else [.PLTE ⟨image.palette⟩])
        (typesBefore depths.isSome (!image.palette.isEmpty) false)) := by
    cases he : image.palette.isEmpty with
    | true =>
      have : image.palette.size = 0 := of_decide_eq_true he
      simp only [ite_true, List.append_nil, this]
      exact .nil
    | false =>
      have := adds_palette hv.header hv.palette he (chunks := chunks) hn (p2 depths.isSome)
      simp only [Bool.false_eq_true, ite_false]
      cases depths <;> exact this
  -- What is transparent.
  have h3 (n : Nat) (hn : n ≠ 0) (chunks : List ChunkData) : Adds (.having { header := image.header.data, colors := image.palette.size } chunks
        (typesBefore depths.isSome (!image.palette.isEmpty) false)) n
      ((image.transparency.map ChunkData.tRNS).toList.map (chunkWith image.header.type.colorType))
      (.having { header := image.header.data, colors := image.palette.size } (chunks ++ (image.transparency.map ChunkData.tRNS).toList)
        (typesBefore depths.isSome (!image.palette.isEmpty) image.transparency.isSome)) := by
    cases ht : image.transparency with
    | none => rw [show (Option.map ChunkData.tRNS none).toList = [] from rfl, List.append_nil]; exact .nil
    | some x =>
      obtain ⟨hf, hw⟩ := hv.transparency x ht
      have hs : ∀ alphas, x = .colorType3 alphas → alphas.size ≤ 256 := by
        rintro alphas rfl
        have : wrongIf (decide (image.palette.size < alphas.size)) .moreAlphasThanColors = [] := hw
        rw [wrongIf_eq_nil, decide_eq_false_iff_not] at this
        have := palette_le hv
        omega
      have := adds_other (known := { header := image.header.data, colors := image.palette.size }) (chunks := chunks) (n := n) (data := .tRNS x) hn (.inr rfl) (p3 depths.isSome !image.palette.isEmpty) hf
        (size_tRNS hf hs) hw
      rw [show (some x).isSome = true from rfl, typesBefore_tRNS]
      exact this
  have h12 := (adds_header hv.header image.header.type.colorType).append (h1.append (h2 _ (by rw [List.length_map]; omega) _))
  have := h12.append (h3 _ (by simp only [List.length_append, List.length_cons, List.length_map]; omega) _)
  rw [show [chunkWith image.header.type.colorType (.IHDR image.header.data)] =
    [ChunkData.IHDR image.header.data].map (chunkWith image.header.type.colorType) from rfl] at this
  simpa only [List.append_assoc] using this

/-- Nothing is wrong with such chunks as a whole. -/
theorem types_at_last : ∀ a b c, let types := typesBefore a b c ++ [some .IDAT, some .IEND]
    types.contains (some .IDAT) = true ∧ types.contains (some .iCCP) = false ∧ types.contains (some .sRGB) = false ∧ types.contains (some .mDCV) = false := by
  decide

theorem atLast_of_types {r : Reading} {a b c : Bool} (ht : r.types = typesBefore a b c ++ [some .IDAT, some .IEND]) : r.atLast = r := by
  obtain ⟨h1, h2, h3, h4⟩ := types_at_last a b c
  unfold Reading.atLast
  dsimp only
  simp only [ht, h1, h2, h3, h4, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]

/-- What is read of an image that an encoder wrote. -/
theorem read_encode {image : Image} (hv : image.IsValid) (encoder : Encoder) {depths : Option sBIT} (hd : ∀ d, depths = some d → image.AllowsDepths d) :
    read (image.encode encoder (depths.map ChunkData.sBIT).toList) =
      ({ known := some { header := image.header.data, colors := image.palette.size }
         chunks := (image.before depths ++
           [ChunkData.IDAT ⟨encoder.compress (image.header.filter (encoder.filters image.header image.scanlines) image.scanlines)⟩, .IEND {}]).toArray
         types := typesBefore depths.isSome (!image.palette.isEmpty) image.transparency.isSome ++ [some .IDAT, some .IEND] }, .atEnd) := by
  obtain ⟨-, -, -, p4, p5, p6⟩ := places_before
  generalize hdata : encoder.compress (image.header.filter (encoder.filters image.header image.scanlines) image.scanlines) = data
  have hchunks : image.chunks encoder (depths.map ChunkData.sBIT).toList = (image.before depths).map (chunkWith image.header.type.colorType) ++
      (split encoder.part data).map (fun part => chunkWith image.header.type.colorType (.IDAT ⟨part⟩)) ++ [chunkWith image.header.type.colorType (.IEND {})] := by
    unfold Image.chunks Image.before
    dsimp only
    rw [hdata]
    cases depths with
    | none =>
      simp only [Option.map_none, Option.toList, List.filter_nil, List.append_nil, List.map_append, List.map_map]
      rfl
    | some x =>
      have a0 : isFirstFrame [ChunkData.sBIT x] = false := rfl
      have a1 : [ChunkData.sBIT x].filter (placeOf false · = .beforePalette) = [.sBIT x] := rfl
      have a2 : [ChunkData.sBIT x].filter (placeOf false · = .beforeData) = [] := rfl
      have a3 : [ChunkData.sBIT x].filter (placeOf false · = .afterData) = [] := rfl
      simp only [Option.map_some, Option.toList, a0, a1, a2, a3, List.append_nil, List.map_append, List.map_map]
      rfl
  have hk : Known.hasColors { header := image.header.data, colors := image.palette.size } = true := by
    unfold Known.hasColors
    rw [Bool.or_eq_true, bne_iff_ne, bne_iff_ne]
    refine Decidable.or_iff_not_imp_left.2 fun h => ?_
    rw [Decidable.not_not] at h
    show image.palette.size ≠ 0
    have ht : image.header.type = .indexedColor := by
      have := (of?_colorType image.header.type).symm.trans h
      exact Option.some.inj this
    have := hv.palette.size
    rw [ht] at this
    dsimp only at this
    omega
  have h1 := adds_before hv hd
  have h2 := h1.append (adds_data image.header.type.colorType hk (p4 _ _ _) (p5 _ _ _) encoder.part data (n := 0 + ((image.before depths).map (chunkWith image.header.type.colorType)).length)
    (by rw [Nat.zero_add, List.length_map]; unfold Image.before; simp only [List.length_append, List.length_cons]; omega))
  unfold Image.encode
  rw [hchunks]
  have hend : (0 : Nat) ≤ mostLength := Nat.zero_le _
  have hadd := add_chunkWith (r := .within { header := image.header.data, colors := image.palette.size } (image.before depths) data
      (typesBefore depths.isSome (!image.palette.isEmpty) image.transparency.isSome))
    (n := ((image.before depths).map (chunkWith image.header.type.colorType) ++ (split encoder.part data).map (fun part => chunkWith image.header.type.colorType (ChunkData.IDAT ⟨part⟩))).length)
    (ct := image.header.type.colorType) (data := .IEND {}) (known := { header := image.header.data, colors := image.palette.size })
    (by intro h; rw [List.length_append, List.length_map] at h; unfold Image.before at h; simp only [List.length_append, List.length_cons] at h; omega)
    (p6 _ _ _).1 rfl rfl hend rfl rfl nofun nofun
  -- What the last chunk makes of the reading.
  have hkeep : (Reading.within { header := image.header.data, colors := image.palette.size } (image.before depths) data
      (typesBefore depths.isSome (!image.palette.isEmpty) image.transparency.isSome)).keep .IEND (.IEND {}) =
      { known := some { header := image.header.data, colors := image.palette.size }
        chunks := (image.before depths ++ [ChunkData.IDAT ⟨data⟩, .IEND {}]).toArray
        types := typesBefore depths.isSome (!image.palette.isEmpty) image.transparency.isSome ++ [some .IDAT, some .IEND] } := by
    simp only [Reading.keep, Reading.within, Reading.closed, Reading.learn, List.push_toArray, List.append_assoc, remember_new (p6 _ _ _).2]
    rfl
  rw [show typeOf (.IEND {}) = .IEND from rfl, hkeep] at hadd
  have hfit : Chunk.layout.fits (chunkWith image.header.type.colorType (.IEND {})) = true ∧ (chunkWith image.header.type.colorType (.IEND {})).chunkData.size ≤ mostLength :=
    fits_chunkOf .IEND (data := .empty) hend
  rw [read_datastream h2 hfit hadd ?_]
  · exact Prod.ext (atLast_of_types rfl) rfl
  · show (typesBefore depths.isSome (!image.palette.isEmpty) image.transparency.isSome ++ [some ChunkType.IDAT, some ChunkType.IEND]).getLast? = _
    rw [List.getLast?_append]
    rfl

/-- What the chunks of an encoder say of an image. -/
theorem find_before (image : Image) (depths : Option sBIT) (data : ByteArray) :
    let chunks := (image.before depths ++ [ChunkData.IDAT ⟨data⟩, .IEND {}]).toArray
    chunks.findSome? significantIn = depths ∧ (chunks.findSome? colorsIn).getD #[] = image.palette ∧ chunks.findSome? transparencyIn = image.transparency ∧
      chunks.findSome? imageDataIn = some data := by
  dsimp only
  simp only [List.findSome?_toArray]
  unfold Image.before
  cases depths <;> cases he : image.palette.isEmpty <;> cases ht : image.transparency <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] <;> refine ⟨rfl, ?_, rfl, rfl⟩ <;> first | rfl | exact (Array.isEmpty_iff.1 he).symm

/-- Without limits every image is within them. -/
theorem header?_of (r : Reading) : r.header? = r.known.bind fun known => headerOf known.header := by
  unfold Reading.header?
  cases r.known.bind fun known => headerOf known.header <;> rfl

/-- A limit that an image is not beyond changes nothing, and beyond one there is no image. -/
theorem header?_limits (r : Reading) (limits : Limits) : r.header? limits = r.header?.filter fun header => (limits.beyond? header.width header.height).isNone := by
  rw [header?_of]
  rfl

/-- The image of a reading with these chunks. -/
theorem static?_of {image : Image} (hv : image.header.IsValid) {colors : Nat} {chunks : Array ChunkData} {types : List (Option ChunkType)} {data : ByteArray}
    (h1 : (chunks.findSome? colorsIn).getD #[] = image.palette) (h2 : chunks.findSome? transparencyIn = image.transparency) (h3 : chunks.findSome? imageDataIn = some data)
    (hd : image.header.decompress data = (image.scanlines, true, [])) :
    Reading.static? { known := some { header := image.header.data, colors }, chunks, types } =
      some ⟨image, true, if image.hasIndexBeyond then [.indexBeyondPalette] else []⟩ := by
  unfold Reading.static?
  rw [header?_of, show (Reading.known { known := some { header := image.header.data, colors }, chunks, types }).bind (fun known => headerOf known.header) = headerOf image.header.data from rfl,
    headerOf_data hv]
  unfold Reading.find?
  dsimp only [bind, Option.bind_some]
  rw [h3]
  dsimp only [Option.bind_some, pure]
  congr 1
  unfold Reading.decode
  rw [hd]
  dsimp only
  have : Reading.imageOf { known := some { header := image.header.data, colors }, chunks, types } image.header image.scanlines = image := by
    unfold Reading.imageOf Reading.find?
    dsimp only
    rw [h1, h2]
  rw [this]

/-- spec 066 FR14, FR17: an image that an encoder writes is the image that a decoder reads, with nothing wrong and with the depths that were written down. This is so for every image,
every way to make zlib datastreams, every choice of filter types and every size of the parts. -/
theorem png_round_trip {image : Image} (hv : image.IsValid) {encoder : Encoder} (hc : MakesZlib encoder.compress) {depths : Option sBIT}
    (hd : ∀ d, depths = some d → image.AllowsDepths d) :
    let all := read (image.encode encoder (depths.map ChunkData.sBIT).toList)
    all.2 = .atEnd ∧ all.1.problems = #[] ∧ all.1.find? significantIn = depths ∧
      all.1.static? = some ⟨image, true, if image.hasIndexBeyond then [.indexBeyondPalette] else []⟩ := by
  rw [read_encode hv encoder hd]
  obtain ⟨h1, h2, h3, h4⟩ := find_before image depths (encoder.compress (image.header.filter (encoder.filters image.header image.scanlines) image.scanlines))
  exact ⟨rfl, rfl, h1, static?_of hv.header h2 h3 h4 (Header.decompress_compress hv.header hc _ hv.scanlines)⟩

end Images.Png
