import Images.Png.EncodeLaws

/-!
# More bytes never show fewer pixels (PNG 3 §13.8, §13.10)

"The compression technique used in this specification does not require the entire compressed datastream to be available before decompression can start. Display can therefore
commence before the entire decompressed datastream is available." (§13.8) What is shown of the first bytes of a file stays when more of them come: first for scanlines, then for the
chunks one after the other, then for the pixels of the image.
-/

namespace Images.Png

open Images.Gen.Png
open Raster (Layout)

/-! ## Scanlines -/

theorem begins_append (a b : ByteArray) : Begins a (a ++ b) :=
  ⟨by rw [ByteArray.size_append]; omega, fun k hk => Compression.getElem!_append_left b hk⟩

theorem begins_reconRow {type : FilterType} {pixelBytes rowBytes : Nat} {isFirst : Bool} {data : ByteArray} (more i start : Nat) (out : ByteArray) :
    Begins out (reconRow type pixelBytes rowBytes isFirst data more i start out) := by
  induction more generalizing i start out with
  | zero => exact .refl _
  | succ more ih => exact (begins_push _ _).trans (ih ..)

theorem begins_reconRows {pixelBytes rowBytes : Nat} {data : ByteArray} (rows : Nat) (isFirst : Bool) (start : Nat) (out : ByteArray) :
    Begins out (reconRows pixelBytes rowBytes data rows isFirst start out).1 := by
  induction rows generalizing isFirst start out with
  | zero => exact .refl _
  | succ rows ih =>
    rw [reconRows]
    split
    · split
      · exact .refl _
      · exact (begins_reconRow ..).trans (ih ..)
    · exact .refl _

theorem begins_reconPasses {pixelBytes : Nat} {data : ByteArray} (passes : List Reduced) (start : Nat) (out : ByteArray) :
    Begins out (reconPasses pixelBytes data passes start out).1 := by
  induction passes generalizing start out with
  | nil => exact .refl _
  | cons r rest ih =>
    have := begins_reconRows (pixelBytes := pixelBytes) (rowBytes := r.rowBytes) (data := data) r.rows true start out
    rw [reconPasses]
    split
    · next h => rw [h] at this; exact this.trans (ih ..)
    · next h => rw [h] at this; exact this

/-- A scanline comes out the same when only the bytes behind it are others. -/
theorem reconRow_congr {type : FilterType} {pixelBytes rowBytes : Nat} {isFirst : Bool} {data data' : ByteArray} (more i start : Nat) (out : ByteArray)
    (h : ∀ k < more, data'[start + k]! = data[start + k]!) :
    reconRow type pixelBytes rowBytes isFirst data' more i start out = reconRow type pixelBytes rowBytes isFirst data more i start out := by
  induction more generalizing i start out with
  | zero => rfl
  | succ more ih =>
    rw [reconRow, reconRow]
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    dsimp only
    rw [h0]
    exact ih _ _ _ fun k hk => by have := h (k + 1) (by omega); rwa [Nat.add_assoc, Nat.add_comm 1 k]

/-- With more bytes the scanlines are the same or go on, and are the same where they did not end for want of bytes. -/
theorem reconRows_grows {pixelBytes rowBytes : Nat} (data more : ByteArray) (rows : Nat) (isFirst : Bool) (start : Nat) (out : ByteArray) :
    let a := reconRows pixelBytes rowBytes data rows isFirst start out
    let b := reconRows pixelBytes rowBytes (data ++ more) rows isFirst start out
    (a.2.1 ≠ .needsInput → b = a) ∧ Begins a.1 b.1 := by
  induction rows generalizing isFirst start out with
  | zero => exact ⟨fun _ => rfl, .refl _⟩
  | succ rows ih =>
    dsimp only
    by_cases hs : start + 1 + rowBytes ≤ data.size
    · have hs' : start + 1 + rowBytes ≤ (data ++ more).size := by rw [ByteArray.size_append]; omega
      have h0 : (data ++ more)[start]! = data[start]! := Compression.getElem!_append_left more (by omega)
      rw [reconRows, reconRows, ite_eq_left hs, ite_eq_left hs', h0]
      cases hf : FilterType.of? data[start]!.toNat with
      | none => exact ⟨fun _ => rfl, .refl _⟩
      | some type =>
        dsimp only
        rw [reconRow_congr (data := data) (data' := data ++ more) rowBytes 0 (start + 1) out fun k hk => Compression.getElem!_append_left more (by omega)]
        exact ih ..
    · have ha : reconRows pixelBytes rowBytes data (rows + 1) isFirst start out = (out, .needsInput, start) := by rw [reconRows, ite_eq_right hs]
      rw [ha]
      exact ⟨fun h => absurd rfl h, begins_reconRows ..⟩

theorem reconPasses_grows {pixelBytes : Nat} (data more : ByteArray) (passes : List Reduced) (start : Nat) (out : ByteArray) :
    Begins (reconPasses pixelBytes data passes start out).1 (reconPasses pixelBytes (data ++ more) passes start out).1 := by
  induction passes generalizing start out with
  | nil => exact .refl _
  | cons r rest ih =>
    obtain ⟨h1, h2⟩ := reconRows_grows (pixelBytes := pixelBytes) (rowBytes := r.rowBytes) data more r.rows true start out
    generalize ha : reconRows pixelBytes r.rowBytes data r.rows true start out = a at h1 h2
    obtain ⟨out1, ended, next⟩ := a
    rw [reconPasses, reconPasses, ha]
    cases ended with
    | done => rw [h1 nofun]; exact ih ..
    | filterType k => rw [h1 nofun]; exact .refl _
    | needsInput =>
      dsimp only at h2 ⊢
      refine h2.trans ?_
      split
      · next h => rw [h]; exact begins_reconPasses ..
      · next h => rw [h]; exact .refl _

/-- With more compressed data there are more scanlines, and the first ones are the same. -/
theorem Header.decompress_grows (h : Header) (data more : ByteArray) : Begins (h.decompress data).1 (h.decompress (data ++ more)).1 := by
  obtain ⟨bs, hb⟩ := (Compression.Zlib.zlib_is_faithful { output := some h.filteredSize } .standard []).grows data more
  have fst (data : ByteArray) : (h.decompress data).1 = (h.reconstruct (Compression.Zlib.decode data { output := some h.filteredSize }).output).1 := by
    unfold Header.decompress
    dsimp only
    split <;> rfl
  rw [fst, fst, hb]
  exact reconPasses_grows ..

/-! ## Pixels -/

/-- The bits of a sample are among those of its pixel. -/
theorem le_bits {h : Header} {pixel c : Nat} (hc : c < h.channels) : (pixel * h.channels + c) * h.bitDepth + h.bitDepth ≤ (pixel + 1) * h.bitsPerPixel := by
  unfold Header.bitsPerPixel
  rw [Nat.mul_comm h.bitDepth h.channels, ← Nat.mul_assoc, ← Nat.succ_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [Nat.succ_mul]
  omega

/-- A pixel that is there is there in more bytes, and has the same samples. -/
theorem sample_grows {h : Header} (hv : h.IsValid) {a b : ByteArray} (hab : Begins a b) {x y : Nat} (hp : h.isThere a x y = true) :
    h.isThere b x y = true ∧ ∀ c < h.channels, h.sample b x y c = h.sample a x y c := by
  unfold Header.isThere at hp ⊢
  dsimp only at hp ⊢
  rw [decide_eq_true_eq] at hp ⊢
  refine ⟨Nat.le_trans hp hab.1, fun c hc => ?_⟩
  unfold Header.sample
  dsimp only
  generalize h.place x y = place at hp
  obtain ⟨start, pixel⟩ := place
  dsimp only at hp ⊢
  have hd := isDepth_of_mem (type := h.type) (d := h.bitDepth) (by rw [List.contains_eq_mem]; exact decide_eq_true hv.depth)
  have h0 : 0 < h.bitDepth := by unfold IsDepth at hd; omega
  have hlt := le_bits (pixel := pixel) hc
  unfold Header.rowBytes at hp
  generalize pixel * h.channels + c = k at hlt
  generalize (pixel + 1) * h.bitsPerPixel = bits at hlt hp
  unfold sampleAt
  split
  · next h16 =>
    rw [h16] at hlt
    rw [hab.2 (start + 2 * k) (by omega), hab.2 (start + 2 * k + 1) (by omega)]
  · rw [hab.2 (start + k * h.bitDepth / 8) (by omega)]

/-! ## Places that are closed -/

/-- A rule of table 7 that a chunk of a type would break. -/
theorem no_place {types : List (Option ChunkType)} {type : ChunkType} (rule : Images.Png.Rule ChunkType) (hm : rule ∈ criticalChunks ++ ancillaryChunks)
    (hr : (decide (rule.chunkType = type) || rule.constraints.any (·.others.contains type)) = true) (hh : rule.holdsSoFar (types ++ [some type]) = false) :
    hasPlace types type = false := by
  unfold hasPlace
  rw [Bool.and_eq_false_iff, List.all_eq_false]
  exact .inr ⟨rule, hm, by rw [hr, hh]; decide⟩

theorem dropWhile_ne_nil {α : Type} {p : α → Bool} {xs : List α} {x : α} (hx : x ∈ xs) (hp : p x = false) : (xs.dropWhile p).isEmpty = false := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.dropWhile_cons]
    split
    · next hy =>
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hp] at hy; cases hy
      · exact ih hx
    · rfl

/-- What stands behind an element that is not dropped is left. -/
theorem dropWhile_concat {α : Type} {p : α → Bool} {xs : List α} {x : α} (hx : x ∈ xs) (hp : p x = false) (y : α) : (xs ++ [y]).dropWhile p = xs.dropWhile p ++ [y] := by
  rw [List.dropWhile_append, dropWhile_ne_nil hx hp]
  rfl

theorem contains_concat {types : List (Option ChunkType)} (type : Option ChunkType) : (types ++ [type]).contains type = true := by
  rw [List.contains_append]
  simp

/-- Behind image data there is no palette and nothing that says what is transparent. -/
theorem no_place_behind_data {types : List (Option ChunkType)} (h : types.contains (some .IDAT) = true) :
    hasPlace types .PLTE = false ∧ hasPlace types .tRNS = false := by
  have hm : some ChunkType.IDAT ∈ types := List.contains_iff_mem.1 h
  have hp : ∀ own : ChunkType, (Constraint.before [ChunkType.IDAT]).holds own (types ++ [some own]) = false := by
    intro own
    show (!((types ++ [some own]).dropWhile fun one => !one.any [ChunkType.IDAT].contains).contains (some own)) = false
    rw [dropWhile_concat hm rfl, contains_concat]
    rfl
  constructor
  · refine no_place ⟨.PLTE, false, false, [.before [.IDAT]]⟩ (by decide) (by decide) ?_
    unfold Rule.holdsSoFar
    simp only [List.all_cons, List.all_nil, hp, Constraint.isAdvice, Bool.or_self, Bool.false_and, Bool.and_false]
  · refine no_place ⟨.tRNS, false, false, [.after [.PLTE], .before [.IDAT]]⟩ (by decide) (by decide) ?_
    unfold Rule.holdsSoFar
    simp only [List.all_cons, List.all_nil, hp, Constraint.isAdvice, Bool.or_self, Bool.false_and, Bool.and_false]

/-- There is no second header. -/
theorem no_second_header {types : List (Option ChunkType)} (h : types ≠ []) : hasPlace types .IHDR = false := by
  refine no_place ⟨.IHDR, true, false, [.first]⟩ (by decide) (by decide) ?_
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
  have : (Constraint.first : Constraint ChunkType).holds .IHDR (x :: xs ++ [some .IHDR]) = false := by
    show (!((x :: xs ++ [some ChunkType.IHDR]).drop 1).contains (some .IHDR)) = false
    rw [show (x :: xs ++ [some ChunkType.IHDR]).drop 1 = xs ++ [some .IHDR] from rfl, contains_concat]
    rfl
  unfold Rule.holdsSoFar
  simp only [List.all_cons, List.all_nil, this, Constraint.isAdvice, Bool.or_self, Bool.false_and, Bool.and_false]

/-- Whether something stands behind image data. -/
def IsInterrupted (types : List (Option ChunkType)) : Prop := ∃ before after x, types = before ++ some .IDAT :: x :: after ∧ x ≠ some .IDAT

theorem no_more_data {types : List (Option ChunkType)} (h : IsInterrupted types) : hasPlace types .IDAT = false := by
  obtain ⟨before, after, x, rfl, hx⟩ := h
  refine no_place ⟨.IDAT, true, true, [.consecutive]⟩ (by decide) (by decide) ?_
  have : (Constraint.consecutive : Constraint ChunkType).holds .IDAT ((before ++ some .IDAT :: x :: after) ++ [some .IDAT]) = false := by
    show (!((((before ++ some ChunkType.IDAT :: x :: after) ++ [some ChunkType.IDAT]).dropWhile (· != some ChunkType.IDAT)).dropWhile (· == some ChunkType.IDAT)).contains
      (some ChunkType.IDAT)) = false
    have hm : some ChunkType.IDAT ∈ before ++ some .IDAT :: x :: after := List.mem_append_right _ (List.mem_cons_self ..)
    have hx' : x ∈ (before ++ some ChunkType.IDAT :: x :: after).dropWhile (· != some .IDAT) := by
      rw [List.dropWhile_append]
      split
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [dropWhile_concat hm (by decide), dropWhile_concat hx' (by simpa using hx), contains_concat]
    rfl
  unfold Rule.holdsSoFar
  simp only [List.all_cons, List.all_nil, this, Constraint.isAdvice, Bool.or_self, Bool.false_and, Bool.and_false]

theorem contains_remember (types : List (Option ChunkType)) (type other : Option ChunkType) :
    (remember types type).contains other = (types.contains other || type == other) := by
  unfold remember
  split
  · next h =>
    rw [Bool.and_eq_true] at h
    by_cases he : type = other
    · subst he; rw [h.1]; rfl
    · rw [show (type == other) = false from beq_eq_false_iff_ne.2 he, Bool.or_false]
  · rw [List.contains_append]
    congr 1
    rw [List.contains_cons, List.contains_nil, Bool.or_false, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact eq_comm

theorem interrupted_remember {types : List (Option ChunkType)} (type : Option ChunkType) (h : IsInterrupted types) : IsInterrupted (remember types type) := by
  obtain ⟨before, after, x, rfl, hx⟩ := h
  unfold remember
  split
  · exact ⟨before, after, x, rfl, hx⟩
  · exact ⟨before, after ++ [type], x, by simp, hx⟩

theorem interrupted_of_last {types : List (Option ChunkType)} {type : Option ChunkType} (h : types.getLast? = some (some .IDAT)) (ht : type ≠ some .IDAT) :
    IsInterrupted (remember types type) := by
  obtain ⟨before, rfl⟩ := List.getLast?_eq_some_iff.1 h
  unfold remember
  rw [List.getLast?_concat]
  exact ⟨before, [], type, by simp, ht⟩

/-! ## One more chunk -/

/-- The image data so far, whether more can come or not. -/
def Reading.data? (r : Reading) : Option ByteArray := (r.find? imageDataIn).or r.imageData

/-- What is so of a reading that `n` chunks were added to. -/
structure Reading.IsSound (r : Reading) (n : Nat) : Prop where
  first : n = 0 → r.known = none
  header : r.known.isSome = true → r.types ≠ []
  types : r.types.contains (some .IDAT) = r.data?.isSome
  open' : r.imageData.isSome = true → r.find? imageDataIn = none ∧ r.types.getLast? = some (some .IDAT)
  closed : (r.find? imageDataIn).isSome = true → IsInterrupted r.types

/-- What stays of a reading when it goes on: the header, the image data, and once there are any of these the colors. -/
structure Continues (a b : Reading) : Prop where
  header : ∀ known, a.known = some known → ∃ known', b.known = some known' ∧ known'.header = known.header
  data : ∀ data, a.data? = some data → ∃ more, b.data? = some (data ++ more)
  colors : a.data?.isSome = true → b.find? colorsIn = a.find? colorsIn ∧ b.find? transparencyIn = a.find? transparencyIn

theorem Continues.refl (a : Reading) : Continues a a :=
  ⟨fun k h => ⟨k, h, rfl⟩, fun d h => ⟨.empty, by rw [h, ByteArray.append_empty]⟩, fun _ => ⟨rfl, rfl⟩⟩

theorem Continues.trans {a b c : Reading} (h : Continues a b) (h' : Continues b c) : Continues a c := by
  refine ⟨fun k hk => ?_, fun d hd => ?_, fun ha => ?_⟩
  · obtain ⟨k', hk', e⟩ := h.header k hk
    obtain ⟨k'', hk'', e'⟩ := h'.header k' hk'
    exact ⟨k'', hk'', e'.trans e⟩
  · obtain ⟨m, hm⟩ := h.data d hd
    obtain ⟨m', hm'⟩ := h'.data _ hm
    exact ⟨m ++ m', by rw [hm', ByteArray.append_assoc]⟩
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ha
    obtain ⟨m, hm⟩ := h.data d hd
    obtain ⟨h1, h2⟩ := h.colors ha
    obtain ⟨h3, h4⟩ := h'.colors (by rw [hm]; rfl)
    exact ⟨h3.trans h1, h4.trans h2⟩

/-- Problems are not looked at. -/
theorem sound_problems {r : Reading} {n : Nat} (h : r.IsSound n) (p : Array Problem) : ({ r with problems := p } : Reading).IsSound n :=
  ⟨h.first, h.header, h.types, h.open', h.closed⟩

theorem continues_problems {a b : Reading} (h : Continues a b) (p q : Array Problem) : Continues { a with problems := p } { b with problems := q } :=
  ⟨h.header, h.data, h.colors⟩

theorem continues_note (r : Reading) (p : Problem) : Continues r (r.note p) := ⟨(Continues.refl r).header, (Continues.refl r).data, (Continues.refl r).colors⟩

theorem sound_succ {r : Reading} {n : Nat} (h : r.IsSound n) : r.IsSound (n + 1) := ⟨nofun, h.header, h.types, h.open', h.closed⟩

theorem find_push {α : Type} (chunks : Array ChunkData) (x : ChunkData) (f : ChunkData → Option α) : (chunks.push x).findSome? f = (chunks.findSome? f).or (f x) :=
  Array.findSome?_push

/-- The image data that are over are a chunk. -/
theorem closed_parts (r : Reading) :
    r.closed.known = r.known ∧ r.closed.types = r.types ∧ r.closed.imageData = none ∧ r.closed.find? imageDataIn = r.data? ∧ r.closed.find? colorsIn = r.find? colorsIn ∧
      r.closed.find? transparencyIn = r.find? transparencyIn := by
  unfold Reading.closed Reading.data?
  split
  · next hd => exact ⟨rfl, rfl, hd, by rw [hd, Option.or_none], rfl, rfl⟩
  · next d hd =>
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · show (r.chunks.push _).findSome? _ = _
      rw [find_push, hd]
      rfl
    · show (r.chunks.push _).findSome? _ = _
      rw [find_push]
      exact Option.or_none
    · show (r.chunks.push _).findSome? _ = _
      rw [find_push]
      exact Option.or_none

theorem learn_parts (r : Reading) (data : ChunkData) : (r.learn data).chunks = r.chunks ∧ (r.learn data).types = r.types ∧ (r.learn data).imageData = r.imageData := by
  cases data <;> exact ⟨rfl, rfl, rfl⟩

/-- What a chunk that is kept makes of a reading, for image data. -/
theorem keep_data {r : Reading} {n : Nat} (h : r.IsSound n) (hp : hasPlace r.types .IDAT = true) (more : ByteArray) :
    (r.keep .IDAT (.IDAT ⟨more⟩)).IsSound (n + 1) ∧ Continues r (r.keep .IDAT (.IDAT ⟨more⟩)) ∧ (r.keep .IDAT (.IDAT ⟨more⟩)).data? = some (r.data?.getD .empty ++ more) := by
  have hc : r.find? imageDataIn = none := by
    cases hf : r.find? imageDataIn with
    | none => rfl
    | some d =>
      have := no_more_data (h.closed (by rw [hf]; rfl))
      rw [hp] at this
      cases this
  unfold Reading.keep
  split
  · next d hd =>
    have hdata : r.data? = some d := by unfold Reading.data?; rw [hc, hd]; rfl
    have hdata' : ({ r with imageData := some (d ++ more) } : Reading).data? = some (d ++ more) := by
      show (r.find? imageDataIn).or _ = _
      rw [hc]; rfl
    refine ⟨⟨nofun, h.header, ?_, fun _ => ⟨hc, (h.open' (by rw [hd]; rfl)).2⟩, h.closed⟩, ⟨fun k hk => ⟨k, hk, rfl⟩, fun d' hd' => ?_, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
    · rw [hdata']; exact h.types.trans (by rw [hdata]; rfl)
    · rw [hdata] at hd'; cases hd'; exact ⟨more, hdata'⟩
    · rw [hdata', hdata]; rfl
  · next hd =>
    have hdata : r.data? = none := by unfold Reading.data?; rw [hc, hd]; rfl
    have hnew : r.types.contains (some .IDAT) = false := by rw [h.types, hdata]; rfl
    have hdata' : ({ r with imageData := some more, types := remember r.types (some .IDAT) } : Reading).data? = some more := by
      show (r.find? imageDataIn).or _ = _
      rw [hc]; rfl
    refine ⟨⟨nofun, fun _ => ?_, ?_, fun _ => ⟨hc, ?_⟩, fun hs => ?_⟩, ⟨fun k hk => ⟨k, hk, rfl⟩, fun d' hd' => ?_, fun hs => ?_⟩, ?_⟩
    · show remember r.types _ ≠ []
      rw [remember_new hnew]; simp
    · show (remember r.types _).contains _ = _
      rw [hdata', remember_new hnew, contains_concat]; rfl
    · show (remember r.types _).getLast? = _
      rw [remember_new hnew, List.getLast?_concat]
    · have : (r.find? imageDataIn).isSome = true := hs
      rw [hc] at this; cases this
    · rw [hdata] at hd'; cases hd'
    · rw [hdata] at hs; cases hs
    · rw [hdata', hdata]
      show _ = some (.empty ++ more)
      rw [ByteArray.empty_append]

/-- The same for any other chunk. -/
theorem keep_other {r : Reading} {n : Nat} (h : r.IsSound n) {data : ChunkData} (ht : typeOf data ≠ .IDAT) (hp : hasPlace r.types (typeOf data) = true ∨ typeOf data = .fcTL) :
    (r.keep (typeOf data) data).IsSound (n + 1) ∧ Continues r (r.keep (typeOf data) data) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := closed_parts r
  have hkeep : r.keep (typeOf data) data = { r.closed.learn data with chunks := (r.closed.learn data).chunks.push data, types := remember (r.closed.learn data).types (some (typeOf data)) } := by
    cases data <;> first | rfl | exact absurd rfl ht
  obtain ⟨l1, l2, l3⟩ := learn_parts r.closed data
  rw [l1, l2, c2] at hkeep
  have hno : imageDataIn data = none := by cases data <;> first | rfl | exact absurd rfl ht
  -- What is found afterwards.
  have find {α : Type} (f : ChunkData → Option α) (hf : f data = none) : (r.keep (typeOf data) data).find? f = r.closed.find? f := by
    rw [hkeep]
    show (r.closed.chunks.push data).findSome? f = _
    rw [find_push, hf, Option.or_none]
    rfl
  have hi : (r.keep (typeOf data) data).imageData = none := by rw [hkeep]; exact l3.trans c3
  have hd : (r.keep (typeOf data) data).data? = r.data? := by
    unfold Reading.data?
    rw [find _ hno, c4, hi, Option.or_none]
    rfl
  have htypes : (r.keep (typeOf data) data).types = remember r.types (some (typeOf data)) := by rw [hkeep]
  have hne : some (typeOf data) ≠ some ChunkType.IDAT := fun e => ht (Option.some.inj e)
  refine ⟨⟨nofun, fun _ => ?_, ?_, fun hs => ?_, fun hs => ?_⟩, ⟨fun k hk => ?_, fun d hd' => ⟨.empty, ?_⟩, fun hs => ?_⟩⟩
  · rw [htypes]
    intro e
    have := contains_remember r.types (some (typeOf data)) (some (typeOf data))
    rw [e] at this
    simp at this
  · rw [htypes, contains_remember, hd, h.types, beq_eq_false_iff_ne.2 hne, Bool.or_false]
  · rw [hi] at hs; cases hs
  · -- Image data that were there are over now.
    rw [find _ hno, c4] at hs
    rw [htypes]
    unfold Reading.data? at hs
    cases hf : r.find? imageDataIn with
    | some d => exact interrupted_remember _ (h.closed (by rw [hf]; rfl))
    | none =>
      rw [hf, Option.none_or] at hs
      exact interrupted_of_last (h.open' hs).2 hne
  · -- The header.
    have hk' : r.closed.known = some k := by rw [c1, hk]
    rw [hkeep]
    show ∃ k', (r.closed.learn data).known = some k' ∧ _
    have hh : typeOf data ≠ .IHDR := by
      intro e
      have := no_second_header (h.header (by rw [hk]; rfl))
      rw [e, this] at hp
      exact absurd hp (by decide)
    cases data <;> first | exact ⟨k, hk', rfl⟩ | exact absurd rfl hh | skip
    next palette =>
    refine ⟨{ k with colors := palette.entries.size }, ?_, rfl⟩
    rw [show (r.closed.learn (.PLTE palette)).known = r.closed.known.map fun known => { known with colors := palette.entries.size } from rfl, hk']
    rfl
  · rw [hd, hd', ByteArray.append_empty]
  · -- The colors.
    obtain ⟨n1, n2⟩ := no_place_behind_data (by rw [h.types, hs])
    have hc : colorsIn data = none ∧ transparencyIn data = none := by
      cases data <;> first | exact ⟨rfl, rfl⟩ | (exact absurd hp (by rw [show typeOf (.PLTE _) = .PLTE from rfl, n1]; decide)) | skip
      exact absurd hp (by rw [show typeOf (.tRNS _) = .tRNS from rfl, n2]; decide)
    exact ⟨(find _ hc.1).trans c5, (find _ hc.2).trans c6⟩

/-- A chunk that is not used. -/
theorem keep_unknown {r : Reading} {n : Nat} (h : r.IsSound n) : r.pass.IsSound (n + 1) ∧ Continues r r.pass := by
  unfold Reading.pass
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := closed_parts r
  have hd : ({ r.closed with types := remember r.types none } : Reading).data? = r.data? := by
    show (r.closed.find? imageDataIn).or r.closed.imageData = _
    rw [c4, c3, Option.or_none]
  refine ⟨⟨nofun, fun _ => ?_, ?_, fun hs => ?_, fun hs => ?_⟩, ⟨fun k hk => ⟨k, c1.trans hk, rfl⟩, fun d hd' => ⟨.empty, by rw [hd, hd', ByteArray.append_empty]⟩, fun _ => ⟨c5, c6⟩⟩⟩
  · show remember r.types none ≠ []
    intro e
    have := contains_remember r.types none none
    rw [e] at this
    simp at this
  · rw [hd]
    show (remember r.types none).contains _ = _
    rw [contains_remember, h.types]
    simp
  · have : r.closed.imageData.isSome = true := hs
    rw [c3] at this; cases this
  · have hs : (r.closed.find? imageDataIn).isSome = true := hs
    show IsInterrupted (remember r.types none)
    rw [c4] at hs
    unfold Reading.data? at hs
    cases hf : r.find? imageDataIn with
    | some d => exact interrupted_remember _ (h.closed (by rw [hf]; rfl))
    | none =>
      rw [hf, Option.none_or] at hs
      exact interrupted_of_last (h.open' hs).2 nofun

/-- The data that a layout has for a type are of that type. -/
theorem typeOf_of_fits {type : ChunkType} {ct : Nat} {data : ChunkData} (h : (ChunkData.layout type ct).fits data = true) : typeOf data = type := by
  cases type <;> cases data <;> first | rfl | cases h

theorem note_all (notes : List Problem) (r : Reading) : ∃ problems, notes.foldl Reading.note r = { r with problems } := by
  induction notes generalizing r with
  | nil => exact ⟨r.problems, rfl⟩
  | cons p notes ih => exact ih (r.note p)

theorem sound_any {r : Reading} {n m : Nat} (h : r.IsSound (n + 1)) : r.IsSound (m + 1) := ⟨nofun, h.header, h.types, h.open', h.closed⟩

/-- Every step of a decoder: what is there stays. -/
theorem add_grows {r r' : Reading} {n : Nat} {chunk : Chunk} (h : r.IsSound n) (hadd : r.add n chunk = .ok r' ∨ r.add n chunk = .error r') :
    r'.IsSound (n + 1) ∧ Continues r r' := by
  have refused {r : Reading} (hr : r.IsSound (n + 1)) {isFatal : Bool} {p : Problem} (e : r.refuse isFatal p = .ok r' ∨ r.refuse isFatal p = .error r') :
      r'.IsSound (n + 1) ∧ Continues r r' := by
    unfold Reading.refuse at e
    split at e <;> rcases e with e | e <;> cases e
    · exact ⟨sound_problems hr _, continues_note r p⟩
    · obtain ⟨h1, h2⟩ := keep_unknown hr
      exact ⟨sound_problems (sound_any h1) _, h2.trans (continues_note r.pass p)⟩
  unfold Reading.add at hadd
  dsimp only at hadd
  split at hadd
  · -- Another check value.
    split at hadd
    · next hd =>
      rw [Bool.and_eq_true] at hd
      have hp : hasPlace r.types .IDAT = true := (Bool.and_eq_true_iff.1 hd.2).1
      obtain ⟨h1, h2, -⟩ := keep_data h hp chunk.chunkData
      obtain ⟨h3, h4⟩ := refused h1 hadd
      exact ⟨h3, h2.trans h4⟩
    · exact refused (sound_succ h) hadd
  · -- With the problems of the chunk.
    obtain ⟨p, hp⟩ := note_all ((wrongsOfChunk chunk).map (.chunk n)) r
    rw [List.foldl_map] at hp
    rw [hp] at hadd
    have hs : ({ r with problems := p } : Reading).IsSound n := sound_problems h p
    have hcont : Continues r { r with problems := p } := ⟨(Continues.refl r).header, (Continues.refl r).data, (Continues.refl r).colors⟩
    suffices r'.IsSound (n + 1) ∧ Continues { r with problems := p } r' from ⟨this.1, hcont.trans this.2⟩
    clear hcont hp h
    revert hadd hs
    generalize ({ r with problems := p } : Reading) = r
    intro hadd hs
    have noted (p : Problem) : (r.note p).IsSound (n + 1) ∧ Continues r (r.note p) := ⟨sound_problems (sound_succ hs) _, continues_note r p⟩
    split at hadd
    · -- An unknown chunk.
      split at hadd
      · rcases hadd with e | e <;> cases e; exact keep_unknown hs
      · rcases hadd with e | e <;> cases e; exact noted _
    · next type hof =>
      -- With the problem of a second control.
      obtain ⟨p, hp⟩ : ∃ p, (if (decide (type = .fcTL) && !hasPlace r.types type) = true then r.note (.misplaced n type) else r) = { r with problems := p } := by
        split
        · exact ⟨_, rfl⟩
        · exact ⟨r.problems, rfl⟩
      rw [hp] at hadd
      have hs := sound_problems hs p
      have hcont : Continues r { r with problems := p } := ⟨(Continues.refl r).header, (Continues.refl r).data, (Continues.refl r).colors⟩
      have hplaced : hasPlace r.types type = hasPlace ({ r with problems := p } : Reading).types type := rfl
      rw [hplaced] at hadd
      suffices r'.IsSound (n + 1) ∧ Continues { r with problems := p } r' from ⟨this.1, hcont.trans this.2⟩
      clear hcont hp noted hplaced
      revert hadd hs
      generalize ({ r with problems := p } : Reading) = r
      intro hadd hs
      have noted (p : Problem) : (r.note p).IsSound (n + 1) ∧ Continues r (r.note p) := ⟨sound_problems (sound_succ hs) _, continues_note r p⟩
      split at hadd
      · rcases hadd with e | e <;> cases e; exact noted _
      · split at hadd
        · exact refused (sound_succ hs) hadd
        · next hplace =>
          split at hadd
          · exact refused (sound_succ hs) hadd
          · next data hdata =>
            have ht : typeOf data = type := typeOf_of_fits ((Layout.of_iff _).1 hdata).1
            replace hplace : hasPlace r.types type = true ∨ type = .fcTL := by
              cases h : hasPlace r.types type with
              | true => exact .inl rfl
              | false => exact .inr (by simpa [h] using hplace)
            subst ht
            -- With the problems of its values.
            generalize hw : (List.map (Problem.value n (typeOf data)) (wrongs (r.known.getD { header := headerIn data }) data)).toArray = ps at hadd
            have hs' : ({ r with problems := r.problems ++ ps } : Reading).IsSound n := sound_problems hs _
            have hcont : Continues r { r with problems := r.problems ++ ps } := ⟨(Continues.refl r).header, (Continues.refl r).data, (Continues.refl r).colors⟩
            have passed := keep_unknown hs'
            split at hadd
            · split at hadd <;> rcases hadd with e | e <;> cases e
              · exact ⟨sound_succ hs', hcont⟩
              · exact ⟨passed.1, hcont.trans passed.2⟩
            · have kept (hne : typeOf data ≠ .IDAT) := keep_other hs' hne hplace
              have noted (p : Problem) := And.intro (sound_problems (sound_succ hs') _ : (Reading.note { r with problems := r.problems ++ ps } p).IsSound (n + 1))
                (hcont.trans (continues_note { r with problems := r.problems ++ ps } p))
              split at hadd
              · split at hadd <;> rcases hadd with e | e <;> cases e
                · obtain ⟨h1, h2, -⟩ := keep_data hs' (hplace.resolve_right nofun) _
                  exact ⟨h1, hcont.trans h2⟩
                · exact noted _
              · split at hadd <;> rcases hadd with e | e <;> cases e
                · exact ⟨sound_problems passed.1 _, hcont.trans (passed.2.trans (continues_note _ _))⟩
                · obtain ⟨h1, h2⟩ := kept nofun
                  exact ⟨h1, hcont.trans h2⟩
              · next hn _ =>
                rcases hadd with e | e <;> cases e
                have hne : typeOf data ≠ .IDAT := fun e => by cases data <;> first | exact (hn _ rfl).elim | exact nomatch e
                obtain ⟨h1, h2⟩ := kept hne
                exact ⟨h1, hcont.trans h2⟩

/-! ## All chunks -/

/-- What stands in the bytes stays there when more follow. -/
theorem read_append {α : Type} (l : Layout .own α) {data : ByteArray} {i j : Nat} {x : α} (more : ByteArray) (h : l.read data i data.size = some (x, j)) :
    l.read (data ++ more) i (data ++ more).size = some (x, j) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := l.write_read (Nat.le_refl _) h
  have hi : (data.extract 0 i).size = i := by rw [ByteArray.size_extract]; omega
  have hw : (l.write x).size = j - i := by rw [← h4, ByteArray.size_extract]; omega
  have hd : data.extract 0 i ++ l.write x ++ (data.extract j data.size ++ more) = data ++ more := by
    rw [← h4, ← ByteArray.extract_eq_extract_append_extract i (Nat.zero_le _) h2, ← ByteArray.append_assoc,
      ← ByteArray.extract_eq_extract_append_extract j (Nat.zero_le _) h3, ByteArray.extract_zero_size]
  have := l.read_write h1 (data.extract 0 i) (data.extract j data.size ++ more) (data ++ more).size (by rw [hi, hw, ByteArray.size_append]; omega) (by rw [hd]; exact Nat.le_refl _)
    nofun
  rw [hd, hi, hw, show i + (j - i) = j by omega] at this
  exact this

theorem bigEndian_append_left (data more : ByteArray) (i : Nat) : (count : Nat) → i + count ≤ data.size → Raster.bigEndian (data ++ more) i count = Raster.bigEndian data i count
  | 0, _ => rfl
  | count + 1, h => by
    rw [Raster.bigEndian, Raster.bigEndian, bigEndian_append_left data more i count (by omega), Compression.getElem!_append_left more (by omega)]

/-- A chunk has twelve bytes or more, so the next one stands behind it. -/
theorem read_chunk_lt {data : ByteArray} {i j : Nat} {chunk : Chunk} (h : Chunk.layout.read data i data.size = some (chunk, j)) : i < j ∧ j ≤ data.size := by
  obtain ⟨-, h2, h3, h4, -⟩ := Chunk.layout.write_read (Nat.le_refl _) h
  have : 0 < (Chunk.layout.write chunk).size := by
    show 0 < (Raster.bigEndianBytes 4 _ ++ _).size
    rw [ByteArray.size_append, Raster.size_bigEndianBytes]
    omega
  rw [← h4, ByteArray.size_extract] at this
  omega

theorem addPart_grows {r : Reading} {n : Nat} (h : r.IsSound n) (file : ByteArray) (i : Nat) : (r.addPart file i).IsSound (n + 1) ∧ Continues r (r.addPart file i) := by
  unfold Reading.addPart
  split
  · next hd =>
    rw [Bool.and_eq_true] at hd
    obtain ⟨h1, h2, -⟩ := keep_data h (Bool.and_eq_true_iff.1 hd.2).1 (file.extract (i + 8) (min file.size (i + 8 + Raster.bigEndian file i 4)))
    exact ⟨h1, h2⟩
  · exact ⟨sound_succ h, .refl _⟩

/-- Whatever comes, what is there stays. -/
theorem readChunks_continues (file : ByteArray) (fuel i n : Nat) {r : Reading} (h : r.IsSound n) :
    Continues r (readChunks file fuel i n r).1 ∧ ((readChunks file fuel i n r).2 = .atEnd → (readChunks file fuel i n r).1.imageData = none) := by
  induction fuel generalizing i n r with
  | zero => exact ⟨continues_note r _, nofun⟩
  | succ fuel ih =>
    rw [readChunks]
    split
    · exact ⟨continues_note r _, nofun⟩
    · split
      · exact ⟨(addPart_grows h file i).2.trans (continues_note _ _), nofun⟩
      · split
        · next r' hadd => exact ⟨(add_grows h (.inr hadd)).2, nofun⟩
        · next r' hadd =>
          obtain ⟨h1, h2⟩ := add_grows h (.inl hadd)
          split
          · next hlast =>
            -- Behind the last chunk no image data can go on.
            have hi : r'.imageData = none := by
              cases hd : r'.imageData with
              | none => rfl
              | some d => rw [(h1.open' (by rw [hd]; rfl)).2] at hlast; cases hlast
            split
            · exact ⟨h2.trans (continues_note _ _), fun _ => hi⟩
            · exact ⟨h2, fun _ => hi⟩
          · obtain ⟨h3, h4⟩ := ih _ _ h1
            exact ⟨h2.trans h3, h4⟩

/-! ## A chunk with image data that is not all there -/

/-- Where the parts of a chunk are. -/
theorem read_chunk_eq (data : ByteArray) (i stop : Nat) :
    Chunk.layout.read data i stop =
      let size := Raster.bigEndian data i 4
      if i + 8 + size + 4 ≤ stop then
        some (⟨data.extract (i + 4) (i + 8), data.extract (i + 8) (i + 8 + size), Raster.bigEndian data (i + 8 + size) 4⟩, i + 8 + size + 4)
      else none := by
  dsimp only
  generalize hs : Raster.bigEndian data i 4 = size
  unfold Chunk.layout Layout.counted Layout.map Layout.pair Layout.andThen Layout.bytes Layout.number
  dsimp only
  by_cases h : i + 8 + size + 4 ≤ stop
  · rw [ite_eq_left (show i + 4 ≤ stop by omega), ite_eq_left h]
    dsimp only
    rw [hs, ite_eq_left (show i + 4 + 4 ≤ stop by omega)]
    dsimp only
    rw [ite_eq_left (show i + 4 + 4 + size ≤ stop by omega)]
    dsimp only
    rw [ite_eq_left (show i + 4 + 4 + size + 4 ≤ stop by omega)]
  · rw [ite_eq_right h]
    by_cases h1 : i + 4 ≤ stop
    · rw [ite_eq_left h1]
      dsimp only
      rw [hs]
      by_cases h2 : i + 4 + 4 ≤ stop
      · rw [ite_eq_left h2]
        dsimp only
        by_cases h3 : i + 4 + 4 + size ≤ stop
        · rw [ite_eq_left h3]
          dsimp only
          rw [ite_eq_right (show ¬ i + 4 + 4 + size + 4 ≤ stop by omega)]
        · rw [ite_eq_right h3]
      · rw [ite_eq_right h2]
    · rw [ite_eq_right h1]

theorem keep_data_parts (r : Reading) (more : ByteArray) : (r.keep .IDAT (.IDAT ⟨more⟩)).known = r.known ∧ (r.keep .IDAT (.IDAT ⟨more⟩)).chunks = r.chunks := by
  unfold Reading.keep
  split <;> exact ⟨rfl, rfl⟩

/-- What a chunk of image data makes of a reading that takes it, right or damaged. -/
theorem add_data {r r' : Reading} {n : Nat} {chunk : Chunk} (h : r.IsSound n) (ht : chunk.chunkType = ChunkType.IDAT.bytes) (hd : r.takesData = true)
    (hadd : r.add n chunk = .ok r' ∨ r.add n chunk = .error r') :
    r'.known = r.known ∧ r'.chunks = r.chunks ∧ r'.data? = some (r.data?.getD .empty ++ chunk.chunkData) := by
  have hd' := hd
  unfold Reading.takesData at hd'
  rw [Bool.and_eq_true] at hd'
  obtain ⟨hplace, hk⟩ := hd'
  obtain ⟨known, hknown, hcolors⟩ := (Option.any_eq_true ..).1 hk
  have hn : n ≠ 0 := fun e => by rw [h.first e] at hknown; cases hknown
  have parts := keep_data_parts r chunk.chunkData
  have hdata := (keep_data h hplace chunk.chunkData).2.2
  unfold Reading.add at hadd
  dsimp only at hadd
  split at hadd
  · rw [ht, hd, (ChunkType.of?_iff ChunkType.IDAT.bytes .IDAT).2 rfl] at hadd
    simp only [decide_true, Bool.and_self, ite_true, Option.elim_some] at hadd
    unfold Reading.refuse at hadd
    rw [show ∀ r : Reading, r.isFatal .IDAT = true from fun _ => rfl] at hadd
    rcases hadd with e | e <;> cases e
    exact ⟨parts.1, parts.2, hdata⟩
  · -- The problems of the chunk change nothing else.
    obtain ⟨p, hp⟩ := note_all ((wrongsOfChunk chunk).map (.chunk n)) r
    rw [List.foldl_map] at hp
    rw [hp, (ChunkType.of?_iff _ _).2 ht.symm] at hadd
    have parts : (({ r with problems := p } : Reading).keep .IDAT (.IDAT ⟨chunk.chunkData⟩)).known = r.known ∧ (({ r with problems := p } : Reading).keep .IDAT (.IDAT ⟨chunk.chunkData⟩)).chunks = r.chunks :=
      keep_data_parts { r with problems := p } chunk.chunkData
    have hdata : (({ r with problems := p } : Reading).keep .IDAT (.IDAT ⟨chunk.chunkData⟩)).data? = some (r.data?.getD .empty ++ chunk.chunkData) :=
      (keep_data (sound_problems h p) hplace chunk.chunkData).2.2
    dsimp only at hadd
    have hsecond : (decide (ChunkType.IDAT = .fcTL) && !hasPlace r.types .IDAT) = false := rfl
    rw [hsecond] at hadd
    simp only [Bool.false_eq_true, ite_false] at hadd
    have ho : (ChunkData.layout .IDAT (r.known.elim 0 (·.header.colorType))).of chunk.chunkData = some (.IDAT ⟨chunk.chunkData⟩) := (Layout.of_iff _).2 ⟨fits_IDAT .., write_IDAT ..⟩
    rw [ho] at hadd
    have hfirst : (decide (n = 0) && ChunkType.IDAT != .IHDR) = false := by rw [decide_eq_false hn]; rfl
    rw [hfirst, hplace] at hadd
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false] at hadd
    have hget (other : Known) : r.known.getD other = known := by rw [hknown]; rfl
    have hw : wrongs known (.IDAT ⟨chunk.chunkData⟩) = [] := rfl
    simp only [hget, hw, Bool.false_eq_true, ite_false, List.any_nil, hcolors, ite_true, List.map_nil, Array.append_empty] at hadd
    rcases hadd with e | e <;> cases e
    exact ⟨parts.1, parts.2, hdata⟩

/-- A reading whose image data go on. -/
theorem continues_of_prefix {a b r : Reading} (ha : a.known = r.known ∧ a.chunks = r.chunks) (hb : b.known = r.known ∧ b.chunks = r.chunks) {d more : ByteArray}
    (hda : a.data? = some d) (hdb : b.data? = some (d ++ more)) : Continues a b := by
  refine ⟨fun k hk => ⟨k, by rw [hb.1, ← ha.1, hk], rfl⟩, fun d' hd' => ?_, fun _ => ?_⟩
  · rw [hda] at hd'; cases hd'; exact ⟨more, hdb⟩
  · unfold Reading.find?
    rw [ha.2, hb.2]
    exact ⟨rfl, rfl⟩

theorem continues_of_note {a b : Reading} (h : Continues a b) (p : Problem) : Continues (a.note p) b := ⟨h.header, h.data, h.colors⟩

theorem continues_to_note {a b : Reading} (h : Continues a b) (p : Problem) : Continues a (b.note p) := ⟨h.header, h.data, h.colors⟩

/-- What is read of the first bytes of a file stays when more of them come, and a reading that ended has ended. -/
theorem readChunks_grows (file more : ByteArray) (fuel fuel' i n : Nat) {r : Reading} (h : r.IsSound n) (hi : i ≤ file.size) (hf : file.size < i + fuel)
    (hf' : (file ++ more).size < i + fuel') :
    Continues (readChunks file fuel i n r).1 (readChunks (file ++ more) fuel' i n r).1 ∧
      ((readChunks file fuel i n r).2 ≠ .needsInput → (readChunks (file ++ more) fuel' i n r).2 = (readChunks file fuel i n r).2) := by
  have hsize : (file ++ more).size = file.size + more.size := ByteArray.size_append
  induction fuel generalizing fuel' i n r with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    have whole := (readChunks_continues (file ++ more) (fuel' + 1) i n h).1
    cases hr : Chunk.layout.read file i file.size with
    | some found =>
      obtain ⟨chunk, j⟩ := found
      obtain ⟨hj1, hj2⟩ := read_chunk_lt hr
      have hr' := read_append Chunk.layout more hr
      have h4 : i + 4 ≤ file.size := by
        rw [read_chunk_eq] at hr
        dsimp only at hr
        split at hr
        · omega
        · cases hr
      have hc : (decide (i + 4 ≤ (file ++ more).size) && decide (mostLength < Raster.bigEndian (file ++ more) i 4)) =
          (decide (i + 4 ≤ file.size) && decide (mostLength < Raster.bigEndian file i 4)) := by
        rw [bigEndian_append_left file more i 4 h4, decide_eq_true h4, decide_eq_true (show i + 4 ≤ (file ++ more).size by omega)]
      rw [readChunks, readChunks, hc, hr, hr']
      split
      · exact ⟨.refl _, fun _ => rfl⟩
      · dsimp only
        cases hadd : r.add n chunk with
        | error r' => exact ⟨.refl _, fun _ => rfl⟩
        | ok r' =>
          dsimp only
          split
          · refine ⟨?_, fun _ => rfl⟩
            have notes (a b : Prop) [Decidable a] [Decidable b] : Continues (if a then r'.note .afterEnd else r') (if b then r'.note .afterEnd else r') := by
              split <;> split <;> exact ⟨(Continues.refl r').header, (Continues.refl r').data, (Continues.refl r').colors⟩
            exact notes ..
          · exact ih _ _ _ (add_grows h (.inl hadd)).1 hj2 (by omega) (by omega)
    | none =>
      -- The chunk is not all there. What there is of its image data comes again, with more.
      rw [readChunks, hr]
      split
      · next hc =>
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
        have hc' : (decide (i + 4 ≤ (file ++ more).size) && decide (mostLength < Raster.bigEndian (file ++ more) i 4)) = true := by
          rw [bigEndian_append_left file more i 4 hc.1, decide_eq_true hc.2, decide_eq_true (show i + 4 ≤ (file ++ more).size by omega)]
          rfl
        rw [readChunks, hc', ite_eq_left rfl]
        exact ⟨.refl _, fun _ => rfl⟩
      · next hc =>
        refine ⟨continues_of_note ?_ _, fun e => absurd rfl e⟩
        by_cases hd : (decide (i + 8 ≤ file.size) && decide (file.extract (i + 4) (i + 8) = ChunkType.IDAT.bytes) && r.takesData) = true
        · have ha : r.addPart file i = r.keep .IDAT (.IDAT ⟨file.extract (i + 8) (min file.size (i + 8 + Raster.bigEndian file i 4))⟩) := by
            unfold Reading.addPart
            rw [hd, ite_eq_left rfl]
          rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hd
          obtain ⟨⟨h8, htype⟩, htakes⟩ := hd
          have hp : hasPlace r.types .IDAT = true := (Bool.and_eq_true_iff.1 htakes).1
          rw [ha]
          have pa := keep_data_parts r (file.extract (i + 8) (min file.size (i + 8 + Raster.bigEndian file i 4)))
          have da := (keep_data h hp (file.extract (i + 8) (min file.size (i + 8 + Raster.bigEndian file i 4)))).2.2
          have hlen := bigEndian_append_left file more i 4 (by omega)
          have htype' : (file ++ more).extract (i + 4) (i + 8) = ChunkType.IDAT.bytes := by
            rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le (show i + 4 ≤ file.size by omega), Nat.sub_eq_zero_of_le h8, ByteArray.extract_same, ByteArray.append_empty, htype]
          generalize hs : Raster.bigEndian file i 4 = size at *
          -- The image data of the chunk, as far as they are in some bytes, begin with those.
          have prefix' (stop : Nat) (h1 : min file.size (i + 8 + size) ≤ stop) : ∃ rest, (file ++ more).extract (i + 8) stop = file.extract (i + 8) (min file.size (i + 8 + size)) ++ rest := by
            rw [ByteArray.extract_append, ByteArray.extract_eq_extract_append_extract (min file.size (i + 8 + size)) (by omega) h1, ByteArray.append_assoc]
            exact ⟨_, rfl⟩
          have hc' : (decide (i + 4 ≤ (file ++ more).size) && decide (mostLength < size)) = false := by
            rw [Bool.and_eq_true, not_and, decide_eq_true_eq, decide_eq_true_eq] at hc
            rw [decide_eq_false (hc (by omega)), Bool.and_false]
          rw [readChunks, hlen, hc', ite_eq_right Bool.false_ne_true]
          cases hr' : Chunk.layout.read (file ++ more) i (file ++ more).size with
          | none =>
            -- It is not all there in these bytes either.
            have hb : r.addPart (file ++ more) i = r.keep .IDAT (.IDAT ⟨(file ++ more).extract (i + 8) (min (file ++ more).size (i + 8 + size))⟩) := by
              unfold Reading.addPart
              rw [htype', htakes, hlen, decide_eq_true (show i + 8 ≤ (file ++ more).size by omega)]
              rfl
            have pb := keep_data_parts r ((file ++ more).extract (i + 8) (min (file ++ more).size (i + 8 + size)))
            have db := (keep_data h hp ((file ++ more).extract (i + 8) (min (file ++ more).size (i + 8 + size)))).2.2
            obtain ⟨rest, hrest⟩ := prefix' (min (file ++ more).size (i + 8 + size)) (by omega)
            rw [hrest, ← ByteArray.append_assoc] at db
            rw [hrest] at pb hb
            refine continues_to_note ?_ _
            rw [hb]
            exact continues_of_prefix pa pb da db
          | some found =>
            obtain ⟨chunk, j⟩ := found
            obtain ⟨rest, hrest⟩ := prefix' (i + 8 + size) (Nat.min_le_right ..)
            rw [read_chunk_eq, hlen] at hr'
            dsimp only at hr'
            split at hr'
            · cases hr'
              dsimp only
              generalize hchunk : Chunk.mk ((file ++ more).extract (i + 4) (i + 8)) ((file ++ more).extract (i + 8) (i + 8 + size)) (Raster.bigEndian (file ++ more) (i + 8 + size) 4) = chunk
              have hdata : chunk.chunkData = (file ++ more).extract (i + 8) (i + 8 + size) := by rw [← hchunk]
              replace htype' : chunk.chunkType = ChunkType.IDAT.bytes := by rw [← hchunk]; exact htype'
              have cont {r' : Reading} (hadd : r.add n chunk = .ok r' ∨ r.add n chunk = .error r') : Continues (r.keep .IDAT (.IDAT ⟨file.extract (i + 8) (min file.size (i + 8 + size))⟩)) r' := by
                obtain ⟨k1, k2, k3⟩ := add_data h htype' htakes hadd
                rw [hdata, hrest, ← ByteArray.append_assoc] at k3
                exact continues_of_prefix pa ⟨k1, k2⟩ da k3
              split
              · next r' hadd => exact cont (.inr hadd)
              · next r' hadd =>
                have hs := (add_grows h (.inl hadd)).1
                split
                · split
                  · exact continues_to_note (cont (.inl hadd)) _
                  · exact cont (.inl hadd)
                · exact (cont (.inl hadd)).trans (readChunks_continues _ _ _ _ hs).1
            · cases hr'
        · have ha : r.addPart file i = r := by unfold Reading.addPart; rw [ite_eq_right hd]
          rw [ha]
          exact whole

/-! ## The whole file -/

theorem sound_nothing : ({} : Reading).IsSound 0 := ⟨fun _ => rfl, nofun, rfl, nofun, nofun⟩

/-- A reading that has nothing goes on in every way. -/
theorem continues_nothing {a b : Reading} (h1 : a.known = none) (h2 : a.data? = none) : Continues a b :=
  ⟨fun _ h => (by rw [h1] at h; cases h), fun _ h => (by rw [h2] at h; cases h), fun h => (by rw [h2] at h; cases h)⟩

theorem atLast_problems (r : Reading) : ∃ p, r.atLast = { r with problems := p } := by
  have note (r' : Reading) (h : ∃ p, r' = { r with problems := p }) (c : Prop) [Decidable c] (p : Problem) : ∃ q, (if c then r'.note p else r') = { r with problems := q } := by
    obtain ⟨q, rfl⟩ := h
    split <;> exact ⟨_, rfl⟩
  have note' (r' : Reading) (h : ∃ p, r' = { r with problems := p }) (c : Prop) [Decidable c] (p : Problem) : ∃ q, (if c then r' else r'.note p) = { r with problems := q } := by
    obtain ⟨q, rfl⟩ := h
    split <;> exact ⟨_, rfl⟩
  unfold Reading.atLast
  exact note _ (note _ (note _ (note' _ ⟨_, rfl⟩ _ _) _ _) _ _) _ _

/-- What `read` gives of a reading that has come to its end, in whichever way. -/
theorem ended_grows {a b : Reading × Stopped} (h : Continues a.1 b.1) :
    Continues (if a.2 = .atEnd then a.1.atLast else a.1.closed) (if b.2 = .atEnd then b.1.atLast else b.1.closed) := by
  have closed (r : Reading) : r.closed.known = r.known ∧ r.closed.data? = r.data? ∧ r.closed.find? colorsIn = r.find? colorsIn ∧ r.closed.find? transparencyIn = r.find? transparencyIn := by
    obtain ⟨c1, -, c3, c4, c5, c6⟩ := closed_parts r
    exact ⟨c1, by rw [Reading.data?, c4, c3, Option.or_none], c5, c6⟩
  have last (r : Reading) (c : Prop) [Decidable c] : let r' := if c then r.atLast else r.closed
      r'.known = r.known ∧ r'.data? = r.data? ∧ r'.find? colorsIn = r.find? colorsIn ∧ r'.find? transparencyIn = r.find? transparencyIn := by
    dsimp only
    split
    · obtain ⟨p, hp⟩ := atLast_problems r
      rw [hp]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact closed r
  obtain ⟨a1, a2, a3, a4⟩ := last a.1 (a.2 = .atEnd)
  obtain ⟨b1, b2, b3, b4⟩ := last b.1 (b.2 = .atEnd)
  exact ⟨by rw [a1, b1]; exact h.header, by rw [a2, b2]; exact h.data, by rw [a2, a3, a4, b3, b4]; exact h.colors⟩

theorem size_signature : signature.size = 8 := rfl

/-- What `read` does with a file that begins with the signature. -/
theorem read_signed {file : ByteArray} (h : file.extract 0 signature.size = signature) :
    read file = (let a := readChunks file (file.size + 1) signature.size 0 {}; (if a.2 = .atEnd then a.1.atLast else a.1.closed, a.2)) := by
  unfold read
  rw [ite_eq_left h]

/-- What is read of a file goes on in what is read of the file with more bytes, and one that ended has ended in the same way. -/
theorem read_grows (file more : ByteArray) :
    Continues (read file).1 (read (file ++ more)).1 ∧ ((read file).2 ≠ .needsInput → (read (file ++ more)).2 = (read file).2) := by
  by_cases h : file.extract 0 signature.size = signature
  · have hs : signature.size ≤ file.size := by
      have := congrArg ByteArray.size h
      rw [ByteArray.size_extract] at this
      omega
    have h' : (file ++ more).extract 0 signature.size = signature := by
      rw [ByteArray.extract_append, Nat.zero_sub, Nat.sub_eq_zero_of_le hs, ByteArray.extract_same, ByteArray.append_empty, h]
    rw [read_signed h, read_signed h']
    obtain ⟨h1, h2⟩ := readChunks_grows file more (file.size + 1) ((file ++ more).size + 1) signature.size 0 sound_nothing hs (by omega) (by omega)
    exact ⟨ended_grows h1, h2⟩
  · -- There is no signature, so nothing is read.
    have hread : read file = if (decide (file.size < signature.size) && decide (signature.extract 0 file.size = file)) = true then ({ problems := #[.endOfStream] }, .needsInput)
        else ({ problems := #[.signature] }, .fatal) := by
      unfold read
      rw [ite_eq_right h]
    by_cases hp : (decide (file.size < signature.size) && decide (signature.extract 0 file.size = file)) = true
    · rw [hread, ite_eq_left hp]
      exact ⟨continues_nothing rfl rfl, fun e => absurd rfl e⟩
    · rw [hread, ite_eq_right hp]
      refine ⟨continues_nothing rfl rfl, fun _ => ?_⟩
      -- Neither is there one in the longer file.
      have begins (n : Nat) (hn : file.size ≤ n) (e : (file ++ more).extract 0 n = signature.extract 0 n) : signature.extract 0 file.size = file := by
        have := congrArg (·.extract 0 file.size) e
        simp only [ByteArray.extract_extract, Nat.zero_add, Nat.min_eq_left hn] at this
        rw [← this, ByteArray.extract_append_eq_left rfl]
      have h' : ¬ (file ++ more).extract 0 signature.size = signature := by
        intro e
        by_cases hs : signature.size ≤ file.size
        · rw [ByteArray.extract_append, Nat.zero_sub, Nat.sub_eq_zero_of_le hs, ByteArray.extract_same, ByteArray.append_empty] at e
          exact h e
        · exact hp (by rw [decide_eq_true (by omega), decide_eq_true (begins signature.size (by omega) (by rw [e, ByteArray.extract_zero_size]))]; rfl)
      have hp' : ¬ (decide ((file ++ more).size < signature.size) && decide (signature.extract 0 (file ++ more).size = file ++ more)) = true := by
        intro e
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at e
        have hsize : (file ++ more).size = file.size + more.size := ByteArray.size_append
        exact hp (by rw [decide_eq_true (by omega), decide_eq_true (begins (file ++ more).size (by omega) (by rw [ByteArray.extract_zero_size, e.2]))]; rfl)
      unfold read
      rw [ite_eq_right h', ite_eq_right hp']

/-- No image data wait for more. -/
theorem read_closed (file : ByteArray) : (read file).1.imageData = none := by
  by_cases h : file.extract 0 signature.size = signature
  · rw [read_signed h]
    obtain ⟨-, h2⟩ := readChunks_continues file (file.size + 1) signature.size 0 sound_nothing
    dsimp only
    split
    · next e =>
      obtain ⟨p, hp⟩ := atLast_problems (readChunks file (file.size + 1) signature.size 0 {}).1
      rw [hp]
      exact h2 e
    · exact (closed_parts _).2.2.1
  · unfold read
    rw [ite_eq_right h]
    split <;> rfl

/-! ## More bytes never show fewer pixels -/

theorem Image.pixelOf_scanlines (header : Header) (palette : Array PLTE.Entry) (transparency : Option tRNS) (a b : ByteArray) (sample : Nat → Nat) :
    (Image.mk header palette transparency b).pixelOf sample = (Image.mk header palette transparency a).pixelOf sample := by
  unfold Image.pixelOf
  cases header.type <;> rfl

theorem reconRows_nothing {pixelBytes rowBytes : Nat} (rows start : Nat) (isFirst : Bool) : (reconRows pixelBytes rowBytes .empty rows isFirst start .empty).1 = .empty := by
  cases rows with
  | zero => rfl
  | succ rows => rw [reconRows, ite_eq_right (by show ¬ start + 1 + rowBytes ≤ 0; omega)]

theorem reconPasses_nothing {pixelBytes : Nat} (passes : List Reduced) (start : Nat) : (reconPasses pixelBytes .empty passes start .empty).1 = .empty := by
  induction passes generalizing start with
  | nil => rfl
  | cons r rest ih =>
    have := reconRows_nothing (pixelBytes := pixelBytes) (rowBytes := r.rowBytes) r.rows start true
    rw [reconPasses]
    split
    · next h => rw [h] at this; dsimp only at this; rw [this]; exact ih _
    · next h => rw [h] at this; exact this

/-- spec 066 FR8, FR9, FR17: more bytes never show fewer pixels: when there is an image, there is one with the same header after more bytes, and each pixel that was there is there and is the
same. This is so with any limits. -/
theorem png_grows (file more : ByteArray) (limits : Limits) {before : Decoded} (h : (read file).1.static? limits = some before) :
    ∃ after, (read (file ++ more)).1.static? limits = some after ∧ after.image.header = before.image.header ∧
      ∀ x y, before.image.header.isThere before.image.scanlines x y = true →
        after.image.header.isThere after.image.scanlines x y = true ∧ after.image.pixel x y = before.image.pixel x y := by
  obtain ⟨hc, -⟩ := read_grows file more
  have ca := read_closed file
  have cb := read_closed (file ++ more)
  generalize (read file).1 = a at *
  generalize (read (file ++ more)).1 = b at *
  have da : a.data? = a.find? imageDataIn := by rw [Reading.data?, ca, Option.or_none]
  have db : b.data? = b.find? imageDataIn := by rw [Reading.data?, cb, Option.or_none]
  unfold Reading.static? at h ⊢
  obtain ⟨header, hh, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨da', hda, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  rw [header?_limits, header?_of] at hh
  obtain ⟨hh, hwithin⟩ := Option.filter_eq_some_iff.1 hh
  obtain ⟨known, hk, hof⟩ := Option.bind_eq_some_iff.1 hh
  obtain ⟨known', hk', he⟩ := hc.header known hk
  have hh' : b.header? limits = some header := by
    rw [header?_limits, header?_of]
    exact Option.filter_eq_some_iff.2 ⟨by rw [hk', Option.bind_some, he, hof], hwithin⟩
  have hd : a.data? = some da' := da.trans hda
  obtain ⟨m, hm⟩ := hc.data _ hd
  rw [hh', ← db, hm]
  refine ⟨_, rfl, rfl, ?_⟩
  obtain ⟨v1, v2, v3, v4, v5⟩ := headerOf_some hof
  have hv : header.IsValid := ⟨⟨v1, v2⟩, ⟨v3, v4⟩, v5⟩
  intro x y hp
  -- The scanlines go on.
  have hb : Begins (header.decompress da').1 (header.decompress (da' ++ m)).1 := Header.decompress_grows ..
  replace hp : header.isThere (header.decompress da').1 x y = true := hp
  obtain ⟨s1, s2⟩ := sample_grows hv hb hp
  refine ⟨s1, ?_⟩
  -- With image data the colors are there, too.
  obtain ⟨c1, c2⟩ := hc.colors (by rw [hd]; rfl)
  have same (sa sb : ByteArray) (hs : ∀ c < header.channels, header.sample sb x y c = header.sample sa x y c) :
      (b.imageOf header sb).pixel x y = (a.imageOf header sa).pixel x y := by
    unfold Reading.imageOf Image.pixel
    rw [c1, c2]
    exact (Image.pixelOf_scanlines header _ _ sa sb _).trans (Image.pixelOf_congr _ fun c hc => hs c hc)
  exact same _ _ s2

end Images.Png
