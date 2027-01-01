import Compression.Writer

/-!
# The streams that a compressor may write

A compressor has many choices: how it cuts its input, what it copies, which codes it takes. So what it may write for an input is
a set of streams (spec 062 FR3, spec 001 FR13): those that decode to the input and end with it (`Format.Allows`). `allows_iff`
says what is in there, for every format: any series of elements, each written by any bits that are read as this element. So
nothing that the format has is missing, and whoever writes a stream shows of each element that it is read as what was meant,
which `Compression.Writer` has the means for.

What a text forbids to compressors and lets decompressors take is said for each format: `Deflate.Compresses`, `Zlib.Compresses`,
`Gzip.Compresses`, `Brotli.Compresses`, `Zstd.Compresses`. Where that is about single elements, `Format.holding` is a format that has
fewer streams than the decoder takes, so that a stream can be tried with it.
-/

namespace Compression

namespace Reader

variable {ε α : Type}

/-- The bits of an input between two positions. -/
def between (data : ByteArray) (pos pos' : Nat) : List Bool := (List.range (pos' - pos)).map fun i => bit data (pos + i)

theorem between_length (data : ByteArray) (pos pos' : Nat) : (between data pos pos').length = pos' - pos := by simp [between]

theorem between_getD (data : ByteArray) (pos pos' : Nat) {i : Nat} (h : i < pos' - pos) :
    (between data pos pos').getD i false = bit data (pos + i) := by
  simp [between, List.getD_eq_getElem?_getD, h]

/-- What a steady reader finds, it finds wherever these bits are. -/
theorem finds_of_ok {r : Reader ε α} (hr : r.Steady) {data : ByteArray} {pos pos' : Nat} {a : α} (h : r data pos = .ok a pos') :
    Finds r pos (between data pos pos') a := by
  have hf := hr.forward h
  intro data' ⟨hi, hs⟩
  rw [between_length] at hi hs ⊢
  rw [show pos + (pos' - pos) = pos' by omega] at hi ⊢
  refine hr.passes h ⟨hi, fun i h1 h2 => ?_⟩
  have := hs (i - pos) (by omega)
  rw [between_getD data pos pos' (by omega), show pos + (i - pos) = i by omega] at this
  exact this.symm

/-- Between two positions are the bits that are known to be there. -/
theorem between_of_hasBits {data : ByteArray} {pos : Nat} {bits : List Bool} (h : HasBits data pos bits) :
    between data pos (pos + bits.length) = bits := by
  refine List.ext_getElem (by rw [between_length]; omega) fun i h1 h2 => ?_
  have := h.same i h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at this
  rw [show bits[i] = bit data (pos + i) from this.symm]
  simp [between]

theorem between_same {data data' : ByteArray} {pos pos' : Nat} (h : Same data data' pos pos') :
    between data pos pos' = between data' pos pos' := by
  unfold between
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  exact h.same _ (by omega) (by omega)

/-- A reader that finds only what `ok` says of the bits, and fails for others. -/
def holding (r : Reader ε α) (ok : (bits : List Bool) → Bool) (why : ε) : Reader ε α := fun data pos =>
  match r data pos with
  | .ok a pos' => if ok (between data pos pos') then .ok a pos' else .error why
  | .needsInput => .needsInput
  | .error e => .error e

theorem holding_ok {r : Reader ε α} {ok : List Bool → Bool} {why : ε} {data : ByteArray} {pos pos' : Nat} {a : α} :
    r.holding ok why data pos = .ok a pos' ↔ r data pos = .ok a pos' ∧ ok (between data pos pos') = true := by
  unfold holding
  cases r data pos with
  | needsInput | error => simp
  | ok a' pos₁ =>
    dsimp only
    constructor
    · intro h
      split at h
      · next ho => cases h; exact ⟨rfl, ho⟩
      · cases h
    · rintro ⟨h, ho⟩
      cases h
      rw [ite_eq_left ho]

theorem steady_holding {r : Reader ε α} (hr : r.Steady) (ok : List Bool → Bool) (why : ε) : (r.holding ok why).Steady where
  forward h := hr.forward (holding_ok.1 h).1
  inside hp h := hr.inside hp (holding_ok.1 h).1
  passes h hs := holding_ok.2 ⟨hr.passes (holding_ok.1 h).1 hs, between_same hs ▸ (holding_ok.1 h).2⟩
  error {data data' pos e} hp h ha := by
    unfold holding at h ⊢
    cases hd : r data pos with
    | needsInput => rw [hd] at h; cases h
    | error e' => rw [hd] at h; rw [hr.error hp hd ha]; exact h
    | ok a pos' =>
      have same := (ha.mono (hr.inside hp hd)).sameFrom pos
      rw [hd] at h
      rw [hr.passes hd same]
      dsimp only at h ⊢
      rw [← between_same same]
      exact h
  moved before data pos := by
    unfold holding
    rw [hr.moved]
    cases r data pos with
    | needsInput | error => rfl
    | ok a pos' =>
      have : between (before ++ data) (8 * before.size + pos) (8 * before.size + pos') = between data pos pos' := by
        unfold between
        rw [show 8 * before.size + pos' - (8 * before.size + pos) = pos' - pos by omega]
        exact List.map_congr_left fun i _ => by rw [Nat.add_assoc, bit_append]
      dsimp only [Read.moved]
      rw [this]
      split <;> rfl

theorem finds_holding {r : Reader ε α} {ok : List Bool → Bool} {why : ε} {pos : Nat} {bits : List Bool} {a : α}
    (h : Finds r pos bits a) (hb : ok bits = true) : Finds (r.holding ok why) pos bits a := fun data hd =>
  holding_ok.2 ⟨h data hd, by rwa [between_of_hasBits hd]⟩

theorem Finds.of_holding {r : Reader ε α} {ok : List Bool → Bool} {why : ε} {pos : Nat} {bits : List Bool} {a : α}
    (h : Finds (r.holding ok why) pos bits a) : Finds r pos bits a := fun data hd => (holding_ok.1 (h data hd)).1

/-- The same bits stand for the same after more whole bytes. -/
theorem Finds.moved {r : Reader ε α} (hr : r.Steady) {pos : Nat} {bits : List Bool} {a : α} (h : Finds r pos bits a) (n : Nat) :
    Finds r (8 * n + pos) bits a := by
  intro data ⟨hi, hs⟩
  have hn : n ≤ data.size := by omega
  have split : data.extract 0 n ++ data.extract n data.size = data := by
    rw [ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right hn]
    exact ByteArray.extract_zero_size
  have size : (data.extract 0 n).size = n := by rw [ByteArray.size_extract]; omega
  have there : HasBits (data.extract n data.size) pos bits := by
    refine ⟨by rw [ByteArray.size_extract]; omega, fun i hb => ?_⟩
    rw [← hs i hb]
    conv => rhs; rw [← split]
    rw [Nat.add_assoc]
    have := bit_append (data.extract 0 n) (data.extract n data.size) (pos + i)
    rw [size] at this
    exact this.symm
  have := hr.moved (data.extract 0 n) (data.extract n data.size) pos
  rw [split, size, h _ there] at this
  rw [this, Nat.add_assoc]
  rfl

end Reader

namespace Format

variable {σ ε : Type} {F : Format σ ε}

/-- The streams that a format has for an input: the ones that decode to it, with nothing behind them. -/
def Allows (F : Format σ ε) (input stream : ByteArray) : Prop := F.decode stream = ⟨input, stream.size, .done⟩

/-- The bits of the elements of a stream for an input: all but the last one, and that. -/
structure Elements (F : Format σ ε) (input : ByteArray) (bits : List Bool) : Prop where
  are : ∃ first out s last p, Goes F 0 .empty F.start first out s ∧ Reader.Finds (F.next s out) first.length last (.last p) ∧
    p.add out = input ∧ bits = first ++ last

theorem between_append {data : ByteArray} {a b c : Nat} (h : a ≤ b) (h' : b ≤ c) :
    Reader.between data a b ++ Reader.between data b c = Reader.between data a c := by
  apply List.ext_getElem
  · simp only [List.length_append, Reader.between_length]; omega
  · intro i h1 h2
    rw [Reader.between_length] at h2
    by_cases hi : i < b - a
    · rw [List.getElem_append_left (by rw [Reader.between_length]; exact hi)]
      simp [Reader.between]
    · rw [List.getElem_append_right (by rw [Reader.between_length]; omega)]
      simp only [Reader.between, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 1
      omega

/-- A run that is done went through some elements and a last one. -/
theorem elements_of_run (hF : F.Lawful) (hs : ∀ s out, (F.next s out).Steady) (data : ByteArray) {pos : Nat}
    (hp : pos ≤ 8 * data.size) (out : ByteArray) (s : σ) (h : (F.runFrom {} data pos out s).why = .done) :
    ∃ first out' s' last p, Goes F pos out s first out' s' ∧ Reader.Finds (F.next s' out') (pos + first.length) last (.last p) ∧
      p.add out' = (F.runFrom {} data pos out s).out ∧
      first ++ last = Reader.between data pos (F.runFrom {} data pos out s).pos := by
  refine runFrom_induction hF {} data (P := fun pos out s => (F.runFrom {} data pos out s).why = .done →
    ∃ first out' s' last p, Goes F pos out s first out' s' ∧ Reader.Finds (F.next s' out') (pos + first.length) last (.last p) ∧
      p.add out' = (F.runFrom {} data pos out s).out ∧
      first ++ last = Reader.between data pos (F.runFrom {} data pos out s).pos) (fun pos out s hp ih h => ?_) hp out s h
  cases hn : F.next s out data pos with
  | needsInput => rw [runFrom_needsInput hn] at h; cases h
  | error e => rw [runFrom_error hn] at h; cases h
  | ok element pos' =>
    have hl := exceeded_unlimited ((pos' + 7) / 8) (out.size + element.piece.size)
    have found := Reader.finds_of_ok (hs s out) hn
    have hf := (hs s out).forward hn
    cases element with
    | last p =>
      rw [runFrom_last hn hl] at h ⊢
      exact ⟨[], out, s, _, p, .here, found, rfl, rfl⟩
    | more p s' =>
      have hw : ({} : Limits).refuses (F.window s') = false := rfl
      rw [runFrom_step hF hp hn hl hw] at h ⊢
      obtain ⟨first, out', s₁, last, p', h1, h2, h3, h4⟩ := ih p s' pos' hn hl hw h
      have length : pos + (Reader.between data pos pos').length = pos' := by rw [Reader.between_length]; omega
      refine ⟨Reader.between data pos pos' ++ first, out', s₁, last, p', .step found (by rwa [length]), ?_, h3, ?_⟩
      · rw [List.length_append, ← Nat.add_assoc, length]; exact h2
      · rw [List.append_assoc, h4]
        exact between_append hf (runFrom_pos hF {} data ((hs s out).inside hp hn) _ _).1

/-- spec 062 FR3: the streams for an input are the ones that begin with the bits of a series of elements for it, up to the byte
that the last of them ends in. The bits behind that, which are seven at most, are whatever they are. -/
theorem allows_iff (hF : F.Lawful) (hs : ∀ s out, (F.next s out).Steady) {input stream : ByteArray} :
    F.Allows input stream ↔ ∃ bits, F.Elements input bits ∧ HasBits stream 0 bits ∧ stream.size = (bits.length + 7) / 8 := by
  constructor
  · intro h
    unfold Allows decode at h
    simp only [Decoded.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨first, out, s, last, p, g1, g2, g3, g4⟩ := elements_of_run hF hs stream (Nat.zero_le _) .empty F.start h3
    rw [Nat.zero_add] at g2
    have inside := (runFrom_pos hF {} stream (Nat.zero_le _) .empty F.start).2
    refine ⟨first ++ last, ⟨first, out, s, last, p, g1, g2, g3.trans h1, rfl⟩, ?_, ?_⟩
    · rw [g4]
      refine ⟨by rw [Reader.between_length]; omega, fun i hi => ?_⟩
      rw [Reader.between_length] at hi
      exact (Reader.between_getD stream _ _ hi).symm
    · rw [g4, Reader.between_length, Nat.sub_zero]
      exact h2.symm
  · rintro ⟨bits, ⟨first, out, s, last, p, h1, h2, h3, rfl⟩, h4, h5⟩
    have ⟨a, b⟩ := hasBits_append.1 h4
    rw [Nat.zero_add] at b
    have := h1.run hF a
    rw [Nat.zero_add, runFrom_last (h2 _ b) (exceeded_unlimited _ _)] at this
    unfold Allows decode
    rw [List.length_append] at h5
    rw [this, h3]
    exact congrArg (Decoded.mk input · .done) h5.symm

/-- There are bytes in which some bits are at some place. -/
theorem _root_.Compression.hasBits_behind (pos : Nat) (bits : List Bool) : HasBits (pack (List.replicate pos false ++ bits)) pos bits := by
  have := (hasBits_append.1 (hasBits_pack (List.replicate pos false ++ bits))).2
  rwa [List.length_replicate, Nat.zero_add] at this

/-- Elements that have whole bytes each have whole bytes together. -/
theorem Goes.whole (whole : ∀ s out, (F.next s out).Whole) {pos : Nat} {out out' : ByteArray} {s s' : σ} {bits : List Bool} (h : Goes F pos out s bits out' s') :
    pos % 8 = 0 → (pos + bits.length) % 8 = 0 := by
  induction h with
  | here => exact id
  | step hn _ ih =>
    intro h8
    rw [List.length_append, ← Nat.add_assoc]
    exact ih (whole _ _ _ _ _ _ (hn _ (hasBits_behind _ _)) h8)

theorem Elements.whole (whole : ∀ s out, (F.next s out).Whole) {input : ByteArray} {bits : List Bool} (h : F.Elements input bits) : bits.length % 8 = 0 := by
  obtain ⟨first, out, s, last, p, h1, h2, _, rfl⟩ := h
  have h1 := h1.whole whole rfl
  rw [Nat.zero_add] at h1
  rw [List.length_append]
  exact whole _ _ _ _ _ _ (h2 _ (hasBits_behind _ _)) h1

/-- spec 062 FR3: so of such a format the streams for an input are exactly the bits of a series of elements for it, packed. -/
theorem allows_iff_pack (hF : F.Lawful) (hs : ∀ s out, (F.next s out).Steady) (whole : ∀ s out, (F.next s out).Whole) {input stream : ByteArray} :
    F.Allows input stream ↔ ∃ bits, F.Elements input bits ∧ stream = pack bits := by
  rw [allows_iff hF hs]
  constructor
  · rintro ⟨bits, h, hb, size⟩
    refine ⟨bits, h, ext_bits (by rw [pack_size]; exact size) fun i hi => ?_⟩
    have := h.whole whole
    rw [bit_pack, ← hb.same i (by omega), Nat.zero_add]
  · rintro ⟨bits, h, rfl⟩
    exact ⟨bits, h, hasBits_pack bits, pack_size bits⟩

/-- What is written as the bits of some elements is one of these streams. -/
theorem Elements.allows (hF : F.Lawful) {input : ByteArray} {bits : List Bool} (h : F.Elements input bits) :
    F.Allows input (pack bits) := by
  obtain ⟨first, out, s, last, p, h1, h2, h3, rfl⟩ := h
  rw [← h3]
  exact decode_of_goes hF h1 h2

/-- A format without the elements of which `ok` says no, by the state and the output before them. -/
def holding (F : Format σ ε) (ok : σ → (out : ByteArray) → (bits : List Bool) → Bool) (why : ε) : Format σ ε :=
  { F with next := fun s out => (F.next s out).holding (ok s out) why }

/-- What a format goes through another one goes through, when that reads each element as this one does. -/
theorem Goes.into {G : Format σ ε} (h : ∀ {s out pos bits e}, Reader.Finds (F.next s out) pos bits e → Reader.Finds (G.next s out) pos bits e)
    (settle : ∀ s, G.settle s = F.settle s) {pos : Nat} {out out' : ByteArray} {s s' : σ} {bits : List Bool}
    (hg : Goes F pos out s bits out' s') : Goes G pos out s bits out' s' := by
  induction hg with
  | here => exact .here
  | step hn _ ih => exact .step (h hn) (by rw [settle]; exact ih)

theorem Elements.into {G : Format σ ε} (h : ∀ {s out pos bits e}, Reader.Finds (F.next s out) pos bits e → Reader.Finds (G.next s out) pos bits e)
    (start : G.start = F.start) (settle : ∀ s, G.settle s = F.settle s) {input : ByteArray} {bits : List Bool} (he : F.Elements input bits) :
    G.Elements input bits := by
  obtain ⟨first, out, s, last, p, h1, h2, h3, h4⟩ := he
  exact ⟨first, out, s, last, p, start ▸ h1.into h settle, h h2, h3, h4⟩

/-- What is left are streams of the format. -/
theorem Elements.of_holding {ok : σ → ByteArray → List Bool → Bool} {why : ε} {input : ByteArray} {bits : List Bool}
    (h : (F.holding ok why).Elements input bits) : F.Elements input bits :=
  Elements.into (F := F.holding ok why) (G := F) (fun h => Reader.Finds.of_holding h) rfl (fun _ => rfl) h

/-! ## Bytes that are only stored -/

/-- Bytes that are read one by one, up to the last of them. `f` is the state with so many bytes after the next one. -/
theorem goes_bytes (f : Nat → σ) (hf : ∀ more b out pos, Reader.Finds (F.next (f (more + 1)) out) pos (numberBits 8 b)
      (.more (.byte b.toUInt8) (f more)) ∨ ¬ b < 2 ^ 8)
    (hs : ∀ more, F.settle (f more) = f more) : ∀ (bytes : List UInt8) (b : UInt8) (out : ByteArray) (pos : Nat),
    Goes F pos out (f bytes.length) ((b :: bytes).dropLast.flatMap fun b => numberBits 8 b.toNat)
      (out ++ (b :: bytes).dropLast.toByteArray) (f 0)
  | [], b, out, pos => by
    have : out ++ ([] : List UInt8).toByteArray = out := ByteArray.append_empty
    rw [show ([b] : List UInt8).dropLast = [] from rfl, this]
    exact .here
  | c :: bytes, b, out, pos => by
    have hn := (hf bytes.length b.toNat out pos).resolve_right (fun h => h b.toNat_lt)
    have own : b.toNat.toUInt8 = b := by simp
    rw [own] at hn
    have := Goes.step hn (by rw [hs]; exact goes_bytes f hf hs bytes c (out.push b) _)
    rw [show (b :: c :: bytes).dropLast = b :: (c :: bytes).dropLast from rfl, List.flatMap_cons]
    have same : out ++ (b :: (c :: bytes).dropLast).toByteArray = out.push b ++ (c :: bytes).dropLast.toByteArray := by
      rw [← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc, ← List.toByteArray_append]
      rfl
    rw [same]
    exact this

/-- The bits of some bytes are those of all but the last one, and of that. -/
theorem bytesBits_last {bytes : ByteArray} {b : UInt8} {bs : List UInt8} (h : bytes.data.toList = b :: bs) :
    bytesBits bytes = ((b :: bs).dropLast.flatMap fun b => numberBits 8 b.toNat) ++ numberBits 8 ((b :: bs).getLast nofun).toNat ∧
      ∀ out : ByteArray, (out ++ (b :: bs).dropLast.toByteArray).push ((b :: bs).getLast nofun) = out ++ bytes := by
  constructor
  · unfold bytesBits
    rw [h]
    conv => lhs; rw [← List.dropLast_concat_getLast (l := b :: bs) nofun]
    rw [List.flatMap_append, List.flatMap_singleton]
  · intro out
    have whole : (b :: bs).toByteArray = bytes := by
      rw [← h]; apply ByteArray.ext; rw [List.data_toByteArray, Array.toArray_toList]
    rw [← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc, ← List.toByteArray_append,
      List.dropLast_concat_getLast, whole]

/-- Some bytes, one at least, that are read one by one, when another element follows them. -/
theorem goes_all_bytes (f : Nat → σ) (after : σ) (hf : ∀ more b out pos, Reader.Finds (F.next (f more) out) pos (numberBits 8 b)
      (.more (.byte b.toUInt8) (if more = 0 then after else f (more - 1))) ∨ ¬ b < 2 ^ 8)
    (hs : ∀ s, F.settle s = s) {bytes : ByteArray} (h : 0 < bytes.size) (out : ByteArray) (pos : Nat) :
    Goes F pos out (f (bytes.size - 1)) (bytesBits bytes) (out ++ bytes) after := by
  have size : bytes.data.toList.length = bytes.size := by rw [Array.length_toList]; rfl
  cases hb : bytes.data.toList with
  | nil => rw [hb] at size; simp only [List.length_nil] at size; omega
  | cons b bs =>
    rw [hb, List.length_cons] at size
    have ⟨h1, h2⟩ := bytesBits_last hb
    rw [h1, ← h2 out, show bytes.size - 1 = bs.length by omega]
    refine (goes_bytes f (fun more b out pos => ?_) (fun _ => hs _) bs b out pos).trans ?_
    · simpa using hf (more + 1) b out pos
    · have last := (hf 0 ((b :: bs).getLast nofun).toNat (out ++ (b :: bs).dropLast.toByteArray)
        (pos + ((b :: bs).dropLast.flatMap fun b => numberBits 8 b.toNat).length)).resolve_right (fun h => h (UInt8.toNat_lt _))
      have own (b : UInt8) : b.toNat.toUInt8 = b := by simp
      rw [own] at last
      have := Goes.one last
      rwa [hs] at this

end Format

end Compression
