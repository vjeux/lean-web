import Compression.Deflate.Search
import Compression.Deflate.Wrapped
import Compression.Encoders.Zlib.BlockLaws
import Compression.Encoders.Zlib.Deflate

/-!
# What zlib finds in its window adds up to the input (`deflate_slow`)

The window has the last bytes of the input, and slides over it. Every match is compared byte by byte, so a hash that is of another string, or a chain that leads elsewhere, only costs a match. What has to be shown is that no byte of the input
is left out or comes twice, whatever is waiting while the window slides or a block ends.
-/

namespace Compression.Encoders.Zlib

open Compression.Deflate (Symbol Adds Rules Block Blocks IsMatch)

/-! ## Byte strings -/

theorem copySlice_size {src dest : ByteArray} {from_ to count : Nat} (h1 : from_ + count ≤ src.size) (h2 : to + count ≤ dest.size) :
    (src.copySlice from_ dest to count).size = dest.size := by
  rw [ByteArray.copySlice_eq_append]
  have d : dest.data.size = dest.size := rfl
  have s : src.data.size = src.size := rfl
  rw [d, s]
  simp only [ByteArray.size_append, ByteArray.size_extract]
  omega

theorem getElem!_copySlice {src dest : ByteArray} {from_ to count : Nat} (h1 : from_ + count ≤ src.size) (h2 : to + count ≤ dest.size) (i : Nat) :
    (src.copySlice from_ dest to count)[i]! = if to ≤ i ∧ i < to + count then src[from_ + (i - to)]! else dest[i]! := by
  rw [ByteArray.copySlice_eq_append]
  have s1 : (dest.extract 0 to).size = to := by rw [ByteArray.size_extract]; omega
  have s2 : (src.extract from_ (from_ + count)).size = count := by rw [ByteArray.size_extract]; omega
  have both : (dest.extract 0 to ++ src.extract from_ (from_ + count)).size = to + count := by rw [ByteArray.size_append, s1, s2]
  by_cases h : i < to + count
  · rw [getElem!_append_left _ (by rw [both]; exact h)]
    by_cases h' : i < to
    · rw [getElem!_append_left _ (by rw [s1]; exact h'), getElem!_extract dest (by omega) (by omega), ite_eq_right (by omega), Nat.zero_add]
    · obtain ⟨k, rfl⟩ : ∃ k, i = to + k := ⟨i - to, by omega⟩
      have := getElem!_append_add (dest.extract 0 to) (src.extract from_ (from_ + count)) k
      rw [s1] at this
      rw [this, getElem!_extract src (by omega) (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · obtain ⟨k, rfl⟩ : ∃ k, i = to + count + k := ⟨i - (to + count), by omega⟩
    have := getElem!_append_add (dest.extract 0 to ++ src.extract from_ (from_ + count)) (dest.extract (to + min count (src.data.size - from_)) dest.data.size) k
    rw [both] at this
    have m : min count (src.data.size - from_) = count := by
      have : src.data.size = src.size := rfl
      omega
    rw [this, m, ite_eq_right (by omega)]
    have d : dest.data.size = dest.size := rfl
    rw [d]
    by_cases hi : to + count + k < dest.size
    · rw [getElem!_extract dest hi (Nat.le_refl _)]
    · rw [getElem!_neg (dest.extract (to + count) dest.size) _ (by rw [ByteArray.size_extract]; omega), getElem!_neg dest _ hi]

theorem extract_grow {a : ByteArray} (b : ByteArray) {n : Nat} (h : n ≤ a.size) : (a ++ b).extract 0 n = a.extract 0 n := by
  rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le h, Nat.zero_sub, ByteArray.extract_same, ByteArray.append_empty]

theorem extract_two (a : ByteArray) {i j k : Nat} (h1 : i ≤ j) (h2 : j ≤ k) : a.extract i j ++ a.extract j k = a.extract i k := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left h1, Nat.max_eq_right h2]

/-- The same bytes from two places on are the same byte string. -/
theorem extract_same_bytes {a b : ByteArray} {i j count : Nat} (h1 : i + count ≤ a.size) (h2 : j + count ≤ b.size) (h : ∀ k < count, a[i + k]! = b[j + k]!) :
    a.extract i (i + count) = b.extract j (j + count) := by
  refine ByteArray.ext_getElem (by rw [ByteArray.size_extract, ByteArray.size_extract]; omega) fun k hk hk' => ?_
  rw [ByteArray.size_extract] at hk
  rw [← getElem!_pos _ k, ← getElem!_pos _ k, getElem!_extract _ (by omega) h1, getElem!_extract _ (by omega) h2]
  exact h k (by omega)

/-! ## What there is between two steps -/

/-- The window has the bytes of the input from `off` on, as far as that has been read. It is never so full that a block could be larger than what a stored block can have. -/
structure Window (all : ByteArray) (off : Nat) (window : ByteArray) (start ahead : Nat) : Prop where
  size : window.size = 65552
  read : all.size = off + start + ahead
  same : ∀ i < start + ahead, window[i]! = all[off + i]!
  fits : start + ahead ≤ 65536
  low : start ≤ 65535

/-- What has come out, with what still waits to, is `head` and blocks for the input up to where the present block begins; and the symbols of that one add the input up to `done`. `old` came out in the calls before. -/
structure Sent (rules : Rules) (reaches : Nat → Nat → Bool) (head : List Bool) (old all : ByteArray) (off done : Nat) (blockStart : Int) (symbols : Array Symbol) (out : Bits)
    (gone : ByteArray) : Prop where
  right : Bits.Right out
  sent : ∃ (begun : Nat) (first : List Bool), (begun : Int) = off + blockStart ∧ begun ≤ done ∧ bytesBits (old ++ gone) ++ out.list = head ++ first ∧
    Blocks rules reaches .empty head.length .empty first (all.extract 0 begun) ∧ Adds reaches (all.extract 0 begun) symbols.toList (all.extract 0 done)

/-- What waits for the next step to decide is the byte before `start`, and a match for the string there if it has a length. -/
structure Waits (reaches : Nat → Nat → Bool) (all : ByteArray) (off start : Nat) (isOpen : Bool) (length distance : Nat) : Prop where
  opened : isOpen = true → 1 ≤ start
  found : 3 ≤ length → isOpen = true ∧ IsMatch reaches all (off + start - 1) length distance

/-- All of it, for the input `all` as far as it has been read. -/
structure State.Good (rules : Rules) (reaches : Nat → Nat → Bool) (head : List Bool) (old all : ByteArray) (s : State) : Prop where
  is : ∃ off, Window all off s.window s.start s.ahead ∧ Sent rules reaches head old all off (off + s.start - s.isOpen.toNat) s.blockStart s.symbols s.out s.given ∧
    Waits reaches all off s.start s.isOpen s.length s.distance

variable {rules : Rules} {reaches : Nat → Nat → Bool} {head : List Bool} {old all : ByteArray} {off done : Nat}

theorem IsMatch_grow {at_ length distance : Nat} (h : IsMatch reaches all at_ length distance) (more : ByteArray) : IsMatch reaches (all ++ more) at_ length distance := by
  have := h.inside
  refine ⟨h.least, h.most, h.near, h.reached, by rw [ByteArray.size_append]; omega, fun i hi => ?_⟩
  rw [getElem!_append_left _ (by omega), getElem!_append_left _ (by omega)]
  exact h.same i hi

theorem Sent.grow {blockStart : Int} {symbols : Array Symbol} {out : Bits} {gone : ByteArray} (h : Sent rules reaches head old all off done blockStart symbols out gone)
    (hd : done ≤ all.size) (more : ByteArray) : Sent rules reaches head old (all ++ more) off done blockStart symbols out gone := by
  obtain ⟨begun, first, h1, h2, h3, h4, h5⟩ := h.sent
  exact ⟨h.right, begun, first, h1, h2, h3, by rw [extract_grow _ (by omega)]; exact h4, by rw [extract_grow _ (by omega), extract_grow _ hd]; exact h5⟩

/-- `flush_pending` moves bytes from what waits to what has come out. -/
theorem Sent.give {blockStart : Int} {symbols : Array Symbol} {out : Bits} {gone : ByteArray} (h : Sent rules reaches head old all off done blockStart symbols out gone)
    {count : Nat} (hc : count ≤ out.bytes.size) :
    Sent rules reaches head old all off done blockStart symbols { out with bytes := out.bytes.extract count out.bytes.size } (gone ++ out.bytes.extract 0 count) := by
  obtain ⟨begun, first, h1, h2, h3, h4, h5⟩ := h.sent
  refine ⟨⟨h.right.few, h.right.small⟩, begun, first, h1, h2, ?_, h4, h5⟩
  rw [← h3, ← ByteArray.append_assoc, bytesBits_append]
  unfold Bits.list
  dsimp only
  rw [List.append_assoc, ← List.append_assoc (bytesBits (out.bytes.extract 0 count)), ← bytesBits_append, extract_two _ (Nat.zero_le _) hc, ByteArray.extract_zero_size]

/-! ## A block ends -/

theorem Blocks_snoc {pos : Nat} {out mid out' : ByteArray} {first bits : List Bool} (h : Blocks rules reaches .empty pos out first mid)
    (h' : Block rules reaches .empty (pos + first.length) mid false bits out') : Blocks rules reaches .empty pos out (first ++ bits) out' := by
  induction h with
  | nil =>
    have := Blocks.cons h' .nil
    rwa [List.append_nil] at this
  | @cons pos out bits₁ out₁ bits₂ mid hb _ ih =>
    rw [List.append_assoc]
    refine .cons hb (ih ?_)
    rwa [List.length_append, ← Nat.add_assoc] at h'

/-- What `FLUSH_BLOCK_ONLY` writes is a block for all symbols that there are. -/
theorem flush_block (hr : 30 ≤ rules.distanceCodes) {window : ByteArray} {start ahead : Nat} (hw : Window all off window start ahead) {blockStart : Int} {symbols : Array Symbol} {out : Bits}
    (right : out.Right) {begun : Nat} (h1 : (begun : Int) = off + blockStart) (h2 : begun ≤ off + start) (h5 : Adds reaches (all.extract 0 begun) symbols.toList (all.extract 0 (off + start)))
    (size : Nat) (last : Bool) :
    let out' := flushBlock symbols (if 0 ≤ blockStart then some (window.extract blockStart.toNat start) else none) size last out
    out'.Right ∧ ∃ bits n, out'.list = out.list ++ bits ++ List.replicate n false ∧
      Block rules reaches .empty out.list.length (all.extract 0 begun) last bits (all.extract 0 (off + start)) ∧
      if last then (out.list ++ bits).length + n = 8 * (((out.list ++ bits).length + 7) / 8) else n = 0 := by
  have two := extract_two all (Nat.zero_le begun) h2
  have := hw.read
  have := hw.low
  have := hw.size
  rw [← two] at h5 ⊢
  refine flushBlock_spec hr h5 (fun s hs => ?_) size last right
  split at hs
  · next h0 =>
    cases hs
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hb : begun = off + n := by omega
    subst hb
    rw [Int.toNat_natCast]
    have hn : n ≤ start := by omega
    have same := extract_same_bytes (a := window) (b := all) (i := n) (j := off + n) (count := start - n) (by omega) (by omega) fun k hk => by
      rw [Nat.add_assoc]; exact hw.same _ (by omega)
    rw [Nat.add_sub_cancel' hn, show off + n + (start - n) = off + start by omega] at same
    exact ⟨same, by rw [ByteArray.size_extract]; omega⟩
  · cases hs

/-- A block that isn't the last one. -/
theorem flush_spec (hr : 30 ≤ rules.distanceCodes) {s : State} (hw : Window all off s.window s.start s.ahead)
    (h : Sent rules reaches head old all off (off + s.start) s.blockStart s.symbols s.out s.given) :
    ∃ symbols blockStart out gone room, s.flush false = { s with symbols, blockStart, out, given := gone, room } ∧
      Sent rules reaches head old all off (off + s.start) blockStart symbols out gone := by
  obtain ⟨begun, first, h1, h2, h3, h4, h5⟩ := h.sent
  have ⟨f1, bits, n, f2, f3, f4⟩ := flush_block hr hw h.right h1 h2 h5 (s.start - s.blockStart).toNat false
  rw [ite_eq_right Bool.false_ne_true] at f4
  subst f4
  refine ⟨_, _, _, _, _, rfl, Sent.give ?_ (Nat.min_le_right _ _)⟩
  refine ⟨f1, off + s.start, first ++ bits, by show _ = (off : Int) + (s.start : Int); omega, Nat.le_refl _, ?_, Blocks_snoc h4 ?_, .nil⟩
  · rw [f2, List.replicate_zero, List.append_nil, ← List.append_assoc, h3, List.append_assoc]
  · have := congrArg List.length h3
    rw [List.length_append, List.length_append, bytesBits_length] at this
    rw [← this]
    exact (Block.moves _).2 f3

theorem flushFull_spec (hr : 30 ≤ rules.distanceCodes) {s : State} (hw : Window all off s.window s.start s.ahead)
    (h : Sent rules reaches head old all off (off + s.start) s.blockStart s.symbols s.out s.given) :
    ∃ symbols blockStart out gone room, s.flushFull = { s with symbols, blockStart, out, given := gone, room } ∧
      Sent rules reaches head old all off (off + s.start) blockStart symbols out gone := by
  unfold State.flushFull
  split
  · exact flush_spec hr hw h
  · exact ⟨_, _, _, _, _, rfl, h⟩

/-! ## Matches -/

/-- `compare256` counts bytes that are the same. -/
theorem sameBytes_spec (window : ByteArray) (a b : Nat) : ∀ (left length : Nat), (∀ i < length, window[a + i]! = window[b + i]!) →
    length ≤ sameBytes window a b left length ∧ sameBytes window a b left length ≤ length + left ∧ ∀ i < sameBytes window a b left length, window[a + i]! = window[b + i]!
  | 0, length, h => ⟨Nat.le_refl _, Nat.le_refl _, h⟩
  | left + 1, length, h => by
    unfold sameBytes
    split
    · next he =>
      have ⟨h1, h2, h3⟩ := sameBytes_spec window a b left (length + 1) fun i hi => by
        by_cases hl : i = length
        · rw [hl]; exact eq_of_beq he
        · exact h i (by omega)
      exact ⟨by omega, by omega, h3⟩
    · exact ⟨Nat.le_refl _, by omega, h⟩

/-- What a match in the window is: up to 258 bytes that are there `distance` before as well, no farther back than `limit`. -/
structure Found (window : ByteArray) (start limit length distance : Nat) : Prop where
  most : length ≤ 258
  near : 1 ≤ distance ∧ distance ≤ start ∧ limit < start - distance + 1 ∧ limit ≤ start - distance
  same : ∀ i < length, window[start - distance + i]! = window[start + i]!

/-- `longest_match` gives the match that it was given, or a longer one. -/
theorem longestMatch_spec {window : ByteArray} {prev : Array Nat} {start limit nice : Nat} : ∀ (chain place best distance : Nat), limit ≤ place →
    longestMatch window prev start limit nice chain place best distance = (best, distance) ∨
      best < (longestMatch window prev start limit nice chain place best distance).1 ∧
        Found window start limit (longestMatch window prev start limit nice chain place best distance).1 (longestMatch window prev start limit nice chain place best distance).2
  | 0, _, _, _, _ => .inl rfl
  | chain + 1, place, best, distance, hp => by
    unfold longestMatch
    split
    · exact .inl rfl
    · next hs =>
      -- What is found at one place.
      have one : ∀ length, length = (if window[place + best]! == window[start + best]! && window[place + best - 1]! == window[start + best - 1]! then sameBytes window place start 258 0 else 0) →
          Found window start limit length (start - place) := by
        intro length hl
        have back : start - (start - place) = place := by omega
        refine ⟨?_, ⟨by omega, by omega, by omega, by omega⟩, fun i hi => ?_⟩
        · rw [hl]
          split
          · have := (sameBytes_spec window place start 258 0 (fun i hi => absurd hi (Nat.not_lt_zero _))).2.1; omega
          · exact Nat.zero_le _
        · rw [back]
          rw [hl] at hi
          split at hi
          · exact (sameBytes_spec window place start 258 0 (fun i hi => absurd hi (Nat.not_lt_zero _))).2.2 i hi
          · exact absurd hi (Nat.not_lt_zero _)
      generalize (if window[place + best]! == window[start + best]! && window[place + best - 1]! == window[start + best - 1]! then sameBytes window place start 258 0 else 0) = length at *
      have one := one length rfl
      dsimp only
      split
      · next h =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .inr ⟨h.1, one⟩
      · -- The next one of the chain, from the longer one of the two on.
        have next : ∀ best' distance', (best' = best ∧ distance' = distance ∨ best < best' ∧ Found window start limit best' distance') →
            let r := if limit < prev[place % windowSize]! then longestMatch window prev start limit nice chain prev[place % windowSize]! best' distance' else (best', distance')
            r = (best, distance) ∨ best < r.1 ∧ Found window start limit r.1 r.2 := by
          intro best' distance' h
          dsimp only
          split
          · next hn =>
            rcases longestMatch_spec (window := window) (prev := prev) (start := start) (nice := nice) chain prev[place % windowSize]! best' distance' (Nat.le_of_lt hn) with r | ⟨r1, r2⟩
            · rw [r]
              rcases h with ⟨h1, h2⟩ | h
              · exact .inl (by rw [h1, h2])
              · exact .inr h
            · refine .inr ⟨?_, r2⟩
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          · rcases h with ⟨h1, h2⟩ | h
            · exact .inl (by rw [h1, h2])
            · exact .inr h
        by_cases hb : best < length
        · rw [ite_eq_left hb]; exact next length (start - place) (.inr ⟨hb, one⟩)
        · rw [ite_eq_right hb]; exact next best distance (.inl ⟨rfl, rfl⟩)

/-- What a browser's window allows: every copy from at most 32,768 bytes back. -/
def ReachesAll (reaches : Nat → Nat → Bool) : Prop := ∀ length distance, distance ≤ 32768 → reaches length distance = true

/-- What is found for a string is a match of the input there; or it is no longer than the match before, and so nobody takes it. -/
theorem search_spec (hreach : ReachesAll reaches) {s : State} (hw : Window all off s.window s.start s.ahead) (c : Config) (first : Nat) :
    let r := s.search c first
    3 ≤ r.1 → s.length < r.1 → IsMatch reaches all (off + s.start) r.1 r.2 := by
  intro r h3 hl
  have value : r = s.search c first := rfl
  unfold State.search at value
  dsimp only at value
  split at value
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, _⟩, hd⟩ := h
    have spec := longestMatch_spec (window := s.window) (prev := s.chains.prev) (start := s.start) (limit := s.start - maxDistance) (nice := min c.nice s.ahead)
      (if c.good ≤ s.length then c.chain / 4 else c.chain) first s.length s.distance (by omega)
    generalize longestMatch s.window s.chains.prev s.start (s.start - maxDistance) (min c.nice s.ahead) (if c.good ≤ s.length then c.chain / 4 else c.chain) first s.length s.distance = found at *
    obtain ⟨best, distance⟩ := found
    dsimp only at value spec
    -- What is taken is the match, cut to what there is.
    have taken : r = (2, distance) ∨ r = (min best s.ahead, distance) := by
      split at value
      · exact .inl value
      · exact .inr value
    rcases taken with taken | taken
    · rw [taken] at h3; exact absurd h3 (by decide : ¬3 ≤ 2)
    · rw [taken] at h3 hl ⊢
      dsimp only at h3 hl ⊢
      rcases spec with spec | ⟨_, spec⟩
      · have : best = s.length := congrArg Prod.fst spec
        omega
      · obtain ⟨n1, n2, _, n3⟩ := spec.near
        have most := spec.most
        have small : maxDistance = 32506 := rfl
        have := hw.read
        refine ⟨h3, by omega, ⟨by omega, by omega, by omega⟩, hreach _ _ (by omega), by omega, fun i hi => ?_⟩
        have e := spec.same i (by omega)
        rw [hw.same _ (by omega), hw.same _ (by omega)] at e
        rw [Nat.add_assoc, ← e]
        congr 1
        omega
  · rw [value] at h3; exact absurd h3 (by decide)

/-! ## The window moves -/

theorem slide_good {s : State} (h : s.Good rules reaches head old all) (hs : 65274 ≤ s.start) (ha : s.ahead < 262) : s.slide.Good rules reaches head old all ∧
    s.slide.start = s.start - 32768 ∧ s.slide.ahead = s.ahead := by
  obtain ⟨off, hw, hsent, hwait⟩ := h.is
  have w1 : windowSize = 32768 := rfl
  have size := hw.size
  have low := hw.low
  have fits := hw.fits
  -- As many bytes are moved as there are behind the first half, up to 65,536.
  have more : windowSize - (2 * windowSize - s.ahead - s.start) = s.start + s.ahead - 32768 := by rw [w1]; omega
  refine ⟨⟨off + 32768, ?_, ?_, ?_⟩, rfl, rfl⟩
  · unfold State.slide
    dsimp only
    rw [more, w1]
    refine ⟨?_, ?_, fun i hi => ?_, by omega, by omega⟩
    · rw [copySlice_size (by omega) (by omega)]; exact size
    · have := hw.read; omega
    · rw [getElem!_copySlice (by omega) (by omega), ite_eq_left (by omega), Nat.sub_zero, hw.same _ (by omega)]
      congr 1
      omega
  · unfold State.slide
    dsimp only
    rw [w1]
    obtain ⟨begun, first, h1, h2, h3, h4, h5⟩ := hsent.sent
    have same : off + 32768 + (s.start - 32768) - s.isOpen.toNat = off + s.start - s.isOpen.toNat := by omega
    rw [same]
    exact ⟨hsent.right, begun, first, by omega, h2, h3, h4, h5⟩
  · unfold State.slide
    dsimp only
    rw [w1]
    refine ⟨fun ho => by have := hwait.opened ho; omega, fun hl => ?_⟩
    have ⟨f1, f2⟩ := hwait.found hl
    have := hwait.opened f1
    refine ⟨f1, ?_⟩
    have same : off + 32768 + (s.start - 32768) - 1 = off + s.start - 1 := by omega
    rw [same]
    exact f2

/-- The chains can be any: what they lead to is compared byte by byte. -/
theorem State.Good.with_chains {s : State} (h : s.Good rules reaches head old all) (chains : Chains) : ({ s with chains } : State).Good rules reaches head old all := ⟨h.is⟩

theorem touch_same (c : Config) (s : State) : ∃ chains, s.touch c = { s with chains } := by
  unfold State.touch
  split
  · exact ⟨_, rfl⟩
  · exact ⟨s.chains, rfl⟩

/-- `fill_window` reads bytes of the input, and keeps what there is. -/
theorem fill_good (c : Config) (input : ByteArray) : ∀ (fuel pos : Nat) (all : ByteArray) (s : State), s.Good rules reaches head old all → s.ahead < 262 → pos ≤ input.size →
    pos ≤ (fill c input fuel pos s).1 ∧ (fill c input fuel pos s).1 ≤ input.size ∧ (fill c input fuel pos s).2.Good rules reaches head old (all ++ input.extract pos (fill c input fuel pos s).1) ∧
      ((fill c input fuel pos s).2.out = s.out ∧ (fill c input fuel pos s).2.given = s.given ∧ (fill c input fuel pos s).2.room = s.room ∧ (fill c input fuel pos s).2.isOpen = s.isOpen) ∧
      (fill c input fuel pos s).1 - pos + s.ahead = (fill c input fuel pos s).2.ahead ∧
      (input.size - pos < fuel → (fill c input fuel pos s).2.ahead < 262 → (fill c input fuel pos s).1 = input.size) ∧
      (0 < fuel ∨ s.start ≤ 65273 → (fill c input fuel pos s).2.start ≤ 65273)
  | 0, pos, all, s, h, _, hp => by
    unfold fill
    refine ⟨Nat.le_refl _, hp, ?_, ⟨rfl, rfl, rfl, rfl⟩, by dsimp only; omega, fun h => absurd h (Nat.not_lt_zero _), fun h => h.resolve_left (Nat.lt_irrefl _)⟩
    dsimp only
    rw [ByteArray.extract_same, ByteArray.append_empty]
    exact h
  | fuel + 1, pos, all, s, h, ha, hp => by
    have w1 : windowSize = 32768 := rfl
    have w2 : maxDistance = 32506 := rfl
    have w3 : minLookahead = 262 := rfl
    -- The window slides first, if it has to.
    have slid : ∃ s', s' = (if windowSize + maxDistance ≤ s.start then s.slide else s) ∧ s'.Good rules reaches head old all ∧ s'.start ≤ 65273 ∧ s'.ahead = s.ahead ∧
        s'.out = s.out ∧ s'.given = s.given ∧ s'.room = s.room ∧ s'.isOpen = s.isOpen := by
      by_cases hs : windowSize + maxDistance ≤ s.start
      · rw [ite_eq_left hs]
        obtain ⟨_, hw, _⟩ := h.is
        have ⟨h1, h2, h3⟩ := slide_good h (by omega) ha
        have := hw.low
        exact ⟨_, rfl, h1, by omega, h3, rfl, rfl, rfl, rfl⟩
      · rw [ite_eq_right hs]; exact ⟨_, rfl, h, by omega, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s', hs', good, low, ahead, out_, given_, room, open_⟩ := slid
    unfold fill
    dsimp only
    rw [← hs']
    split
    · next hn =>
      have : pos = input.size := by omega
      refine ⟨Nat.le_refl _, hp, ?_, ⟨out_, given_, room, open_⟩, by dsimp only; omega, fun _ _ => this, fun _ => low⟩
      dsimp only
      rw [ByteArray.extract_same, ByteArray.append_empty]
      exact good
    · next hn =>
      obtain ⟨off, hw, hsent, hwait⟩ := good.is
      have size := hw.size
      have read := hw.read
      have fits := hw.fits
      -- `read_buf`
      generalize hc : min (input.size - pos) (2 * windowSize - s'.ahead - s'.start) = count
      have c1 : 0 < count := by omega
      have c2 : pos + count ≤ input.size := by omega
      have c3 : s'.start + s'.ahead + count ≤ 65536 := by omega
      have part : (input.extract pos (pos + count)).size = count := by rw [ByteArray.size_extract]; omega
      obtain ⟨chains, touched⟩ := touch_same c { s' with window := input.copySlice pos s'.window (s'.start + s'.ahead) count, ahead := s'.ahead + count }
      rw [touched]
      dsimp only
      have next : ({ s' with window := input.copySlice pos s'.window (s'.start + s'.ahead) count, chains, ahead := s'.ahead + count } : State).Good rules reaches head old
          (all ++ input.extract pos (pos + count)) := by
        refine ⟨off, ⟨?_, ?_, fun i hi => ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [copySlice_size c2 (by omega)]; exact size
        · rw [ByteArray.size_append, part]; dsimp only; omega
        · dsimp only at hi ⊢
          rw [getElem!_copySlice c2 (by omega)]
          split
          · next hi' =>
            have : off + i = all.size + (i - (s'.start + s'.ahead)) := by omega
            rw [this, getElem!_append_add, getElem!_extract _ (by omega) c2]
          · next hi' =>
            rw [getElem!_append_left _ (by omega)]
            exact hw.same i (by omega)
        · dsimp only; omega
        · exact hw.low
        · exact hsent.grow (by omega) _
        · exact ⟨hwait.opened, fun hl => ⟨(hwait.found hl).1, IsMatch_grow (hwait.found hl).2 _⟩⟩
      split
      · next hl =>
        have ⟨r1, r2, r3, ⟨o1, o2, o3, o4⟩, r5, r6, r7⟩ := fill_good c input fuel (pos + count) _ _ next (by dsimp only; omega) c2
        refine ⟨by omega, r2, ?_, ⟨o1.trans out_, o2.trans given_, o3.trans room, o4.trans open_⟩, ?_, fun hf hl => r6 (by omega) hl, fun _ => r7 (.inr low)⟩
        · rwa [ByteArray.append_assoc, extract_two _ (Nat.le_add_right _ _) r1] at r3
        · rw [← r5]; dsimp only; omega
      · next hl =>
        refine ⟨by dsimp only; omega, c2, next, ⟨out_, given_, room, open_⟩, by dsimp only; omega, fun _ hl' => ?_, fun _ => low⟩
        dsimp only at hl'
        omega

/-! ## A step -/

/-- One more byte is a literal of it. -/
theorem Adds_literal {symbols : List Symbol} {out : ByteArray} {n : Nat} (h : Adds reaches out symbols (all.extract 0 n)) (hn : n < all.size) {b : UInt8} (hb : b = all[n]!) :
    Adds reaches out (symbols ++ [.literal b]) (all.extract 0 (n + 1)) := by
  subst hb
  refine h.append (.literal ?_)
  rw [Deflate.extract_push hn]
  exact .nil

/-- A match is copied. -/
theorem Adds_copy {symbols : List Symbol} {out : ByteArray} {n length distance : Nat} (h : Adds reaches out symbols (all.extract 0 n)) (hm : IsMatch reaches all n length distance) :
    Adds reaches out (symbols ++ [.copy length distance]) (all.extract 0 (n + length)) := by
  obtain ⟨m1, m2, ⟨m3, m4, m5⟩, m6, m7, m8⟩ := hm
  refine h.append (.copy m1 m2 m3 m4 (by rw [ByteArray.size_extract]; omega) m6 ?_)
  rw [Deflate.copy_extract length n (by omega) m5 m7 m8]
  exact .nil

/-- More symbols, that add more. -/
theorem Sent.more {blockStart : Int} {symbols : Array Symbol} {out : Bits} {gone : ByteArray} (h : Sent rules reaches head old all off done blockStart symbols out gone) {done' : Nat} (hd : done ≤ done')
    {s : Symbol} (hs : ∀ {out : ByteArray} {symbols : List Symbol}, Adds reaches out symbols (all.extract 0 done) → Adds reaches out (symbols ++ [s]) (all.extract 0 done')) :
    Sent rules reaches head old all off done' blockStart (symbols.push s) out gone := by
  obtain ⟨begun, first, h1, h2, h3, h4, h5⟩ := h.sent
  exact ⟨h.right, begun, first, h1, by omega, h3, h4, by rw [Array.toList_push]; exact hs h5⟩

theorem insertAll_window (c : Config) (length : Nat) (s : State) : (s.copy c length).window = s.window ∧ (s.copy c length).start = s.start + (length - 1) ∧ (s.copy c length).ahead = s.ahead - (length - 1) ∧
    (s.copy c length).blockStart = s.blockStart ∧ (s.copy c length).symbols = s.symbols.push (.copy length s.distance) ∧ (s.copy c length).out = s.out ∧ (s.copy c length).given = s.given ∧
    (s.copy c length).isOpen = false ∧ (s.copy c length).length = 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- spec 062 FR17: a step of `deflate_slow` loses no byte: it writes the match that waits, or the byte that waits, and keeps the next one. -/
theorem step_good (hr : 30 ≤ rules.distanceCodes) (hreach : ReachesAll reaches) (c : Config) {s : State} (h : s.Good rules reaches head old all) (ha : 1 ≤ s.ahead)
    (hs : s.start ≤ 65274) :
    (s.step c).Good rules reaches head old all ∧ (s.step c).ahead < s.ahead := by
  obtain ⟨off, hw, hsent, hwait⟩ := h.is
  have read := hw.read
  have fits := hw.fits
  unfold State.step
  dsimp only
  generalize (if s.ahead < 3 then 0 else hashAt c.hash s.window s.start) = hash
  generalize (if s.ahead < 3 then 0 else s.chains.head[hash]!) = first
  -- The string is in the chains now, and nothing else has changed.
  obtain ⟨chains, hchains⟩ : ∃ chains, (if s.ahead < 3 then s else { s with chains := s.chains.insert hash s.start }) = { s with chains } := by
    split
    · exact ⟨s.chains, rfl⟩
    · exact ⟨_, rfl⟩
  rw [hchains]
  have match_ := search_spec hreach (s := { s with chains }) hw c first
  generalize ({ s with chains } : State).search c first = both at *
  obtain ⟨length, distance⟩ := both
  dsimp only at match_ ⊢
  split
  · next hc =>
    -- The match that waits is as long as this one, or longer.
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have ⟨f1, f2⟩ := hwait.found hc.1
    have o1 := hwait.opened f1
    have least := f2.least
    have most := f2.most
    have inside := f2.inside
    rw [f1, show off + s.start - true.toNat = off + s.start - 1 from rfl] at hsent
    have sent' := hsent.more (done' := off + (s.start + (s.length - 1))) (by omega) fun hs => by
      have := Adds_copy hs f2
      rwa [show off + s.start - 1 + s.length = off + (s.start + (s.length - 1)) by omega] at this
    have hw' : Window all off s.window (s.start + (s.length - 1)) (s.ahead - (s.length - 1)) :=
      ⟨hw.size, by omega, fun i hi => hw.same i (by omega), by omega, by omega⟩
    obtain ⟨symbols, blockStart, out, gone, room, h1, h2⟩ := flushFull_spec hr (s := ({ s with chains } : State).copy c s.length) hw' sent'
    rw [h1]
    refine ⟨⟨off, hw', h2, nofun, fun h => absurd h (by decide : ¬3 ≤ 2)⟩, ?_⟩
    show s.ahead - (s.length - 1) < s.ahead
    omega
  · next hc =>
    have hw' : Window all off s.window (s.start + 1) (s.ahead - 1) := ⟨hw.size, by omega, fun i hi => hw.same i (by omega), by omega, by omega⟩
    -- What waits after this step.
    have wait' : Waits reaches all off (s.start + 1) true length distance := by
      refine ⟨fun _ => Nat.succ_pos _, fun hl => ⟨rfl, ?_⟩⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have := match_ hl (by omega)
      rwa [← Nat.add_assoc, Nat.add_sub_cancel]
    have less : s.ahead - 1 < s.ahead := by omega
    split
    · next ho =>
      -- The byte that waits is a literal.
      have o1 := hwait.opened ho
      rw [ho, show off + s.start - true.toNat = off + s.start - 1 from rfl] at hsent
      have sent' := hsent.more (done' := off + s.start) (s := .literal s.window[s.start - 1]!) (by omega) fun hs => by
        have := Adds_literal hs (by omega) (b := s.window[s.start - 1]!) (by rw [hw.same _ (by omega)]; congr 1; omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
      obtain ⟨symbols, blockStart, out, gone, room, h1, h2⟩ := flushFull_spec hr (s := { s with chains, symbols := s.symbols.push (.literal s.window[s.start - 1]!) }) hw sent'
      rw [h1]
      refine ⟨⟨off, hw', ?_, ?_⟩, less⟩
      · show Sent rules reaches head old all off (off + (s.start + 1) - s.isOpen.toNat) blockStart symbols out gone
        rw [ho]; exact h2
      · show Waits reaches all off (s.start + 1) s.isOpen length distance
        rw [ho]; exact wait'
    · next ho =>
      have ho : s.isOpen = false := by simpa using ho
      rw [ho] at hsent
      exact ⟨⟨off, hw', hsent, wait'⟩, less⟩

/-- What both loops begin with: the window is filled, if there is not enough in it. -/
theorem filled_good (c : Config) (input : ByteArray) {pos : Nat} {s : State} (h : s.Good rules reaches head old all) (hp : pos ≤ input.size) :
    ∃ pos₁ s₁, (if s.ahead < minLookahead then fill c input (input.size - pos + 1) pos s else (pos, s)) = (pos₁, s₁) ∧ pos ≤ pos₁ ∧ pos₁ ≤ input.size ∧ s₁.Good rules reaches head old (all ++ input.extract pos pos₁) ∧
      s₁.out = s.out ∧ s₁.given = s.given ∧ s₁.room = s.room ∧ s₁.ahead + (input.size - pos₁) = s.ahead + (input.size - pos) ∧ (s₁.ahead < 262 → pos₁ = input.size) ∧ s₁.start ≤ 65274 ∧ s₁.isOpen = s.isOpen ∧
      (262 ≤ s.ahead → pos₁ = pos ∧ s₁ = s) := by
  have w3 : minLookahead = 262 := rfl
  by_cases ha : s.ahead < minLookahead
  · rw [ite_eq_left ha]
    have ⟨r1, r2, r3, ⟨r4, r5, r6, r7⟩, r8, r9, r10⟩ := fill_good c input (input.size - pos + 1) pos all s h (by omega) hp
    have r9 := r9 (by omega)
    have r10 := r10 (.inl (by omega))
    generalize fill c input (input.size - pos + 1) pos s = filled at *
    obtain ⟨pos₁, s₁⟩ := filled
    dsimp only at *
    exact ⟨pos₁, s₁, rfl, r1, r2, r3, r4, r5, r6, by omega, r9, by omega, r7, fun h => by omega⟩
  · rw [ite_eq_right ha]
    obtain ⟨_, hw, _⟩ := h.is
    have := hw.fits
    refine ⟨pos, s, rfl, Nat.le_refl _, hp, ?_, rfl, rfl, rfl, rfl, by omega, by omega, rfl, fun _ => ⟨rfl, rfl⟩⟩
    rw [ByteArray.extract_same, ByteArray.append_empty]
    exact h

/-- spec 062 FR17: the loop of `deflate_slow` loses no byte. It has read all of the input unless there is no more room for the output, and at the end of the input it has nothing left. What it does makes less to do; or it has only read what the window can
take, and has written nothing. -/
theorem slow_good (hr : 30 ≤ rules.distanceCodes) (hreach : ReachesAll reaches) (c : Config) (input : ByteArray) (isLast : Bool) : ∀ (fuel pos : Nat) (all : ByteArray) (s : State),
    s.Good rules reaches head old all → pos ≤ input.size → s.ahead + (input.size - pos) < fuel →
    let r := slow c input isLast fuel pos s
    pos ≤ r.1 ∧ r.1 ≤ input.size ∧ r.2.Good rules reaches head old (all ++ input.extract pos r.1) ∧ (r.2.room ≠ 0 → r.1 = input.size ∧ (isLast = true → r.2.ahead = 0)) ∧
      (r.2.ahead + (input.size - r.1) < s.ahead + (input.size - pos) ∨
        r.2.ahead + (input.size - r.1) = s.ahead + (input.size - pos) ∧ r.1 = input.size ∧ (isLast = true → r.2.ahead = 0) ∧ r.2.out = s.out ∧ r.2.given = s.given ∧ r.2.room = s.room)
  | 0, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, pos, all, s, h, hp, hf => by
    have w3 : minLookahead = 262 := rfl
    obtain ⟨pos₁, s₁, value, p1, p2, good, o1, o2, o3, count, ends, low, _⟩ := filled_good c input h hp
    unfold slow
    rw [value]
    dsimp only
    split
    · next hs =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
      have all_ : pos₁ = input.size := ends (by omega)
      have none : isLast = true → s₁.ahead = 0 := fun hl => hs.resolve_left fun h => by rw [hl] at h; cases h.2
      exact ⟨p1, p2, good, fun _ => ⟨all_, none⟩, .inr ⟨count, all_, none, o1, o2, o3⟩⟩
    · next hs =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hs
      have ⟨g1, g2⟩ := step_good hr hreach c good (by omega) low
      split
      · next h0 => exact ⟨p1, p2, g1, fun h => absurd h0 h, .inl (by dsimp only; omega)⟩
      · next h0 =>
        have ⟨r1, r2, r3, r4, r5⟩ := slow_good hr hreach c input isLast fuel pos₁ _ _ g1 p2 (by omega)
        refine ⟨by omega, r2, ?_, r4, .inl (by omega)⟩
        rwa [ByteArray.append_assoc, extract_two _ p1 r1] at r3

/-! ## The end -/

/-- What is there when the last block has been written: all of the input in a stream of blocks, with zeros up to the end of a byte. -/
structure Whole (rules : Rules) (reaches : Nat → Nat → Bool) (head : List Bool) (old all : ByteArray) (tail : List Bool) (out : Bits) (gone : ByteArray) : Prop where
  right : Bits.Right out
  valid : out.valid = 0
  whole : ∃ body n, bytesBits (old ++ gone) ++ out.list = head ++ body ++ List.replicate n false ++ tail ∧ Deflate.CompressesAt rules reaches .empty head.length all body ∧
    head.length + body.length + n = 8 * ((head.length + body.length + 7) / 8)

theorem Whole.give {tail : List Bool} {out : Bits} {gone : ByteArray} (h : Whole rules reaches head old all tail out gone) {count : Nat} (hc : count ≤ out.bytes.size) :
    Whole rules reaches head old all tail { out with bytes := out.bytes.extract count out.bytes.size } (gone ++ out.bytes.extract 0 count) := by
  obtain ⟨body, n, h1, h2, h3⟩ := h.whole
  refine ⟨⟨h.right.few, h.right.small⟩, h.valid, body, n, ?_, h2, h3⟩
  rw [← h1, ← ByteArray.append_assoc, bytesBits_append]
  unfold Bits.list
  dsimp only
  rw [List.append_assoc, ← List.append_assoc (bytesBits (out.bytes.extract 0 count)), ← bytesBits_append, extract_two _ (Nat.zero_le _) hc, ByteArray.extract_zero_size]

/-- spec 062 FR17: with the byte that still waits and a last block, all of the input is there. -/
theorem finish_spec (hr : 30 ≤ rules.distanceCodes) (hh : head.length % 8 = 0) {s : State} (h : s.Good rules reaches head old all) (ha : s.ahead = 0) :
    Whole rules reaches head old all [] s.finish.out s.finish.given ∧ s.finish.ahead = 0 := by
  obtain ⟨off, hw, hsent, hwait⟩ := h.is
  have read := hw.read
  -- The byte that waits is a literal.
  obtain ⟨symbols, value, sent'⟩ : ∃ symbols, (if s.isOpen then { s with symbols := s.symbols.push (.literal s.window[s.start - 1]!), isOpen := false } else s) = { s with symbols, isOpen := false } ∧
      Sent rules reaches head old all off (off + s.start) s.blockStart symbols s.out s.given := by
    by_cases ho : s.isOpen = true
    · have o1 := hwait.opened ho
      rw [ho, show off + s.start - true.toNat = off + s.start - 1 from rfl] at hsent
      refine ⟨_, by rw [ite_eq_left ho], hsent.more (by omega) fun hs => ?_⟩
      have := Adds_literal hs (by omega) (b := s.window[s.start - 1]!) (by rw [hw.same _ (by omega)]; congr 1; omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    · have ho : s.isOpen = false := by simpa using ho
      rw [ho] at hsent
      exact ⟨s.symbols, by rw [ite_eq_right (by rw [ho]; exact Bool.false_ne_true), ← ho], hsent⟩
  unfold State.finish
  dsimp only
  rw [value]
  obtain ⟨begun, first, h1, h2, h3, h4, h5⟩ := sent'.sent
  have ⟨f1, bits, n, f2, f3, f4⟩ := flush_block hr hw sent'.right h1 h2 h5 (s.start - s.blockStart).toNat true
  rw [ite_eq_left rfl] at f4
  refine ⟨Whole.give (count := min s.room _) ?_ (Nat.min_le_right _ _), ha⟩
  have length := congrArg List.length h3
  rw [List.length_append, List.length_append, bytesBits_length] at length
  have total : all.extract 0 (off + s.start) = all := by rw [show off + s.start = all.size by omega, ByteArray.extract_zero_size]
  rw [total] at f3
  rw [List.length_append] at f4
  have bits_ : bytesBits (old ++ s.given) ++ (flushBlock symbols (if 0 ≤ s.blockStart then some (s.window.extract s.blockStart.toNat s.start) else none) (s.start - s.blockStart).toNat true s.out).list =
      head ++ (first ++ bits) ++ List.replicate n false ++ [] := by
    rw [f2, ← List.append_assoc, ← List.append_assoc, h3, List.append_nil, List.append_assoc head]
  refine ⟨f1, ?_, first ++ bits, n, bits_, ⟨first, _, bits, h4, ?_, rfl⟩, ?_⟩
  · have := congrArg List.length bits_
    rw [List.length_append, bytesBits_length, Bits.list_length] at this
    simp only [List.length_append, List.length_replicate, List.length_nil] at this
    have := f1.few
    dsimp only
    omega
  · rw [← length]; exact (Block.moves _).2 f3
  · rw [List.length_append]; omega

end Compression.Encoders.Zlib
