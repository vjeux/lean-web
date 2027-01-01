import Compression.Encoders.Brotli.LengthsLaws

/-!
# The blocks that Brotli's encoder writes are those of RFC 7932 §6

What a header says of the blocks of a category, and the command that goes before each block but the first: a decoder that reads them has the same type at every symbol as
the encoder, and has seen all types at the end.
-/

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure)
open Compression.Brotli (Types Block Rules readCount readBlockCount readTypes)

/-! ## Numbers of types and of codes -/

theorem log2_spec {n : Nat} (h : n ≠ 0) : 2 ^ Nat.log2 n ≤ n ∧ n < 2 ^ (Nat.log2 n + 1) := ⟨Nat.log2_self_le h, Nat.lt_log2_self⟩

/-- spec 062 FR17: `StoreVarLenUint8` writes a number up to 256 as the code that RFC 7932 has for the numbers of types and of trees (§9.2). -/
theorem finds_count {n : Nat} (h1 : 1 ≤ n) (h : n ≤ 256) (pos : Nat) :
    Finds (readCount : Reader Brotli.Error Nat) pos (fieldsBits (countFields n)) n := by
  unfold countFields
  by_cases hn : n ≤ 1
  · have : n = 1 := by omega
    subst this
    rw [ite_eq_left hn]
    unfold readCount
    refine finds_map (Tree.finds_read (s := 0) (code := [false]) (by exact rfl) pos) ?_
    exact finds_map (finds_number (n := 0) (value := 0) (by decide) _) (finds_pure _ _)
  · rw [ite_eq_right hn]
    dsimp only
    have ⟨b1, b2⟩ := log2_spec (n := n - 1) (by omega)
    have b8 : Nat.log2 (n - 1) < 8 := (Nat.log2_lt (by omega)).2 (by omega)
    generalize Nat.log2 (n - 1) = b at *
    have leads : Compression.Brotli.countRows.Leads (numberBits 1 1 ++ numberBits 3 b) (b + 1) := by
      match b, b8 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact rfl
    have row : ∃ bits, Gen.Brotli.counts[b + 1]! = (2 ^ b + 1, b, bits) := by
      match b, b8 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact ⟨_, rfl⟩
    obtain ⟨bits, row⟩ := row
    rw [fieldsBits_cons, fieldsBits_cons, fieldsBits_cons, fieldsBits_nil, List.append_nil, ← List.append_assoc]
    dsimp only
    unfold readCount
    refine finds_bind (Tree.finds_read leads pos) ?_
    dsimp only
    rw [row]
    dsimp only
    refine finds_map (finds_number (by rw [Nat.pow_succ] at b2; omega) _) ?_
    rw [show 2 ^ b + 1 + (n - 1 - 2 ^ b) = n by omega]
    exact finds_pure _ _

theorem fit_count {n : Nat} (h : n ≤ 256) : Fit (countFields n) := by
  unfold countFields
  split
  · intro f hf; rw [List.mem_singleton] at hf; subst hf; decide
  · next hn =>
    have ⟨b1, b2⟩ := log2_spec (n := n - 1) (by omega)
    have b8 : Nat.log2 (n - 1) < 8 := (Nat.log2_lt (by omega)).2 (by omega)
    dsimp only
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · decide
    · exact b8
    · rw [Nat.pow_succ] at b2; dsimp only; omega

/-! ## Lengths of blocks -/

/-- The last of some numbers that has a property, when 0 has it. -/
theorem last_filter (p : Nat → Bool) (h0 : p 0 = true) : ∀ n, 0 < n →
    ((List.range n).filter p).getLastD 0 < n ∧ p (((List.range n).filter p).getLastD 0) = true ∧
      ∀ j, ((List.range n).filter p).getLastD 0 < j → j < n → p j = false
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => by
    rw [List.range_succ, List.filter_append]
    by_cases hn : p n = true
    · rw [List.filter_cons_of_pos hn, List.filter_nil, List.getLastD_concat]
      exact ⟨Nat.lt_succ_self n, hn, fun j h1 h2 => by omega⟩
    · rw [List.filter_cons_of_neg hn, List.filter_nil, List.append_nil]
      cases n with
      | zero => exact absurd h0 hn
      | succ n =>
        have ⟨a, b, c⟩ := last_filter p h0 (n + 1) (Nat.succ_pos n)
        refine ⟨Nat.lt_succ_of_lt a, b, fun j h1 h2 => ?_⟩
        by_cases hj : j = n + 1
        · subst hj; simpa using hn
        · exact c j h1 (by omega)

theorem lengthSymbol_spec {length : Nat} (h1 : 1 ≤ length) (h : length ≤ 2 ^ 24) : lengthSymbol length < 26 ∧
    (Gen.Brotli.blockCounts[lengthSymbol length]!).1 ≤ length ∧
    length - (Gen.Brotli.blockCounts[lengthSymbol length]!).1 < 2 ^ (Gen.Brotli.blockCounts[lengthSymbol length]!).2 := by
  have ⟨a, b, c⟩ := last_filter (fun i => decide ((Gen.Brotli.blockCounts[i]!).1 ≤ length)) (decide_eq_true h1) 26 (by decide)
  unfold lengthSymbol
  generalize ((List.range 26).filter fun i => decide ((Gen.Brotli.blockCounts[i]!).1 ≤ length)).getLastD 0 = s at *
  have b := of_decide_eq_true b
  refine ⟨a, b, ?_⟩
  by_cases hs : s = 25
  · subst hs
    show length - 16625 < 2 ^ 24
    omega
  · have := of_decide_eq_false (c (s + 1) (Nat.lt_succ_self s) (by omega))
    have next : ∀ s < 25, (Gen.Brotli.blockCounts[s + 1]!).1 = (Gen.Brotli.blockCounts[s]!).1 + 2 ^ (Gen.Brotli.blockCounts[s]!).2 := by decide
    have := next s (by omega)
    omega

/-- spec 062 FR17: the length of a block is read as it is, when its symbol has a code. -/
theorem finds_length {s : Switches} {f : Full} {length : Nat} (h1 : 1 ≤ length) (h : length ≤ 2 ^ 24) (hs : Sends s.lengths.codes f (lengthSymbol length)) :
    Fit (s.length length) ∧ ∀ pos, Finds (readBlockCount f : Reader Brotli.Error Nat) pos (fieldsBits (s.length length)) length := by
  have ⟨a, b, c⟩ := lengthSymbol_spec h1 h
  unfold Switches.length
  dsimp only
  generalize lengthSymbol length = symbol at *
  have there : Gen.Brotli.blockCounts[symbol]? = some Gen.Brotli.blockCounts[symbol]! := by
    have : symbol < Gen.Brotli.blockCounts.size := a
    rw [getElem!_pos Gen.Brotli.blockCounts symbol this, Array.getElem?_eq_getElem this]
  constructor
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hs.1
    · exact c
  · intro pos
    rw [fieldsBits_cons, fieldsBits_cons, fieldsBits_nil, List.append_nil]
    unfold readBlockCount
    refine finds_bind (Full.finds_read hs.2 pos) ?_
    rw [there]
    dsimp only
    refine finds_map (finds_number c _) ?_
    rw [Nat.add_sub_cancel' b]
    exact finds_pure _ _

/-! ## The blocks of a category -/

/-- How many symbols are still to come in a walk over the blocks. -/
def Walk.remaining (w : Walk) : Nat := w.left + (w.rest.map (·.2)).sum

/-- Blocks behind one of a type: each has a type below the number of types and another one than the block before it, and a length that can be written. -/
def Follow (count : Nat) : (last : Nat) → List (Nat × Nat) → Prop
  | _, [] => True
  | last, (type, length) :: rest => type < count ∧ type ≠ last ∧ 1 ≤ length ∧ length ≤ 2 ^ 24 ∧ Follow count type rest

/-- A category of the encoder, and what a decoder that has read as much has for it. -/
structure Together (c : Category) (t : Types) (b : Block) : Prop where
  type : b.type = c.walk.type
  /-- Every type that the category has was seen or is still to come. -/
  seen : ∀ i, i < t.count → b.seen.testBit i = true ∨ i ∈ c.walk.rest.map (·.1)
  below : ∀ i, b.seen.testBit i = true → i < t.count
  /-- With one type nothing says what comes next, and the decoder has room for all symbols. -/
  one : c.switches = none → t = ⟨1, none⟩ ∧ c.walk.rest = [] ∧ c.walk.left ≤ b.left
  /-- With several, each block that is still to come has its codes. -/
  several : ∀ s, c.switches = some s → ∃ ft fl, t.codes = some (ft, fl) ∧ b.before = c.before ∧ b.left = c.walk.left ∧ Follow t.count c.walk.type c.walk.rest ∧
    (∀ x ∈ typeSymbols c.walk.type c.before c.walk.rest, Sends s.types.codes ft x) ∧ ∀ p ∈ c.walk.rest, Sends s.lengths.codes fl (lengthSymbol p.2)

theorem typeOf_typeSymbol {t : Types} {b : Block} {type : Nat} (h : type < t.count) : t.typeOf b (typeSymbol b.type b.before type) = type := by
  unfold typeSymbol
  split
  · next h1 => subst h1; exact ite_eq_left h
  · split
    · next h2 => subst h2; rfl
    · show type + 2 - 2 = type; omega

/-- spec 062 FR17: what goes before a symbol of a category is what a decoder reads before it, and then both are in a block of the same type. -/
theorem Together.next {c : Category} {t : Types} {b : Block} (h : Together c t b) (rules : Rules) (hr : 0 < c.walk.remaining) :
    Fit c.next.1 ∧ c.next.2.walk.remaining + 1 = c.walk.remaining ∧ c.next.2.codes = c.codes ∧
      ∃ b', (∀ pos, Finds (t.next rules b : Reader Brotli.Error Block) pos (fieldsBits c.next.1) b') ∧ Together c.next.2 t { b' with left := b'.left - 1 } ∧
        b'.type = c.next.2.walk.type := by
  obtain ⟨switches, codes, ⟨type, left, rest⟩, before⟩ := c
  unfold Walk.remaining at hr ⊢
  unfold Category.next
  dsimp only at hr ⊢
  by_cases hl : left = 0
  · subst hl
    rw [ite_eq_left rfl]
    cases rest with
    | nil => simp at hr
    | cons p rest =>
      obtain ⟨type', length⟩ := p
      cases hs : switches with
      | none => have := (h.one hs).2.1; cases this
      | some s =>
        obtain ⟨ft, fl, ht, h1, h2, h3, h4, h5⟩ := h.several s hs
        have hty := h.type
        have hseen := h.seen
        have hbelow := h.below
        dsimp only at h1 h2 h3 h4 h5 hty hseen ⊢
        obtain ⟨f1, f2, f3, f4, f5⟩ := h3
        have sendType := h4 (typeSymbol type before type') (by unfold typeSymbols; exact .head _)
        have ⟨fit, len⟩ := finds_length (s := s) f3 f4 (h5 (type', length) (.head _))
        refine ⟨?_, ?_, rfl, { type := type', before := b.type, left := length, seen := b.seen ||| 1 <<< type' }, ?_, ?_, rfl⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact sendType.1
          · exact fit x hx
        · simp only [List.map_cons, List.sum_cons]; omega
        · intro pos
          rw [fieldsBits_cons]
          unfold Types.next
          rw [ite_eq_left h2]
          unfold Types.switch
          rw [ht]
          dsimp only
          refine finds_bind (Full.finds_read sendType.2 pos) ?_
          rw [← hty, ← h1, typeOf_typeSymbol f1]
          rw [ite_eq_right (by rw [hty]; simp [f2])]
          exact finds_map (len _) (finds_pure _ _)
        · have bits (i : Nat) : (b.seen ||| 1 <<< type').testBit i = (b.seen.testBit i || decide (type' = i)) := by
            rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
          exact {
            type := rfl
            seen := fun i hi => by
              dsimp only
              rw [bits]
              rcases hseen i hi with h | h
              · exact .inl (by rw [h]; rfl)
              · rcases List.mem_cons.1 h with h | h
                · exact .inl (by rw [decide_eq_true (show type' = i from h.symm), Bool.or_true])
                · exact .inr h
            below := fun i hi => by
              dsimp only at hi
              rw [bits, Bool.or_eq_true] at hi
              rcases hi with hi | hi
              · exact hbelow i hi
              · rw [← of_decide_eq_true hi]; exact f1
            one := fun h => by cases h
            several := fun s' hs' => by
              cases hs'
              refine ⟨ft, fl, ht, hty, rfl, f5, fun x hx => h4 x ?_, fun p hp => h5 p (.tail _ hp)⟩
              unfold typeSymbols
              exact .tail _ hx }
  · rw [ite_eq_right hl]
    refine ⟨fun x hx => absurd hx List.not_mem_nil, ?_, rfl, b, fun pos => ?_, ?_, h.type⟩
    · show left - 1 + (rest.map (·.2)).sum + 1 = left + (rest.map (·.2)).sum
      omega
    · unfold Types.next
      have : b.left ≠ 0 := by
        cases hs : switches with
        | none => have := (h.one hs).2.2; dsimp only at this; omega
        | some s => obtain ⟨_, _, _, _, h2, _⟩ := h.several s hs; dsimp only at h2; omega
      rw [ite_eq_right this]
      exact finds_pure _ _
    · exact {
        type := h.type, seen := h.seen, below := h.below
        one := fun hs => by
          have ⟨a, b, c⟩ := h.one hs
          dsimp only at a b c ⊢
          exact ⟨a, b, by omega⟩
        several := fun s hs => by
          obtain ⟨ft, fl, h1, h2, h3, h4⟩ := h.several s hs
          dsimp only at h3
          exact ⟨ft, fl, h1, h2, by dsimp only; rw [h3], h4⟩ }

/-- At the end every type was there. -/
theorem Together.areUsed {c : Category} {t : Types} {b : Block} (h : Together c t b) (hr : c.walk.rest = []) : t.areUsed b = true := by
  unfold Types.areUsed
  have : b.seen = 2 ^ t.count - 1 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < t.count
    · rw [decide_eq_true hi]
      rcases h.seen i hi with h | h
      · exact h
      · rw [hr] at h; cases h
    · rw [decide_eq_false hi]
      exact Bool.eq_false_iff.2 fun h' => hi (h.below i h')
  rw [this, Nat.one_shiftLeft, decide_eq_true_eq]
  have := Nat.two_pow_pos t.count
  omega

/-! ## What a header says of them -/

/-- What the blocks of a category have to be for a header: as many symbols as come up, or nothing. -/
structure Blocks.Right (b : Blocks) (symbols : Nat) : Prop where
  some_ : 1 ≤ b.types
  /-- With one type there is one block, or none when there is no symbol. -/
  one : b.types = 1 → b.blocks = [] ∧ symbols = 0 ∨ b.blocks = [(0, symbols)]
  /-- With several, the first type is 0, each block has another type than the one before it, and no type is missing. -/
  several : 1 < b.types → ∃ length rest, b.blocks = (0, length) :: rest ∧ 1 ≤ length ∧ length ≤ 2 ^ 24 ∧ Follow b.types 0 rest ∧
    (∀ i, 0 < i → i < b.types → i ∈ rest.map (·.1)) ∧ length + (rest.map (·.2)).sum = symbols

/-- The category with which the encoder begins. -/
def Blocks.start (b : Blocks) (switches : Option Switches) (codes : Array Coding) : Category := { switches, codes, walk := b.walk }

theorem typeSymbols_lt {count : Nat} : ∀ (blocks : List (Nat × Nat)) (last second : Nat), Follow count last blocks → ∀ x ∈ typeSymbols last second blocks, x < count + 2
  | [], _, _, _, x, hx => by cases hx
  | (type, length) :: rest, last, second, h, x, hx => by
    unfold typeSymbols at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have := h.1
      unfold typeSymbol
      split
      · omega
      · split <;> omega
    · exact typeSymbols_lt rest type last h.2.2.2.2 x hx

theorem follow_lengths {count : Nat} : ∀ (blocks : List (Nat × Nat)) (last : Nat), Follow count last blocks → ∀ p ∈ blocks, 1 ≤ p.2 ∧ p.2 ≤ 2 ^ 24
  | [], _, _, p, hp => by cases hp
  | (type, length) :: rest, last, h, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨h.2.2.1, h.2.2.2.1⟩
    · exact follow_lengths rest type h.2.2.2.2 p hp

/-- spec 062 FR17: `BuildAndStoreBlockSplitCode`, and what a decoder has of the category then. -/
theorem switchesOf_spec {b : Blocks} {symbols : Nat} (h : b.Right symbols) (hm : symbols ≤ 2 ^ 24) {s : Option Switches} {fields : List Field}
    (hs : switchesOf b = some (s, fields)) (codes : Array Coding) :
    Fit fields ∧ (b.start s codes).walk.remaining = symbols ∧ ∃ (t : Types) (first : Block), t.count = b.types ∧ Together (b.start s codes) t first ∧
      ∀ pos, Finds (readTypes : Reader Brotli.Error (Types × Block)) pos (fieldsBits fields) (t, first) := by
  unfold switchesOf at hs
  by_cases h1 : b.types ≤ 1
  · have h1' : b.types = 1 := by have := h.some_; omega
    rw [ite_eq_left h1] at hs
    cases hs
    have zero : ∀ i, (1 : Nat).testBit i = true ↔ i = 0 := fun i => by
      have := Nat.testBit_two_pow (n := 0) (m := i)
      rw [Nat.pow_zero] at this
      rw [this]; simp [eq_comm]
    have walk : (b.start none codes).walk = ⟨0, symbols, []⟩ := by
      unfold Blocks.start Blocks.walk
      rcases h.one h1' with ⟨h2, h3⟩ | h2
      · rw [h2, h3]
      · rw [h2]
    refine ⟨fit_count (by decide), by rw [walk]; simp [Walk.remaining], ⟨1, none⟩, {}, h1'.symm, ?_, fun pos => ?_⟩
    · exact {
        type := by rw [walk]
        seen := fun i hi => .inl ((zero i).2 (by have : i < 1 := hi; omega))
        below := fun i hi => by have := (zero i).1 hi; subst this; exact Nat.one_pos
        one := fun _ => ⟨rfl, by rw [walk], by rw [walk]; exact hm⟩
        several := fun s hs => by cases hs }
    · unfold readTypes
      refine finds_map (finds_count (by decide) (by decide) pos) ?_
      rw [ite_eq_left rfl]
      exact finds_pure _ _
  · rw [ite_eq_right h1] at hs
    have most : b.types ≤ 256 := Nat.le_of_not_lt fun h => by rw [ite_eq_left h] at hs; cases hs
    rw [ite_eq_right (by omega)] at hs
    obtain ⟨length, rest, blocks, l1, l2, follow, missing, total⟩ := h.several (by omega)
    obtain ⟨types, ht, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨lengths, hl, hs⟩ := Option.bind_eq_some_iff.1 hs
    cases hs
    have symbolsEq : (typeSymbols 1 0 b.blocks).tail = typeSymbols 0 1 rest := by rw [blocks]; rfl
    rw [symbolsEq] at ht
    have ⟨fitT, ft, readT, sendT⟩ := codingOf_spec (by omega) ht
    have ⟨fitL, fl, readL, sendL⟩ := codingOf_spec (by decide) hl
    have all := follow_lengths rest 0 follow
    have ofLength : ∀ p ∈ b.blocks, 1 ≤ p.2 ∧ p.2 ≤ 2 ^ 24 := fun p hp => by
      rw [blocks] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨l1, l2⟩
      · exact all p hp
    have sendsL : ∀ p ∈ b.blocks, Sends lengths.codes fl (lengthSymbol p.2) := fun p hp => by
      have small := (lengthSymbol_spec (ofLength p hp).1 (ofLength p hp).2).1
      exact sendL _ small (countsOf_ne_zero small (List.mem_map_of_mem hp))
    have first : (0, length) ∈ b.blocks := by rw [blocks]; exact .head _
    have ⟨fitF, readF⟩ := finds_length (s := { types, lengths }) l1 l2 (sendsL (0, length) first)
    have walk : (b.start (some { types, lengths }) codes).walk = ⟨0, length, rest⟩ := by unfold Blocks.start Blocks.walk; rw [blocks]
    have head : (b.blocks.headD (0, 0)).2 = length := by rw [blocks]; rfl
    rw [head]
    refine ⟨?_, by rw [walk]; exact total, ⟨b.types, some (ft, fl)⟩, { left := length }, rfl, ?_, fun pos => ?_⟩
    · rw [fit_append, fit_append, fit_append]
      exact ⟨⟨⟨fit_count most, fitT⟩, fitL⟩, fitF⟩
    · have zero : ∀ i, (1 : Nat).testBit i = true ↔ i = 0 := fun i => by
        have := Nat.testBit_two_pow (n := 0) (m := i)
        rw [Nat.pow_zero] at this
        rw [this]; simp [eq_comm]
      exact {
        type := by rw [walk]
        seen := fun i hi => by
          rw [walk]
          by_cases h0 : i = 0
          · exact .inl ((zero i).2 h0)
          · exact .inr (missing i (by omega) hi)
        below := fun i hi => by have := (zero i).1 hi; subst this; exact h.some_
        one := fun hs => by cases hs
        several := fun s hs => by
          cases hs
          refine ⟨ft, fl, rfl, rfl, by rw [walk], by rw [walk]; exact follow, fun x hx => ?_, fun p hp => ?_⟩
          · rw [walk] at hx
            have small := typeSymbols_lt rest 0 1 follow x hx
            exact sendT x small (countsOf_ne_zero small hx)
          · rw [walk] at hp
            exact sendsL p (by rw [blocks]; exact .tail _ hp) }
    · rw [fieldsBits_append, fieldsBits_append, fieldsBits_append, List.append_assoc, List.append_assoc]
      unfold readTypes
      refine finds_bind (finds_count h.some_ most pos) ?_
      rw [ite_eq_right (by omega)]
      refine finds_bind (readT _) (finds_bind (readL _) (finds_map (readF _) ?_))
      exact finds_pure _ _

end Compression.Encoders.Brotli
