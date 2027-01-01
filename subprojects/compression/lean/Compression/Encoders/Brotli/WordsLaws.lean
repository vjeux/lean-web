import Compression.Encoders.Brotli.SearchLaws

/-!
# The words that Brotli's encoder finds are those of the dictionary

Each word that `Dictionary.search` gives for a length is one that a decoder makes of its distance and the length that is written for it (RFC 7932 §8), and the input has it there.
-/

namespace Compression.Encoders.Brotli

open Compression.Brotli (word elementary transform? findWord inPlace findWord_builtIn)

variable {input : ByteArray}

/-! ## Loops that keep something -/

theorem foldl_keeps {α β : Type} {P : β → Prop} {f : β → α → β} : ∀ {l : List α} {b : β}, P b → (∀ a ∈ l, ∀ b, P b → P (f b a)) → P (l.foldl f b)
  | [], _, hb, _ => hb
  | a :: l, _, hb, h => foldl_keeps (l := l) (h a (.head _) _ hb) fun a ha => h a (.tail _ ha)

theorem forIn_list_keeps {α β : Type} {P : β → Prop} {f : α → β → Id (ForInStep β)} : ∀ {l : List α} {b : β}, P b → (∀ a ∈ l, ∀ b, P b → P (f a b).run.value) → P (forIn (m := Id) l b f).run
  | [], _, hb, _ => hb
  | a :: l, b, hb, h => by
    have step := h a (.head _) b hb
    rw [List.forIn_cons]
    show P (Id.run (match (f a b).run with | .done b => pure b | .yield b => forIn l b f))
    cases hf : (f a b).run with
    | done b' => rw [hf] at step; exact step
    | yield b' => rw [hf] at step; exact forIn_list_keeps (l := l) step fun a ha => h a (.tail _ ha)

/-- `for i in [first:last] do`: what holds before and after each round holds at the end. -/
theorem forIn_range_keeps {β : Type} {P : β → Prop} {first last : Nat} {f : Nat → β → Id (ForInStep β)} {b : β} (hb : P b)
    (h : ∀ i, first ≤ i → i < last → ∀ b, P b → P (f i b).run.value) : P (forIn (m := Id) [first:last] b f).run := by
  have size : ([first:last] : Std.Legacy.Range).size = last - first := by simp [Std.Legacy.Range.size]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', size]
  refine forIn_list_keeps hb fun i hi b hb => ?_
  have hi : first ≤ i ∧ i < first + (last - first) := List.mem_range'_1.1 hi
  exact h i hi.1 (by omega) b hb

/-! ## The words -/

theorem packed_bytes_length : ∀ (count n : Nat), (Packed.bytes count n).length = count
  | 0, _ => rfl
  | count + 1, n => by rw [Packed.bytes, List.length_cons, packed_bytes_length]

theorem word_length (length index : Nat) : (word length index).length = length := packed_bytes_length _ _

theorem size_setByte {b : ByteArray} {i : Nat} {v : UInt8} (h : i < b.size) : (setByte b i v).size = b.size := by
  unfold setByte; rw [dite_eq_left h]; exact Array.size_set ..

/-- One step of the two functions of the text keeps the length, and goes on. -/
theorem ferment_spec {w : ByteArray} {pos : Nat} (h : pos < w.size) : (Gen.Brotli.Ferment w w.size pos).2.size = w.size ∧ 1 ≤ (Gen.Brotli.Ferment w w.size pos).1 := by
  unfold Gen.Brotli.Ferment
  simp only [Id.run]
  split
  · split
    · exact ⟨size_setByte h, Nat.le_refl 1⟩
    · exact ⟨rfl, Nat.le_refl 1⟩
  · split
    · split
      · next h' => exact ⟨size_setByte h', (by decide : 1 ≤ 2)⟩
      · exact ⟨rfl, (by decide : 1 ≤ 2)⟩
    · split
      · next h' => exact ⟨size_setByte h', (by decide : 1 ≤ 3)⟩
      · exact ⟨rfl, (by decide : 1 ≤ 3)⟩

theorem fermentFirst_size (w : ByteArray) : (Gen.Brotli.FermentFirst w w.size).size = w.size := by
  unfold Gen.Brotli.FermentFirst
  simp only [Id.run]
  split
  · next h => exact (ferment_spec h).1
  · rfl

theorem fermentAll_loop {size : Nat} : ∀ (n i : Nat) (w : ByteArray), w.size = size → size ≤ i + n →
    let s := whileUpTo (fun s : ByteArray × Nat => s.2 < size) (fun s => ((Gen.Brotli.Ferment s.1 size s.2).2, s.2 + (Gen.Brotli.Ferment s.1 size s.2).1)) n (w, i)
    ¬s.2 < size ∧ s.1.size = size
  | 0, i, w, hw, h => ⟨by show ¬i < size; omega, hw⟩
  | n + 1, i, w, hw, h => by
    unfold whileUpTo
    by_cases hi : i < size
    · rw [ite_eq_left (show (w, i).2 < size from hi)]
      have ⟨a, b⟩ := ferment_spec (w := w) (pos := i) (by omega)
      rw [hw] at a b
      exact fermentAll_loop n _ _ a (by dsimp only; omega)
    · rw [ite_eq_right (show ¬(w, i).2 < size from hi)]
      exact ⟨hi, hw⟩

theorem fermentAll_size (w : ByteArray) : (Gen.Brotli.FermentAll w w.size).size = w.size := by
  have loop := forIn_while w.size (w, 0) (fun s : ByteArray × Nat => s.2 < w.size) fun s => ((Gen.Brotli.Ferment s.1 w.size s.2).2, s.2 + (Gen.Brotli.Ferment s.1 w.size s.2).1)
  have ⟨a, b⟩ := fermentAll_loop w.size 0 w rfl (by omega)
  have size (s : ByteArray × Nat) (bad : ByteArray) (h1 : ¬s.2 < w.size) (h2 : s.1.size = w.size) : (if s.2 < w.size then bad else s.1).size = w.size := by rw [ite_eq_right h1]; exact h2
  rw [← loop] at a b
  exact size _ _ a b

theorem elementary_length {kind : Nat} (hk : kind ≤ 2) (w : List UInt8) : (elementary kind w).length = w.length := by
  have size : w.toByteArray.size = w.length := List.size_toByteArray
  unfold elementary inPlace
  rcases (by omega : kind = 0 ∨ kind = 1 ∨ kind = 2) with rfl | rfl | rfl
  · rfl
  · show (Gen.Brotli.FermentFirst w.toByteArray w.length).data.toList.length = _
    rw [← size, Array.length_toList]
    exact fermentFirst_size _
  · show (Gen.Brotli.FermentAll w.toByteArray w.length).data.toList.length = _
    rw [← size, Array.length_toList]
    exact fermentAll_size _

/-- An entry of the table is a word of the dictionary, as it is or after one of two transformations. -/
structure Entry.Right (e : Entry) : Prop where
  length : 4 ≤ e.length ∧ e.length ≤ 24
  index : e.index < 2 ^ Gen.Brotli.sizeBits[e.length]!
  kind : e.kind ≤ 2
  bytes : e.bytes = (elementary e.kind (word e.length e.index)).toByteArray

theorem Entry.Right.size {e : Entry} (h : e.Right) : (elementary e.kind (word e.length e.index)).length = e.length := by
  rw [elementary_length h.kind, word_length]

theorem entry_right {length index kind : Nat} (h1 : 4 ≤ length) (h2 : length ≤ 24) (hi : index < 2 ^ Gen.Brotli.sizeBits[length]!) (hk : kind ≤ 2) : (Entry.of length index kind).Right :=
  ⟨⟨h1, h2⟩, hi, hk, rfl⟩

/-! ## What the input has at a place -/

/-- The input has some bytes at a place. -/
def Has (input : ByteArray) (pos : Nat) (l : List UInt8) : Prop := ∀ k (h : k < l.length), input[pos + k]! = l[k]

theorem Has.append {pos : Nat} {a b : List UInt8} (ha : Has input pos a) (hb : Has input (pos + a.length) b) : Has input pos (a ++ b) := by
  intro k h
  by_cases hk : k < a.length
  · rw [List.getElem_append_left hk]; exact ha k hk
  · rw [List.getElem_append_right (by omega)]
    have := hb (k - a.length) (by rw [List.length_append] at h; omega)
    rw [← this]; congr 1; omega

theorem Has.nil (pos : Nat) : Has input pos [] := fun _ h => absurd h (Nat.not_lt_zero _)

theorem Has.extract {pos : Nat} {l : List UInt8} (h : Has input pos l) (hs : pos + l.length ≤ input.size) : (input.extract pos (pos + l.length)).data.toList = l := by
  apply List.ext_getElem
  · rw [Array.length_toList]; show (input.extract pos (pos + l.length)).size = _; rw [ByteArray.size_extract]; omega
  · intro k h1 h2
    rw [← h k h2, getElem!_pos input (pos + k) (by omega), Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data, ByteArray.getElem_extract]

theorem toByteArray_get {l : List UInt8} {k : Nat} (h : k < l.length) : l.toByteArray[k]! = l[k] := by
  rw [getElem!_pos l.toByteArray k (by rw [List.size_toByteArray]; exact h)]
  simp [ByteArray.getElem_eq_getElem_data]

theorem hasAt_spec {pos : Nat} {l : List UInt8} (h : hasAt input pos l.toByteArray = true) : Has input pos l := by
  have go : ∀ (left i : Nat), hasAt.go input pos l.toByteArray left i = true → ∀ k, i ≤ k → k < i + left → input[pos + k]! = l.toByteArray[k]! := by
    intro left
    induction left with
    | zero => intro i _ k h1 h2; omega
    | succ left ih =>
      intro i h k h1 h2
      unfold hasAt.go at h
      rw [Bool.and_eq_true] at h
      by_cases hk : k = i
      · subst hk; simpa using h.1
      · exact ih (i + 1) h.2 k (by omega) (by omega)
  intro k hk
  unfold hasAt at h
  rw [List.size_toByteArray] at h
  rw [go l.length 0 h k (Nat.zero_le _) (by omega), toByteArray_get hk]

theorem matched_spec {e : Entry} {pos most : Nat} : e.matched input pos most ≤ min e.length most ∧ ∀ k < e.matched input pos most, input[pos + k]! = e.bytes[k]! := by
  have go : ∀ (left i : Nat), Entry.matched.go input pos e left i ≤ i + left ∧ ∀ k, i ≤ k → k < Entry.matched.go input pos e left i → input[pos + k]! = e.bytes[k]! := by
    intro left
    induction left with
    | zero => intro i; unfold Entry.matched.go; exact ⟨Nat.le_refl _, fun k h1 h2 => by omega⟩
    | succ left ih =>
      intro i
      unfold Entry.matched.go
      by_cases h : input[pos + i]! = e.bytes[i]!
      · rw [ite_eq_left h]
        have ⟨a, b⟩ := ih (i + 1)
        refine ⟨by omega, fun k h1 h2 => ?_⟩
        by_cases hk : k = i
        · subst hk; exact h
        · exact b k (by omega) h2
      · rw [ite_eq_right h]
        exact ⟨by omega, fun k h1 h2 => by omega⟩
  have ⟨a, b⟩ := go (min e.length most) 0
  exact ⟨by unfold Entry.matched; omega, fun k hk => b k (Nat.zero_le _) hk⟩

/-- So many bytes of an entry's word are there. -/
theorem has_matched {e : Entry} (h : e.Right) {pos most count : Nat} (hc : count ≤ e.matched input pos most) : Has input pos ((elementary e.kind (word e.length e.index)).take count) := by
  intro k hk
  rw [List.length_take] at hk
  have := (matched_spec (input := input) (e := e) (pos := pos) (most := most)).2 k (by omega)
  rw [this, h.bytes, toByteArray_get (by omega), List.getElem_take]

/-! ## Words by their length -/

/-- A word for a length: what a decoder makes of its distance and its code is in the input, and has that length. -/
def WordRight (input : ByteArray) (pos length : Nat) (f : Nat × Nat) : Prop :=
  ∃ l : List UInt8, findWord f.2 [{}] f.1 = some l ∧ l.length = length ∧ Has input pos l ∧ 4 ≤ f.2 ∧ f.2 ≤ 24

def FoundRight (input : ByteArray) (pos : Nat) (found : Found) : Prop := ∀ length f, found[length]! = some f → WordRight input pos length f

theorem getElem!_modify {α : Type} [Inhabited α] {a : Array α} {i j : Nat} {f : α → α} : (a.modify i f)[j]! = if i = j ∧ j < a.size then f a[j]! else a[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos _ j (by rw [Array.size_modify]; exact hj), getElem!_pos a j hj, Array.getElem_modify]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left ⟨h, hj⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]
  · rw [getElem!_neg _ j (by rw [Array.size_modify]; exact hj), getElem!_neg a j hj, ite_eq_right fun h' => hj h'.2]

theorem FoundRight.add {pos length distance code : Nat} {found : Found} (h : FoundRight input pos found) (hw : WordRight input pos length (distance, code)) :
    FoundRight input pos (add found length distance code) := by
  intro l f hf
  unfold Compression.Encoders.Brotli.add at hf
  rw [getElem!_modify] at hf
  split at hf
  · next hl =>
    obtain ⟨rfl, _⟩ := hl
    split at hf
    · cases hf; exact hw
    · next d c he =>
      split at hf
      · cases hf; exact hw
      · rw [← he] at hf; exact h _ _ hf
  · exact h _ _ hf

/-- What a decoder makes of a word's number and that of a transformation. -/
theorem findWord_entry {e : Entry} (h : e.Right) {i kind : Nat} {pre post : List UInt8} (ht : Gen.Brotli.transforms[i]? = some (pre, kind, post)) :
    findWord e.length [{}] (e.index + i * 2 ^ Gen.Brotli.sizeBits[e.length]!) = some (pre ++ elementary kind (word e.length e.index) ++ post) := by
  have bits : Gen.Brotli.sizeBits[e.length]?.getD 0 = Gen.Brotli.sizeBits[e.length]! := by rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]; rfl
  have some_ : Gen.Brotli.sizeBits[e.length]! ≠ 0 := by
    have all : ∀ n, 4 ≤ n → n ≤ 24 → Gen.Brotli.sizeBits[n]! ≠ 0 := by
      intro n h1 h2
      have : ∀ n < 25, 4 ≤ n → Gen.Brotli.sizeBits[n]! ≠ 0 := by decide
      exact this n (by omega) h1
    exact all _ h.length.1 h.length.2
  have pow := Nat.two_pow_pos Gen.Brotli.sizeBits[e.length]!
  have hi := h.index
  rw [findWord_builtIn, bits, ite_eq_right some_, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ pow, Nat.div_eq_of_lt hi, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  unfold transform?
  rw [ht]

/-- A word with a prefix and a suffix that the input has. -/
theorem wordRight_whole {e : Entry} (h : e.Right) {i pos : Nat} {pre post : List UInt8} (ht : Gen.Brotli.transforms[i]? = some (pre, e.kind, post)) (hp : Has input pos pre)
    {most : Nat} (hm : e.matched input (pos + pre.length) most = e.length) (hq : Has input (pos + pre.length + e.length) post) :
    WordRight input pos (pre.length + e.length + post.length) (e.index + i * 2 ^ Gen.Brotli.sizeBits[e.length]!, e.length) := by
  have size := h.size
  have own := has_matched h (Nat.le_of_eq hm.symm)
  rw [List.take_of_length_le (by omega)] at own
  refine ⟨_, findWord_entry h ht, by rw [List.length_append, List.length_append, size], (hp.append own).append ?_, h.length⟩
  rw [List.length_append, size, ← Nat.add_assoc]
  exact hq

/-! ## The table and the transformations that the encoder knows -/

/-- Every entry of a table is a word. -/
def TableRight (table : Array (List Entry)) : Prop := ∀ key : Nat, ∀ e ∈ table[key]!, e.Right

theorem TableRight.add {table : Array (List Entry)} {e : Entry} (h : TableRight table) (he : e.Right) : TableRight (addEntry table e) := by
  unfold addEntry
  dsimp only
  split
  · exact h
  · intro key f hf
    rw [getElem!_modify] at hf
    split at hf
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact he
      · exact h _ f hf
    · exact h _ f hf

theorem run_pure {α : Type} (a : α) : (pure a : Id α).run = a := rfl

theorem dictionaryTable_right (buckets : Nat) : TableRight (dictionaryTable buckets) := by
  have start : TableRight (Array.replicate buckets []) := fun key e he => by
    exfalso
    by_cases h : key < (Array.replicate buckets ([] : List Entry)).size
    · rw [getElem!_pos _ key h, Array.getElem_replicate] at he; exact absurd he List.not_mem_nil
    · rw [getElem!_neg _ key h] at he; exact absurd he List.not_mem_nil
  have each (length kind : Nat) (when : List UInt8 → Bool) (h1 : 4 ≤ length) (h2 : length ≤ 24) (hk : kind ≤ 2) (table : Array (List Entry)) (ht : TableRight table) :
      TableRight (addWords length kind when table) := by
    unfold addWords
    refine foldl_keeps ht fun i hi table ht => ?_
    split
    · exact ht.add (entry_right h1 h2 (List.mem_range.1 hi) hk)
    · exact ht
  unfold dictionaryTable
  refine foldl_keeps start fun k hk table ht => ?_
  rw [List.mem_range] at hk
  have h1 : 4 ≤ 4 + k := by omega
  have h2 : 4 + k ≤ 24 := by omega
  exact each _ 2 _ h1 h2 (Nat.le_refl 2) _ (each _ 1 _ h1 h2 (Nat.le_succ 1) _ (each _ 0 _ h1 h2 (Nat.zero_le 2) _ ht))

/-- A transformation has this prefix and this elementary one, and a suffix that the encoder knows. -/
def Named (pre : List UInt8) (kind : Nat) (t : Nat × ByteArray) : Prop := ∃ post : List UInt8, t.2 = post.toByteArray ∧ Gen.Brotli.transforms[t.1]? = some (pre, kind, post)

/-- What the encoder knows of the dictionary is right: its entries are words, and behind each prefix come the numbers of transformations that have it. -/
structure Dictionary.Right (d : Dictionary) : Prop where
  table : TableRight d.table
  plain : ∀ kind, ∀ t ∈ d.plain.getD kind [], Named [] kind t
  spaced : ∀ kind, ∀ t ∈ d.spaced.getD kind [], Named [0x20] kind t
  behind : ∀ p ∈ d.behind, ∃ pre : List UInt8, p.1 = pre.toByteArray ∧ ∀ t ∈ p.2, Named pre 0 t

theorem transformsWith_spec {pre : List UInt8} {kind : Nat} : ∀ t ∈ transformsWith pre kind, Named pre kind t := by
  intro t ht
  unfold transformsWith at ht
  obtain ⟨⟨⟨own, k, post⟩, i⟩, hm, h⟩ := List.mem_filterMap.1 ht
  dsimp only at h
  split at h
  · next hc =>
    obtain ⟨rfl, rfl⟩ := hc
    cases h
    refine ⟨post, rfl, ?_⟩
    have := List.mem_zipIdx' hm
    dsimp only at this ⊢
    rw [← Array.getElem?_toList, List.getElem?_eq_getElem this.1]
    exact congrArg some this.2.symm
  · cases h

theorem dictionary_right (buckets : Nat) : (Dictionary.make buckets).Right := by
  have three (pre : List UInt8) (kind : Nat) : ∀ t ∈ ([0, 1, 2].map (transformsWith pre)).getD kind [], Named pre kind t := by
    have names : ∀ k, ([0, 1, 2].map (transformsWith pre)).getD k [] = if k ≤ 2 then transformsWith pre k else [] := fun k => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      by_cases hk : k ≤ 2
      · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
      · rw [ite_eq_right hk, List.getElem?_eq_none (by simp; omega)]; rfl
    intro t ht
    rw [names] at ht
    split at ht
    · exact transformsWith_spec t ht
    · exact absurd ht List.not_mem_nil
  generalize hd : Dictionary.make buckets = d
  unfold Dictionary.make at hd
  have table := congrArg Dictionary.table hd
  have plain := congrArg Dictionary.plain hd
  have spaced := congrArg Dictionary.spaced hd
  have behind := congrArg Dictionary.behind hd
  dsimp only at table plain spaced behind
  exact {
    table := by rw [← table]; exact dictionaryTable_right _
    plain := by rw [← plain]; exact three []
    spaced := by rw [← spaced]; exact three [0x20]
    behind := by
      rw [← behind]
      intro p hp
      obtain ⟨pre, _, rfl⟩ := List.mem_map.1 hp
      exact ⟨pre, rfl, transformsWith_spec⟩ }

/-! ## The search -/

/-- spec 062 FR17: a word with a prefix, and each of some transformations whose end the input has behind it. -/
theorem addAll_spec {e : Entry} (h : e.Right) {pos most mostE : Nat} {pre : List UInt8} {transforms : List (Nat × ByteArray)} {found : Found} (hp : Has input pos pre)
    (hm : e.matched input (pos + pre.length) mostE = e.length)
    (ht : ∀ t ∈ transforms, Named pre e.kind t) (hf : FoundRight input pos found) :
    FoundRight input pos (addAll input pos most pre.length e transforms found) := by
  unfold addAll
  dsimp only
  refine foldl_keeps hf fun t htm found hf => ?_
  obtain ⟨post, h1, h2⟩ := ht t htm
  split
  · next hc =>
    rw [h1, List.size_toByteArray] at hc ⊢
    exact hf.add (wordRight_whole h h2 hp hm (hasAt_spec hc.2.2))
  · exact hf

theorem elementary_cut {t : Nat} (h : 12 ≤ t) (w : List UInt8) : elementary t w = w.take (w.length - (t - 11)) := by
  unfold elementary
  rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t = 1 by omega), ite_eq_right (show ¬t = 2 by omega), ite_eq_right (show ¬t < 12 by omega)]

/-- A word without its last bytes: the transformations by which `kCutoffTransforms` counts. -/
theorem wordRight_cut {e : Entry} (h : e.Right) (h0 : e.kind = 0) {pos most length : Nat} (hl : length ≤ e.length) (h9 : e.length - length ≤ 9) (hm : length ≤ e.matched input pos most) :
    WordRight input pos length (e.index + cutoffs[e.length - length]! * 2 ^ Gen.Brotli.sizeBits[e.length]!, e.length) := by
  have size := h.size
  have own := has_matched h hm
  have names : ∀ cut < 10, Gen.Brotli.transforms[cutoffs[cut]!]? = some ([], if cut = 0 then 0 else cut + 11, []) := by decide +kernel
  have name := names (e.length - length) (by omega)
  have wl := word_length e.length e.index
  have cutWord : elementary (if e.length - length = 0 then 0 else e.length - length + 11) (word e.length e.index) = (elementary e.kind (word e.length e.index)).take length := by
    have zero : elementary 0 (word e.length e.index) = word e.length e.index := rfl
    rw [h0, zero]
    generalize word e.length e.index = w at wl zero ⊢
    by_cases hc : e.length - length = 0
    · rw [ite_eq_left hc, zero, List.take_of_length_le (show w.length ≤ length by omega)]
    · rw [ite_eq_right hc, elementary_cut (by omega), wl, show e.length - (e.length - length + 11 - 11) = length by omega]
  refine ⟨_, findWord_entry h name, ?_, ?_, h.length⟩
  · rw [cutWord, List.append_nil, List.nil_append, List.length_take]; omega
  · rw [cutWord, List.append_nil, List.nil_append]; exact own

theorem Named.of_filter {pre : List UInt8} {kind : Nat} {all : List (Nat × ByteArray)} {p : Nat × ByteArray → Bool} {c : Prop} [Decidable c] (h : ∀ t ∈ all, Named pre kind t) :
    ∀ t ∈ (if c then all else all.filter p), Named pre kind t := by
  split
  · exact h
  · exact fun t ht => h t (List.mem_filter.1 ht).1

/-- spec 062 FR17: what the dictionary gives for each length is a word that the input has at the place, and a decoder makes the same of it. -/
theorem search_spec {d : Dictionary} (hd : d.Right) (pos least most : Nat) : FoundRight input pos (d.search input pos least most) := by
  unfold Dictionary.search
  dsimp only
  have none_ : FoundRight input pos (Array.replicate (mostWord + 1) none) := fun length f hf => by
    exfalso
    by_cases h : length < (Array.replicate (mostWord + 1) (none : Option (Nat × Nat))).size
    · rw [getElem!_pos _ length h, Array.getElem_replicate] at hf; cases hf
    · rw [getElem!_neg _ length h] at hf; cases hf
  -- Words that stand alone.
  have first : FoundRight input pos ((d.table[hash 15 input[pos]! input[pos + 1]! input[pos + 2]! input[pos + 3]!]!).foldl (init := Array.replicate (mostWord + 1) none) fun found e =>
      if e.kind = 0 then
        let count := 2 ^ Gen.Brotli.sizeBits[e.length]!
        let own := e.matched input pos most
        let found := if own = e.length then add found e.length e.index e.length else found
        let found := if e.length - 1 ≤ own then
            let found := add found (e.length - 1) (e.index + 12 * count) e.length
            if e.length + 2 < most && hasAt input (pos + e.length - 1) "ing ".toUTF8 then add found (e.length + 3) (e.index + 49 * count) e.length else found
          else found
        let from_ := max least (e.length - 9)
        let found := (List.range (min own (e.length - 2) + 1 - from_)).foldl (init := found) fun found k =>
          let length := from_ + k
          add found length (e.index + cutoffs[e.length - length]! * count) e.length
        if own < e.length || most ≤ e.length + 6 then found
        else addAll input pos most 0 e (d.plain.getD 0 []) found
      else if 0 + e.length ≤ most && e.matched input (pos + 0) (most - 0) = e.length then
        let all := d.plain.getD e.kind []
        addAll input pos most 0 e (if e.length + 1 < most then all else all.filter (·.2.size = 0)) found
      else found) := by
    refine foldl_keeps none_ fun e he found hf => ?_
    have h := hd.table _ e he
    have l4 := h.length
    split
    · next h0 =>
      dsimp only
      have whole : ∀ length, length ≤ e.length → e.length - length ≤ 9 → length ≤ e.matched input pos most →
          WordRight input pos length (e.index + cutoffs[e.length - length]! * 2 ^ Gen.Brotli.sizeBits[e.length]!, e.length) := fun length a b c => wordRight_cut h h0 a b c
      have f1 : FoundRight input pos (if e.matched input pos most = e.length then add found e.length e.index e.length else found) := by
        split
        · next hm =>
          have := whole e.length (Nat.le_refl _) (by omega) (by omega)
          rw [Nat.sub_self, show cutoffs[0]! = 0 from rfl, Nat.zero_mul, Nat.add_zero] at this
          exact hf.add this
        · exact hf
      generalize (if e.matched input pos most = e.length then add found e.length e.index e.length else found) = found1 at *
      have f2 : FoundRight input pos (if e.length - 1 ≤ e.matched input pos most then
            if (e.length + 2 < most && hasAt input (pos + e.length - 1) "ing ".toUTF8) = true then
              add (add found1 (e.length - 1) (e.index + 12 * 2 ^ Gen.Brotli.sizeBits[e.length]!) e.length) (e.length + 3) (e.index + 49 * 2 ^ Gen.Brotli.sizeBits[e.length]!) e.length
            else add found1 (e.length - 1) (e.index + 12 * 2 ^ Gen.Brotli.sizeBits[e.length]!) e.length
          else found1) := by
        split
        · next hm =>
          have one := whole (e.length - 1) (by omega) (by omega) hm
          rw [show e.length - (e.length - 1) = 1 by omega, show cutoffs[1]! = 12 from rfl] at one
          have f := f1.add one
          split
          · next hi =>
            rw [Bool.and_eq_true] at hi
            have ing : "ing ".toUTF8 = ([105, 110, 103, 32] : List UInt8).toByteArray := by decide +kernel
            rw [ing] at hi
            have there := hasAt_spec hi.2
            have name : Gen.Brotli.transforms[49]? = some ([], 12, [105, 110, 103, 32]) := by decide +kernel
            refine f.add ⟨_, findWord_entry h name, ?_, ?_, l4⟩
            · rw [elementary_cut (Nat.le_refl 12), List.nil_append, List.length_append, List.length_take, word_length]
              show min (e.length - (12 - 11)) e.length + 4 = e.length + 3
              omega
            · have own := has_matched h hm
              have zero : elementary e.kind (word e.length e.index) = word e.length e.index := by rw [h0]; rfl
              rw [zero] at own
              rw [elementary_cut (Nat.le_refl 12), List.nil_append, word_length]
              refine Has.append own ?_
              rw [List.length_take, word_length, show pos + min (e.length - (12 - 11)) e.length = pos + e.length - 1 by omega]
              exact there
          · exact f
        · exact f1
      generalize (if e.length - 1 ≤ e.matched input pos most then
            if (e.length + 2 < most && hasAt input (pos + e.length - 1) "ing ".toUTF8) = true then
              add (add found1 (e.length - 1) (e.index + 12 * 2 ^ Gen.Brotli.sizeBits[e.length]!) e.length) (e.length + 3) (e.index + 49 * 2 ^ Gen.Brotli.sizeBits[e.length]!) e.length
            else add found1 (e.length - 1) (e.index + 12 * 2 ^ Gen.Brotli.sizeBits[e.length]!) e.length
          else found1) = found2 at *
      have f3 : FoundRight input pos ((List.range (min (e.matched input pos most) (e.length - 2) + 1 - max least (e.length - 9))).foldl (init := found2) fun found k =>
          add found (max least (e.length - 9) + k) (e.index + cutoffs[e.length - (max least (e.length - 9) + k)]! * 2 ^ Gen.Brotli.sizeBits[e.length]!) e.length) := by
        refine foldl_keeps f2 fun k hk found hf => ?_
        rw [List.mem_range] at hk
        exact hf.add (whole _ (by omega) (by omega) (by omega))
      split
      · exact f3
      · next hm =>
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hm
        have := (matched_spec (input := input) (e := e) (pos := pos) (most := most)).1
        have named := hd.plain 0
        rw [← h0] at named
        have all := addAll_spec h (pre := []) (pos := pos) (most := most) (mostE := most) (.nil _) (by rw [List.length_nil, Nat.add_zero]; omega) named f3
        rw [h0] at all
        exact all
    · split
      · next hm =>
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hm
        exact addAll_spec h (pre := []) (pos := pos) (most := most) (mostE := most - 0) (.nil _) hm.2 (.of_filter (hd.plain _)) hf
      · exact hf
  generalize List.foldl _ (Array.replicate (mostWord + 1) none) _ = found at *
  -- Words behind a space.
  have second : FoundRight input pos (if (5 ≤ most && input[pos]! = 0x20) = true then
      (d.table[hash 15 input[pos + 1]! input[pos + 1 + 1]! input[pos + 1 + 2]! input[pos + 1 + 3]!]!).foldl (init := found) fun found e =>
        if 1 + e.length ≤ most && e.matched input (pos + 1) (most - 1) = e.length then
          let all := d.spaced.getD e.kind []
          addAll input pos most 1 e (if e.length + 2 < most then all else all.filter (·.2.size = 0)) found
        else found
      else found) := by
    split
    · next hc =>
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
      have space : Has input pos [0x20] := fun k hk => by
        have : k = 0 := by simpa using hk
        subst this; exact hc.2
      refine foldl_keeps first fun e he found hf => ?_
      split
      · next hm =>
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hm
        exact addAll_spec (hd.table _ e he) (pre := [0x20]) (pos := pos) (most := most) (mostE := most - 1) space hm.2 (.of_filter (hd.spaced _)) hf
      · exact hf
    · exact first
  refine foldl_keeps second fun p hp found hf => ?_
  obtain ⟨pre, h1, h2⟩ := hd.behind p hp
  obtain ⟨bytes, all⟩ := p
  dsimp only at h1 h2 ⊢
  subst h1
  split
  · next hc =>
    rw [Bool.and_eq_true] at hc
    refine foldl_keeps hf fun e he found hf => ?_
    split
    · next hm =>
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, List.size_toByteArray] at hm
      have h := hd.table _ e he
      have named : ∀ t ∈ all, Named pre e.kind t := by rw [hm.1]; exact h2
      rw [List.size_toByteArray]
      exact addAll_spec h (pre := pre) (pos := pos) (most := most) (mostE := most - pre.length) (hasAt_spec hc.2) hm.2.2 (.of_filter named) hf
    · exact hf
  · exact hf

/-! ## All that is found at a place -/

/-- What `findAll` gives: a string that came before, or a word, which is farther than any string. -/
def MatchRight (input : ByteArray) (cur : Nat) (f : Match) : Prop :=
  StringRight input cur f ∨ ∃ (distance : Nat) (l : List UInt8), f.distance = mostAt cur + distance + 1 ∧ findWord f.code [{}] distance = some l ∧ l.length = f.length ∧ Has input cur l ∧
    4 ≤ f.code ∧ f.code ≤ 24 ∧ cur + f.length ≤ input.size ∧ 4 ≤ f.length ∧ f.length ≤ mostWord

/-- spec 062 FR17: what `FindAllMatches` gives at a place is right, each string and each word; and the trees are right behind it. -/
theorem findAll_spec {t : Trees} {d : Dictionary} (hd : d.Right) {c cur most depth : Nat} (ht : t.Good input c) (hc : c ≤ cur) (hs : cur + most ≤ input.size) (h3 : 4 ≤ most) :
    (∀ f ∈ (findAll t d input cur most depth).2, MatchRight input cur f) ∧ (findAll t d input cur most depth).1.Good input (if treeLength ≤ most then cur + 1 else c) := by
  unfold findAll
  have ⟨n1, n2⟩ := near_spec (input := input) (cur := cur) (most := most) hs (cur - 1 - (cur - 64)) (cur - 1) 1 #[] (by omega) (by omega) (Nat.le_refl 1) none_found
  dsimp only
  generalize near input cur most (cur - 1 - (cur - 64)) (cur - 1) 1 #[] = r at *
  obtain ⟨best, found⟩ := r
  dsimp only at n1 n2 ⊢
  have next : (∀ f ∈ (if best < most then t.store input cur most (min cur mostBackward) best found depth else (t, found)).2, StringRight input cur f) ∧
      (if best < most then t.store input cur most (min cur mostBackward) best found depth else (t, found)).1.Good input (if treeLength ≤ most then cur + 1 else c) := by
    split
    · exact ht.store hc (by omega) hs (Nat.min_le_right _ _) n1 n2
    · exact ⟨n2, ht.later (by split <;> omega)⟩
  generalize (if best < most then t.store input cur most (min cur mostBackward) best found depth else (t, found)) = s at *
  obtain ⟨t', found'⟩ := s
  dsimp only at next ⊢
  obtain ⟨f1, f2⟩ := next
  refine ⟨?_, f2⟩
  have words := search_spec (input := input) hd cur (max 4 ((found'.back?.map (·.length)).getD best + 1)) most
  refine foldl_keeps (P := fun found : Array Match => ∀ f ∈ found, MatchRight input cur f) (fun f hf => .inl (f1 f hf)) fun k hk found hf => ?_
  rw [List.mem_range] at hk
  split
  · next distance code he =>
    obtain ⟨l, w1, w2, w3, w4, w5⟩ := words _ _ he
    intro f hf'
    rcases Array.mem_push.1 hf' with hf' | rfl
    · exact hf f hf'
    · exact .inr ⟨distance, l, by unfold mostAt; rw [Nat.min_comm], w1, w2, w3, w4, w5, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  · exact hf

end Compression.Encoders.Brotli
