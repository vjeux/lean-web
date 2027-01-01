import Pdf.Linearized

/-!
# Theorems about files whose first page comes first (ISO 32000-2, annexes F and G)

Proofs for `spec 070 FR1, FR22` about `Pdf.Linearized`:
- `bitsAt?` (F.4.1): when it reads, how large a number is, and that reading is by single bits, the high ones first
- `merged` (annex G): no empty range, ranges in order and separated by at least one byte, the same bytes as before, and no more ranges
  than before
- `rangesFor` (G.4) and `unchanged` (G.7): what follows for them, and which pages still count
-/

namespace Pdf.LinearizedProof

open Pdf.Linearized

/-! ## 1. Tables of bits -/

/-- The number that some bits are, behind a number that is there already. -/
private def number (bit : Nat → Bool) (before : Nat) (places : List Nat) : Nat :=
  places.foldl (fun n i => 2 * n + if bit i then 1 else 0) before

private theorem number_eq (bit : Nat → Bool) (places : List Nat) (before : Nat) :
    number bit before places = before * 2 ^ places.length + number bit 0 places := by
  induction places generalizing before with
  | nil => simp [number]
  | cons i rest ih =>
    have h (n : Nat) : number bit n (i :: rest) = number bit (2 * n + if bit i then 1 else 0) rest := rfl
    rw [h, h, ih, ih (2 * 0 + _), List.length_cons, Nat.pow_succ]
    simp only [Nat.add_mul, Nat.mul_zero, Nat.zero_mul]
    have : 2 * before * 2 ^ rest.length = before * (2 ^ rest.length * 2) := by
      rw [Nat.mul_comm 2 before, Nat.mul_assoc, Nat.mul_comm 2]
    omega

private theorem number_lt (bit : Nat → Bool) (places : List Nat) : number bit 0 places < 2 ^ places.length := by
  induction places with
  | nil => simp [number]
  | cons i rest ih =>
    have h : number bit 0 (i :: rest) = number bit (2 * 0 + if bit i then 1 else 0) rest := rfl
    rw [h, number_eq, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- The bit at a place of the data, the high one of each byte first. -/
def bitAt (data : ByteArray) (place : Nat) : Bool := (data[place / 8]?.getD 0).toNat.testBit (7 - place % 8)

private theorem bitsAt?_eq (data : ByteArray) (place count : Nat) : bitsAt? data place count =
    if place + count ≤ 8 * data.size then some (number (fun i => bitAt data (place + i)) 0 (List.range count)) else none := rfl

/-- spec 070 FR1, FR22 (F.4.1): bits are read exactly when all of them are in the data. -/
theorem bitsAt?_isSome (data : ByteArray) (place count : Nat) :
    (bitsAt? data place count).isSome ↔ place + count ≤ 8 * data.size := by
  rw [bitsAt?_eq]; split <;> simp_all

/-- spec 070 FR1, FR22 (F.4.1): nothing is read exactly when the data end before the bits do. -/
theorem bitsAt?_eq_none (data : ByteArray) (place count : Nat) :
    bitsAt? data place count = none ↔ 8 * data.size < place + count := by
  rw [bitsAt?_eq]; split <;> simp <;> omega

/-- spec 070 FR1, FR22 (F.4.1): a number of so many bits is less than that power of two. -/
theorem bitsAt?_lt {data : ByteArray} {place count n : Nat} (h : bitsAt? data place count = some n) : n < 2 ^ count := by
  rw [bitsAt?_eq] at h
  split at h
  · have := number_lt (fun i => bitAt data (place + i)) (List.range count)
    simp_all
  · simp at h

/-- spec 070 FR1, FR22 (F.4.1): no bits are the number 0, at each place up to the end of the data. -/
theorem bitsAt?_zero (data : ByteArray) (place : Nat) :
    bitsAt? data place 0 = if place ≤ 8 * data.size then some 0 else none := rfl

/-- spec 070 FR1, FR22 (F.4.1): one bit is what stands there. -/
theorem bitsAt?_one (data : ByteArray) (place : Nat) :
    bitsAt? data place 1 = if place < 8 * data.size then some (bitAt data place).toNat else none := by
  rw [bitsAt?_eq]
  by_cases h : place < 8 * data.size
  · rw [ite_eq_left (by omega), ite_eq_left h]
    cases hb : bitAt data place <;> simp [number, List.range_succ, hb]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- spec 070 FR1, FR22 (F.4.1): bits behind others are the low ones of the number of all. With `bitsAt?_zero` and `bitsAt?_one` this says
what every number is. -/
theorem bitsAt?_add (data : ByteArray) (place high low : Nat) : bitsAt? data place (high + low) =
    (bitsAt? data place high).bind fun n => (bitsAt? data (place + high) low).map fun m => n * 2 ^ low + m := by
  simp only [bitsAt?_eq]
  by_cases h : place + (high + low) ≤ 8 * data.size
  · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [Option.bind_some, Option.map_some, Option.some.injEq]
    have split : number (fun i => bitAt data (place + i)) 0 (List.range (high + low)) =
        number (fun i => bitAt data (place + i)) (number (fun i => bitAt data (place + i)) 0 (List.range high))
          ((List.range low).map (high + ·)) := by
      simp only [number, List.range_add, List.foldl_append]
    rw [split, number_eq]
    simp only [number, List.length_map, List.length_range, List.foldl_map, Nat.add_assoc]
  · rw [ite_eq_right h]
    by_cases h' : place + high ≤ 8 * data.size
    · rw [ite_eq_left h', ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right h']; rfl

/-! ## 2. Ranges of bytes -/

/-- Whether a byte is in one of some ranges. -/
def Covers (ranges : List (Nat × Nat)) (x : Nat) : Prop := ∃ r ∈ ranges, r.1 ≤ x ∧ x < r.1 + r.2

/-- What `merged` does with a range before those that are done. -/
private def step (a : Nat × Nat) (rest : List (Nat × Nat)) : List (Nat × Nat) := absorb a.1 a.2 rest

/-- The ranges that are not empty, by their beginnings. -/
private def sorted (ranges : List (Nat × Nat)) : List (Nat × Nat) :=
  (ranges.filter (·.2 != 0)).mergeSort fun a b => a.1 ≤ b.1

private theorem merged_eq (ranges : List (Nat × Nat)) : merged ranges = (sorted ranges).foldr step [] := by
  unfold merged sorted step
  congr 1

private theorem mem_sorted {ranges : List (Nat × Nat)} {r : Nat × Nat} : r ∈ sorted ranges ↔ r ∈ ranges ∧ 0 < r.2 := by
  simp [sorted, List.mem_mergeSort, List.mem_filter, Nat.pos_iff_ne_zero]

private theorem sorted_pairwise (ranges : List (Nat × Nat)) : (sorted ranges).Pairwise fun a b => a.1 ≤ b.1 := by
  have h := List.pairwise_mergeSort (le := fun (a b : Nat × Nat) => decide (a.1 ≤ b.1))
    (by simp only [decide_eq_true_eq]; omega) (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (ranges.filter (·.2 != 0))
  exact h.imp (by simp)

private theorem absorb_start_mem (s n : Nat) (l : List (Nat × Nat)) :
    ∀ r ∈ absorb s n l, r.1 = s ∨ ∃ q ∈ l, r.1 = q.1 := by
  induction l generalizing n with
  | nil => intro r hr; simp [absorb] at hr; exact Or.inl (by rw [hr])
  | cons b l ih =>
    obtain ⟨x, m⟩ := b
    simp only [absorb]
    split
    · intro r hr
      rcases ih _ r hr with h | ⟨q, hq, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hr, rfl⟩

private theorem absorb_end_mem (s n : Nat) (l : List (Nat × Nat)) (h : ∀ r ∈ l, s ≤ r.1) :
    ∀ r ∈ absorb s n l, r.1 + r.2 = s + n ∨ ∃ q ∈ l, r.1 + r.2 = q.1 + q.2 := by
  induction l generalizing n with
  | nil => intro r hr; simp [absorb] at hr; exact Or.inl (by rw [hr])
  | cons b l ih =>
    obtain ⟨x, m⟩ := b
    have hsx : s ≤ x := h (x, m) (by simp)
    have hrest : ∀ r ∈ l, s ≤ r.1 := fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp only [absorb]
    split
    · intro r hr
      rcases ih _ hrest r hr with he | ⟨q, hq, e⟩
      · by_cases hm : x + m ≤ s + n
        · exact Or.inl (by omega)
        · exact Or.inr ⟨(x, m), by simp, by simp only; omega⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hr, rfl⟩

private theorem absorb_pos (s n : Nat) (hn : 0 < n) (l : List (Nat × Nat))
    (hl : ∀ r ∈ l, 0 < r.2) : ∀ r ∈ absorb s n l, 0 < r.2 := by
  induction l generalizing n with
  | nil => intro r hr; simp [absorb] at hr; rw [hr]; exact hn
  | cons b l ih =>
    obtain ⟨x, m⟩ := b
    simp only [absorb]
    split
    · exact ih _ (by omega) fun r hr => hl r (List.mem_cons_of_mem _ hr)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hn
      · exact hl r hr

private theorem absorb_apart (s n : Nat) (l : List (Nat × Nat)) (h : l.Pairwise fun a b => a.1 + a.2 < b.1) :
    (absorb s n l).Pairwise fun a b => a.1 + a.2 < b.1 := by
  induction l generalizing n with
  | nil => simp [absorb]
  | cons b l ih =>
    obtain ⟨x, m⟩ := b
    have ⟨first, rest⟩ := List.pairwise_cons.mp h
    simp only [absorb]
    split
    · exact ih _ rest
    · refine List.pairwise_cons.mpr ⟨fun c hc => ?_, h⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only; omega
      · have := first c hc; simp only at *; omega

private theorem absorb_covers (s n : Nat) (l : List (Nat × Nat)) (h : ∀ r ∈ l, s ≤ r.1) (x : Nat) :
    Covers (absorb s n l) x ↔ (s ≤ x ∧ x < s + n) ∨ Covers l x := by
  induction l generalizing n with
  | nil => simp [absorb, Covers]
  | cons b l ih =>
    obtain ⟨y, m⟩ := b
    have := h (y, m) (by simp)
    simp only [absorb]
    split
    · rw [ih _ fun r hr => h r (List.mem_cons_of_mem _ hr)]
      simp only [Covers, List.mem_cons, exists_eq_or_imp]
      rw [← or_assoc]
      refine or_congr_left ?_
      simp only at *; omega
    · simp only [Covers, List.mem_cons, exists_eq_or_imp]

private theorem absorb_length (s n : Nat) (l : List (Nat × Nat)) : (absorb s n l).length ≤ l.length + 1 := by
  induction l generalizing n with
  | nil => simp [absorb]
  | cons b l ih =>
    obtain ⟨x, m⟩ := b
    simp only [absorb]
    split
    · have := ih (max (s + n) (x + m) - s)
      simp only [List.length_cons]; omega
    · simp [List.length_cons]

/-- Each range that comes out begins where one of those before began. -/
private theorem foldr_start (l : List (Nat × Nat)) : ∀ r ∈ l.foldr step [], ∃ q ∈ l, r.1 = q.1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro r hr
    rw [List.foldr_cons] at hr
    rcases absorb_start_mem a.1 a.2 _ r hr with h | ⟨q, hq, e⟩
    · exact ⟨a, by simp, h⟩
    · have ⟨q', hq', e'⟩ := ih q hq
      exact ⟨q', List.mem_cons_of_mem _ hq', e.trans e'⟩

/-- Each range that comes out ends where one of those before ended. -/
private theorem foldr_end (l : List (Nat × Nat)) (order : l.Pairwise fun a b => a.1 ≤ b.1) :
    ∀ r ∈ l.foldr step [], ∃ q ∈ l, r.1 + r.2 = q.1 + q.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ⟨first, order⟩ := List.pairwise_cons.mp order
    have low : ∀ r ∈ l.foldr step [], a.1 ≤ r.1 := fun r hr => by
      have ⟨q, hq, e⟩ := foldr_start l r hr
      have := first q hq
      omega
    intro r hr
    rw [List.foldr_cons] at hr
    rcases absorb_end_mem a.1 a.2 _ low r hr with h | ⟨q, hq, e⟩
    · exact ⟨a, by simp, h⟩
    · have ⟨q', hq', e'⟩ := ih order q hq
      exact ⟨q', List.mem_cons_of_mem _ hq', e.trans e'⟩

private theorem foldr_pos (l : List (Nat × Nat)) (positive : ∀ r ∈ l, 0 < r.2) : ∀ r ∈ l.foldr step [], 0 < r.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    exact absorb_pos a.1 a.2 (positive a (by simp)) _ (ih fun r h => positive r (List.mem_cons_of_mem _ h))

private theorem foldr_apart (l : List (Nat × Nat)) : (l.foldr step []).Pairwise fun a b => a.1 + a.2 < b.1 := by
  induction l with
  | nil => simp
  | cons a l ih => exact absorb_apart a.1 a.2 _ ih

private theorem covers_cons (a : Nat × Nat) (l : List (Nat × Nat)) (x : Nat) :
    Covers (a :: l) x ↔ (a.1 ≤ x ∧ x < a.1 + a.2) ∨ Covers l x := by
  simp [Covers]

private theorem foldr_covers (l : List (Nat × Nat)) (order : l.Pairwise fun a b => a.1 ≤ b.1) (x : Nat) :
    Covers (l.foldr step []) x ↔ Covers l x := by
  induction l with
  | nil => simp [Covers]
  | cons a l ih =>
    have ⟨first, order⟩ := List.pairwise_cons.mp order
    have low : ∀ r ∈ l.foldr step [], a.1 ≤ r.1 := fun r hr => by
      have ⟨q, hq, e⟩ := foldr_start l r hr
      have := first q hq
      omega
    rw [List.foldr_cons, covers_cons, ← ih order]
    exact absorb_covers a.1 a.2 _ low x

private theorem foldr_length (l : List (Nat × Nat)) : (l.foldr step []).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, List.length_cons]
    exact Nat.le_trans (absorb_length a.1 a.2 _) (Nat.succ_le_succ ih)

/-- spec 070 FR1, FR22 (annex G): no range that is asked for is empty. -/
theorem merged_pos {ranges : List (Nat × Nat)} : ∀ r ∈ merged ranges, 0 < r.2 := by
  rw [merged_eq]
  exact foldr_pos _ fun r h => (mem_sorted.mp h).2

/-- spec 070 FR1, FR22 (annex G): there is at least one byte between each two ranges that are asked for. -/
theorem merged_apart (ranges : List (Nat × Nat)) : (merged ranges).Pairwise fun a b => a.1 + a.2 < b.1 := by
  rw [merged_eq]
  exact foldr_apart _

/-- spec 070 FR1, FR22 (annex G): the ranges are in the order of the file, and no two begin at the same byte. -/
theorem merged_sorted (ranges : List (Nat × Nat)) : (merged ranges).Pairwise fun a b => a.1 < b.1 :=
  (merged_apart ranges).imp (by omega)

/-- spec 070 FR1, FR22 (annex G): exactly those bytes are asked for that were wanted. -/
theorem merged_covers (ranges : List (Nat × Nat)) (x : Nat) :
    (∃ r ∈ merged ranges, r.1 ≤ x ∧ x < r.1 + r.2) ↔ ∃ r ∈ ranges, r.1 ≤ x ∧ x < r.1 + r.2 := by
  rw [merged_eq]
  refine (foldr_covers _ (sorted_pairwise ranges) x).trans ?_
  constructor
  · intro ⟨r, hr, h⟩
    exact ⟨r, (mem_sorted.mp hr).1, h⟩
  · intro ⟨r, hr, h⟩
    exact ⟨r, mem_sorted.mpr ⟨hr, by omega⟩, h⟩

/-- spec 070 FR1, FR22 (annex G): there are not more ranges than before. -/
theorem merged_length (ranges : List (Nat × Nat)) : (merged ranges).length ≤ ranges.length := by
  rw [merged_eq]
  refine Nat.le_trans (foldr_length _) ?_
  rw [sorted, List.length_mergeSort]
  exact List.length_filter_le ..

/-- spec 070 FR1, FR22 (annex G): each range begins where a wanted one begins, and ends where a wanted one ends. -/
theorem merged_bounds {ranges : List (Nat × Nat)} {r : Nat × Nat} (h : r ∈ merged ranges) :
    (∃ q ∈ ranges, r.1 = q.1) ∧ ∃ q ∈ ranges, r.1 + r.2 = q.1 + q.2 := by
  rw [merged_eq] at h
  have ⟨p, hp, e⟩ := foldr_start _ r h
  have ⟨q, hq, e'⟩ := foldr_end _ (sorted_pairwise ranges) r h
  exact ⟨⟨p, (mem_sorted.mp hp).1, e⟩, ⟨q, (mem_sorted.mp hq).1, e'⟩⟩

/-! ## 3. What a page needs -/

/-- The first page of the file, and no other, has the first entry of the tables. -/
theorem placeOf_eq_zero (parameters : Parameters) (index : Nat) :
    placeOf parameters index = 0 ↔ index = parameters.firstIndex := by
  unfold placeOf
  split
  · simp_all
  · split <;> omega

/-- The shared objects that a page uses, as far as the table has them. -/
def sharedOf (hints : Hints) (index : Nat) : List Group :=
  ((hints.pages.pages[placeOf hints.parameters index]?.map (·.shared)).getD []).filterMap fun (group, _) => hints.shared[group]?

/-- What a page other than the first needs, before ranges are joined. -/
def wanted (hints : Hints) (index : Nat) : List (Nat × Nat) :=
  let parameters := hints.parameters
  let place := placeOf parameters index
  let entries := parameters.entries
  (pagePlaces parameters hints.pages)[place]?.toList
    ++ (match (firstObjects hints.pages parameters.firstPage)[place]?, hints.pages.pages[place]? with
      | some number, some page => [entries number page.objects]
      | _, _ => [])
    ++ (sharedOf hints index).flatMap fun group => if group.place + group.length ≤ parameters.firstPageEnd then []
      else [(group.place, group.length), entries group.number group.objects]

/-- spec 070 FR1, FR22 (G.2): for the first page of the file it is the beginning of the file. -/
theorem rangesFor_first (hints : Hints) :
    rangesFor hints hints.parameters.firstIndex = [(0, hints.parameters.firstPageEnd)] := by
  simp [rangesFor, placeOf]

/-- spec 070 FR1, FR22 (G.4): for each other page it is what that page needs, joined. -/
theorem rangesFor_other {hints : Hints} {index : Nat} (h : index ≠ hints.parameters.firstIndex) :
    rangesFor hints index = merged (wanted hints index) := by
  have h := mt (placeOf_eq_zero hints.parameters index).mp h
  simp only [rangesFor, ite_eq_right h]
  rfl

/-- spec 070 FR1, FR22 (G.4): no range for a page other than the first is empty. -/
theorem rangesFor_pos {hints : Hints} {index : Nat} (h : index ≠ hints.parameters.firstIndex) :
    ∀ r ∈ rangesFor hints index, 0 < r.2 := by
  rw [rangesFor_other h]
  exact merged_pos

/-- spec 070 FR1, FR22 (G.4): the ranges for each page are in the order of the file. -/
theorem rangesFor_sorted (hints : Hints) (index : Nat) : (rangesFor hints index).Pairwise fun a b => a.1 < b.1 := by
  by_cases h : index = hints.parameters.firstIndex
  · subst h
    simp [rangesFor_first]
  · rw [rangesFor_other h]
    exact merged_sorted _

/-- spec 070 FR1, FR22 (G.4): there is a byte between each two ranges for a page. -/
theorem rangesFor_apart (hints : Hints) (index : Nat) :
    (rangesFor hints index).Pairwise fun a b => a.1 + a.2 < b.1 := by
  by_cases h : index = hints.parameters.firstIndex
  · subst h
    simp [rangesFor_first]
  · rw [rangesFor_other h]
    exact merged_apart _

/-- spec 070 FR1, FR22 (G.4): exactly the bytes that a page needs are asked for. -/
theorem rangesFor_covers {hints : Hints} {index : Nat} (h : index ≠ hints.parameters.firstIndex) (x : Nat) :
    Covers (rangesFor hints index) x ↔ Covers (wanted hints index) x := by
  rw [rangesFor_other h]
  exact merged_covers _ x

/-- spec 070 FR1, FR22 (G.4): all bytes of a page's own objects are asked for. -/
theorem rangesFor_own {hints : Hints} {index : Nat} (h : index ≠ hints.parameters.firstIndex) {own : Nat × Nat}
    (there : (pagePlaces hints.parameters hints.pages)[placeOf hints.parameters index]? = some own) {x : Nat}
    (from' : own.1 ≤ x) (to : x < own.1 + own.2) : Covers (rangesFor hints index) x :=
  (rangesFor_covers h x).mpr ⟨own, by simp [wanted, there], from', to⟩

/-- spec 070 FR1, FR22 (G.4): all bytes of the shared objects that a page uses are asked for, unless they came with the first page. -/
theorem rangesFor_shared {hints : Hints} {index : Nat} (h : index ≠ hints.parameters.firstIndex) {group : Group}
    (used : group ∈ sharedOf hints index) (later : hints.parameters.firstPageEnd < group.place + group.length) {x : Nat}
    (from' : group.place ≤ x) (to : x < group.place + group.length) : Covers (rangesFor hints index) x := by
  refine (rangesFor_covers h x).mpr ⟨(group.place, group.length), ?_, from', to⟩
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨group, used, ?_⟩)
  rw [ite_eq_right (by omega)]
  simp

/-! ## 4. Which pages still count -/

/-- That none of some objects is among so many from a number on. -/
def NoneIn (changed : List Nat) (number count : Nat) : Prop := ∀ object ∈ changed, ¬(number ≤ object ∧ object < number + count)

/-- spec 070 FR1, FR22 (G.7): a page still counts exactly when the document has it, the tables have it, and no changed object is one of its
own or in a group that it uses. -/
theorem mem_unchanged {hints : Hints} {changed : List Nat} {index : Nat} : index ∈ unchanged hints changed ↔
    index < hints.parameters.pages ∧ ∃ page first, hints.pages.pages[placeOf hints.parameters index]? = some page
      ∧ (firstObjects hints.pages hints.parameters.firstPage)[placeOf hints.parameters index]? = some first
      ∧ NoneIn changed first page.objects
      ∧ ∀ group ∈ sharedOf hints index, NoneIn changed group.number group.objects := by
  simp only [unchanged, List.mem_filter, List.mem_range]
  refine and_congr_right fun _ => ?_
  cases hp : hints.pages.pages[placeOf hints.parameters index]? with
  | none => simp
  | some page =>
    cases hf : (firstObjects hints.pages hints.parameters.firstPage)[placeOf hints.parameters index]? with
    | none => simp
    | some first =>
      simp [NoneIn, sharedOf, hp, List.all_eq_true, Option.all_eq_true]
      exact fun _ => ⟨fun h group a b m e => h a b m group e, fun h a b m group e => h group a b m e⟩

/-- spec 070 FR1, FR22 (G.7): only pages that the document has are named. -/
theorem unchanged_lt {hints : Hints} {changed : List Nat} : ∀ index ∈ unchanged hints changed, index < hints.parameters.pages :=
  fun _ h => (mem_unchanged.mp h).1

/-- spec 070 FR1, FR22 (G.7): the pages are named in their order, each once. -/
theorem unchanged_sorted (hints : Hints) (changed : List Nat) : (unchanged hints changed).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- spec 070 FR1, FR22 (G.7): not more pages are named than the document has. -/
theorem unchanged_length (hints : Hints) (changed : List Nat) : (unchanged hints changed).length ≤ hints.parameters.pages :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)

/-- spec 070 FR1, FR22 (G.7): when more objects change, no page counts that did not before. -/
theorem unchanged_mono {hints : Hints} {fewer more : List Nat} (h : ∀ object ∈ fewer, object ∈ more) :
    ∀ index ∈ unchanged hints more, index ∈ unchanged hints fewer := by
  intro index hi
  have ⟨lt, page, first, hp, hf, own, shared⟩ := mem_unchanged.mp hi
  exact mem_unchanged.mpr ⟨lt, page, first, hp, hf, fun o ho => own o (h o ho), fun g hg o ho => shared g hg o (h o ho)⟩

end Pdf.LinearizedProof
