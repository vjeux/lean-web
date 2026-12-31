import Fonts.Characters

/-!
# Format 4 binary search on `endCode` matches linear segment lookup

`Elems.search` / `Elems.first?` on a monotone predicate agree with `List.range` scan (spec 064 FR13).
`Cmap.SubtableFormat4.find` uses that search; linear segment choice gives the same glyph.
-/

namespace Fonts

open Cmap

/-! ## Pure binary search -/

/-- First index in `[low, high)` with `p`, or `high` if none. -/
def pureSearch (p : Nat → Bool) (low high : Nat) : Nat :=
  if h : low < high then
    let mid := (low + high) / 2
    if p mid then pureSearch p low mid else pureSearch p (mid + 1) high
  else low
termination_by high - low

/-- First index `< n` with `p`, if any. -/
def pureFirst (n : Nat) (p : Nat → Bool) : Option Nat :=
  (List.range n).find? p

def MonotonePred (n : Nat) (p : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < n → p i → p j

theorem range_find_before {n k : Nat} {p : Nat → Bool}
    (h : (List.range n).find? p = some k) (hk : k < n) :
    ∀ j, j < k → !p j := by
  rw [List.find?_eq_some_iff_getElem] at h
  obtain ⟨_, i, hi, heq, before⟩ := h
  have ik : i = k := by rw [← heq, List.getElem_range hi]
  intro j hj
  have hjn : j < (List.range n).length := by rw [List.length_range]; omega
  simpa [List.getElem_range hjn] using before j (by omega : j < i)

/-- If `k ∈ [low, high]` is the boundary where `p` flips from `false` to `true`,
`pureSearch p low high = k`. -/
theorem pureSearch_eq_boundary {p : Nat → Bool} (low high k : Nat)
    (hk_lo : low ≤ k) (hk_hi : k ≤ high)
    (before : ∀ j, low ≤ j → j < k → !p j)
    (after : ∀ j, k ≤ j → j < high → p j) :
    pureSearch p low high = k := by
  unfold pureSearch
  split
  · rename_i hlt
    dsimp only
    by_cases pm : p ((low + high) / 2)
    · simp only [pm, ↓reduceIte]
      have hk_mid : k ≤ (low + high) / 2 := by
        by_cases h : k ≤ (low + high) / 2
        · exact h
        · have hb := before ((low + high) / 2) (by omega) (by omega)
          simp [pm] at hb
      exact pureSearch_eq_boundary low ((low + high) / 2) k hk_lo hk_mid before
        (fun j hj1 hj2 => after j hj1 (by omega))
    · simp only [pm, Bool.false_eq_true, ↓reduceIte]
      have hmid_k : (low + high) / 2 + 1 ≤ k := by
        by_cases h : (low + high) / 2 + 1 ≤ k
        · exact h
        · have ha := after ((low + high) / 2) (by omega) (by omega)
          exact absurd ha pm
      exact pureSearch_eq_boundary ((low + high) / 2 + 1) high k hmid_k hk_hi
        (fun j hj1 hj2 => before j (by omega) hj2) after
  · omega
termination_by high - low

theorem pureSearch_eq_of_none (p : Nat → Bool) (low high : Nat) (hlo : low ≤ high)
    (none : ∀ k, low ≤ k → k < high → !p k) :
    pureSearch p low high = high :=
  pureSearch_eq_boundary low high high hlo (Nat.le_refl high) none (fun _ h1 h2 => by omega)

theorem pureSearch_eq_of_some {p : Nat → Bool} {low high k : Nat} (_hlo : low ≤ high)
    (hk_lo : low ≤ k) (hk_hi : k < high) (_hit : p k)
    (before : ∀ j, low ≤ j → j < k → !p j)
    (after : ∀ j, k ≤ j → j < high → p j) :
    pureSearch p low high = k :=
  pureSearch_eq_boundary low high k hk_lo (Nat.le_of_lt hk_hi) before after

theorem pureSearch_eq_first {n : Nat} {p : Nat → Bool} (mono : MonotonePred n p) :
    pureSearch p 0 n = (pureFirst n p).getD n := by
  dsimp [pureFirst]
  rcases h : (List.range n).find? p with _ | k
  · have none : ∀ k, 0 ≤ k → k < n → !p k := fun k _ hk => by
      have hf := List.find?_eq_none.mp h k (List.mem_range.mpr hk)
      cases hpk : p k
      · rfl
      · exact absurd hpk hf
    simpa [h] using pureSearch_eq_of_none p 0 n (by omega) none
  · have hk : k < n := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have pk : p k := List.find?_some h
    have before : ∀ j, 0 ≤ j → j < k → !p j :=
      fun j _ hj => range_find_before h hk j hj
    have after (j : Nat) (hj : k ≤ j) (hj' : j < n) : p j := mono k j hj hj' pk
    simpa [h, Option.getD] using
      pureSearch_eq_of_some (by omega) (by omega) hk pk before
        (fun j hj_hi hj_end => after j hj_hi hj_end)

/-! ## `Elems.search` and `Elems.first?` -/

theorem Elems.search_eq_pure {α : Type} (a : Elems α) (is : α → Bool) (f : Nat → α) (low high : Nat)
    (high_le : high ≤ a.count) (hlo : low ≤ high)
    (get_ok : ∀ k, k < a.count → a.get k = .ok (f k)) :
    a.search is low high = .ok (pureSearch (fun k => is (f k)) low high) := by
  unfold Elems.search pureSearch
  split
  · rename_i hlt
    have mid_lt : (low + high) / 2 < a.count := by omega
    have hget : a.get ((low + high) / 2) = .ok (f ((low + high) / 2)) := get_ok _ mid_lt
    dsimp only
    rw [hget]
    by_cases h : is (f ((low + high) / 2))
    · simp only [h, ↓reduceIte, Bind.bind, Except.bind]
      exact Elems.search_eq_pure a is f low ((low + high) / 2) (by omega) (by omega) get_ok
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
      exact Elems.search_eq_pure a is f ((low + high) / 2 + 1) high high_le (by omega) get_ok
  · have _ := hlo
    rfl
termination_by high - low

theorem Elems.first?_eq_range_find? {α : Type} (a : Elems α) (is : α → Bool) (f : Nat → α)
    (get_ok : ∀ k, k < a.count → a.get k = .ok (f k))
    (mono : MonotonePred a.count (fun k => is (f k))) :
    a.first? is = .ok ((List.range a.count).find? fun k => is (f k)) := by
  dsimp [Elems.first?]
  rw [Elems.search_eq_pure a is f 0 a.count (Nat.le_refl _) (by omega) get_ok, pureSearch_eq_first mono]
  rcases h : (List.range a.count).find? (fun k => is (f k)) with _ | k
  · simp [pureFirst, h, Functor.map, Except.map]
  · have hk : k < a.count := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp [pureFirst, h, hk, Functor.map, Except.map]

/-! ## Format 4 -/

def EndsSorted (count : Nat) (ends : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → j < count → ends i ≤ ends j

theorem ends_mono_le {count : Nat} {ends : Nat → Nat} {c : Nat}
    (sorted : EndsSorted count ends) : MonotonePred count (fun k => decide (c ≤ ends k)) :=
  fun i j hij hj pi =>
    decide_eq_true_iff.mpr (Nat.le_trans (decide_eq_true_iff.mp pi) (sorted i j hij hj))

def cmap4_tail (t : SubtableFormat4) (c k : Nat) : Read Nat := do
  if c < (← t.startCode.get k) then return 0
  let delta ← t.idDelta.get k
  let offset ← t.idRangeOffset.get k
  if offset = 0 then return ((c + delta) % 0x10000).toNat
  let place := k + offset / 2 + (c - (← t.startCode.get k))
  if place < t.segCountX2 / 2 then return 0
  let glyph ← t.glyphIdArray.get (place - t.segCountX2 / 2)
  return if glyph = 0 then 0 else ((glyph + delta) % 0x10000).toNat

def cmap4_segment_lookup (t : SubtableFormat4) (c : Nat) (ends : Nat → Nat) : Read Nat := do
  if c > 0xFFFF then return 0
  match pureFirst (t.segCountX2 / 2) (fun k => decide (c ≤ ends k)) with
  | none => return 0
  | some k => cmap4_tail t c k

theorem endCode_first?_eq_linear (t : SubtableFormat4) (c : Nat) (ends : Nat → Nat)
    (hcount : t.endCode.count = t.segCountX2 / 2)
    (ends_get : ∀ k, k < t.endCode.count → t.endCode.get k = .ok (ends k))
    (sorted : EndsSorted t.endCode.count ends) :
    t.endCode.first? (c ≤ ·) =
      .ok ((List.range (t.segCountX2 / 2)).find? fun k => decide (c ≤ ends k)) := by
  simpa [hcount, pureFirst] using
    Elems.first?_eq_range_find? t.endCode (c ≤ ·) ends ends_get (ends_mono_le sorted)

/-- spec 064 FR13: `SubtableFormat4.find` agrees with linear segment lookup on sorted `endCode`. -/
theorem cmap4_search_is_lookup (t : SubtableFormat4) (c : Nat) (ends : Nat → Nat)
    (hcount : t.endCode.count = t.segCountX2 / 2)
    (ends_get : ∀ k, k < t.endCode.count → t.endCode.get k = .ok (ends k))
    (sorted : EndsSorted t.endCode.count ends) :
    t.find c = cmap4_segment_lookup t c ends := by
  unfold SubtableFormat4.find cmap4_segment_lookup
  by_cases hc : c > 0xFFFF
  · simp [hc]
  · simp only [hc]
    have seg := endCode_first?_eq_linear t c ends hcount ends_get sorted
    rcases hseg : ((List.range (t.segCountX2 / 2)).find? fun k => decide (c ≤ ends k)) with _ | k
    · have hnone : t.endCode.first? (c ≤ ·) = .ok none := by simpa [hseg] using seg
      simp only [hnone, pureFirst, hseg]
      rfl
    · have hsome : t.endCode.first? (c ≤ ·) = .ok (some k) := by simpa [hseg] using seg
      simp only [hsome, pureFirst, hseg, cmap4_tail]
      rfl

theorem cmap4_find_in_segment (t : SubtableFormat4) (c k : Nat) (ends starts : Nat → Nat)
    (_hcount : t.endCode.count = t.segCountX2 / 2)
    (hk : k < t.segCountX2 / 2)
    (inside : starts k ≤ c ∧ c ≤ ends k)
    (before : ∀ j, j < k → c > ends j)
    (_sorted : EndsSorted (t.segCountX2 / 2) ends) :
    pureFirst (t.segCountX2 / 2) (fun j => decide (c ≤ ends j)) = some k := by
  dsimp [pureFirst]
  rcases inside with ⟨_, hc⟩
  rw [List.find?_eq_some_iff_getElem]
  have hk_len : k < (List.range (t.segCountX2 / 2)).length := by rw [List.length_range]; exact hk
  refine ⟨decide_eq_true_iff.mpr hc, k, hk_len, ?_, fun j hj => ?_⟩
  · simp [List.getElem_range hk_len]
  · have hj_len : j < (List.range (t.segCountX2 / 2)).length := by omega
    have hgt := before j hj
    simp only [List.getElem_range hj_len, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
    exact hgt

end Fonts