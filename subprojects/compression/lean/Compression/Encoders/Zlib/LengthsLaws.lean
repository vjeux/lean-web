import Compression.Encoders.Zlib.Trees
import Compression.Kraft

/-!
# The lengths that zlib gives to symbols are those of a complete code

`gen_bitlen` takes the lengths from a tree. When some are longer than a code can be, it cuts them, and then there are too many codes: each two nodes that were too deep make one too many. For each of these a leaf further up goes down one
step, with one of them as its brother, and that takes the sum back by one. So the sum of Kraft's inequality is reached in the end, whatever the tree was.
-/

namespace Compression.Encoders.Zlib

/-! ## Sums -/

/-- `f 1 + … + f n`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f (n + 1)

theorem sumTo_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, 1 ≤ i → i ≤ n → f i = g i) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by rw [sumTo, sumTo, sumTo_congr fun i h1 h2 => h i h1 (by omega), h (n + 1) (by omega) (by omega)]

theorem sumTo_zero {f : Nat → Nat} : ∀ {n : Nat}, (∀ i, 1 ≤ i → i ≤ n → f i = 0) → sumTo f n = 0
  | 0, _ => rfl
  | n + 1, h => by rw [sumTo, sumTo_zero fun i h1 h2 => h i h1 (by omega), h (n + 1) (by omega) (by omega)]

/-- A sum of which one part changes. -/
theorem sumTo_change {f g : Nat → Nat} {i : Nat} (hi : 1 ≤ i) : ∀ {n : Nat}, i ≤ n → (∀ j, j ≠ i → g j = f j) → sumTo g n + f i = sumTo f n + g i
  | 0, h, _ => by omega
  | n + 1, h, same => by
    rw [sumTo, sumTo]
    by_cases hn : i = n + 1
    · subst hn
      have : sumTo g n = sumTo f n := sumTo_congr fun j _ hj => same j (by omega)
      omega
    · have := sumTo_change hi (n := n) (by omega) same
      rw [same (n + 1) (by omega)]
      omega

/-! ## Trees -/

/-- The symbols of a tree, from left to right. -/
def Shape.symbols : Shape → List Nat
  | symbol n => [n]
  | father n m => n.symbols ++ m.symbols

/-- Kraft's sum of some codes, in units of the longest ones. A code that is longer than these counts as one of them. -/
def sumOf (most : Nat) (leaves : List (Nat × Nat)) : Nat := (leaves.map fun leaf => 2 ^ (most - leaf.2)).sum

theorem sumOf_append (most : Nat) (a b : List (Nat × Nat)) : sumOf most (a ++ b) = sumOf most a + sumOf most b := by
  simp [sumOf]

theorem Shape.leaves_symbols : ∀ (t : Shape) (d : Nat), (t.leaves d).map (·.1) = t.symbols
  | symbol _, _ => rfl
  | father n m, d => by rw [leaves, List.map_append, n.leaves_symbols, m.leaves_symbols, symbols]

theorem Shape.leaves_length (t : Shape) (d : Nat) : (t.leaves d).length = t.symbols.length := by
  rw [← t.leaves_symbols d, List.length_map]

theorem Shape.le_leaves : ∀ (t : Shape) (d : Nat), ∀ leaf ∈ t.leaves d, d ≤ leaf.2
  | symbol _, _, _, h => by rw [leaves, List.mem_singleton] at h; subst h; exact Nat.le_refl _
  | father n m, d, leaf, h => by
    rw [leaves, List.mem_append] at h
    rcases h with h | h
    · have := n.le_leaves _ leaf h; omega
    · have := m.le_leaves _ leaf h; omega

theorem Shape.leaves_le {most : Nat} : ∀ (t : Shape) (d : Nat), t.overflow most d = 0 → ∀ leaf ∈ t.leaves d, leaf.2 ≤ most
  | symbol _, d, h, leaf, hl => by
    rw [leaves, List.mem_singleton] at hl
    subst hl
    unfold overflow at h
    split at h
    · cases h
    · dsimp only; omega
  | father n m, d, h, leaf, hl => by
    unfold overflow at h
    rw [leaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact n.leaves_le _ (by omega) leaf hl
    · exact m.leaves_le _ (by omega) leaf hl

/-- The sum of a tree's codes when those that are too long are cut: every two nodes that are too deep are one too many. -/
theorem Shape.sum_leaves (most : Nat) : ∀ (t : Shape) (d : Nat),
    (d ≤ most → 2 * sumOf most (t.leaves d) = 2 * 2 ^ (most - d) + t.overflow most d) ∧
      (most < d → 2 * sumOf most (t.leaves d) = t.overflow most d + 1)
  | symbol n, d => by
    unfold leaves overflow
    constructor <;> intro h
    · rw [ite_eq_right (by omega)]; simp [sumOf]
    · rw [ite_eq_left h]; simp [sumOf, Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  | father n m, d => by
    have ⟨n1, n2⟩ := n.sum_leaves most (d + 1)
    have ⟨m1, m2⟩ := m.sum_leaves most (d + 1)
    unfold leaves overflow
    rw [sumOf_append]
    constructor <;> intro h
    · rw [ite_eq_right (by omega)]
      by_cases hd : d + 1 ≤ most
      · have := n1 hd
        have := m1 hd
        rw [show most - d = most - (d + 1) + 1 by omega, Nat.pow_succ]
        omega
      · have := n2 (by omega)
        have := m2 (by omega)
        rw [show most - d = 0 by omega]
        omega
    · rw [ite_eq_left h]
      have := n2 (by omega)
      have := m2 (by omega)
      omega

/-- At least half as many symbols are as deep as a code can be, or deeper. -/
theorem Shape.overflow_le (most : Nat) : ∀ (t : Shape) (d : Nat),
    t.overflow most d + (if most < d then 1 else 0) ≤ 2 * ((t.leaves d).filter (most ≤ ·.2)).length
  | symbol n, d => by
    unfold leaves overflow
    by_cases h : most < d
    · simp [h, Nat.le_of_lt h]
    · simp [h]
  | father n m, d => by
    have := n.overflow_le most (d + 1)
    have := m.overflow_le most (d + 1)
    unfold leaves overflow
    rw [List.filter_append, List.length_append]
    by_cases h : most < d
    · rw [ite_eq_left (by omega)] at *
      omega
    · rw [ite_eq_right h]
      omega

/-! ## Counts -/

/-- What some counts say, an entry for each length up to `most`: how many symbols there are, and what the sum of their codes is. -/
structure Counts (most : Nat) (counts : Array Nat) (count sum : Nat) : Prop where
  size : counts.size = most + 1
  count : sumTo (counts[·]!) most = count
  sum : sumTo (fun i => counts[i]! * 2 ^ (most - i)) most = sum

theorem getElem!_modify {a : Array Nat} {i j : Nat} {f : Nat → Nat} (hi : i < a.size) :
    (a.modify i f)[j]! = if j = i then f a[i]! else a[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos (a.modify i f) j (by simpa using hj), Array.getElem_modify]
    by_cases h : j = i
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, getElem!_pos a j hj]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, getElem!_pos a j hj]
  · rw [getElem!_neg _ _ (by simpa using hj), ite_eq_right (by omega), getElem!_neg a j hj]

/-- One count changes, and what the counts say with it. -/
theorem Counts.modify {most count sum i : Nat} {counts : Array Nat} (h : Counts most counts count sum) (h1 : 1 ≤ i) (h2 : i ≤ most) (f : Nat → Nat) :
    ∃ count' sum', Counts most (counts.modify i f) count' sum' ∧ count' + counts[i]! = count + f counts[i]! ∧
      sum' + counts[i]! * 2 ^ (most - i) = sum + f counts[i]! * 2 ^ (most - i) := by
  have hi : i < counts.size := by have := h.size; omega
  have same : ∀ j, j ≠ i → (counts.modify i f)[j]! = counts[j]! := fun j hj => by rw [getElem!_modify hi, ite_eq_right hj]
  have own : (counts.modify i f)[i]! = f counts[i]! := by rw [getElem!_modify hi, ite_eq_left rfl]
  refine ⟨_, _, ⟨by rw [Array.size_modify]; exact h.size, rfl, rfl⟩, ?_, ?_⟩
  · have := sumTo_change (f := (counts[·]!)) (g := ((counts.modify i f)[·]!)) h1 h2 same
    rw [h.count, own] at this
    exact this
  · have := sumTo_change (f := fun i => counts[i]! * 2 ^ (most - i)) (g := fun j => (counts.modify i f)[j]! * 2 ^ (most - j)) h1 h2
      fun j hj => by rw [same j hj]
    rw [h.sum, own] at this
    exact this

theorem getElem!_replicate (n i : Nat) : (Array.replicate n 0 : Array Nat)[i]! = 0 := by
  by_cases h : i < n
  · rw [getElem!_pos _ _ (by simpa using h), Array.getElem_replicate]
  · rw [getElem!_neg _ _ (by simpa using h)]; rfl

/-- The counts of a tree's leaves. -/
theorem countLengths_spec {most : Nat} (hm : 1 ≤ most) (leaves : List (Nat × Nat)) (h : ∀ leaf ∈ leaves, 1 ≤ leaf.2) :
    Counts most (countLengths most leaves) leaves.length (sumOf most leaves) ∧
      (countLengths most leaves)[most]! = (leaves.filter (most ≤ ·.2)).length := by
  have go : ∀ (leaves : List (Nat × Nat)) (counts : Array Nat) (count sum : Nat), (∀ leaf ∈ leaves, 1 ≤ leaf.2) → Counts most counts count sum →
      let counts' := leaves.foldl (fun counts leaf => counts.modify (min leaf.2 most) (· + 1)) counts
      Counts most counts' (count + leaves.length) (sum + sumOf most leaves) ∧
        counts'[most]! = counts[most]! + (leaves.filter (most ≤ ·.2)).length := by
    intro leaves
    induction leaves with
    | nil => intro counts count sum _ h; exact ⟨by simpa [sumOf] using h, by simp⟩
    | cons leaf leaves ih =>
      intro counts count sum hl hc
      have h1 := hl leaf (List.mem_cons_self ..)
      obtain ⟨count', sum', hc', h2, h3⟩ := hc.modify (i := min leaf.2 most) (by omega) (by omega) (· + 1)
      have ⟨h4, h5⟩ := ih _ _ _ (fun l hl' => hl l (List.mem_cons_of_mem _ hl')) hc'
      have same : 2 ^ (most - min leaf.2 most) = 2 ^ (most - leaf.2) := by congr 1; omega
      rw [Nat.add_mul, Nat.one_mul, same] at h3
      dsimp only at h2 ⊢
      rw [List.foldl_cons]
      refine ⟨?_, ?_⟩
      · have : sum + sumOf most (leaf :: leaves) = sum' + sumOf most leaves := by
          simp only [sumOf, List.map_cons, List.sum_cons] at *; omega
        rw [this, show count + (leaf :: leaves).length = count' + leaves.length by rw [List.length_cons]; omega]
        exact h4
      · rw [h5, getElem!_modify (by have := hc.size; omega), List.filter_cons]
        by_cases hb : most ≤ leaf.2
        · rw [ite_eq_left (by omega), ite_eq_left (by simpa using hb), show min leaf.2 most = most by omega, List.length_cons]; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by simpa using hb)]
  have start : Counts most (Array.replicate (most + 1) 0) 0 0 :=
    ⟨Array.size_replicate, sumTo_zero fun i _ _ => getElem!_replicate _ _, sumTo_zero fun i _ _ => by rw [getElem!_replicate, Nat.zero_mul]⟩
  have := go leaves _ 0 0 h start
  rw [Nat.zero_add, Nat.zero_add, getElem!_replicate, Nat.zero_add] at this
  exact this

theorem lastUsed_spec (counts : Array Nat) : ∀ bits, lastUsed counts bits ≤ bits ∧
    (lastUsed counts bits ≠ 0 → counts[lastUsed counts bits]! ≠ 0) ∧ (lastUsed counts bits = 0 → ∀ i, 1 ≤ i → i ≤ bits → counts[i]! = 0)
  | 0 => ⟨Nat.le_refl _, fun h => absurd rfl h, fun _ i h1 h2 => by omega⟩
  | bits + 1 => by
    have ⟨h1, h2, h3⟩ := lastUsed_spec counts bits
    unfold lastUsed
    split
    · next h =>
      refine ⟨by omega, h2, fun h0 i hi1 hi2 => ?_⟩
      by_cases hi : i = bits + 1
      · rw [hi]; exact h
      · exact h3 h0 i hi1 (by omega)
    · next h => exact ⟨Nat.le_refl _, fun _ => h, fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩

/-- Each time that a leaf goes down one step, the sum gets smaller by one: until it is that of a complete code. There is such a leaf as long as the sum is too large, since there are no more symbols than codes of the longest kind. -/
theorem moveOverflow_spec {most : Nat} (hm : 1 ≤ most) : ∀ (times : Nat) {counts : Array Nat} {count : Nat}, count ≤ 2 ^ most →
    Counts most counts count (2 ^ most + times) → times ≤ counts[most]! → Counts most (moveOverflow most times counts) count (2 ^ most)
  | 0, _, _, _, h, _ => h
  | times + 1, counts, count, hc, h, hl => by
    unfold moveOverflow
    have ⟨b1, b2, b3⟩ := lastUsed_spec counts (most - 1)
    generalize lastUsed counts (most - 1) = bits at *
    have used : bits ≠ 0 := by
      intro h0
      have none := b3 h0
      -- All symbols have the longest codes then, and the sum is how many there are.
      obtain ⟨k, rfl⟩ : ∃ k, most = k + 1 := ⟨most - 1, by omega⟩
      have h1 := h.count
      have h2 := h.sum
      rw [sumTo, sumTo_zero fun i hi1 hi2 => none i hi1 (by omega)] at h1
      rw [sumTo, sumTo_zero fun i hi1 hi2 => by rw [none i hi1 (by omega), Nat.zero_mul]] at h2
      rw [Nat.sub_self] at h2
      omega
    have here := b2 used
    dsimp only
    obtain ⟨c1, s1, k1, e1, f1⟩ := h.modify (i := bits) (by omega) (by omega) (· - 1)
    obtain ⟨c2, s2, k2, e2, f2⟩ := k1.modify (i := bits + 1) (by omega) (by omega) (· + 2)
    obtain ⟨c3, s3, k3, e3, f3⟩ := k2.modify (i := most) hm (Nat.le_refl _) (· - 1)
    have z1 : bits < counts.size := by have := h.size; omega
    have z2 : bits + 1 < (counts.modify bits (· - 1)).size := by have := k1.size; omega
    have z3 : most < ((counts.modify bits (· - 1)).modify (bits + 1) (· + 2)).size := by have := k2.size; omega
    have two : 2 ^ (most - bits) = 2 * 2 ^ (most - (bits + 1)) := by rw [show most - bits = most - (bits + 1) + 1 by omega, Nat.pow_succ]; omega
    have last : times + 1 ≤ ((counts.modify bits (· - 1)).modify (bits + 1) (· + 2))[most]! := by
      rw [getElem!_modify z2]
      split
      · next h' => rw [← h', getElem!_modify z1, ite_eq_right (by omega)]; omega
      · rw [getElem!_modify z1, ite_eq_right (by omega)]; exact hl
    have less : times ≤ (((counts.modify bits (· - 1)).modify (bits + 1) (· + 2)).modify most (· - 1))[most]! := by
      rw [getElem!_modify z3, ite_eq_left rfl]; omega
    rw [Nat.add_mul] at f2
    rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.mul_one] at f3
    have f1' : counts[bits]! * 2 ^ (most - bits) = (counts[bits]! - 1) * 2 ^ (most - bits) + 2 ^ (most - bits) := by
      rw [← Nat.succ_mul]; congr 1; omega
    have ec : c3 = count := by omega
    have es : s3 = 2 ^ most + times := by omega
    subst ec es
    exact moveOverflow_spec hm times hc k3 less

/-- The symbols one after the other, with as many codes of each length as the counts say. -/
theorem spread_spec {most : Nat} (counts : Array Nat) : ∀ (bits : Nat) (symbols : List Nat), sumTo (counts[·]!) bits = symbols.length →
    (spread counts bits symbols).map (·.1) = symbols ∧ (∀ leaf ∈ spread counts bits symbols, 1 ≤ leaf.2 ∧ leaf.2 ≤ bits) ∧
      sumOf most (spread counts bits symbols) = sumTo (fun i => counts[i]! * 2 ^ (most - i)) bits
  | 0, symbols, h => by
    have : symbols = [] := List.length_eq_zero_iff.1 h.symm
    subst this
    exact ⟨rfl, nofun, rfl⟩
  | bits + 1, symbols, h => by
    rw [sumTo] at h
    have ⟨h1, h2, h3⟩ := spread_spec (most := most) counts bits (symbols.drop counts[bits + 1]!) (by rw [List.length_drop]; omega)
    unfold spread
    refine ⟨?_, fun leaf hl => ?_, ?_⟩
    · rw [List.map_append, h1, List.map_map]
      show (symbols.take _).map id ++ _ = _
      rw [List.map_id, List.take_append_drop]
    · rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨n, _, rfl⟩ := List.mem_map.1 hl
        exact ⟨Nat.succ_pos _, Nat.le_refl _⟩
      · have := h2 leaf hl; omega
    · rw [sumOf_append, h3, sumTo]
      have : sumOf most ((symbols.take counts[bits + 1]!).map (·, bits + 1)) = counts[bits + 1]! * 2 ^ (most - (bits + 1)) := by
        unfold sumOf
        rw [List.map_map]
        have all : ∀ l : List Nat, (l.map ((fun leaf : Nat × Nat => 2 ^ (most - leaf.2)) ∘ (·, bits + 1))).sum = l.length * 2 ^ (most - (bits + 1)) := by
          intro l
          induction l with
          | nil => simp
          | cons x l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; dsimp only [Function.comp]; omega
        rw [all, List.length_take, Nat.min_eq_left (by omega)]
      omega

/-- The lengths of a tree with several symbols, where no symbol comes twice. -/
theorem bitLengths_spec {most : Nat} (hm : 1 ≤ most) {n m : Shape} {sorted : List Nat} (hs : sorted.Perm (Shape.father n m).symbols)
    (hc : (Shape.father n m).symbols.length ≤ 2 ^ most) :
    ((bitLengths most (.father n m) sorted).map (·.1)).Perm (Shape.father n m).symbols ∧
      (∀ leaf ∈ bitLengths most (.father n m) sorted, 1 ≤ leaf.2 ∧ leaf.2 ≤ most) ∧ sumOf most (bitLengths most (.father n m) sorted) = 2 ^ most := by
  have deep : ∀ leaf ∈ (Shape.father n m).leaves 0, 1 ≤ leaf.2 := fun leaf h => by
    rw [Shape.leaves, List.mem_append] at h
    rcases h with h | h
    · exact n.le_leaves _ leaf h
    · exact m.le_leaves _ leaf h
  have sum := ((Shape.father n m).sum_leaves most 0).1 (Nat.zero_le _)
  rw [Nat.sub_zero] at sum
  have few := (Shape.father n m).overflow_le most 0
  have len := (Shape.father n m).leaves_length 0
  have names := (Shape.father n m).leaves_symbols 0
  have low := (Shape.father n m).leaves_le (most := most) 0
  unfold bitLengths
  generalize (Shape.father n m).leaves 0 = leaves at *
  generalize (Shape.father n m).overflow most 0 = overflow at *
  dsimp only
  split
  · next h0 =>
    refine ⟨by rw [names], fun leaf h => ⟨deep leaf h, low h0 leaf h⟩, by omega⟩
  · next h0 =>
    have ⟨c1, c2⟩ := countLengths_spec hm leaves deep
    rw [ite_eq_right (by omega)] at few
    have c3 := moveOverflow_spec hm (overflow / 2) (count := leaves.length) (by omega)
      (by rw [show 2 ^ most + overflow / 2 = sumOf most leaves by omega]; exact c1) (by rw [c2]; omega)
    have ⟨s1, s2, s3⟩ := spread_spec (most := most) (moveOverflow most (overflow / 2) (countLengths most leaves)) most sorted.reverse
      (by rw [c3.count, List.length_reverse, hs.length_eq, len])
    refine ⟨by rw [s1]; exact sorted.reverse_perm.trans hs, s2, by rw [s3]; exact c3.sum⟩

end Compression.Encoders.Zlib
