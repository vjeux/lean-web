import Compression.Encoders.Zlib.LengthsLaws

/-!
# Every symbol that comes up has a code, and the code is complete (`build_tree`)

What `build_tree` puts together two by two are the nodes of a heap. In which order it takes them decides how long the codes are, and not whether they are a code: that follows from no node being lost.
-/

namespace Compression.Encoders.Zlib

/-! ## The heap keeps its nodes -/

theorem downHeap_perm : ∀ (fuel k : Nat) (heap : Array Node), (downHeap fuel k heap).toList.Perm heap.toList
  | 0, _, _ => .refl _
  | fuel + 1, k, heap => by
    have go (j : Nat) : (if smaller heap[k]! heap[j]! then heap else downHeap fuel j (heap.swapIfInBounds k j)).toList.Perm heap.toList := by
      split
      · exact .refl _
      · refine (downHeap_perm fuel j _).trans ?_
        unfold Array.swapIfInBounds
        split
        · split
          · exact Array.perm_iff_toList_perm.1 (Array.swap_perm _ _)
          · exact .refl _
        · exact .refl _
    unfold downHeap
    dsimp only
    split
    · exact .refl _
    · exact go _

theorem downHeap_size (fuel k : Nat) (heap : Array Node) : (downHeap fuel k heap).size = heap.size := by
  have := (downHeap_perm fuel k heap).length_eq
  simpa using this

theorem heap_perm (count : Nat) (heap : Array Node) :
    ((List.range count).reverse.foldl (fun heap k => downHeap heap.size k heap) heap).toList.Perm heap.toList := by
  generalize (List.range count).reverse = all
  induction all generalizing heap with
  | nil => exact .refl _
  | cons k all ih => exact (ih _).trans (downHeap_perm _ _ _)

/-- `pqremove`: the first node goes, and the others stay. -/
theorem remove_perm {heap : Array Node} (h : 0 < heap.size) : (heap[0]! :: (heap.set! 0 heap[heap.size - 1]!).pop.toList).Perm heap.toList := by
  obtain ⟨list, rfl⟩ : ∃ list : List Node, heap = list.toArray := ⟨heap.toList, by simp⟩
  cases list with
  | nil => simp at h
  | cons a rest =>
    cases hr : rest.reverse with
    | nil =>
      have : rest = [] := by simpa using hr
      subst this
      simp
    | cons b front =>
      have : rest = front.reverse ++ [b] := by
        have := congrArg List.reverse hr
        simpa using this
      subst this
      have last : (a :: (front.reverse ++ [b])).toArray[(a :: (front.reverse ++ [b])).toArray.size - 1]! = b := by
        rw [getElem!_pos _ _ (by simp)]
        simp
      rw [last]
      have first : (a :: (front.reverse ++ [b])).toArray[0]! = a := by rw [getElem!_pos _ _ (by simp)]; rfl
      rw [first]
      have : ((a :: (front.reverse ++ [b])).toArray.set! 0 b).pop.toList = b :: front.reverse := by
        have : ((a :: (front.reverse ++ [b])).toArray.set! 0 b).pop.toList = (b :: (front.reverse ++ [b])).dropLast := by
          simp [Array.set!_eq_setIfInBounds]
        rw [this, ← List.cons_append, List.dropLast_concat]
      rw [this]
      refine List.Perm.cons _ ?_
      simpa using (List.perm_append_comm (l₁ := [b]) (l₂ := front.reverse))

theorem first_of {heap : Array Node} {b : Node} {others : List Node} (h : heap.toList = b :: others) : heap[0]! = b := by
  have : heap = (b :: others).toArray := by rw [← h]
  subst this
  rw [getElem!_pos _ _ (by simp)]
  rfl

/-! ## Combining -/

/-- The symbols of all trees of some nodes. -/
def symbolsOf (nodes : List Node) : List Nat := nodes.flatMap (·.shape.symbols)

/-- The symbols that have no father yet. -/
def singles (nodes : List Node) : List Nat := nodes.flatMap (·.shape.single)

theorem symbolsOf_perm {a b : List Node} (h : a.Perm b) : (symbolsOf a).Perm (symbolsOf b) := h.flatMap_right _

theorem singles_perm {a b : List Node} (h : a.Perm b) : (singles a).Perm (singles b) := h.flatMap_right _

/-- When two nodes are left at least, all of them become one tree with two sons, with all of their symbols, and `sorted` has each of these in the end. -/
theorem combineAll_spec : ∀ (fuel : Nat) (heap : Array Node) (sorted : List Nat), 2 ≤ heap.size → heap.size ≤ fuel + 1 →
    ∃ n m, (combineAll fuel heap sorted).1 = .father n m ∧ (Shape.father n m).symbols.Perm (symbolsOf heap.toList) ∧
      (combineAll fuel heap sorted).2.Perm (singles heap.toList ++ sorted)
  | 0, heap, _, h1, h2 => by omega
  | fuel + 1, heap, sorted, h1, h2 => by
    unfold combineAll
    rw [ite_eq_right (by omega)]
    -- The two nodes that are taken.
    have p1 := remove_perm (heap := heap) (by omega)
    generalize hr : (heap.set! 0 heap[heap.size - 1]!).pop = rest at *
    have size : rest.size = heap.size - 1 := by rw [← hr]; simp [Array.set!_eq_setIfInBounds]
    generalize heap[0]! = a at *
    dsimp only
    have p2 := downHeap_perm heap.size 0 rest
    have size2 := downHeap_size heap.size 0 rest
    generalize downHeap heap.size 0 rest = two at *
    -- What is left when the second one has given its place to the father.
    obtain ⟨b, others, ht⟩ : ∃ b others, two.toList = b :: others := by
      cases ht : two.toList with
      | nil =>
        have : two.size = 0 := by simpa using congrArg List.length ht
        omega
      | cons b others => exact ⟨b, others, rfl⟩
    have hb : two[0]! = b := first_of ht
    rw [hb]
    have set : ∀ father : Node, (two.set! 0 father).toList = father :: others := fun father => by
      rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, ht]; rfl
    have p3 : (a :: b :: others).Perm heap.toList := by rw [← ht]; exact (p2.cons a).trans p1
    generalize hf : ({ shape := .father a.shape b.shape, freq := a.freq + b.freq, depth := max a.depth b.depth + 1 } : Node) = father
    have fs : father.shape = .father a.shape b.shape := by rw [← hf]
    have p4 := downHeap_perm two.size 0 (two.set! 0 father)
    rw [set] at p4
    have size4 : (downHeap two.size 0 (two.set! 0 father)).size = heap.size - 1 := by
      rw [downHeap_size, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; omega
    generalize downHeap two.size 0 (two.set! 0 father) = next at *
    have all : (symbolsOf next.toList).Perm (symbolsOf heap.toList) := by
      refine (symbolsOf_perm p4).trans (.trans ?_ (symbolsOf_perm p3))
      unfold symbolsOf
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, fs, Shape.symbols, List.append_assoc]
    have single : ∀ s, (singles next.toList ++ (b.shape.single ++ a.shape.single ++ s)).Perm (singles heap.toList ++ s) := fun s => by
      have h1 := singles_perm p4
      have h2 := singles_perm p3
      unfold singles at *
      rw [List.flatMap_cons, fs] at h1
      rw [List.flatMap_cons, List.flatMap_cons] at h2
      refine (h1.append_right _).trans (.trans ?_ (h2.append_right _))
      rw [show (Shape.father a.shape b.shape).single = [] from rfl]
      refine List.perm_iff_count.2 fun x => ?_
      simp only [List.count_append, List.count_nil]
      omega
    by_cases last : heap.size = 2
    · -- One node is left: the father.
      have none : others = [] := by
        have := congrArg List.length ht
        have : others.length = 0 := by simp at this; omega
        exact List.length_eq_zero_iff.1 this
      subst none
      have only : next.toList = [father] := List.perm_singleton.1 p4
      have result : combineAll fuel next (b.shape.single ++ a.shape.single ++ sorted) = (father.shape, b.shape.single ++ a.shape.single ++ sorted) := by
        cases fuel with
        | zero => rw [combineAll, first_of only]
        | succ fuel => rw [combineAll, ite_eq_left (by omega), first_of only]
      rw [result, fs]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · refine .trans ?_ all
        rw [only]
        unfold symbolsOf
        rw [List.flatMap_singleton, fs]
      · have := single sorted
        rw [only] at this
        unfold singles at this
        rw [List.flatMap_singleton, fs] at this
        exact this
    · obtain ⟨n, m, h3, h4, h5⟩ := combineAll_spec fuel next (b.shape.single ++ a.shape.single ++ sorted) (by omega) (by omega)
      exact ⟨n, m, h3, h4.trans all, h5.trans (single sorted)⟩

/-! ## Two symbols at least -/

/-- What `forced` adds to the symbols that come up: with them there are two at least, none comes twice, and none is above the last one. -/
theorem forced_spec {elems : Nat} (h3 : 3 ≤ elems) {used : List Nat} (hs : used.Pairwise (· < ·)) (hu : ∀ n ∈ used, n < elems) :
    ∃ more last, forced 2 used.getLast? used.length = (more, some last) ∧ (used ++ more).Nodup ∧ 2 ≤ (used ++ more).length ∧
      (∀ n ∈ used ++ more, n ≤ last) ∧ last < elems := by
  match used, hs, hu with
  | [], _, _ => exact ⟨[0, 1], 1, rfl, by decide, by decide, by decide, by omega⟩
  | [u], _, hu =>
    have hu := hu u (List.mem_singleton.2 rfl)
    by_cases h : u < 2
    · refine ⟨[u + 1], u + 1, ?_, by simp, by simp, by simp, by omega⟩
      simp [forced, h]
    · refine ⟨[0], u, ?_, by simp; omega, by simp, by simp, hu⟩
      simp [forced, h]
  | a :: b :: rest, hs, hu =>
    have last : (a :: b :: rest).getLast? = some ((a :: b :: rest).getLast nofun) := List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
    refine ⟨[], (a :: b :: rest).getLast nofun, ?_, ?_, by simp, ?_, hu _ (List.getLast_mem _)⟩
    · rw [last]; simp [forced]
    · rw [List.append_nil]; exact hs.imp (fun h => Nat.ne_of_lt h)
    · rw [List.append_nil]
      intro n hn
      have := List.dropLast_concat_getLast (l := a :: b :: rest) nofun
      rw [← this] at hn hs
      rcases List.mem_append.1 hn with hn | hn
      · exact Nat.le_of_lt ((List.pairwise_append.1 hs).2.2 n hn _ (List.mem_singleton.2 rfl))
      · rw [List.mem_singleton.1 hn]; exact Nat.le_refl _

/-! ## The lengths in their places -/

theorem kraft_set (most : Nat) {v : Nat} (hv : 1 ≤ v) : ∀ (lengths : List Nat) (i : Nat), i < lengths.length → lengths.getD i 0 = 0 →
    kraft most (lengths.set i v) = kraft most lengths + 2 ^ (most - v)
  | [], _, h, _ => absurd h (Nat.not_lt_zero _)
  | l :: lengths, 0, _, h => by
    have : l = 0 := by simpa using h
    subst this
    simp only [kraft, List.set_cons_zero, List.map_cons, List.sum_cons, ite_true]
    rw [ite_eq_right (by omega)]
    omega
  | l :: lengths, i + 1, h, h0 => by
    have := kraft_set most hv lengths i (by simpa using h) (by simpa using h0)
    simp only [kraft, List.set_cons_succ, List.map_cons, List.sum_cons] at *
    omega

theorem kraft_replicate (most n : Nat) : kraft most (List.replicate n 0) = 0 := by
  simp [kraft]

/-- The lengths of some symbols, put where the symbols are. -/
def place (leaves : List (Nat × Nat)) (lengths : Array Nat) : Array Nat := leaves.foldl (fun lengths leaf => lengths.set! leaf.1 leaf.2) lengths

theorem place_spec {most : Nat} : ∀ (leaves : List (Nat × Nat)) (lengths : Array Nat), (leaves.map (·.1)).Nodup →
    (∀ leaf : Nat × Nat, leaf ∈ leaves → leaf.1 < lengths.size ∧ lengths[leaf.1]! = 0 ∧ 1 ≤ leaf.2) →
    (place leaves lengths).size = lengths.size ∧ (∀ leaf : Nat × Nat, leaf ∈ leaves → (place leaves lengths)[leaf.1]! = leaf.2) ∧
      (∀ n, n ∉ leaves.map (·.1) → (place leaves lengths)[n]! = lengths[n]!) ∧
      kraft most (place leaves lengths).toList = kraft most lengths.toList + sumOf most leaves
  | [], _, _, _ => ⟨rfl, nofun, fun _ _ => rfl, rfl⟩
  | leaf :: leaves, lengths, hn, h => by
    have ⟨h1, h2, h3⟩ := h leaf (List.mem_cons_self ..)
    rw [List.map_cons, List.nodup_cons] at hn
    have get (n : Nat) : (lengths.set! leaf.1 leaf.2 : Array Nat)[n]! = if n = leaf.1 then leaf.2 else lengths[n]! := by
      rw [Array.set!_eq_setIfInBounds]
      by_cases hs : n < lengths.size
      · rw [getElem!_pos (lengths.setIfInBounds leaf.1 leaf.2) n (by simpa using hs), getElem!_pos lengths n hs, Array.getElem_setIfInBounds (by simpa using hs)]
        by_cases he : leaf.1 = n
        · simp [he]
        · simp [he, Ne.symm he]
      · rw [getElem!_neg (lengths.setIfInBounds leaf.1 leaf.2) n (by simpa using hs), getElem!_neg lengths n hs, ite_eq_right (by omega)]
    have size : (lengths.set! leaf.1 leaf.2).size = lengths.size := by simp [Array.set!_eq_setIfInBounds]
    have ⟨p1, p2, p3, p4⟩ := place_spec (most := most) leaves (lengths.set! leaf.1 leaf.2) hn.2 fun l hl => by
      have ⟨a, b, c⟩ := h l (List.mem_cons_of_mem _ hl)
      have : l.1 ≠ leaf.1 := fun e => hn.1 (e ▸ List.mem_map_of_mem hl)
      exact ⟨by rw [size]; exact a, by rw [get, ite_eq_right this]; exact b, c⟩
    refine ⟨p1.trans size, fun l hl => ?_, fun n hn' => ?_, ?_⟩
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact (p3 _ hn.1).trans (by rw [get, ite_eq_left rfl])
      · exact p2 l hl
    · rw [List.map_cons, List.mem_cons, not_or] at hn'
      exact (p3 n hn'.2).trans (by rw [get, ite_eq_right hn'.1])
    · refine p4.trans ?_
      have zero : lengths.toList.getD leaf.1 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getElem?_eq_getElem h1, ← getElem!_pos lengths _ h1, h2]; rfl
      rw [show (lengths.set! leaf.1 leaf.2).toList = lengths.toList.set leaf.1 leaf.2 by simp [Array.set!_eq_setIfInBounds],
        kraft_set most h3 _ _ (by simpa using h1) zero]
      simp only [sumOf, List.map_cons, List.sum_cons]
      omega

/-- spec 062 FR17: `build_tree` gives a complete code, whose lengths are at most as many bits as the alphabet allows, in which every symbol that comes up has one. The last symbol of all lengths is the last one that has any, so there are no more
of them than symbols, and as many as the last symbol that comes up needs. -/
theorem buildTree_spec {d : Description} (h3 : 3 ≤ d.elems) (hm : 1 ≤ d.maxLength) (he : d.elems ≤ 2 ^ d.maxLength) (freq : Array Nat) :
    (∀ l ∈ buildTree d freq, l ≤ d.maxLength) ∧ kraft d.maxLength (buildTree d freq) = 2 ^ d.maxLength ∧ 1 ≤ (buildTree d freq).length ∧
      (buildTree d freq).length ≤ d.elems ∧
      ∀ n < d.elems, freq[n]! ≠ 0 → n < (buildTree d freq).length ∧ (buildTree d freq).getD n 0 ≠ 0 := by
  generalize hu : (List.range d.elems).filter (fun n => freq[n]! ≠ 0) = used
  have mem : ∀ n, n ∈ used ↔ n < d.elems ∧ freq[n]! ≠ 0 := fun n => by rw [← hu]; simp
  have sorted_used : used.Pairwise (· < ·) := by rw [← hu]; exact List.Pairwise.filter _ List.pairwise_lt_range
  obtain ⟨more, last, hf, f1, f2, f3, f4⟩ := forced_spec h3 sorted_used fun n hn => ((mem n).1 hn).1
  -- The nodes of the heap at first.
  generalize hn : (used.map (fun n => ({ shape := .symbol n, freq := freq[n]! } : Node)) ++ more.map fun n => { shape := .symbol n, freq := 1 }) = nodes
  have names : symbolsOf nodes = used ++ more ∧ singles nodes = used ++ more ∧ nodes.length = (used ++ more).length := by
    have all : ∀ (l : List Nat) (f : Nat → Nat), symbolsOf (l.map fun n => { shape := .symbol n, freq := f n }) = l ∧
        singles (l.map fun n => { shape := .symbol n, freq := f n }) = l := by
      intro l f
      unfold symbolsOf singles
      constructor <;> (rw [List.flatMap_map]; simp [Shape.symbols, Shape.single, List.flatMap_singleton'])
    have ⟨a1, a2⟩ := all used (freq[·]!)
    have ⟨b1, b2⟩ := all more fun _ => 1
    rw [← hn]
    unfold symbolsOf singles at *
    refine ⟨by rw [List.flatMap_append, a1, b1], by rw [List.flatMap_append, a2, b2], by simp⟩
  have few : (used ++ more).length ≤ d.elems := by
    have := f1.length_le_of_subset (l₂ := List.range (last + 1)) fun n hn => List.mem_range.2 (Nat.lt_succ_of_le (f3 n hn))
    rw [List.length_range] at this
    omega
  generalize hh : (List.range (nodes.length / 2)).reverse.foldl (fun heap k => downHeap heap.size k heap) nodes.toArray = heap
  have hp : heap.toList.Perm nodes := by rw [← hh]; simpa using heap_perm (nodes.length / 2) nodes.toArray
  have size : heap.size = nodes.length := by simpa using hp.length_eq
  obtain ⟨n, m, c1, c2, c3⟩ := combineAll_spec heap.size heap [] (by omega) (by omega)
  rw [List.append_nil] at c3
  have s1 : (Shape.father n m).symbols.Perm (used ++ more) := by have := c2.trans (symbolsOf_perm hp); rwa [names.1] at this
  have s2 : (combineAll heap.size heap []).2.Perm (used ++ more) := by have := c3.trans (singles_perm hp); rwa [names.2.1] at this
  have ⟨l1, l2, l3⟩ := bitLengths_spec hm (s2.trans s1.symm) (by rw [s1.length_eq]; omega)
  have l1 := l1.trans s1
  have value : buildTree d freq = (place (bitLengths d.maxLength (.father n m) (combineAll heap.size heap []).2) (.replicate (last + 1) 0)).toList := by
    unfold buildTree
    dsimp only
    rw [hu, hf]
    dsimp only
    rw [hn, hh, c1]
    rfl
  generalize bitLengths d.maxLength (.father n m) (combineAll heap.size heap []).2 = leaves at *
  have ⟨p1, p2, p3, p4⟩ := place_spec (most := d.maxLength) leaves (.replicate (last + 1) 0) (l1.nodup_iff.2 f1) fun leaf hl => by
    have : leaf.1 ∈ used ++ more := l1.mem_iff.1 (List.mem_map_of_mem hl)
    exact ⟨by rw [Array.size_replicate]; exact Nat.lt_succ_of_le (f3 _ this), getElem!_replicate _ _, (l2 leaf hl).1⟩
  rw [Array.size_replicate] at p1
  rw [Array.toList_replicate, kraft_replicate, Nat.zero_add, l3] at p4
  generalize place leaves (.replicate (last + 1) 0) = lengths at *
  have at_ (n : Nat) (h : n < lengths.size) : lengths.toList.getD n 0 = lengths[n]! := by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getElem?_eq_getElem h, getElem!_pos lengths _ h]; rfl
  have either (n : Nat) (h : n < lengths.size) : (∃ leaf ∈ leaves, leaf.1 = n ∧ lengths[n]! = leaf.2) ∨ lengths[n]! = 0 := by
    by_cases hn : n ∈ leaves.map (·.1)
    · obtain ⟨leaf, hl, rfl⟩ := List.mem_map.1 hn
      exact .inl ⟨leaf, hl, rfl, p2 leaf hl⟩
    · exact .inr ((p3 n hn).trans (getElem!_replicate _ _))
  rw [value]
  refine ⟨fun l hl => ?_, p4, by rw [Array.length_toList]; omega, by rw [Array.length_toList]; omega, fun s hs h0 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi' : i < lengths.size := by simpa using hi
    rw [Array.getElem_toList, ← getElem!_pos lengths i hi']
    rcases either i hi' with ⟨leaf, hl, _, h⟩ | h
    · rw [h]; exact (l2 leaf hl).2
    · rw [h]; exact Nat.zero_le _
  · have hu : s ∈ used := (mem s).2 ⟨hs, h0⟩
    have hs' : s < lengths.size := by have := f3 s (List.mem_append_left _ hu); omega
    refine ⟨by simpa using hs', ?_⟩
    rw [at_ s hs']
    have : s ∈ leaves.map (·.1) := l1.mem_iff.2 (List.mem_append_left _ hu)
    obtain ⟨leaf, hl, rfl⟩ := List.mem_map.1 this
    rw [p2 leaf hl]
    have := (l2 leaf hl).1
    omega

end Compression.Encoders.Zlib
