import Compression.Encoders.Brotli.GrowLaws

/-!
# The plan of a meta-block says what its commands need

Which symbols share a code is chosen by what they would cost, and nothing here is about that. Whatever is chosen, the blocks of each category have all of its symbols, each type and each code comes up, and a code has every symbol that is
written by it.
-/

namespace Compression.Encoders.Brotli

/-! ## Loops with an invariant -/

/-- What holds behind a round that goes on. -/
def Yields {β : Type} (P : β → Prop) : ForInStep β → Prop
  | .yield b => P b
  | .done _ => False

theorem forIn_list_invariant {α β : Type} {P : Nat → β → Prop} {f : α → β → Id (ForInStep β)} : ∀ (l : List α) (i : Nat) (b : β), P i b →
    (∀ k (h : k < l.length), ∀ b, P (i + k) b → Yields (P (i + k + 1)) (f l[k] b).run) → P (i + l.length) (forIn (m := Id) l b f).run
  | [], _, _, hb, _ => hb
  | a :: l, i, b, hb, h => by
    have step := h 0 (Nat.succ_pos _) b hb
    rw [List.forIn_cons]
    show P _ (Id.run (match (f a b).run with | .done b => pure b | .yield b => forIn l b f))
    have step : Yields (P (i + 1)) (f a b).run := step
    cases hf : (f a b).run with
    | done b' => rw [hf] at step; exact step.elim
    | yield b' =>
      rw [hf] at step
      have := forIn_list_invariant (P := P) (f := f) l (i + 1) b' step fun k hk b hb => by
        have := h (k + 1) (Nat.succ_lt_succ hk) b (by rwa [show i + (k + 1) = i + 1 + k by omega])
        rwa [show i + (k + 1) + 1 = i + 1 + k + 1 by omega] at this
      rwa [List.length_cons, show i + (l.length + 1) = i + 1 + l.length by omega]

/-- `for i in [first:last] do` without a `break`: what holds of `first` and goes over from each number to the next holds of `last`. -/
theorem forIn_range_invariant {β : Type} (P : Nat → β → Prop) {first last : Nat} {f : Nat → β → Id (ForInStep β)} {b : β} (hl : first ≤ last) (hb : P first b)
    (h : ∀ i, first ≤ i → i < last → ∀ b, P i b → Yields (P (i + 1)) (f i b).run) : P last (forIn (m := Id) [first:last] b f).run := by
  have size : ([first:last] : Std.Legacy.Range).size = last - first := by simp [Std.Legacy.Range.size]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', size]
  have := forIn_list_invariant (P := P) (f := f) (List.range' first (last - first) 1) first b hb fun k hk b hb => by
    rw [List.length_range'] at hk
    rw [List.getElem_range', Nat.one_mul]
    exact h _ (by omega) (by omega) b hb
  rwa [List.length_range', Nat.add_sub_cancel' hl] at this

/-! ## Blocks -/

/-- spec 062 FR17: the runs of some bytes have all of them, and none is empty. -/
theorem runs_spec (ids : ByteArray) : (runs ids).toList.sum = ids.size ∧ ∀ l ∈ (runs ids).toList, 1 ≤ l := by
  unfold runs
  have := forIn_range_invariant (fun i (s : Array Nat × Nat) => s.1.toList.sum + s.2 = i ∧ (i = ids.size → s.2 = 0) ∧ ∀ l ∈ s.1.toList, 1 ≤ l) (first := 0) (last := ids.size)
    (f := fun i (s : Array Nat × Nat) => if (decide (i + 1 = ids.size) || decide (ids[i]! ≠ ids[i + 1]!)) = true then pure (.yield (s.1.push (s.2 + 1), 0)) else pure (.yield (s.1, s.2 + 1)))
    (b := (#[], 0)) (Nat.zero_le _) ⟨rfl, fun _ => rfl, fun l hl => absurd hl List.not_mem_nil⟩ fun i _ hi s hs => by
      obtain ⟨a, b, c⟩ := hs
      split
      · refine ⟨?_, fun _ => rfl, fun l hl => ?_⟩
        · rw [Array.toList_push, List.sum_append]; show _ + (s.2 + 1 + 0) + 0 = i + 1; omega
        · rw [Array.toList_push] at hl
          rcases List.mem_append.1 hl with hl | hl
          · exact c l hl
          · rw [List.mem_singleton] at hl; omega
      · next hc =>
        rw [Bool.or_eq_true, decide_eq_true_eq] at hc
        exact ⟨by show s.1.toList.sum + (s.2 + 1) = i + 1; omega, fun h => absurd (.inl h) hc, c⟩
  have last (s : Array Nat × Nat) (h : s.1.toList.sum + s.2 = ids.size ∧ (ids.size = ids.size → s.2 = 0) ∧ ∀ l ∈ s.1.toList, 1 ≤ l) : s.1.toList.sum = ids.size ∧ ∀ l ∈ s.1.toList, 1 ≤ l :=
    ⟨by have := h.1; have := h.2.1 rfl; omega, h.2.2⟩
  exact last _ this

/-! ## The types of blocks -/

/-- spec 062 FR17: `BrotliHistogramReindex`: some numbers in the order in which they come up first. Each number below how many there are comes up, each stands for what was there, and the first one is 0. -/
theorem reindex_spec {symbols : Array Nat} {size : Nat} (h : ∀ s ∈ symbols.toList, s < size) : (reindex symbols size).1.size = symbols.size ∧
    (∀ i < symbols.size, (reindex symbols size).1[i]! < (reindex symbols size).2.size ∧ (reindex symbols size).2[(reindex symbols size).1[i]!]! = symbols[i]!) ∧
    (∀ n < (reindex symbols size).2.size, n ∈ (reindex symbols size).1.toList) ∧ (0 < symbols.size → (reindex symbols size).1[0]! = 0) := by
  unfold reindex
  rw [← Array.foldl_toList]
  -- What the loop has behind some of them.
  have go : ∀ (todo done : List Nat) (s : Array (Option Nat) × Array Nat × Array Nat), (∀ s ∈ todo, s < size) → s.1.size = size → s.2.2.size = done.length →
      (∀ (i : Nat) (hi : i < done.length), s.2.2[i]! < s.2.1.size ∧ s.2.1[s.2.2[i]!]! = done[i]) → (∀ n < s.2.1.size, n ∈ s.2.2.toList) → (0 < done.length → s.2.2[0]! = 0) →
      (done = [] → s.2.1.size = 0) → (∀ v < size, ∀ n, s.1[v]! = some n → n < s.2.1.size ∧ s.2.1[n]! = v) →
      let r := todo.foldl (fun (x : Array (Option Nat) × Array Nat × Array Nat) s => match x with
        | (numbers, order, mapped) => match numbers[s]! with
          | some n => (numbers, order, mapped.push n)
          | none => (numbers.set! s (some order.size), order.push s, mapped.push order.size)) s
      r.2.2.size = (done ++ todo).length ∧ (∀ (i : Nat) (hi : i < (done ++ todo).length), r.2.2[i]! < r.2.1.size ∧ r.2.1[r.2.2[i]!]! = (done ++ todo)[i]) ∧
        (∀ n < r.2.1.size, n ∈ r.2.2.toList) ∧ (0 < (done ++ todo).length → r.2.2[0]! = 0) := by
    intro todo
    induction todo with
    | nil => intro done s _ _ a b c d _ _; rw [List.append_nil]; exact ⟨a, b, c, d⟩
    | cons v todo ih =>
      intro done s hl h1 h2 h3 h4 h5 h6 h7
      obtain ⟨numbers, order, mapped⟩ := s
      dsimp only at h1 h2 h3 h4 h5 h6 h7
      have hv := hl v (.head _)
      have next := ih (done ++ [v]) (match numbers[v]! with
          | some n => (numbers, order, mapped.push n)
          | none => (numbers.set! v (some order.size), order.push v, mapped.push order.size)) (fun s hs => hl s (.tail _ hs))
      rw [List.append_assoc, List.singleton_append] at next
      rw [List.foldl_cons]
      dsimp only
      refine next ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> clear next ih
      · split <;> simp [h1]
      · split <;> simp [h2]
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        cases hn : numbers[v]! with
        | some n =>
          have ⟨n1, n2⟩ := h7 v hv n hn
          dsimp only
          rw [getElem!_push]
          by_cases he : i = mapped.size
          · rw [ite_eq_left he]; subst he
            refine ⟨n1, ?_⟩
            rw [n2, List.getElem_append_right (by omega)]; simp [h2]
          · rw [ite_eq_right he, List.getElem_append_left (by omega)]; exact h3 i (by omega)
        | none =>
          dsimp only
          rw [getElem!_push, Array.size_push]
          by_cases he : i = mapped.size
          · rw [ite_eq_left he]; subst he
            refine ⟨Nat.lt_succ_self _, ?_⟩
            rw [getElem!_push, ite_eq_left rfl, List.getElem_append_right (by omega)]; simp [h2]
          · rw [ite_eq_right he, List.getElem_append_left (by omega)]
            have ⟨a, b⟩ := h3 i (by omega)
            exact ⟨by omega, by rw [getElem!_push, ite_eq_right (by omega)]; exact b⟩
      · intro n hn'
        cases hn : numbers[v]! with
        | some m => rw [hn] at hn'; dsimp only at hn' ⊢; rw [Array.toList_push]; exact List.mem_append_left _ (h4 n hn')
        | none =>
          rw [hn] at hn'
          dsimp only at hn' ⊢
          rw [Array.size_push] at hn'
          rw [Array.toList_push]
          by_cases he : n = order.size
          · subst he; simp
          · exact List.mem_append_left _ (h4 n (by omega))
      · intro _
        by_cases h0 : done = []
        · have o0 := h6 h0
          have m0 : mapped.size = 0 := by rw [h2, h0]; rfl
          cases hn : numbers[v]! with
          | some n => have := (h7 v hv n hn).1; omega
          | none => dsimp only; rw [getElem!_push, ite_eq_left m0.symm, o0]
        · have pos := List.length_pos_iff.2 h0
          have := h5 pos
          split <;> (dsimp only; rw [getElem!_push, ite_eq_right (by omega)]; exact this)
      · intro h; simp at h
      · intro w hw n hn'
        cases hn : numbers[v]! with
        | some m => rw [hn] at hn'; exact h7 w hw n hn'
        | none =>
          rw [hn] at hn'
          dsimp only at hn' ⊢
          rw [Array.size_push, getElem!_push]
          have set : (numbers.set! v (some order.size))[w]! = if v = w then some order.size else numbers[w]! := by
            by_cases he : v = w
            · subst he
              rw [ite_eq_left rfl, Array.set!_eq_setIfInBounds, getElem!_pos _ _ (by rw [Array.size_setIfInBounds]; omega)]; simp
            · rw [ite_eq_right he]
              simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne he]
          rw [set] at hn'
          split at hn'
          · next he => cases hn'; subst he; rw [ite_eq_left rfl]; exact ⟨Nat.lt_succ_self _, rfl⟩
          · have ⟨a, b⟩ := h7 w hw n hn'
            rw [ite_eq_right (by omega)]
            exact ⟨by omega, b⟩
  have all := go symbols.toList [] (Array.replicate size none, #[], #[]) h (by simp) rfl (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun n hn => absurd hn (Nat.not_lt_zero n))
    (fun h => absurd h (Nat.not_lt_zero 0)) (fun _ => rfl) fun v hv n hn => by
      exfalso
      dsimp only at hn
      rw [getElem!_pos _ v (by simpa using hv), Array.getElem_replicate] at hn; cases hn
  rw [List.nil_append] at all
  generalize symbols.toList.foldl _ (Array.replicate size none, #[], #[]) = r at all ⊢
  obtain ⟨_, order, mapped⟩ := r
  obtain ⟨a, b, c, d⟩ := all
  refine ⟨by simpa using a, fun i hi => ?_, c, fun h0 => d (by simpa using h0)⟩
  have := b i (by simpa using hi)
  rw [getElem!_pos symbols i hi]
  simpa using this

/-! ## Blocks that stand side by side -/

/-- No block has the type of the one before it. -/
def Apart : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.1 ≠ b.1 ∧ Apart (b :: rest)

theorem le_sum {n : Nat} : ∀ {l : List Nat}, n ∈ l → n ≤ l.sum
  | _ :: l, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_sum h; omega

/-- spec 062 FR17: blocks of the same type that stand side by side become one: no two that are left have the same type, and all of their symbols stay. -/
theorem joinSame_spec {types : Nat} : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p.1 < types ∧ 1 ≤ p.2) → ((clusterBlocks.joinSame l).map (·.2)).sum = (l.map (·.2)).sum ∧
    (∀ t, t ∈ (clusterBlocks.joinSame l).map (·.1) ↔ t ∈ l.map (·.1)) ∧ (∀ p ∈ clusterBlocks.joinSame l, p.1 < types ∧ 1 ≤ p.2) ∧
    (clusterBlocks.joinSame l).head?.map (·.1) = l.head?.map (·.1) ∧ Apart (clusterBlocks.joinSame l)
  | [], _ => ⟨rfl, fun _ => Iff.rfl, fun p hp => absurd hp List.not_mem_nil, rfl, trivial⟩
  | (type, length) :: l, h => by
    have ⟨a, b, c, d, e⟩ := joinSame_spec l fun p hp => h p (.tail _ hp)
    have own := h (type, length) (.head _)
    unfold clusterBlocks.joinSame
    split
    · next other more after hr =>
      rw [hr] at a b c d e
      split
      · next he =>
        subst he
        refine ⟨?_, fun t => ?_, ?_, rfl, ?_⟩
        · simp only [List.map_cons, List.sum_cons] at a ⊢; omega
        · have := b t
          simp only [List.map_cons, List.mem_cons] at this ⊢
          rw [← this]
          constructor
          · rintro (rfl | h)
            · exact .inl rfl
            · exact .inr (.inr h)
          · rintro (rfl | rfl | h)
            · exact .inl rfl
            · exact .inl rfl
            · exact .inr h
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · have := c (other, more) (.head _); exact ⟨own.1, by dsimp only at own ⊢; omega⟩
          · exact c p (.tail _ hp)
        · cases after with
          | nil => trivial
          | cons q after => exact e
      · next he =>
        refine ⟨?_, fun t => ?_, ?_, rfl, ?_⟩
        · simp only [List.map_cons, List.sum_cons] at a ⊢; omega
        · have := b t
          simp only [List.map_cons, List.mem_cons] at this ⊢
          rw [this]
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact own
          · exact c p hp
        · exact ⟨fun h => he h.symm, e⟩
    · next hr =>
      rw [hr] at a b c
      refine ⟨?_, fun t => ?_, ?_, rfl, trivial⟩
      · simp only [List.map_nil, List.sum_nil] at a
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      · have := b t
        simp only [List.map_nil] at this
        simp only [List.map_cons, List.map_nil, List.mem_cons]
        rw [← this]
      · intro p hp
        rw [List.mem_singleton] at hp
        subst hp; exact own

theorem follow_of_chain {types : Nat} : ∀ (l : List (Nat × Nat)) (last length : Nat), (∀ p ∈ l, p.1 < types ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 ^ 24) →
    Apart ((last, length) :: l) → Follow types last l
  | [], _, _, _, _ => trivial
  | (type, more) :: l, last, length, h, hc => by
    have own := h (type, more) (.head _)
    exact ⟨own.1, Ne.symm hc.1, own.2.1, own.2.2, follow_of_chain l type more (fun p hp => h p (.tail _ hp)) hc.2⟩

/-- spec 062 FR17: what `ClusterBlocks` makes of some blocks with their types is right for a header. -/
theorem blocks_right {symbols lengths : Array Nat} {n total : Nat} (hs : symbols.size = lengths.size) (h0 : 0 < symbols.size) (hn : ∀ s ∈ symbols.toList, s < n) (hl : ∀ l ∈ lengths.toList, 1 ≤ l)
    (ht : lengths.toList.sum = total) (hm : total ≤ 2 ^ 24) :
    ({ types := (reindex symbols n).2.size, blocks := clusterBlocks.joinSame ((reindex symbols n).1.toList.zip lengths.toList) } : Blocks).Right total := by
  have ⟨r1, r2, r3, r4⟩ := reindex_spec hn
  generalize reindex symbols n = r at *
  obtain ⟨types, order⟩ := r
  dsimp only at r1 r2 r3 r4 ⊢
  have len : types.toList.length = lengths.toList.length := by rw [Array.length_toList, Array.length_toList]; omega
  have firsts : (types.toList.zip lengths.toList).map (·.1) = types.toList := List.map_fst_zip (Nat.le_of_eq len)
  have seconds : (types.toList.zip lengths.toList).map (·.2) = lengths.toList := List.map_snd_zip (Nat.le_of_eq len.symm)
  have inside : ∀ p ∈ types.toList.zip lengths.toList, p.1 < order.size ∧ 1 ≤ p.2 := fun p hp => by
    refine ⟨?_, hl p.2 (by rw [← seconds]; exact List.mem_map_of_mem hp)⟩
    have : p.1 ∈ types.toList := by rw [← firsts]; exact List.mem_map_of_mem hp
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem this
    have := (r2 i (by rw [Array.length_toList] at hi; omega)).1
    rw [getElem!_pos types i (by simpa using hi)] at this
    rw [← e]; simpa using this
  have ⟨a, b, c, d, e⟩ := joinSame_spec (types := order.size) _ inside
  rw [firsts] at b
  rw [seconds, ht] at a
  have head : ((types.toList.zip lengths.toList).head?.map (·.1)) = some 0 := by
    have : (types.toList.zip lengths.toList).head?.map (·.1) = ((types.toList.zip lengths.toList).map (·.1)).head? := by rw [List.head?_map]
    rw [this, firsts, List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [Array.length_toList]; omega)]
    have := r4 h0
    rw [getElem!_pos types 0 (by omega)] at this
    simpa using this
  rw [head] at d
  generalize clusterBlocks.joinSame (types.toList.zip lengths.toList) = l at *
  have each : ∀ p ∈ l, p.2 ≤ 2 ^ 24 := fun p hp => by
    have : p.2 ≤ (l.map (·.2)).sum := le_sum (List.mem_map_of_mem hp)
    omega
  cases l with
  | nil => cases d
  | cons q l =>
    obtain ⟨type, length⟩ := q
    have zero : type = 0 := by simpa using d
    subst zero
    have order1 : 1 ≤ order.size := by have := (c (0, length) (.head _)).1; omega
    refine { some_ := order1, one := fun h1 => .inr ?_, several := fun _ => ?_ }
    · -- With one type all blocks are one.
      have h1 : order.size = 1 := h1
      cases l with
      | nil => simp at a; rw [a]
      | cons q l =>
        exfalso
        have := (c q (.tail _ (.head _))).1
        exact e.1 (by show 0 = q.1; omega)
    · refine ⟨length, l, rfl, (c _ (.head _)).2, each _ (.head _), follow_of_chain l 0 length (fun p hp => ?_) e, fun i i0 hi => ?_, by simpa using a⟩
      · have := c p (.tail _ hp); exact ⟨this.1, this.2, each p (.tail _ hp)⟩
      · have := (b i).2 (r3 i hi)
        rw [List.map_cons] at this
        rcases List.mem_cons.1 this with h | h
        · omega
        · exact h

/-! ## Clusters -/

/-- Pairs name two clusters that are there, the first one the smaller. -/
def PairRight (clusters : Array Nat) (p : Pair) : Prop := p.first ∈ clusters ∧ p.second ∈ clusters ∧ p.first < p.second

theorem compareAndPush_right {out : Array Histogram} {sizes clusters : Array Nat} {a b most : Nat} {pairs : Array Pair} (ha : a ∈ clusters) (hb : b ∈ clusters) (h : ∀ p ∈ pairs, PairRight clusters p) :
    ∀ p ∈ compareAndPush out sizes a b most pairs, PairRight clusters p := by
  unfold compareAndPush
  split
  · exact h
  · next hab =>
    dsimp only
    have own (combined more : Float) : PairRight clusters { first := min a b, second := max a b, combined, more } := by
      unfold PairRight
      dsimp only
      rcases Nat.le_total a b with h | h
      · rw [Nat.min_eq_left h, Nat.max_eq_right h]; exact ⟨ha, hb, by omega⟩
      · rw [Nat.min_eq_right h, Nat.max_eq_left h]; exact ⟨hb, ha, by omega⟩
    split
    · exact h
    · next cost _ =>
      generalize hq : ({ first := min a b, second := max a b, combined := cost, more := half * clusterCost sizes[min a b]! sizes[max a b]! - out[min a b]!.cost - out[max a b]!.cost + cost } : Pair) = q
      have own : PairRight clusters q := by rw [← hq]; exact own _ _
      split
      · next front he =>
        have isFront : front ∈ pairs := by
          rw [Array.getElem?_eq_some_iff] at he
          obtain ⟨hi, e⟩ := he
          rw [← e]; exact Array.getElem_mem hi
        split
        · intro p hp
          rw [Array.set!_eq_setIfInBounds] at hp
          rcases Array.mem_or_eq_of_mem_setIfInBounds hp with hp | he
          · split at hp
            · rcases Array.mem_push.1 hp with hp | he
              · exact h p hp
              · rw [he]; exact h _ isFront
            · exact h p hp
          · rw [he]; exact own
        · split
          · intro p hp
            rcases Array.mem_push.1 hp with hp | he
            · exact h p hp
            · rw [he]; exact own
          · exact h
      · split
        · intro p hp
          have : p = q := by simpa using hp
          rw [this]; exact own
        · intro p hp; exact absurd hp (Array.not_mem_empty p)

/-- What is left without the pairs of two clusters are pairs that were there and name none of the two. -/
theorem without_right {pairs : Array Pair} {a b : Nat} : ∀ p ∈ without pairs a b, p ∈ pairs ∧ p.first ≠ b ∧ p.second ≠ b := by
  -- What the loop keeps: each kept pair is a good one, and so is the front, once something is kept.
  have keeps : ∀ (l : List Pair) (s : Pair × Array Pair), (∀ p ∈ l, p ∈ pairs) → (∀ p ∈ s.2, p ∈ pairs ∧ p.first ≠ b ∧ p.second ≠ b) →
      (s.2.size ≠ 0 → s.1 ∈ pairs ∧ s.1.first ≠ b ∧ s.1.second ≠ b) → ∀ p ∈ (forIn (m := Id) l s fun p s =>
        if (decide (p.first = a) || decide (p.second = a) || decide (p.first = b) || decide (p.second = b)) = true then pure (ForInStep.yield (s.1, s.2))
        else if s.1.isLess p = true then
          if s.2.isEmpty = true then pure (ForInStep.yield (p, #[p])) else pure (ForInStep.yield (p, (s.2.push s.1).set! 0 p))
        else if (s.2.push p).size = 1 then pure (ForInStep.yield (p, s.2.push p)) else pure (ForInStep.yield (s.1, s.2.push p))).run.2,
        p ∈ pairs ∧ p.first ≠ b ∧ p.second ≠ b := by
    intro l
    induction l with
    | nil => intro s _ h _; exact h
    | cons p l ih =>
      intro s hl h hf
      rw [List.forIn_cons]
      have rest := fun q hq => hl q (.tail _ hq)
      split
      · exact ih (s.1, s.2) rest h hf
      · next hc =>
        have good : p ∈ pairs ∧ p.first ≠ b ∧ p.second ≠ b := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
          exact ⟨hl p (.head _), hc.1.2, hc.2⟩
        have pushed : ∀ q ∈ s.2.push p, q ∈ pairs ∧ q.first ≠ b ∧ q.second ≠ b := fun q hq => by
          rcases Array.mem_push.1 hq with hq | he
          · exact h q hq
          · rw [he]; exact good
        split
        · split
          · exact ih (p, #[p]) rest (fun q hq => by have : q = p := by { simpa using hq }; rw [this]; exact good) fun _ => good
          · next he =>
            have full : s.2.size ≠ 0 := fun h0 => he (by rw [Array.isEmpty_iff_size_eq_zero]; exact h0)
            refine ih (p, (s.2.push s.1).set! 0 p) rest (fun q hq => ?_) fun _ => good
            rw [Array.set!_eq_setIfInBounds] at hq
            rcases Array.mem_or_eq_of_mem_setIfInBounds hq with hq | he
            · rcases Array.mem_push.1 hq with hq | he
              · exact h q hq
              · rw [he]; exact hf full
            · rw [he]; exact good
        · split
          · exact ih (p, s.2.push p) rest pushed fun _ => good
          · next hs =>
            refine ih (s.1, s.2.push p) rest pushed fun _ => hf fun h0 => hs ?_
            rw [Array.size_push, h0]
  have all := keeps pairs.toList (pairs[0]!, #[]) (fun p hp => by simpa using hp) (fun p hp => absurd hp (Array.not_mem_empty p)) fun h => absurd rfl h
  rw [Array.forIn_toList] at all
  unfold without
  exact all

/-- What the loop of unions keeps: a symbol whose cluster is there has one that is there, and no cluster is new. -/
structure Joined (c c' : Clusters) : Prop where
  size : c'.symbols.size = c.symbols.size
  out : c'.out.size = c.out.size
  symbols : ∀ i < c.symbols.size, c.symbols[i]! ∈ c.clusters → c'.symbols[i]! ∈ c'.clusters
  others : ∀ i < c.symbols.size, c.symbols[i]! ∉ c.clusters → c'.symbols[i]! = c.symbols[i]!
  clusters : ∀ k ∈ c'.clusters, k ∈ c.clusters

theorem Joined.refl (c : Clusters) : Joined c c := ⟨rfl, rfl, fun _ _ h => h, fun _ _ _ => rfl, fun _ h => h⟩

theorem Joined.trans {a b c : Clusters} (h : Joined a b) (h' : Joined b c) : Joined a c where
  size := h'.size.trans h.size
  out := h'.out.trans h.out
  symbols := fun i hi hs => h'.symbols i (by rw [h.size]; exact hi) (h.symbols i hi hs)
  others := fun i hi hs => by
    have same := h.others i hi hs
    exact (h'.others i (by rw [h.size]; exact hi) (by rw [same]; exact fun hk => hs (h.clusters _ hk))).trans same
  clusters := fun k hk => h.clusters k (h'.clusters k hk)

theorem union_spec {c : Clusters} {p : Pair} (h1 : p.first ∈ c.clusters) (h2 : p.second ∈ c.clusters) (h3 : p.first < p.second) :
    Joined c (c.union p) ∧ ∀ k, k ∈ (c.union p).clusters ↔ k ∈ c.clusters ∧ k ≠ p.second := by
  have mem (k : Nat) : k ∈ (c.union p).clusters ↔ k ∈ c.clusters ∧ k ≠ p.second := by
    unfold Clusters.union
    dsimp only
    rw [Array.mem_filter]; simp
  have at_ (i : Nat) (hi : i < c.symbols.size) : (c.union p).symbols[i]! = if c.symbols[i]! = p.second then p.first else c.symbols[i]! := by
    unfold Clusters.union
    dsimp only
    rw [getElem!_pos _ i (by simpa using hi), getElem!_pos c.symbols i hi, Array.getElem_map]
  refine ⟨{ size := by simp [Clusters.union], out := by simp [Clusters.union], symbols := fun i hi hs => ?_, others := fun i hi hs => ?_, clusters := fun k hk => ((mem k).1 hk).1 }, mem⟩
  · rw [at_ i hi, mem]
    split
    · exact ⟨h1, by omega⟩
    · next hne => exact ⟨hs, hne⟩
  · rw [at_ i hi, ite_eq_right fun h => hs (by rw [h]; exact h2)]

theorem combineLoop_spec {most mostPairs : Nat} : ∀ (fuel : Nat) (isForced : Bool) (pairs : Array Pair) (c : Clusters), (∀ p ∈ pairs, PairRight c.clusters p) →
    Joined c (combineLoop most mostPairs fuel isForced pairs c)
  | 0, _, _, c, _ => .refl c
  | fuel + 1, isForced, pairs, c, h => by
    unfold combineLoop
    generalize (if isForced = true then most else 1) = limit
    split
    · exact .refl c
    · split
      · exact .refl c
      · next best hb =>
        generalize (if isForced = true then infinite else 0) = worst
        have isBest : best ∈ pairs := by
          rw [Array.getElem?_eq_some_iff] at hb
          obtain ⟨hi, e⟩ := hb
          rw [← e]; exact Array.getElem_mem hi
        have ⟨b1, b2, b3⟩ := h best isBest
        split
        · split
          · exact .refl c
          · exact combineLoop_spec fuel true pairs c h
        · have joined := union_spec b1 b2 b3
          have pairs1 : ∀ p ∈ without pairs best.first best.second, PairRight (c.union best).clusters p := fun p hp => by
            have ⟨a, b, c'⟩ := without_right p hp
            have ⟨d, e, f⟩ := h p a
            exact ⟨(joined.2 _).2 ⟨d, b⟩, (joined.2 _).2 ⟨e, c'⟩, f⟩
          refine joined.1.trans (combineLoop_spec fuel isForced _ (c.union best) ?_)
          rw [← Array.foldl_toList]
          exact foldl_keeps (P := fun pairs : Array Pair => ∀ p ∈ pairs, PairRight (c.union best).clusters p) pairs1 fun other ho pairs hp =>
            compareAndPush_right ((joined.2 _).2 ⟨b1, by omega⟩) (by simpa using ho) hp

theorem getElem!_mem {α : Type} [Inhabited α] {a : Array α} {i : Nat} (h : i < a.size) : a[i]! ∈ a := by rw [getElem!_pos a i h]; exact Array.getElem_mem h

/-- spec 062 FR17: `BrotliHistogramCombine`: what was in one of the clusters is in one that is left. -/
theorem combineHistograms_spec {most mostPairs : Nat} (c : Clusters) : Joined c (combineHistograms most mostPairs c) := by
  unfold combineHistograms
  refine combineLoop_spec _ false _ c ?_
  exact forIn_range_keeps (P := fun pairs : Array Pair => ∀ p ∈ pairs, PairRight c.clusters p) (fun p hp => absurd hp (Array.not_mem_empty p)) fun i _ hi pairs hp =>
    forIn_range_keeps (P := fun pairs : Array Pair => ∀ p ∈ pairs, PairRight c.clusters p) hp fun j _ hj pairs hp => compareAndPush_right (getElem!_mem hi) (getElem!_mem hj) hp

/-- The nearest cluster is one of them, or the one that was there before. -/
theorem nearest_mem {out : Array Histogram} {clusters : Array Nat} {h : Histogram} {own : Nat} (ho : own ∈ clusters) : nearest out clusters h own ∈ clusters := by
  unfold nearest
  rw [← Array.foldl_toList]
  refine foldl_keeps (P := fun s : Nat × Float => s.1 ∈ clusters) ho fun c hc s hs => ?_
  obtain ⟨best, cost⟩ := s
  dsimp only
  split
  · simpa using hc
  · exact hs

/-! ## Each symbol has a histogram -/

/-- spec 062 FR17: `FindBlocks` has a number for each symbol. -/
theorem findBlocks_size {s : Splitter} {data : Array Nat} {all : Array Histogram} (h0 : 0 < data.size) : (findBlocks s data all).size = data.size := by
  have back (signals : ByteArray) (width : Nat) : ∀ (i : Nat) (own : UInt8) (ids : ByteArray), i ≤ ids.size → (traceBack signals width i own ids).size = ids.size := by
    intro i
    induction i with
    | zero => intro own ids _; rfl
    | succ i ih =>
      intro own ids hi
      unfold traceBack
      dsimp only
      have same (v : UInt8) := size_setByte (b := ids) (i := i) (v := v) (by omega)
      rw [ih _ _ (by rw [same]; omega), same]
  have forward : (bestBlocks s data all).2.size = data.size := by
    -- One number is pushed in each round, whatever else it does.
    have loop (f : Nat → FloatArray × ByteArray × ByteArray → Id (ForInStep (FloatArray × ByteArray × ByteArray))) (b : FloatArray × ByteArray × ByteArray) (hb : b.2.2.size = 0)
        (hf : ∀ i r, Yields (fun r' => r'.2.2.size = r.2.2.size + 1) (f i r).run) : (forIn (m := Id) [0:data.size] b f).run.2.2.size = data.size := by
      refine forIn_range_invariant (fun i (r : FloatArray × ByteArray × ByteArray) => r.2.2.size = i) (Nat.zero_le _) hb fun i _ _ r hr => ?_
      have := hf i r
      cases he : (f i r).run with
      | done _ => rw [he] at this; exact this.elim
      | yield r' =>
        rw [he] at this
        show r'.2.2.size = i + 1
        rw [← hr]; exact this
    exact loop _ _ rfl fun i r => ByteArray.size_push ..
  unfold findBlocks
  split
  · show (ByteArray.mk (Array.replicate data.size 0)).data.size = _
    simp
  · dsimp only
    rw [back _ _ _ _ _ (by omega), forward]

theorem nearestOfAll_spec {c : Clusters} {own : Array Histogram} {count : Nat} (h0 : 0 < count) (hs : c.symbols.size = count) (h : ∀ i < count, c.symbols[i]! ∈ c.clusters) :
    (nearestOfAll c own count).size = count ∧ ∀ s ∈ (nearestOfAll c own count).toList, s ∈ c.clusters := by
  have go : ∀ n ≤ count, ∀ symbols : Array Nat, symbols = (List.range n).foldl (init := c.symbols)
      (fun symbols i => symbols.set! i (nearest c.out c.clusters own[i]! (if i = 0 then symbols[0]! else symbols[i - 1]!))) → symbols.size = count ∧ ∀ i < count, symbols[i]! ∈ c.clusters := by
    intro n
    induction n with
    | zero => intro _ symbols e; rw [e]; exact ⟨hs, h⟩
    | succ n ih =>
      intro hn symbols e
      rw [List.range_succ, List.foldl_append] at e
      have ⟨a, b⟩ := ih (by omega) _ rfl
      generalize (List.range n).foldl _ c.symbols = before at a b e
      have e : symbols = before.set! n (nearest c.out c.clusters own[n]! (if n = 0 then before[0]! else before[n - 1]!)) := e
      have near : nearest c.out c.clusters own[n]! (if n = 0 then before[0]! else before[n - 1]!) ∈ c.clusters := nearest_mem (by split <;> exact b _ (by omega))
      refine ⟨by rw [e, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, a], fun i hi => ?_⟩
      rw [e]
      by_cases hin : n = i
      · subst hin
        rw [Array.set!_eq_setIfInBounds, getElem!_pos _ _ (by rw [Array.size_setIfInBounds]; omega)]
        simpa using near
      · rw [show (before.set! n _)[i]! = before[i]! by simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hin]]
        exact b i hi
  have ⟨a, b⟩ := go count (Nat.le_refl _) _ rfl
  refine ⟨a, fun s hs => ?_⟩
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hs
  have hi' : i < (nearestOfAll c own count).size := by simpa using hi
  have a' : (nearestOfAll c own count).size = count := a
  have := b i (by omega)
  rw [← e]
  have e' : (nearestOfAll c own count)[i]! = (nearestOfAll c own count).toList[i] := by rw [getElem!_pos _ i hi']; simp
  rw [← e']; exact this

/-- spec 062 FR17: the first pass of `ClusterBlocks`: each block has a number of a cluster that is there. -/
theorem combined_spec {own : Array Histogram} : ∀ (n : Nat) (s : Array Histogram × Array Nat × Array Nat), s = (List.range n).foldl (clusterBlocks.combined own) (#[], #[], #[]) →
    s.2.2.size = min (64 * n) own.size ∧ ∀ v ∈ s.2.2.toList, v < s.1.size := by
  intro n
  induction n with
  | zero => intro s e; rw [e]; exact ⟨by simp, fun v hv => by simp at hv⟩
  | succ n ih =>
    intro s e
    rw [List.range_succ, List.foldl_append] at e
    have ⟨a, b⟩ := ih _ rfl
    generalize (List.range n).foldl _ (#[], #[], #[]) = before at a b e
    obtain ⟨all, sizes, symbols⟩ := before
    have e : s = clusterBlocks.combined own (all, sizes, symbols) n := e
    unfold clusterBlocks.combined at e
    dsimp only at a b e
    generalize hm : min 64 (own.size - 64 * n) = m at e
    have joined := combineHistograms_spec (most := 64) (mostPairs := 2048) { out := (own.extract (64 * n) (64 * n + m)).map (·.costed), sizes := .replicate m 1, symbols := .range m, clusters := .range m }
    generalize combineHistograms 64 2048 _ = c at joined e
    rw [e]
    dsimp only
    have size := joined.size
    dsimp only at size
    rw [Array.size_range] at size
    refine ⟨by rw [Array.size_append, Array.size_map, size, a]; omega, fun v hv => ?_⟩
    rw [Array.toList_append] at hv
    rw [Array.size_append, Array.size_map]
    rcases List.mem_append.1 hv with hv | hv
    · have := b v hv; omega
    · rw [Array.toList_map] at hv
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
      obtain ⟨i, hi, e'⟩ := List.getElem_of_mem hk
      have hi' : i < m := by rw [Array.length_toList] at hi; omega
      have inside := joined.symbols i (by dsimp only; rw [Array.size_range]; exact hi') (by dsimp only; rw [getElem!_pos _ i (by rw [Array.size_range]; exact hi')]; simp [hi'])
      rw [getElem!_pos c.symbols i (by omega)] at inside
      have isK : c.symbols[i]'(by omega) = k := by simpa using e'
      rw [isK] at inside
      have := Array.idxOf_lt_size_iff.2 inside
      omega

/-- spec 062 FR17: what `ClusterBlocks` gives is right for a header. -/
theorem clusterBlocks_right {s : Splitter} {data : Array Nat} {ids : ByteArray} (h0 : 0 < ids.size) (hm : ids.size ≤ 2 ^ 24) : (clusterBlocks s data ids).Right ids.size := by
  have ⟨r1, r2⟩ := runs_spec ids
  have some_ : 0 < (runs ids).size := by
    refine Nat.pos_of_ne_zero fun h => ?_
    have : (runs ids).toList = [] := by rw [Array.toList_eq_nil_iff]; exact Array.eq_empty_of_size_eq_zero h
    rw [this] at r1; simp at r1; omega
  have sizes : ∀ (l : List Nat) (pos : Nat) (own : Array Histogram), (clusterBlocks.ofRuns s data l pos own).size = own.size + l.length := by
    intro l
    induction l with
    | nil => intro pos own; rfl
    | cons length l ih => intro pos own; unfold clusterBlocks.ofRuns; rw [ih, Array.size_push, List.length_cons]; omega
  have size : (clusterBlocks.ofRuns s data (runs ids).toList 0 (Array.emptyWithCapacity (runs ids).size)).size = (runs ids).size := by
    rw [sizes, Array.length_toList]; exact Nat.zero_add _
  unfold clusterBlocks
  dsimp only
  generalize clusterBlocks.ofRuns s data (runs ids).toList 0 (Array.emptyWithCapacity (runs ids).size) = own at size ⊢
  generalize runs ids = lengths at *
  have ⟨c1, c2⟩ := combined_spec (own := own) ((lengths.size + 63) / 64) _ rfl
  generalize (List.range ((lengths.size + 63) / 64)).foldl (clusterBlocks.combined own) (#[], #[], #[]) = first at c1 c2 ⊢
  obtain ⟨all, counts, symbols⟩ := first
  dsimp only at c1 c2 ⊢
  have joined := combineHistograms_spec (most := 256) (mostPairs := min (64 * all.size) (all.size / 2 * all.size)) { out := all, sizes := counts, symbols, clusters := .range all.size }
  generalize combineHistograms 256 (min (64 * all.size) (all.size / 2 * all.size)) { out := all, sizes := counts, symbols, clusters := .range all.size } = c at joined ⊢
  have count : symbols.size = lengths.size := by omega
  have ⟨n1, n2⟩ := nearestOfAll_spec (c := c) (own := own) (count := lengths.size) some_ (joined.size.trans count) fun i hi =>
    joined.symbols i (by dsimp only; omega) (by
      dsimp only
      have := c2 symbols[i]! (by simpa using getElem!_mem (show i < symbols.size by omega))
      simpa using this)
  refine blocks_right n1 (by omega) (fun s hs => ?_) r2 r1 hm
  have := joined.clusters s (n2 s hs)
  simpa using this

/-- spec 062 FR17: `SplitByteVector` gives right blocks for some symbols, whatever they are. -/
theorem split_right {s : Splitter} {data : Array Nat} (hm : data.size ≤ 2 ^ 24) : (split s data).Right data.size := by
  unfold split
  split
  · next h =>
    have : data.size = 0 := by simpa using h
    rw [this]
    exact { some_ := Nat.le_refl 1, one := fun _ => .inl ⟨rfl, rfl⟩, several := fun h => absurd h (Nat.lt_irrefl 1) }
  · next h =>
    split
    · exact { some_ := Nat.le_refl 1, one := fun _ => .inr rfl, several := fun h => absurd h (Nat.lt_irrefl 1) }
    · next h2 =>
      dsimp only
      -- The last of the ten rounds has a number for each symbol.
      have rounds (first : Array Histogram) : ((List.range 10).foldl (init := (ByteArray.empty, first)) fun (s' : ByteArray × Array Histogram) _ =>
          (findBlocks s data s'.2, rebuilt s data (findBlocks s data s'.2) s'.2.size)).1.size = data.size := by
        rw [List.range_succ, List.foldl_append]
        exact findBlocks_size (by omega)
      have size := rounds (sampled s data (min (data.size / s.symbolsPerHistogram + 1) s.mostHistograms))
      generalize (List.range 10).foldl _ (ByteArray.empty, _) = r at size ⊢
      have := clusterBlocks_right (s := s) (data := data) (ids := r.1) (by omega) (by omega)
      rwa [size] at this

/-! ## Codes for types and contexts -/

/-- A count that is there at a place. -/
theorem plus_get {a b : Histogram} {i : Nat} (h1 : i < a.counts.size) (h2 : i < b.counts.size) : (a.plus b).counts[i]! = a.counts[i]! + b.counts[i]! := by
  unfold Histogram.plus
  dsimp only
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos a.counts i h1, getElem!_pos b.counts i h2, Array.getElem_zipWith]

theorem add_counts {h : Histogram} {symbol i : Nat} : (h.add symbol).counts[i]! = if symbol = i ∧ i < h.counts.size then h.counts[i]! + 1 else h.counts[i]! := by
  unfold Histogram.add
  dsimp only
  exact getElem!_modify

/-- The first pass over some histograms: the clusters that are left are among these, and each has one. -/
theorem firstPass_spec {size : Nat} {c₀ : Clusters} (hsym : c₀.symbols = .range size) : ∀ (n : Nat) (s : Clusters × Array Nat), s = (List.range n).foldl (cluster.firstPass size) (c₀, #[]) →
    s.1.symbols.size = size ∧ s.1.out.size = c₀.out.size ∧ (∀ k ∈ s.2, k < min (64 * n) size) ∧
      ∀ i < size, if i < 64 * n then s.1.symbols[i]! ∈ s.2 else s.1.symbols[i]! = i := by
  intro n
  induction n with
  | zero =>
    intro s e
    have e : s = (c₀, #[]) := e
    rw [e]
    refine ⟨by rw [hsym]; simp, rfl, fun k hk => absurd hk (Array.not_mem_empty k), fun i hi => ?_⟩
    rw [ite_eq_right (by omega)]
    dsimp only
    rw [hsym, getElem!_pos _ i (by simpa using hi)]; simp
  | succ n ih =>
    intro s e
    rw [List.range_succ, List.foldl_append] at e
    have ⟨a, b, c, d⟩ := ih _ rfl
    generalize (List.range n).foldl (cluster.firstPass size) (c₀, #[]) = before at a b c d e
    have e : s = cluster.firstPass size before n := e
    unfold cluster.firstPass at e
    dsimp only at e
    have own (k : Nat) : k ∈ (Array.range (min 64 (size - 64 * n))).map (64 * n + ·) ↔ 64 * n ≤ k ∧ k < min (64 * (n + 1)) size := by
      rw [Array.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩; rw [Array.mem_range] at hj; omega
      · intro h; exact ⟨k - 64 * n, by rw [Array.mem_range]; omega, by omega⟩
    have joined := combineHistograms_spec (most := 256) (mostPairs := 2048) { before.1 with clusters := (Array.range (min 64 (size - 64 * n))).map (64 * n + ·) }
    generalize combineHistograms 256 2048 _ = c' at joined e
    rw [e]
    dsimp only
    refine ⟨joined.size.trans a, joined.out.trans b, fun k hk => ?_, fun i hi => ?_⟩
    · rcases Array.mem_append.1 hk with hk | hk
      · have := c k hk; omega
      · have := (own k).1 (joined.clusters k hk); omega
    · have now := d i hi
      by_cases h1 : i < 64 * n
      · rw [ite_eq_left h1] at now
        rw [ite_eq_left (by omega)]
        have small := c _ now
        rw [joined.others i (by dsimp only; omega) fun h => by have h := (own _).1 h; dsimp only at h; omega]
        exact Array.mem_append.2 (.inl now)
      · rw [ite_eq_right h1] at now
        by_cases h2 : i < 64 * (n + 1)
        · rw [ite_eq_left h2]
          exact Array.mem_append.2 (.inr (joined.symbols i (by dsimp only; omega) (by dsimp only; rw [now]; exact (own i).2 (by omega))))
        · rw [ite_eq_right h2, joined.others i (by dsimp only; omega) fun h => by dsimp only at h; rw [now] at h; have := (own _).1 h; omega]
          exact now

/-- spec 062 FR17: `BrotliClusterHistograms`: each histogram has the number of one that is left, each of these comes up, and what it counted is counted there too. -/
theorem cluster_spec {all : Array Histogram} {size : Nat} (h0 : 0 < all.size) (hs : ∀ i < all.size, all[i]!.counts.size = size) : (cluster all).2.size = all.size ∧ 1 ≤ (cluster all).1.size ∧
    (∀ v ∈ (cluster all).2.toList, v < (cluster all).1.size) ∧ (∀ v < (cluster all).1.size, v ∈ (cluster all).2.toList) ∧
    ∀ i < all.size, ∀ s < size, all[i]!.counts[s]! ≠ 0 → (cluster all).1[(cluster all).2[i]!]!.counts[s]! ≠ 0 := by
  unfold cluster
  dsimp only
  have ⟨f1, f2, f3, f4⟩ := firstPass_spec (size := all.size) (c₀ := { out := all.map (·.costed), sizes := .replicate all.size 1, symbols := .range all.size, clusters := #[] }) rfl ((all.size + 63) / 64) _ rfl
  generalize (List.range ((all.size + 63) / 64)).foldl (cluster.firstPass all.size) _ = first at f1 f2 f3 f4 ⊢
  obtain ⟨c₁, left⟩ := first
  dsimp only at f1 f2 f3 f4 ⊢
  rw [Array.size_map] at f2
  have joined := combineHistograms_spec (most := 256) (mostPairs := min (64 * left.size) (left.size / 2 * left.size)) { c₁ with clusters := left }
  generalize combineHistograms 256 _ { c₁ with clusters := left } = c at joined ⊢
  have ⟨n1, n2⟩ := nearestOfAll_spec (c := c) (own := all) (count := all.size) h0 (joined.size.trans f1) fun i hi =>
    joined.symbols i (by dsimp only; omega) (by have := f4 i hi; rw [ite_eq_left (by omega)] at this; exact this)
  have inside : ∀ s ∈ (nearestOfAll c all all.size).toList, s < all.size := fun s hs => by have := f3 s (joined.clusters s (n2 s hs)); omega
  have outSize : c.out.size = all.size := joined.out.trans f2
  have ⟨r1, r2, r3, r4⟩ := reindex_spec inside
  generalize nearestOfAll c all all.size = symbols at *
  generalize reindex symbols all.size = r at *
  obtain ⟨mapped, order⟩ := r
  dsimp only at r1 r2 r3 r4 ⊢
  have mappedSmall : ∀ v ∈ mapped.toList, v < order.size := fun v hv => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hv
    rw [Array.length_toList] at hi
    have := (r2 i (by omega)).1
    rw [getElem!_pos mapped i hi] at this
    rw [← e]; simpa using this
  -- The sums: a place has the histograms that were added to it.
  generalize hempty : Histogram.empty all[0]!.counts.size = empty
  have emptySize : empty.counts.size = size := by rw [← hempty]; unfold Histogram.empty; dsimp only; rw [Array.size_replicate]; exact hs 0 h0
  have cleared : (c.clusters.foldl (fun out k => out.set! k empty) c.out).size = all.size ∧ ∀ k ∈ c.clusters, (c.clusters.foldl (fun out k => out.set! k empty) c.out)[k]! = empty := by
    rw [← Array.foldl_toList]
    have small : ∀ k ∈ c.clusters, k < all.size := fun k hk => by have := f3 k (joined.clusters k hk); omega
    have go : ∀ (l : List Nat) (out : Array Histogram), out.size = all.size → (∀ k ∈ l, k < all.size) → (l.foldl (fun out k => out.set! k empty) out).size = all.size ∧
        ∀ k, k < all.size → (k ∈ l ∨ out[k]! = empty) → (l.foldl (fun out k => out.set! k empty) out)[k]! = empty := by
      intro l
      induction l with
      | nil => intro out ho _; exact ⟨ho, fun k _ h => by rcases h with h | h; exact absurd h List.not_mem_nil; exact h⟩
      | cons j l ih =>
        intro out ho hl
        rw [List.foldl_cons]
        have hj := hl j (.head _)
        have ⟨a, b⟩ := ih (out.set! j empty) (by simpa using ho) fun k hk => hl k (.tail _ hk)
        refine ⟨a, fun k hk h => b k hk ?_⟩
        by_cases he : j = k
        · subst he
          right
          rw [Array.set!_eq_setIfInBounds, getElem!_pos _ _ (by rw [Array.size_setIfInBounds]; omega)]; simp
        · rcases h with h | h
          · rcases List.mem_cons.1 h with h | h
            · exact absurd h.symm he
            · exact .inl h
          · right
            rw [show (out.set! j empty)[k]! = out[k]! by simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne he]]
            exact h
    have ⟨a, b⟩ := go c.clusters.toList c.out outSize fun k hk => small k (by simpa using hk)
    exact ⟨a, fun k hk => b k (small k hk) (.inl (by simpa using hk))⟩
  have symbolsIn : ∀ i < all.size, symbols[i]! ∈ c.clusters := fun i hi => n2 _ (by simpa using getElem!_mem (show i < symbols.size by omega))
  generalize c.clusters.foldl (fun out k => out.set! k empty) c.out = zeros at cleared ⊢
  obtain ⟨z1, z2⟩ := cleared
  have sums : ∀ n ≤ all.size, ∀ out, out = (List.range n).foldl (fun out i => out.modify symbols[i]! (·.plus all[i]!)) zeros → out.size = all.size ∧ (∀ k ∈ c.clusters, out[k]!.counts.size = size) ∧
      ∀ i < n, ∀ s < size, all[i]!.counts[s]! ≠ 0 → out[symbols[i]!]!.counts[s]! ≠ 0 := by
    intro n
    induction n with
    | zero => intro _ out e; rw [e]; exact ⟨z1, fun k hk => by show zeros[k]!.counts.size = _; rw [z2 k hk]; exact emptySize, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      intro hn out e
      rw [List.range_succ, List.foldl_append] at e
      have ⟨a, b, d⟩ := ih (by omega) _ rfl
      generalize (List.range n).foldl _ zeros = before at a b d e
      have e : out = before.modify symbols[n]! (·.plus all[n]!) := e
      have own := symbolsIn n (by omega)
      have small := f3 _ (joined.clusters _ own)
      have get (k : Nat) : out[k]! = if symbols[n]! = k ∧ k < before.size then before[k]!.plus all[n]! else before[k]! := by rw [e]; exact getElem!_modify
      refine ⟨by rw [e, Array.size_modify]; exact a, fun k hk => ?_, fun i hi s hs' hne => ?_⟩
      · rw [get]
        split
        · unfold Histogram.plus; dsimp only; rw [Array.size_zipWith, b k hk, hs n (by omega)]; exact Nat.min_self _
        · exact b k hk
      · rw [get]
        have sizeI := b _ (symbolsIn i (by omega))
        by_cases hin : i = n
        · subst hin
          rw [ite_eq_left ⟨rfl, by omega⟩, plus_get (by rw [sizeI]; exact hs') (by rw [hs i (by omega)]; exact hs')]
          omega
        · have old := d i (by omega) s hs' hne
          split
          · rw [plus_get (by rw [sizeI]; exact hs') (by rw [hs n (by omega)]; exact hs')]; omega
          · exact old
  have ⟨s1, s2, s3⟩ := sums all.size (Nat.le_refl _) _ rfl
  generalize (List.range all.size).foldl _ zeros = out at s1 s2 s3 ⊢
  have orderSize : (order.map (out[·]!)).size = order.size := Array.size_map ..
  refine ⟨by omega, ?_, by rw [orderSize]; exact mappedSmall, by rw [orderSize]; exact r3, fun i hi s hs' hne => ?_⟩
  · rw [orderSize]
    have := (r2 0 (by omega)).1
    omega
  · have ⟨m1, m2⟩ := r2 i (by omega)
    have : (order.map (out[·]!))[mapped[i]!]! = out[symbols[i]!]! := by
      rw [← m2, getElem!_pos _ _ (by rw [orderSize]; exact m1), Array.getElem_map, getElem!_pos order _ m1]
    rw [this]
    exact s3 i hi s hs' hne

/-! ## Counts that are levelled -/

/-- Counts of as many symbols, where each that was there is there. -/
def Keeps (a b : Array Nat) : Prop := b.size = a.size ∧ ∀ i : Nat, a[i]! ≠ 0 → b[i]! ≠ 0

theorem Keeps.refl (a : Array Nat) : Keeps a a := ⟨rfl, fun _ h => h⟩
theorem Keeps.trans {a b c : Array Nat} (h : Keeps a b) (h' : Keeps b c) : Keeps a c := ⟨h'.1.trans h.1, fun i hi => h'.2 i (h.2 i hi)⟩

theorem getElem!_set {a : Array Nat} {i j v : Nat} : (a.set! i v)[j]! = if i = j ∧ j < a.size then v else a[j]! := by
  by_cases h : i = j
  · subst h
    by_cases hs : i < a.size
    · rw [ite_eq_left ⟨rfl, hs⟩]; exact getElem!_set_self hs
    · rw [ite_eq_right fun h => hs h.2, getElem!_neg _ i (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hs), getElem!_neg a i hs]
  · rw [ite_eq_right fun h' => h h'.1]; exact getElem!_set_ne h

/-- The same number at some places side by side, before `i`. -/
theorem setBack_spec {counts : Array Nat} {i count : Nat} : ∀ (n : Nat), n ≤ i → ((List.range n).foldl (fun counts k => counts.set! (i - k - 1) count) counts).size = counts.size ∧
    ∀ j : Nat, ((List.range n).foldl (fun counts k => counts.set! (i - k - 1) count) counts)[j]! = if i - n ≤ j ∧ j < i ∧ j < counts.size then count else counts[j]!
  | 0, _ => ⟨rfl, fun j => by rw [ite_eq_right (by omega)]; rfl⟩
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append]
    have ⟨a, b⟩ := setBack_spec (counts := counts) (i := i) (count := count) n (by omega)
    generalize (List.range n).foldl _ counts = before at a b ⊢
    refine ⟨by show (before.set! (i - n - 1) count).size = _; rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, a], fun j => ?_⟩
    show (before.set! (i - n - 1) count)[j]! = _
    rw [getElem!_set, b, a]
    by_cases h1 : i - n - 1 = j ∧ j < counts.size
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : i - n ≤ j ∧ j < i ∧ j < counts.size
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- What the last counts before a place add up to. -/
def sumBefore (counts : Array Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => counts[i - n - 1]! + sumBefore counts i n

theorem sumBefore_ne {counts : Array Nat} {i j : Nat} : ∀ {n : Nat}, i - n ≤ j → j < i → counts[j]! ≠ 0 → sumBefore counts i n ≠ 0
  | 0, h1, h2, _ => by omega
  | n + 1, h1, h2, h3 => by
    unfold sumBefore
    by_cases h : j = i - n - 1
    · subst h; omega
    · have := sumBefore_ne (n := n) (by omega) h2 h3; omega

theorem sumBefore_shift {counts : Array Nat} {i : Nat} : ∀ {n : Nat}, n ≤ i → sumBefore counts (i + 1) (n + 1) = counts[i]! + sumBefore counts i n
  | 0, _ => by unfold sumBefore; simp [sumBefore]
  | n + 1, h => by
    rw [sumBefore, sumBefore_shift (by omega), sumBefore]
    rw [show i + 1 - (n + 1) - 1 = i - n - 1 by omega]; omega

/-- What holds of the counts while they are levelled: each that was there is there, and `sum` has the last ones before a place. -/
structure Level.Right (start : Array Nat) (l : Level) (i : Nat) : Prop where
  keeps : Keeps start l.counts
  stride : l.stride ≤ i
  sum : l.sum = sumBefore l.counts i l.stride

theorem Level.Right.stop {start : Array Nat} {l : Level} {length i : Nat} (h : l.Right start i) : (l.stop length i).Right start i := by
  refine ⟨?_, Nat.zero_le _, rfl⟩
  unfold Level.stop
  dsimp only
  split
  · have ⟨a, b⟩ := setBack_spec (counts := l.counts) (i := i) (count := if l.sum = 0 then 0 else max 1 ((l.sum + l.stride / 2) / l.stride)) l.stride h.stride
    refine h.keeps.trans ⟨a, fun j hj => ?_⟩
    rw [b]
    split
    · next hc =>
      have := sumBefore_ne hc.1 hc.2.1 hj
      rw [← h.sum] at this
      rw [ite_eq_right this]; omega
    · exact hj
  · exact h.keeps

/-- spec 062 FR17: levelled counts are still there where they were. -/
theorem levelled_spec {good : Array Bool} {length : Nat} {start : Array Nat} {l₀ : Level} (h0 : l₀.Right start 0) : ∀ n ≤ length + 1,
    Keeps start ((List.range n).foldl (Level.round good length) l₀).counts ∧ (n ≤ length → ((List.range n).foldl (Level.round good length) l₀).Right start n) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨h0.keeps, fun _ => h0⟩
  | succ n ih =>
    intro hn
    have before := (ih (by omega)).2 (by omega)
    rw [List.range_succ, List.foldl_append]
    generalize (List.range n).foldl (Level.round good length) l₀ = l at before ⊢
    show Keeps start (Level.round good length l n).counts ∧ (n + 1 ≤ length → (Level.round good length l n).Right start (n + 1))
    unfold Level.round
    dsimp only
    generalize hl : (if (decide (n = length) || good[n]! || (decide (n ≠ 0) && good[n - 1]!) || decide (256 * l.counts[n]! + 1240 < l.limit) || decide (l.limit + 1240 ≤ 256 * l.counts[n]!)) = true then
      l.stop length n else l) = l'
    have right : l'.Right start n := by rw [← hl]; split; exact before.stop; exact before
    unfold Level.more
    dsimp only
    by_cases h : n = length
    · rw [ite_eq_left h]; exact ⟨right.keeps, fun h' => by omega⟩
    · rw [ite_eq_right h]
      refine ⟨right.keeps, fun _ => ⟨right.keeps, by have := right.stride; dsimp only; omega, ?_⟩⟩
      dsimp only
      rw [sumBefore_shift right.stride, right.sum]; omega

/-- spec 062 FR17: `BrotliOptimizeHuffmanCountsForRle` leaves every symbol a count that had one. -/
theorem smoothed_keeps (counts : Array Nat) (size : Nat) : Keeps counts (smoothed counts size) := by
  unfold smoothed
  dsimp only
  split
  · exact .refl counts
  · generalize size - _ = length
    have filled (b : Bool) : Keeps counts (if b = true then (List.range (length - 2)).foldl smoothed.fillHole counts else counts) := by
      split
      · refine foldl_keeps (P := Keeps counts) (.refl counts) fun k _ c hc => hc.trans ?_
        unfold smoothed.fillHole
        split
        · refine ⟨by simp, fun j hj => ?_⟩
          rw [getElem!_set]
          split
          · decide
          · exact hj
        · exact .refl c
      · exact .refl counts
    split
    · exact filled _
    · exact (levelled_spec ⟨filled _, Nat.le_refl 0, rfl⟩ (length + 1) (Nat.le_refl _)).1

end Compression.Encoders.Brotli
