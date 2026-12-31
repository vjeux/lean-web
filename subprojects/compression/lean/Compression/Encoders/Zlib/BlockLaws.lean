import Compression.Encoders.Zlib.BuildLaws
import Compression.Encoders.Zlib.RunsLaws
import Compression.Encoders.Zlib.SymbolsLaws

/-!
# A block of zlib is a block of RFC 1951 (`_tr_flush_block`)

Whichever of its three ways zlib takes to write a block, the block is one that §3.2.4 to §3.2.7 have, and it stands for the bytes that its symbols add.
-/

namespace Compression.Encoders.Zlib

open Compression.Deflate (Symbol Adds Codes Rules DynamicCodes Block headerOf lengthLengthBits)

/-! ## What comes up in a block -/

/-- A symbol that has come up once is counted, whatever comes after it. -/
theorem modify_ne_zero {a : Array Nat} {i j : Nat} (h : a[j]! ≠ 0) : (a.modify i (· + 1))[j]! ≠ 0 := by
  by_cases hi : i < a.size
  · rw [getElem!_modify hi]; split <;> omega
  · have : a.modify i (· + 1) = a := by
      apply Array.ext
      · simp
      · intro k h1 h2; rw [Array.getElem_modify, ite_eq_right (by omega)]
    rwa [this]

theorem modify_own {a : Array Nat} {i : Nat} (h : i < a.size) : (a.modify i (· + 1))[i]! ≠ 0 := by
  rw [getElem!_modify h, ite_eq_left rfl]; omega

/-- `tally` counts each symbol of a block, and the end. -/
theorem tally_spec {symbols : Array Symbol} (small : ∀ s ∈ symbols.toList, s.IsSmall) :
    (tally symbols).1.size = 286 ∧ (tally symbols).2.size = 30 ∧ (tally symbols).1[256]! ≠ 0 ∧
      (∀ b, .literal b ∈ symbols.toList → (tally symbols).1[b.toNat]! ≠ 0) ∧
      ∀ length distance, .copy length distance ∈ symbols.toList →
        (tally symbols).1[lengthSymbol length]! ≠ 0 ∧ (tally symbols).2[dCode (distance - 1)]! ≠ 0 := by
  unfold tally
  dsimp only
  rw [← Array.foldl_toList]
  generalize symbols.toList = list at *
  have first : ((Array.replicate 286 0).set! 256 1 : Array Nat).size = 286 ∧ ((Array.replicate 286 0).set! 256 1 : Array Nat)[256]! ≠ 0 := by decide +kernel
  have second : (Array.replicate 30 0 : Array Nat).size = 30 := Array.size_replicate
  generalize ((Array.replicate 286 0).set! 256 1 : Array Nat) = a at *
  generalize (Array.replicate 30 0 : Array Nat) = b at *
  -- What is counted stays counted, and each symbol is.
  have go : ∀ (list : List Symbol) (a b : Array Nat), (∀ s ∈ list, s.IsSmall) → a.size = 286 → b.size = 30 →
      let r := list.foldl (init := (a, b)) fun (literals, distances) symbol =>
        match symbol with
        | .literal b => (literals.modify b.toNat (· + 1), distances)
        | .copy length distance => (literals.modify (lengthCode[length - 3]! + 257) (· + 1), distances.modify (dCode (distance - 1)) (· + 1))
      r.1.size = 286 ∧ r.2.size = 30 ∧ (∀ j : Nat, a[j]! ≠ 0 → r.1[j]! ≠ 0) ∧ (∀ j : Nat, b[j]! ≠ 0 → r.2[j]! ≠ 0) ∧
        (∀ b, .literal b ∈ list → r.1[b.toNat]! ≠ 0) ∧
        ∀ length distance, .copy length distance ∈ list → r.1[lengthSymbol length]! ≠ 0 ∧ r.2[dCode (distance - 1)]! ≠ 0 := by
    intro list
    induction list with
    | nil => intro a b _ ha hb; exact ⟨ha, hb, fun _ h => h, fun _ h => h, nofun, nofun⟩
    | cons s list ih =>
      intro a b hs ha hb
      have hs' := fun s h => hs s (List.mem_cons_of_mem _ h)
      cases s with
      | literal c =>
        have ⟨r1, r2, r3, r4, r5, r6⟩ := ih (a.modify c.toNat (· + 1)) b hs' (by simpa using ha) hb
        refine ⟨r1, r2, fun j h => r3 j (modify_ne_zero h), r4, fun b h => ?_, fun l d h => ?_⟩
        · rcases List.mem_cons.1 h with h | h
          · cases h; exact r3 _ (modify_own (by rw [ha]; exact Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)))
          · exact r5 b h
        · rcases List.mem_cons.1 h with h | h
          · cases h
          · exact r6 l d h
      | copy length distance =>
        obtain ⟨h1, h2, h3, h4⟩ := hs _ (List.mem_cons_self ..)
        have l1 := lengthCode_lt (length - 3) (by omega)
        have ⟨d1, _, _⟩ := dCode_spec (dist := distance - 1) (by omega)
        have ⟨r1, r2, r3, r4, r5, r6⟩ := ih (a.modify (lengthCode[length - 3]! + 257) (· + 1)) (b.modify (dCode (distance - 1)) (· + 1)) hs' (by simpa using ha) (by simpa using hb)
        refine ⟨r1, r2, fun j h => r3 j (modify_ne_zero h), fun j h => r4 j (modify_ne_zero h), fun b h => ?_, fun l d h => ?_⟩
        · rcases List.mem_cons.1 h with h | h
          · cases h
          · exact r5 b h
        · rcases List.mem_cons.1 h with h | h
          · cases h; exact ⟨r3 _ (modify_own (by omega)), r4 _ (modify_own (by omega))⟩
          · exact r6 l d h
  have ⟨r1, r2, r3, _, r5, r6⟩ := go list a b small first.1 second
  exact ⟨r1, r2, r3 _ first.2, r5, r6⟩

/-- `countRuns` counts each symbol of the code for lengths. -/
theorem countRuns_spec {runs : List Run} (small : ∀ run ∈ runs, run.symbol < 19) : ∀ run ∈ runs, (countRuns runs (.replicate 19 0))[run.symbol]! ≠ 0 := by
  have set : ∀ (a : Array Nat) (i j v : Nat), i < a.size → (a.set! i v)[j]! = if j = i then v else a[j]! := by
    intro a i j v hi
    rw [Array.set!_eq_setIfInBounds]
    by_cases hj : j < a.size
    · rw [getElem!_pos (a.setIfInBounds i v) j (by simpa using hj), getElem!_pos a j hj, Array.getElem_setIfInBounds hj]
      by_cases he : i = j
      · simp [he]
      · simp [he, Ne.symm he]
    · rw [getElem!_neg (a.setIfInBounds i v) j (by simpa using hj), getElem!_neg a j hj, ite_eq_right (by omega)]
  have go : ∀ (runs : List Run) (a : Array Nat), (∀ run ∈ runs, run.symbol < 19) → a.size = 19 →
      (∀ j : Nat, a[j]! ≠ 0 → (countRuns runs a)[j]! ≠ 0) ∧ ∀ run ∈ runs, (countRuns runs a)[run.symbol]! ≠ 0 := by
    intro runs
    induction runs with
    | nil => intro a _ _; exact ⟨fun _ h => h, nofun⟩
    | cons run runs ih =>
      intro a hs ha
      have h1 := hs run (List.mem_cons_self ..)
      have ⟨r1, r2⟩ := ih (a.set! run.symbol (a[run.symbol]! + 1)) (fun r h => hs r (List.mem_cons_of_mem _ h)) (by simpa [Array.set!_eq_setIfInBounds] using ha)
      refine ⟨fun j h => r1 j ?_, fun r h => ?_⟩
      · rw [set _ _ _ _ (by omega)]; split <;> omega
      · rcases List.mem_cons.1 h with rfl | h
        · refine r1 _ ?_
          rw [set _ _ _ _ (by omega), ite_eq_left rfl]; omega
        · exact r2 r h
  exact (go runs _ small Array.size_replicate).2

/-! ## The codes of a tree -/

theorem elems_are : literalsDescription.elems = 286 ∧ literalsDescription.maxLength = 15 ∧ distancesDescription.elems = 30 ∧ distancesDescription.maxLength = 15 ∧
    lengthsDescription.elems = 19 ∧ lengthsDescription.maxLength = 7 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A list of lengths that `build_tree` gives is a complete code, which decoders take. -/
theorem buildTree_code {d : Description} (h3 : 3 ≤ d.elems) (h15 : d.maxLength = 15) (he : d.elems ≤ 2 ^ 15) (freq : Array Nat) :
    ∃ c, Code.ofLengths 15 (buildTree d freq) = some c ∧ Deflate.codeOf (buildTree d freq) = some c ∧ c.isComplete = true := by
  have ⟨h1, h2, _, _, _⟩ := buildTree_spec (d := d) h3 (by omega) (by rw [h15]; exact he) freq
  rw [h15] at h1 h2
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((Code.ofLengths_isSome h1).2 (Nat.le_of_eq h2))
  have full := (Code.isComplete_iff_kraft (by decide) h1 hc).2 h2
  exact ⟨c, hc, by unfold Deflate.codeOf; rw [hc]; simp [full], full⟩

/-! ## The code for lengths -/

/-- Lengths with zeros behind them, up to the 19 that this code has. -/
def filled (lengths : List Nat) : List Nat := lengths ++ List.replicate (19 - lengths.length) 0

theorem getD_filled (lengths : List Nat) (s : Nat) : (filled lengths).getD s 0 = lengths.getD s 0 := by
  unfold filled
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases h : s < lengths.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := lengths) (by omega), List.getElem?_replicate]
    split <;> rfl

theorem count_filled (lengths : List Nat) {l : Nat} (h : l ≠ 0) : (filled lengths).count l = lengths.count l := by
  unfold filled
  rw [List.count_append, List.count_replicate]
  simp [Ne.symm h]

theorem smallestCodes_filled (lengths : List Nat) : ∀ (left length code : Nat), 1 ≤ length → smallestCodes (filled lengths) left length code = smallestCodes lengths left length code
  | 0, _, _, _ => rfl
  | left + 1, length, code, h => by
    have : (code + if length = 1 then 0 else (filled lengths).count (length - 1)) * 2 = (code + if length = 1 then 0 else lengths.count (length - 1)) * 2 := by
      by_cases h1 : length = 1
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, count_filled _ (by omega)]
    rw [smallestCodes, smallestCodes, this]
    dsimp only
    rw [smallestCodes_filled lengths left (length + 1) _ (by omega)]

theorem kraft_filled (most : Nat) (lengths : List Nat) : kraft most (filled lengths) = kraft most lengths := by
  unfold filled kraft
  rw [List.map_append, List.sum_append]
  simp

theorem assignCodes_zeros : ∀ (lengths : List Nat) (next : Array Nat) (s n : Nat), assignCodes next s (lengths ++ List.replicate n 0) = assignCodes next s lengths := by
  have none : ∀ (n s : Nat) (next : Array Nat), assignCodes next s (List.replicate n 0) = [] := by
    intro n
    induction n with
    | zero => intro s next; rfl
    | succ n ih => intro s next; exact ih _ _
  intro lengths
  induction lengths with
  | nil => intro next s n; exact none n s next
  | cons l lengths ih =>
    intro next s n
    cases l with
    | zero => exact ih next (s + 1) n
    | succ l => simp only [List.cons_append, assignCodes, ih]

/-- Codes with at most seven bits are the same when there could be fifteen. -/
theorem assignCodes_more : ∀ (lengths : List Nat) (a b : List Nat) (s : Nat), (∀ l ∈ lengths, l < a.length) → assignCodes (a ++ b).toArray s lengths = assignCodes a.toArray s lengths := by
  intro lengths
  induction lengths with
  | nil => intro _ _ _ _; rfl
  | cons l lengths ih =>
    intro a b s h
    have rest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases l with
    | zero => exact ih a b (s + 1) rest
    | succ l =>
      have hl := h (l + 1) (List.mem_cons_self ..)
      have same : (a ++ b).toArray[l + 1]! = a.toArray[l + 1]! := by
        rw [getElem!_pos (a ++ b).toArray (l + 1) (by simp; omega), getElem!_pos a.toArray (l + 1) (by simpa using hl)]
        simp [List.getElem_append_left hl]
      simp only [assignCodes, same]
      congr 1
      have set : (a ++ b).toArray.set! (l + 1) (a.toArray[l + 1]! + 1) = (a.set (l + 1) (a.toArray[l + 1]! + 1) ++ b).toArray := by
        simp [Array.set!_eq_setIfInBounds, List.set_append_left _ _ hl]
      have set' : a.toArray.set! (l + 1) (a.toArray[l + 1]! + 1) = (a.set (l + 1) (a.toArray[l + 1]! + 1)).toArray := by
        simp [Array.set!_eq_setIfInBounds]
      rw [set, set']
      exact ih _ b (s + 1) fun x hx => by rw [List.length_set]; exact rest x hx

/-- spec 062 FR17: the code for the lengths, which has at most seven bits, is a code that decoders take, and `gen_codes` gives it. -/
theorem lengths_code {lengths : List Nat} (h7 : ∀ l ∈ lengths, l ≤ 7) (hk : kraft 7 lengths = 2 ^ 7) :
    ∃ c, (∀ pos, Reader.Finds (Deflate.codeLengthCode (filled lengths)) pos [] c) ∧ ∀ s < lengths.length, lengths.getD s 0 ≠ 0 → Sends (genCodes lengths) c s := by
  have f7 : ∀ l ∈ filled lengths, l ≤ 7 := fun l hl => by
    rcases List.mem_append.1 hl with hl | hl
    · exact h7 l hl
    · rw [(List.mem_replicate.1 hl).2]; exact Nat.zero_le _
  have fk : kraft 7 (filled lengths) = 2 ^ 7 := by rw [kraft_filled, hk]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((Code.ofLengths_isSome f7).2 (Nat.le_of_eq fk))
  have full := (Code.isComplete_iff_kraft (by decide) f7 hc).2 fk
  refine ⟨c, fun pos => ?_, fun s hs h0 => ?_⟩
  · unfold Deflate.codeLengthCode
    have some' : (filled lengths).all (· == 0) = false := by
      cases ha : (filled lengths).all (· == 0) with
      | false => rfl
      | true =>
        have all := List.all_eq_true.1 ha
        have : kraft 7 (filled lengths) = 0 := by
          unfold kraft
          have : (filled lengths).map (fun l => if l = 0 then 0 else 2 ^ (7 - l)) = (filled lengths).map fun _ => 0 :=
            List.map_congr_left fun l hl => ite_eq_left (beq_iff_eq.1 (all l hl))
          rw [this]
          generalize filled lengths = list
          induction list with
          | nil => rfl
          | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]
        rw [this] at fk
        exact absurd fk (by decide)
    rw [some', ite_eq_right Bool.false_ne_true, hc]
    dsimp only
    rw [ite_eq_left full]
    exact Reader.finds_pure _ _
  · have ⟨_, h2, h3⟩ := genCodesFrom_spec lengths (0 :: smallestCodes lengths 15 1 0).toArray 0 s hs h0
    have at_ : (genCodes lengths)[s]! = (genCodesFrom (0 :: smallestCodes lengths 15 1 0).toArray lengths).getD s (0, 0) := by
      unfold genCodes
      rw [getElem!_pos _ _ (by rw [List.size_toArray, genCodesFrom_length]; exact hs), List.getElem_toArray, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [genCodesFrom_length]; exact hs)]
      rfl
    unfold Sends
    rw [at_]
    rw [Nat.zero_add] at h3
    generalize (genCodesFrom (0 :: smallestCodes lengths 15 1 0).toArray lengths).getD s (0, 0) = own at *
    refine ⟨h2, Code.leads_ofLengths hc (s, numberBits own.2 own.1) ?_⟩
    unfold codesOf
    rw [smallestCodes_filled _ _ _ _ (Nat.le_refl _)]
    unfold filled
    rw [assignCodes_zeros]
    have more := smallestCodes_more lengths 7 8 1 0
    rw [show 7 + 8 = 15 from rfl] at more
    rw [more, ← List.cons_append, assignCodes_more] at h3
    · exact h3
    · intro l hl
      have : ∀ (left length code : Nat), (smallestCodes lengths left length code).length = left := by
        intro left
        induction left with
        | zero => intro _ _; rfl
        | succ left ih => intro length code; rw [smallestCodes]; dsimp only; rw [List.length_cons, ih]
      rw [List.length_cons, this]
      have := h7 l hl
      omega

/-- How many of these lengths are sent: four at least, and those that are not are 0. -/
theorem lengthsSent_spec (lengths : List Nat) : ∀ count ≤ 19, 4 ≤ lengthsSent lengths count ∧ lengthsSent lengths count ≤ max 4 count ∧
    ∀ i, lengthsSent lengths count ≤ i → i < count → lengths.getD lengthOrder[i]! 0 = 0
  | 0, _ => ⟨Nat.le_refl _, Nat.le_max_left .., fun i _ h => absurd h (Nat.not_lt_zero _)⟩
  | count + 1, h => by
    have ⟨h1, h2, h3⟩ := lengthsSent_spec lengths count (by omega)
    unfold lengthsSent
    split
    · next h4 => exact ⟨Nat.le_refl _, Nat.le_max_left .., fun i hi1 hi2 => by omega⟩
    · next h4 =>
      split
      · next h0 =>
        refine ⟨h1, by omega, fun i hi1 hi2 => ?_⟩
        by_cases hi : i = count
        · rw [hi]; exact h0
        · exact h3 i hi1 (by omega)
      · exact ⟨by omega, by omega, fun i hi1 hi2 => by omega⟩

/-! ## What is sent of the codes -/

theorem order_is : lengthOrder.toList = Gen.Deflate.order ∧ Gen.Deflate.order.length = 19 ∧ lengthOrder.size = 19 := by decide +kernel

/-- `send_all_trees` sends what a decoder makes the codes of the block from. -/
theorem trees_send {rules : Rules} (hr : 30 ≤ rules.distanceCodes) {literals distances : Array Nat} (h256 : literals[256]! ≠ 0) {b : Bits} (hb : b.Right) :
    ∃ codes description, DynamicCodes rules codes description ∧ ((Trees.of literals distances).send b).Right ∧
      ((Trees.of literals distances).send b).list = b.list ++ description ∧
      (∀ s < 286, literals[s]! ≠ 0 → Sends (genCodes (Trees.of literals distances).literals) codes.literals s) ∧
      ∀ s < 30, distances[s]! ≠ 0 → Sends (genCodes (Trees.of literals distances).distances) codes.distances s := by
  have ⟨l1, l2, l3, l4, l5⟩ := buildTree_spec (d := literalsDescription) (by decide) (by decide) (by decide) literals
  have ⟨d1, d2, d3, d4, d5⟩ := buildTree_spec (d := distancesDescription) (by decide) (by decide) (by decide) distances
  obtain ⟨cl, cl1, cl2, cl3⟩ := buildTree_code (d := literalsDescription) (by decide) rfl (by decide) literals
  obtain ⟨cd, cd1, cd2, cd3⟩ := buildTree_code (d := distancesDescription) (by decide) rfl (by decide) distances
  rw [elems_are.1] at l4 l5
  rw [elems_are.2.2.1] at d4 d5
  rw [elems_are.2.1] at l1
  rw [elems_are.2.2.2.1] at d1
  unfold Trees.send Trees.of
  dsimp only
  generalize buildTree literalsDescription literals = l at *
  generalize buildTree distancesDescription distances = d at *
  have small : ∀ run ∈ scanTree l ++ scanTree d, run.symbol < 19 ∧ run.more < 2 ^ run.extra := fun run hr =>
    (List.mem_append.1 hr).elim (scanTree_small l1 run) (scanTree_small d1 run)
  have ⟨b1, b2, b3, b4, b5⟩ := buildTree_spec (d := lengthsDescription) (by decide) (by decide) (by decide) (countRuns (scanTree l ++ scanTree d) (.replicate 19 0))
  rw [elems_are.2.2.2.2.1] at b4 b5
  rw [elems_are.2.2.2.2.2] at b1 b2
  have used := countRuns_spec fun run hr => (small run hr).1
  generalize countRuns (scanTree l ++ scanTree d) (.replicate 19 0) = freq at *
  generalize buildTree lengthsDescription freq = lengths at *
  obtain ⟨c, c1, c2⟩ := lengths_code b1 b2
  have sends : ∀ run ∈ scanTree l ++ scanTree d, Sends (genCodes lengths) c run.symbol := fun run hr => by
    have ⟨h1, h2⟩ := b5 _ (small run hr).1 (used run hr)
    exact c2 _ h1 h2
  have ⟨s1, s2, s3⟩ := lengthsSent_spec lengths 19 (Nat.le_refl _)
  generalize lengthsSent lengths 19 = sent at *
  have small3 : ∀ s, lengths.getD s 0 < 2 ^ 3 := fun s => by
    rw [List.getD_eq_getElem?_getD]
    cases hs : lengths[s]? with
    | none => exact Nat.two_pow_pos _
    | some x => exact Nat.lt_succ_of_le (b1 x (List.mem_of_getElem? hs))
  -- The three counts, and the lengths of the code for lengths.
  have ⟨i1, i2⟩ := l5 256 (by decide) h256
  have ⟨e1, e2⟩ := Bits.send_spec hb (value := l.length - 257) (length := 5) (by omega)
  have ⟨f1, f2⟩ := Bits.send_spec e1 (value := d.length - 1) (length := 5) (by omega)
  have ⟨g1, g2⟩ := Bits.send_spec f1 (value := sent - 4) (length := 4) (by omega)
  have sendAll : ∀ (order : List Nat) {b : Bits}, b.Right → (order.foldl (fun b s => b.send (lengths.getD s 0) 3) b).Right ∧
      (order.foldl (fun b s => b.send (lengths.getD s 0) 3) b).list = b.list ++ order.flatMap fun s => numberBits 3 ((filled lengths).getD s 0) := by
    intro order
    induction order with
    | nil => intro b hb; exact ⟨hb, (List.append_nil _).symm⟩
    | cons s order ih =>
      intro b hb
      have ⟨h1, h2⟩ := Bits.send_spec hb (small3 s)
      have ⟨h3, h4⟩ := ih h1
      exact ⟨h3, by rw [List.flatMap_cons, getD_filled, ← List.append_assoc, ← h2]; exact h4⟩
  have ⟨j1, j2⟩ := sendAll (lengthOrder.toList.take sent) g1
  have ⟨k1, k2⟩ := sendTree_spec (scanTree l ++ scanTree d) (fun run hr => ⟨sends run hr, (small run hr).2⟩) j1
  have read : Deflate.LengthsBits c [] (l ++ d) ((scanTree l ++ scanTree d).flatMap (·.bits (genCodes lengths))) := by
    have second := fun read => scanTree_reads (after := []) (bits := []) d1 (fun run hr => sends run (List.mem_append_right _ hr)) (fun _ => .nil) read
    simp only [List.append_nil] at second
    rw [List.flatMap_append]
    exact scanTree_reads l1 (fun run hr => sends run (List.mem_append_left _ hr)) second []
  have length_filled : (filled lengths).length = 19 := by unfold filled; rw [List.length_append, List.length_replicate]; omega
  refine ⟨⟨cl, cd⟩, _, ⟨l, d, filled lengths, sent, c, _, ?_, ?_, d3, ?_, s1, ?_, ?_, ?_, ?_, c1, read, i2, cl2, cl3, cd2, rfl⟩, k1, ?_, ?_, ?_⟩
  · show 257 ≤ _; omega
  · exact l4
  · show _ ≤ min _ 32; omega
  · show sent ≤ 19; omega
  · rw [length_filled, order_is.2.1]
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact Nat.lt_succ_of_le (b1 x hx)
    · rw [(List.mem_replicate.1 hx).2]; exact Nat.two_pow_pos _
  · intro s hs
    rw [getD_filled]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    rw [List.length_drop, order_is.2.1] at hi
    have := s3 (sent + i) (Nat.le_add_right _ _) (by omega)
    rw [List.getElem_drop]
    have at_ : lengthOrder[sent + i]! = Gen.Deflate.order[sent + i]'(by rw [order_is.2.1]; omega) := by
      rw [getElem!_pos lengthOrder _ (by rw [order_is.2.2]; omega), ← Array.getElem_toList]
      simp only [order_is.1]
    rwa [at_] at this
  · rw [k2, j2, g2, f2, e2]
    have parts : numberBits Gen.Deflate.countBits (l.length - Gen.Deflate.HLIT.least + 2 ^ 5 * (d.length - Gen.Deflate.HDIST.least + 2 ^ 5 * (sent - Gen.Deflate.HCLEN.least))) =
        numberBits 5 (l.length - 257) ++ numberBits 5 (d.length - 1) ++ numberBits 4 (sent - 4) := by
      have h1 : Gen.Deflate.countBits = 5 + (5 + 4) := rfl
      have h2 : Gen.Deflate.HLIT.least = 257 := rfl
      have h3 : Gen.Deflate.HDIST.least = 1 := rfl
      have h4 : Gen.Deflate.HCLEN.least = 4 := rfl
      rw [h1, h2, h3, h4, numberBits_add 5 _ _ _ (by omega), numberBits_add 5 _ _ _ (by omega), List.append_assoc]
    rw [parts]
    unfold lengthLengthBits
    rw [order_is.1]
    have h5 : Gen.Deflate.codeLengthBits = 3 := rfl
    rw [h5]
    simp only [List.append_assoc]
  · intro s hs h0
    have ⟨h1, h2⟩ := l5 s hs h0
    exact genCodes_sends cl1 h1 h2
  · intro s hs h0
    have ⟨h1, h2⟩ := d5 s hs h0
    exact genCodes_sends cd1 h1 h2

/-! ## A block -/

theorem header_bits (last : Bool) : headerOf last 0 = numberBits 3 last.toNat ∧ headerOf last 1 = numberBits 3 (2 + last.toNat) ∧ headerOf last 2 = numberBits 3 (4 + last.toNat) := by
  cases last <;> decide +kernel

/-- `_tr_stored_block` sends a stored block, whose bytes begin where a byte does. -/
theorem storedBlock_spec {rules : Rules} {reaches : Nat → Nat → Bool} {history out bytes : ByteArray} (hs : bytes.size < 2 ^ 16) (last : Bool) {b : Bits} (hb : b.Right) :
    (storedBlock bytes last b).Right ∧ ∃ bits, (storedBlock bytes last b).list = b.list ++ bits ∧ Block rules reaches history b.list.length out last bits (out ++ bytes) := by
  have three : last.toNat < 2 ^ 3 := by cases last <;> decide
  have ⟨a1, a2⟩ := Bits.send_spec hb three
  have ⟨c1, c2, n, c3, c4⟩ := Bits.windup_spec a1
  have ⟨d1, d2⟩ := Bits.send_spec c1 (value := bytes.size) (length := 16) hs
  have ⟨e1, e2⟩ := Bits.send_spec d1 (value := 65535 - bytes.size) (length := 16) (by omega)
  -- Four bytes behind whole bytes are whole bytes.
  have whole : (((b.send last.toNat 3).windup.send bytes.size 16).send (65535 - bytes.size) 16).valid = 0 := by
    have h1 := congrArg List.length e2
    have h2 := congrArg List.length d2
    rw [List.length_append, numberBits_length, Bits.list_length] at h1
    rw [List.length_append, numberBits_length, Bits.list_length (b.send last.toNat 3).windup, c2] at h2
    have := e1.few
    omega
  unfold storedBlock
  dsimp only
  refine ⟨⟨e1.few, e1.small⟩, _, ?_, Block.stored (bytes := bytes) (fill := List.replicate n false) hs ?_⟩
  · rw [Bits.list_append whole, e2, d2, c3, a2]
    have two : numberBits 32 (bytes.size + 2 ^ 16 * (65535 - bytes.size)) = numberBits 16 bytes.size ++ numberBits 16 (65535 - bytes.size) :=
      numberBits_add 16 16 _ _ hs
    rw [two, (header_bits last).1]
    simp only [List.append_assoc]
  · rw [a2, List.length_append, numberBits_length] at c4
    rw [List.length_replicate]
    exact c4

-- What is known of the codes is in lemmas, so that nobody has to compute them again.
attribute [local irreducible] Code.Leads Deflate.fixedCodes

/-- spec 062 FR17: whichever way `_tr_flush_block` takes, it sends a block of the format for what its symbols add to the output, and behind the last one zeros up to the end of a byte. A stored block has the bytes that the symbols stand for, up to
65,535. -/
theorem flushBlock_spec {rules : Rules} (hr : 30 ≤ rules.distanceCodes) {reaches : Nat → Nat → Bool} {history out bytes : ByteArray} {symbols : Array Symbol}
    (ha : Adds reaches out symbols.toList (out ++ bytes)) {stored : Option ByteArray} (hs : ∀ s ∈ stored, s = bytes ∧ s.size < 2 ^ 16) (size : Nat) (last : Bool) {b : Bits} (hb : b.Right) :
    (flushBlock symbols stored size last b).Right ∧ ∃ bits n, (flushBlock symbols stored size last b).list = b.list ++ bits ++ List.replicate n false ∧
      Block rules reaches history b.list.length out last bits (out ++ bytes) ∧
      if last then (b.list ++ bits).length + n = 8 * (((b.list ++ bits).length + 7) / 8) else n = 0 := by
  have small := ha.isSmall
  -- With the zeros behind it or not, the block is the same.
  have wind : ∀ {b' : Bits}, b'.Right → (∃ bits, b'.list = b.list ++ bits ∧ Block rules reaches history b.list.length out last bits (out ++ bytes)) →
      (if last then b'.windup else b').Right ∧ ∃ bits n, (if last then b'.windup else b').list = b.list ++ bits ++ List.replicate n false ∧
        Block rules reaches history b.list.length out last bits (out ++ bytes) ∧
        if last then (b.list ++ bits).length + n = 8 * (((b.list ++ bits).length + 7) / 8) else n = 0 := by
    intro b' h1 ⟨bits, h2, h3⟩
    cases last with
    | false => exact ⟨h1, bits, 0, by rw [List.replicate_zero, List.append_nil]; exact h2, h3, rfl⟩
    | true =>
      have ⟨w1, _, n, w3, w4⟩ := Bits.windup_spec h1
      exact ⟨w1, bits, n, by rw [← h2]; exact w3, h3, by rw [← h2]; exact w4⟩
  have ⟨t1, t2, t3, t4, t5⟩ := tally_spec small
  unfold flushBlock
  generalize tally symbols = both at *
  obtain ⟨literals, distances⟩ := both
  dsimp only at t1 t2 t3 t4 t5 ⊢
  generalize ((Trees.of literals distances).cost literals distances + 3 + 7) / 8 = optimal
  generalize (costOf literalsDescription literals (staticLiterals[·]!.2) + costOf distancesDescription distances (staticDistances[·]!.2) + 3 + 7) / 8 = static
  refine wind ?_ ?_
  all_goals
    split
    · next s h =>
      have ⟨h1, h2⟩ := hs s (by
        split at h
        · exact h
        · cases h)
      subst h1
      first
        | exact (storedBlock_spec (rules := rules) (reaches := reaches) (history := history) (out := out) h2 last hb).1
        | exact (storedBlock_spec h2 last hb).2
    · split
      · have static3 : 2 + last.toNat < 2 ^ 3 := by cases last <;> decide
        have ⟨a1, a2⟩ := Bits.send_spec hb static3
        have codes := static_codes small
        have ⟨c1, c2⟩ := compressBlock_spec codes small a1
        first
          | exact c1
          | refine ⟨_, c2.trans ?_, .fixed (codes.encodes ha) codes.ends.2⟩
            rw [a2, (header_bits last).2.1]
            simp only [List.append_assoc]
      · have dynamic3 : 4 + last.toNat < 2 ^ 3 := by cases last <;> decide
        have ⟨a1, a2⟩ := Bits.send_spec hb dynamic3
        obtain ⟨codes, description, d1, d2, d3, d4, d5⟩ := trees_send (rules := rules) hr (distances := distances) t3 a1
        have has : HasCodes (genCodes (Trees.of literals distances).literals) (genCodes (Trees.of literals distances).distances) codes symbols.toList := by
          refine ⟨fun b h => d4 _ (Nat.lt_of_lt_of_le (UInt8.toNat_lt b) (by decide)) (t4 b h), fun l d h => d4 _ ?_ (t5 l d h).1, fun l d h => d5 _ ?_ (t5 l d h).2, d4 256 (by decide) t3⟩
          · obtain ⟨_, h2, _, _⟩ := small _ h
            have := lengthCode_lt (l - 3) (by omega)
            unfold lengthSymbol; omega
          · obtain ⟨_, _, h3, h4⟩ := small _ h
            exact (dCode_spec (dist := d - 1) (by omega)).1
        have ⟨c1, c2⟩ := compressBlock_spec has small d2
        first
          | exact c1
          | refine ⟨_, c2.trans ?_, .dynamic d1 (has.encodes ha) has.ends.2⟩
            rw [d3, a2, (header_bits last).2.2]
            simp only [List.append_assoc]

end Compression.Encoders.Zlib
