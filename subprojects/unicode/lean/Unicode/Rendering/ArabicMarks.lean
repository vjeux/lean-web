import Unicode.Normalization.Parts

/-!
# The order of Arabic marks for display (UAX #53, AMTRA)

A font puts marks outside of each other in the order in which they come. In canonical order an Arabic vowel stands before the shadda that it belongs on, and a hamza behind both, though it is a part of the letter. `arabicMarkOrder` is the order that §3.2 of the annex
makes of it for display; a text that is stored keeps the one that it has (§5.6/requirement-1).

`areEquivalent_arabicMarkOrder` and `arabicMarkOrder_eq` are what §3.2/prose-3 and §2/prose-8 ask: the result is canonically equivalent to the text, and it is the same one for all equivalent texts.
-/

namespace Unicode.Database

variable (db : Database)

/-- UAX #53 §3.2/1/item-3, of the marks of one row: the shaddas, which alone have class 33, go to its beginning. [UAX #53: 5.2/requirement-1] -/
def shaddasFirst (marks : List Nat) : List Nat :=
  marks.filter (fun c => db.canonicalCombiningClass c == 33) ++ marks.filter fun c => db.canonicalCombiningClass c != 33

/-- UAX #53 §3.2/1/item-4 and §3.2/1/item-5: where the marks of a class begin with some that belong to the letter itself (§3.1/prose-1, the property Modifier_Combining_Mark), these go to the beginning of the row, before whatever is there. The marks of one class
stand together, for the row was in canonical order. -/
def modifiersFirst (ccc : Nat) (marks : List Nat) : List Nat :=
  let before := marks.takeWhile fun c => db.canonicalCombiningClass c != ccc
  let rest := marks.dropWhile fun c => db.canonicalCombiningClass c != ccc
  let isMoved (c : Nat) := db.canonicalCombiningClass c == ccc && db.isModifierCombiningMark c
  rest.takeWhile isMoved ++ (before ++ rest.dropWhile isMoved)

/-- UAX #53 §3.2/1/item-2, for one row S: the three steps, one after the other. -/
def arabicOrderOfMarks (marks : List Nat) : List Nat := db.modifiersFirst 220 (db.modifiersFirst 230 (db.shaddasFirst marks))

/-- UAX #53 §3.2/1/item-2, for a text in NFD: each row of characters that are no starters, as long as it can be, by itself. `row` is what was passed of the one that is being read, the last one first. -/
def arabicOrderAfter (row : List Nat) : (text : List Nat) → List Nat
  | [] => db.arabicOrderOfMarks row.reverse
  | c :: text => match db.isStarter c with
    | true => db.arabicOrderOfMarks row.reverse ++ c :: arabicOrderAfter [] text
    | false => arabicOrderAfter (c :: row) text

/-- UAX #53 §3.2/1, AMTRA: NFD (§3.2/1/item-1), and then each row of marks as above. The annex gives it a combining character sequence with an Arabic mark; a text may be given to it whole, for where no such mark is, it is NFD (`arabicMarkOrder_of_others`). [UAX #53: 3/prose-1; 3.2/prose-2] -/
def arabicMarkOrder (text : List Nat) : List Nat := db.arabicOrderAfter [] (db.normalize .nfd text)

variable {db}

/-! ## Each step keeps the text equivalent -/

theorem of_mem_takeWhile {p : Nat → Bool} {l : List Nat} {c : Nat} (h : c ∈ l.takeWhile p) : p c = true := List.all_eq_true.1 List.all_takeWhile c h

/-- Two rows of marks that have no class in common may change places: the canonical ordering makes the same of both. -/
theorem order_exchange_rows {a b : List Nat} (ha : ∀ c ∈ a, db.isStarter c = false) (hb : ∀ c ∈ b, db.isStarter c = false)
    (hne : ∀ c ∈ a, ∀ d ∈ b, db.canonicalCombiningClass c ≠ db.canonicalCombiningClass d) (rest : List Nat) : db.order (a ++ (b ++ rest)) = db.order (b ++ (a ++ rest)) := by
  have one {c : Nat} (hc : db.isStarter c = false) : 0 < db.canonicalCombiningClass c := by
    have : db.canonicalCombiningClass c ≠ 0 := fun h => by rw [isStarter, h] at hc; cases hc
    omega
  have swap {c d : Nat} (hc : db.isStarter c = false) (hd : db.isStarter d = false) (hne : db.canonicalCombiningClass c ≠ db.canonicalCombiningClass d) (rest : List Nat) :
      db.order (c :: d :: rest) = db.order (d :: c :: rest) := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (db.order_of_exchange (.here rest (db.isReorderable_iff.2 ⟨one hc, h⟩))).symm
    · exact db.order_of_exchange (.here rest (db.isReorderable_iff.2 ⟨one hd, h⟩))
  have past {c : Nat} (hc : db.isStarter c = false) (b : List Nat) (hb : ∀ d ∈ b, db.isStarter d = false) (hne : ∀ d ∈ b, db.canonicalCombiningClass c ≠ db.canonicalCombiningClass d) (rest : List Nat) :
      db.order (c :: (b ++ rest)) = db.order (b ++ c :: rest) := by
    induction b with
    | nil => rfl
    | cons d b ih =>
      rw [List.cons_append, swap hc (hb d (by simp)) (hne d (by simp))]
      exact db.order_append_congr [d] (ih (fun x hx => hb x (List.mem_cons_of_mem d hx)) fun x hx => hne x (List.mem_cons_of_mem d hx))
  induction a with
  | nil => rfl
  | cons c a ih =>
    have h1 := db.order_append_congr [c] (ih (fun x hx => ha x (List.mem_cons_of_mem c hx)) fun x hx => hne x (List.mem_cons_of_mem c hx))
    exact h1.trans (past (ha c (by simp)) b hb (hne c (by simp)) (a ++ rest))

theorem mem_shaddasFirst {c : Nat} {marks : List Nat} : c ∈ db.shaddasFirst marks ↔ c ∈ marks := by
  rw [shaddasFirst, List.mem_append, List.mem_filter, List.mem_filter]
  cases h : db.canonicalCombiningClass c == 33 <;> simp [bne, h]

theorem order_shaddasFirst {marks : List Nat} (hm : ∀ c ∈ marks, db.isStarter c = false) (rest : List Nat) : db.order (db.shaddasFirst marks ++ rest) = db.order (marks ++ rest) := by
  rw [shaddasFirst, List.append_assoc]
  induction marks with
  | nil => rfl
  | cons c marks ih =>
    have hm' := fun d hd => hm d (List.mem_cons_of_mem c hd)
    rw [List.filter_cons, List.filter_cons]
    cases hc : db.canonicalCombiningClass c == 33 with
    | true => simpa [bne, hc] using db.order_append_congr [c] (ih hm')
    | false =>
      have hr := order_exchange_rows (db := db) (a := marks.filter fun c => db.canonicalCombiningClass c == 33) (b := [c]) (fun d hd => hm' d (List.mem_filter.1 hd).1)
        (by simpa using hm c (by simp)) (fun d hd e he => by
          have h1 := (List.mem_filter.1 hd).2
          rw [List.mem_singleton.1 he]; intro h; rw [h] at h1; rw [h1] at hc; cases hc) (marks.filter (fun c => db.canonicalCombiningClass c != 33) ++ rest)
      simpa [bne, hc] using hr.trans (db.order_append_congr [c] (ih hm'))

theorem mem_modifiersFirst {ccc c : Nat} {marks : List Nat} : c ∈ db.modifiersFirst ccc marks ↔ c ∈ marks := by
  have h1 := List.takeWhile_append_dropWhile (p := fun c => db.canonicalCombiningClass c != ccc) (l := marks)
  have h2 := List.takeWhile_append_dropWhile (p := fun c => db.canonicalCombiningClass c == ccc && db.isModifierCombiningMark c)
    (l := marks.dropWhile fun c => db.canonicalCombiningClass c != ccc)
  rw [modifiersFirst]
  dsimp only
  conv => rhs; rw [← h1, ← h2]
  simp only [List.mem_append]
  exact ⟨fun h => h.elim (fun h => .inr (.inl h)) fun h => h.imp id .inr, fun h => h.elim (fun h => .inr (.inl h)) fun h => h.imp id .inr⟩

theorem order_modifiersFirst (ccc : Nat) {marks : List Nat} (hm : ∀ c ∈ marks, db.isStarter c = false) (rest : List Nat) :
    db.order (db.modifiersFirst ccc marks ++ rest) = db.order (marks ++ rest) := by
  have h1 := List.takeWhile_append_dropWhile (p := fun c => db.canonicalCombiningClass c != ccc) (l := marks)
  have h2 := List.takeWhile_append_dropWhile (p := fun c => db.canonicalCombiningClass c == ccc && db.isModifierCombiningMark c)
    (l := marks.dropWhile fun c => db.canonicalCombiningClass c != ccc)
  have hmem {c : Nat} := (mem_modifiersFirst (db := db) (ccc := ccc) (marks := marks) (c := c)).1
  rw [modifiersFirst] at hmem ⊢
  dsimp only at hmem ⊢
  rw [List.append_assoc, List.append_assoc, order_exchange_rows (fun c hc => hm c (hmem (by simp [hc]))) (fun c hc => hm c (hmem (by simp [hc]))) fun c hc d hd h => ?_, ← List.append_assoc (List.takeWhile _ (List.dropWhile _ _)), h2,
    ← List.append_assoc, h1]
  have h3 := of_mem_takeWhile hc
  have h4 := of_mem_takeWhile hd
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h3 h4
  exact h4 (h ▸ h3.1)

theorem mem_arabicOrderOfMarks {c : Nat} {marks : List Nat} : c ∈ db.arabicOrderOfMarks marks ↔ c ∈ marks := by
  rw [arabicOrderOfMarks, mem_modifiersFirst, mem_modifiersFirst, mem_shaddasFirst]

theorem order_arabicOrderOfMarks {marks : List Nat} (hm : ∀ c ∈ marks, db.isStarter c = false) (rest : List Nat) : db.order (db.arabicOrderOfMarks marks ++ rest) = db.order (marks ++ rest) := by
  rw [arabicOrderOfMarks, order_modifiersFirst 220 fun c hc => hm c (mem_shaddasFirst.1 (mem_modifiersFirst.1 hc)), order_modifiersFirst 230 fun c hc => hm c (mem_shaddasFirst.1 hc), order_shaddasFirst hm]

theorem mem_arabicOrderAfter {c : Nat} {row text : List Nat} : c ∈ db.arabicOrderAfter row text ↔ c ∈ row ∨ c ∈ text := by
  induction text generalizing row with
  | nil => simp [arabicOrderAfter, mem_arabicOrderOfMarks]
  | cons d text ih =>
    rw [arabicOrderAfter]
    cases db.isStarter d with
    | true => simp [mem_arabicOrderOfMarks, ih]
    | false => simp [ih, or_left_comm, or_assoc]

theorem order_arabicOrderAfter {row : List Nat} (hr : ∀ c ∈ row, db.isStarter c = false) (text : List Nat) : db.order (db.arabicOrderAfter row text) = db.order (row.reverse ++ text) := by
  have hr' : ∀ c ∈ row.reverse, db.isStarter c = false := by simpa using hr
  induction text generalizing row with
  | nil => simpa [arabicOrderAfter] using order_arabicOrderOfMarks hr' []
  | cons c text ih =>
    rw [arabicOrderAfter]
    cases hc : db.isStarter c with
    | true =>
      dsimp only
      rw [order_arabicOrderOfMarks hr']
      exact db.order_append_congr row.reverse (db.order_append_congr [c] (ih (row := []) (by simp) (by simp)))
    | false =>
      dsimp only
      have hrow : ∀ d ∈ c :: row, db.isStarter d = false := fun d hd => (List.mem_cons.1 hd).elim (fun e => e ▸ hc) (hr d)
      rw [ih (row := c :: row) hrow fun d hd => hrow d (List.mem_reverse.1 hd)]
      simp

/-! ## What the annex asks of the result -/

/-- spec 061 FR9: UAX #53 §3.2/prose-3: the result is canonically equivalent to the text. -/
theorem areEquivalent_arabicMarkOrder (h : db ∈ editions) (text : List Nat) : db.areEquivalent false (db.arabicMarkOrder text) text = true := by
  rw [areEquivalent, beq_iff_eq]
  have hf := (editions_are_normalizing h).isFull_decomposition (isCompatible := false) (text := text)
  have hp : ∀ c ∈ db.arabicMarkOrder text, db.mapping? false c = none := fun c hc => hf c ((mem_arabicOrderAfter.1 hc).resolve_left List.not_mem_nil)
  have hd : db.decomposition false (db.arabicMarkOrder text) = db.order (db.arabicMarkOrder text) := by rw [decomposition, flatMap_decompose hp]
  rw [hd, arabicMarkOrder, order_arabicOrderAfter (by simp), List.reverse_nil, List.nil_append]
  exact db.order_order _

/-- spec 061 FR9: UAX #53 §2/requirement-1 and §2/prose-8: canonically equivalent texts get the same order, and so look the same. -/
theorem arabicMarkOrder_eq (h : db ∈ editions) {a b : List Nat} (he : db.areEquivalent false a b = true) : db.arabicMarkOrder a = db.arabicMarkOrder b := by
  rw [arabicMarkOrder, arabicMarkOrder, (areEquivalent_iff h .nfd a b).1 he]

/-- What is no shadda and doesn't belong to its letter stays in canonical order. [UAX #53: 3.2/prose-2] -/
theorem arabicMarkOrder_of_others {text : List Nat} (hs : ∀ c ∈ db.normalize .nfd text, db.canonicalCombiningClass c ≠ 33 ∧ db.isModifierCombiningMark c = false) :
    db.arabicMarkOrder text = db.normalize .nfd text := by
  have one (ccc : Nat) {marks : List Nat} (hm : ∀ c ∈ marks, db.isModifierCombiningMark c = false) : db.modifiersFirst ccc marks = marks := by
    have h1 := List.takeWhile_append_dropWhile (p := fun c => db.canonicalCombiningClass c != ccc) (l := marks)
    have h2 : ∀ l : List Nat, (∀ c ∈ l, db.isModifierCombiningMark c = false) → l.takeWhile (fun c => db.canonicalCombiningClass c == ccc && db.isModifierCombiningMark c) = [] ∧
        l.dropWhile (fun c => db.canonicalCombiningClass c == ccc && db.isModifierCombiningMark c) = l := by
      intro l hl
      cases l with
      | nil => exact ⟨rfl, rfl⟩
      | cons c l => constructor <;> simp [hl c (by simp)]
    have h3 := h2 (marks.dropWhile fun c => db.canonicalCombiningClass c != ccc) fun c hc => hm c ((List.dropWhile_sublist _).subset hc)
    rw [modifiersFirst]; dsimp only
    rw [h3.1, h3.2, List.nil_append, h1]
  have row {marks : List Nat} (hm : ∀ c ∈ marks, db.canonicalCombiningClass c ≠ 33 ∧ db.isModifierCombiningMark c = false) : db.arabicOrderOfMarks marks = marks := by
    have hsh : db.shaddasFirst marks = marks := by
      rw [shaddasFirst, List.filter_eq_nil_iff.2 (by simpa using fun c hc => (hm c hc).1), List.filter_eq_self.2 (by simpa using fun c hc => (hm c hc).1), List.nil_append]
    rw [arabicOrderOfMarks, hsh, one 230 fun c hc => (hm c hc).2, one 220 fun c hc => (hm c hc).2]
  rw [arabicMarkOrder]
  generalize db.normalize .nfd text = text at hs
  suffices ∀ row, (∀ c ∈ row, db.canonicalCombiningClass c ≠ 33 ∧ db.isModifierCombiningMark c = false) → db.arabicOrderAfter row text = row.reverse ++ text from by simpa using this [] (by simp)
  induction text with
  | nil => intro r hr; rw [arabicOrderAfter, row (by simpa using hr), List.append_nil]
  | cons c text ih =>
    intro r hr
    have ih := ih fun d hd => hs d (List.mem_cons_of_mem c hd)
    rw [arabicOrderAfter]
    cases db.isStarter c with
    | true => dsimp only; rw [row (by simpa using hr), ih [] (by simp)]; rfl
    | false => dsimp only; rw [ih (c :: r) (fun d hd => (List.mem_cons.1 hd).elim (fun e => e ▸ hs c (by simp)) (hr d))]; simp

theorem arabicOrderAfter_starter {s : Nat} (hs : db.isStarter s = true) (before row text : List Nat) :
    db.arabicOrderAfter row (before ++ s :: text) = db.arabicOrderAfter row before ++ s :: db.arabicOrderAfter [] text := by
  induction before generalizing row with
  | nil => rw [List.nil_append, arabicOrderAfter.eq_def db row (s :: text)]; dsimp only; rw [hs, arabicOrderAfter]
  | cons c before ih =>
    rw [List.cons_append, arabicOrderAfter, arabicOrderAfter]
    cases db.isStarter c with
    | true => simp [ih]
    | false => exact ih (c :: row)

/-- spec 061 FR9: UAX #53 §4.2/prose-1, the second sentence: a U+034F between two marks keeps them in their order: what is before it and what is behind it are put in order each by itself. [UAX #53: 4.2/prose-1/2; explains: 4.2/prose-1/1] -/
theorem arabicMarkOrder_joiner (h : db ∈ editions) (a b : List Nat) : db.arabicMarkOrder (a ++ 0x34F :: b) = db.arabicMarkOrder a ++ 0x34F :: db.arabicMarkOrder b := by
  have hj : ∀ db ∈ editions, db.isStarter 0x34F = true ∧ db.mapping? false 0x34F = none := by simp only [editions, List.forall_mem_cons]; decide +kernel
  obtain ⟨hs, hm⟩ := hj db h
  have hd : db.normalize .nfd (a ++ 0x34F :: b) = db.normalize .nfd a ++ 0x34F :: db.normalize .nfd b := by
    show db.order _ = db.order _ ++ 0x34F :: db.order _
    rw [List.flatMap_append, List.flatMap_cons, show Form.nfd.isCompatible = false from rfl, decompose_of_none hm, List.cons_append, List.nil_append, db.order_append hs, order_starter hs]
  rw [arabicMarkOrder, hd, arabicOrderAfter_starter hs]; rfl

end Unicode.Database
