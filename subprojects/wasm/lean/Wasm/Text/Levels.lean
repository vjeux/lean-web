import Wasm.Text.Phrases

/-!
# Blocks are closed in each sequence of instructions, in any context

(spec 016 FR2)
-/

namespace Wasm.Text

variable {J J' : IdCtxt} {name : Option Name} {us vs : List String} {d e f : Nat} {w : String}

/-! ## Brackets and blocks that are open -/

def isEnd (w : String) : Bool := w == "end" || w == "delegate"
def isDivider (w : String) : Bool := w == "else" || w == "catch" || w == "catch_all"

/-- How many brackets and blocks are open behind these words, with `b` brackets and `d` blocks in front of them. What is in brackets opens and closes no block of theirs. There is no answer where something is closed or divided that isn't open. -/
def follow : (b d : Nat) → List String → Option (Nat × Nat)
  | b, d, [] => some (b, d)
  | b, d, w :: ws =>
    if w = "(" then follow (b + 1) d ws
    else if w = ")" then if b = 0 then none else follow (b - 1) d ws
    else if b ≠ 0 then follow b d ws
    else if isBlockWord w then follow 0 (d + 1) ws
    else if isEnd w then if d = 0 then none else follow 0 (d - 1) ws
    else if isDivider w then if d = 0 then none else follow 0 d ws
    else follow 0 d ws

theorem follow_append (us vs : List String) (b d : Nat) : follow b d (us ++ vs) = (follow b d us).bind fun p => follow p.1 p.2 vs := by
  induction us generalizing b d with
  | nil => rfl
  | cons w us ih =>
    rw [List.cons_append, follow, follow]
    repeat' split
    all_goals first | rfl | exact ih _ _

/-- From `d` open blocks to `e`, outside of brackets. -/
def Follows (d : Nat) (us : List String) (e : Nat) : Prop := follow 0 d us = some (0, e)

theorem Follows.append (h : Follows d us e) (h' : Follows e vs f) : Follows d (us ++ vs) f := by unfold Follows at *; rw [follow_append, h]; exact h'

theorem follows_nil : Follows d [] d := rfl

theorem follow_more {b b' k : Nat} (h : follow b d us = some (b', e)) : follow b (d + k) us = some (b', e + k) := by
  induction us generalizing b d with
  | nil => cases h; rfl
  | cons w us ih =>
    rw [follow] at h ⊢
    repeat' split at h
    all_goals first | (cases h; done) | skip
    · next h₁ => rw [ite_eq_left h₁]; exact ih h
    · next h₁ h₂ h₃ => rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right h₃]; exact ih h
    · next h₁ h₂ h₃ => rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃]; exact ih h
    · next h₁ h₂ h₃ h₄ => rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_left h₄, Nat.add_right_comm]; exact ih h
    · next h₁ h₂ h₃ h₄ h₅ h₆ => rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄, ite_eq_left h₅, ite_eq_right (by omega), Nat.sub_add_comm (by omega)]; exact ih h
    · next h₁ h₂ h₃ h₄ h₅ h₆ h₇ => rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄, ite_eq_right h₅, ite_eq_left h₆, ite_eq_right (by omega)]; exact ih h
    · next h₁ h₂ h₃ h₄ h₅ h₆ => rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄, ite_eq_right h₅, ite_eq_right h₆]; exact ih h

/-- Well nested, and each block in it is closed. -/
def Closed (us : List String) : Prop := Follows 0 us 0

theorem Closed.at (h : Closed us) (d : Nat) : Follows d us d := by have := follow_more (k := d) h; simpa [Follows] using this

/-! What each kind of word does. -/

theorem follow_open {b : Nat} : follow b d ("(" :: us) = follow (b + 1) d us := by rw [follow, ite_eq_left rfl]
theorem follow_close {b : Nat} : follow (b + 1) d (")" :: us) = follow b d us := by rw [follow, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by omega)]; rfl
theorem follow_in {b : Nat} (h : w ≠ "(" ∧ w ≠ ")") : follow (b + 1) d (w :: us) = follow (b + 1) d us := by rw [follow, ite_eq_right h.1, ite_eq_right h.2, ite_eq_left (by omega)]

theorem structure_words {w : String} (h : w ∈ structure_) : w ≠ "(" ∧ w ≠ ")" := by
  have all : ∀ w ∈ structure_, w ≠ "(" ∧ w ≠ ")" := by decide
  exact all w h

theorem follow_block (h : isBlockWord w = true) : follow 0 d (w :: us) = follow 0 (d + 1) us := by
  have n := structure_words (block_next h)
  rw [follow, ite_eq_right n.1, ite_eq_right n.2, ite_eq_right (by decide), ite_eq_left h]

theorem follow_end (h : isEnd w = true) : follow 0 (d + 1) (w :: us) = follow 0 d us := by
  have n : w ≠ "(" ∧ w ≠ ")" ∧ ¬isBlockWord w = true := by simp only [isEnd, Bool.or_eq_true, beq_iff_eq] at h; rcases h with rfl | rfl <;> decide
  rw [follow, ite_eq_right n.1, ite_eq_right n.2.1, ite_eq_right (by decide), ite_eq_right n.2.2, ite_eq_left h, ite_eq_right (by omega)]; rfl

theorem follow_divider (h : isDivider w = true) : follow 0 (d + 1) (w :: us) = follow 0 (d + 1) us := by
  have n : w ≠ "(" ∧ w ≠ ")" ∧ ¬isBlockWord w = true ∧ ¬isEnd w = true := by simp only [isDivider, Bool.or_eq_true, beq_iff_eq] at h; rcases h with (rfl | rfl) | rfl <;> decide
  rw [follow, ite_eq_right n.1, ite_eq_right n.2.1, ite_eq_right (by decide), ite_eq_right n.2.2.1, ite_eq_right n.2.2.2, ite_eq_left h, ite_eq_right (by omega)]

theorem follow_other (h : w ≠ "(" ∧ w ≠ ")") (q : w ∉ structure_) : follow 0 d (w :: us) = follow 0 d us := by
  have n₁ : ¬isBlockWord w = true := fun h => q (block_next h)
  have n₂ : ¬isEnd w = true := fun h => q (by simp only [isEnd, Bool.or_eq_true, beq_iff_eq] at h; rcases h with rfl | rfl <;> decide)
  have n₃ : ¬isDivider w = true := fun h => q (by simp only [isDivider, Bool.or_eq_true, beq_iff_eq] at h; rcases h with (rfl | rfl) | rfl <;> decide)
  rw [follow, ite_eq_right h.1, ite_eq_right h.2, ite_eq_right (by decide), ite_eq_right n₁, ite_eq_right n₂, ite_eq_right n₃]

theorem follow_inside {b : Nat} (h : Closing b us) : follow (b + 1) d us = some (1, d) := by
  induction us generalizing b with
  | nil => rw [closing_nil.mp h]; rfl
  | cons w us ih =>
    by_cases h₁ : w = "("
    · subst h₁; rw [follow_open]; exact ih (closing_open.mp h)
    · by_cases h₂ : w = ")"
      · subst h₂
        obtain ⟨c, rfl, h'⟩ := closing_close.mp h
        rw [follow_close]; exact ih h'
      · rw [follow_in ⟨h₁, h₂⟩]; exact ih ((closing_other ⟨h₁, h₂⟩).mp h)

theorem follows_group (h : Balanced us) : Follows d ("(" :: (us ++ [")"])) d := by
  unfold Follows
  rw [follow_open, follow_append, follow_inside (balanced_iff.mp h)]; rfl

theorem follow_quiet {b : Nat} (h : Closing b us) (q : ∀ w ∈ us, w ∉ structure_) : follow b d us = some (0, d) := by
  induction us generalizing b with
  | nil => rw [closing_nil.mp h]; rfl
  | cons w us ih =>
    have q' : ∀ v ∈ us, v ∉ structure_ := fun v hv => q v (List.mem_cons_of_mem _ hv)
    have qw := q w (List.mem_cons_self ..)
    by_cases h₁ : w = "("
    · subst h₁; rw [follow_open]; exact ih (closing_open.mp h) q'
    · by_cases h₂ : w = ")"
      · subst h₂
        obtain ⟨c, rfl, h'⟩ := closing_close.mp h
        rw [follow_close]; exact ih h' q'
      · have h' := (closing_other ⟨h₁, h₂⟩).mp h
        cases b with
        | zero => rw [follow_other ⟨h₁, h₂⟩ qw]; exact ih h' q'
        | succ b => rw [follow_in ⟨h₁, h₂⟩]; exact ih h' q'

theorem Fine.follows (h : Fine us) : Follows d us d := follow_quiet (balanced_iff.mp h.balanced) h.quiet

theorem follow_closing {b : Nat} (h : follow b d us = some (0, e)) : Closing b us := by
  induction us generalizing b d with
  | nil => cases h; exact closing_nil.mpr rfl
  | cons w us ih =>
    by_cases h₁ : w = "("
    · subst h₁; rw [follow_open] at h; exact closing_open.mpr (ih h)
    · by_cases h₂ : w = ")"
      · subst h₂
        cases b with
        | zero => rw [follow, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl] at h; cases h
        | succ b => rw [follow_close] at h; exact closing_close.mpr ⟨b, rfl, ih h⟩
      · refine (closing_other ⟨h₁, h₂⟩).mpr ?_
        cases b with
        | succ b => rw [follow_in ⟨h₁, h₂⟩] at h; exact ih h
        | zero =>
          rw [follow, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right (by decide)] at h
          split at h
          · exact ih h
          · split at h
            · split at h
              · cases h
              · exact ih h
            · split at h
              · split at h
                · cases h
                · exact ih h
              · exact ih h

theorem Closed.balanced (h : Closed us) : Balanced us := balanced_iff.mpr (follow_closing h)

theorem follows_open (h : isBlockWord w = true) : Follows d [w] (d + 1) := by unfold Follows; rw [follow_block h]; rfl
theorem follows_end (h : isEnd w = true) : Follows (d + 1) [w] d := by unfold Follows; rw [follow_end h]; rfl
theorem follows_divider (h : isDivider w = true) : Follows (d + 1) [w] (d + 1) := by unfold Follows; rw [follow_divider h]; rfl

/-! ## Each phrase of instructions is closed, and begins as one -/

/-- Whether a word is the keyword of a plain instruction. -/
def isInstr (w : String) : Bool := (rowOf[w]?).isSome || keywordsByHand.contains w

/-- Whether an instruction begins with this word. -/
def isStart (w : String) : Bool := isInstr w || isBlockWord w

theorem start_block (h : isBlockWord w = true) : isStart w = true := by unfold isStart; rw [h, Bool.or_true]

theorem Found.start {v : Instr} (h : Found J (w :: us) v) : isStart w = true := by
  generalize e : w :: us = ws at h
  cases h with
  | row r _ => cases e; simp [isStart, isInstr, r]
  | hand d => cases e; simp [isStart, isInstr, d.keyword]

theorem start_all {p : String → Bool} (rows : (plainRows.all fun q => p q.1) = true) (hand : ∀ w ∈ keywordsByHand, p w = true) (blocks : ∀ w, isBlockWord w = true → p w = true) (h : isStart w = true) : p w = true := by
  simp only [isStart, isInstr, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨row, h⟩ := Option.isSome_iff_exists.mp h; exact List.all_eq_true.mp rows _ (row_mem h)
  · exact hand w (List.contains_iff_mem.mp h)
  · exact blocks w h

theorem start_calm (h : isStart w = true) : isCalm w = true ∨ isBlockWord w = true := by
  have := start_all (p := fun w => isCalm w || isBlockWord w) (by decide +kernel) (by decide +kernel) (fun w h => by simp [h]) h
  simpa using this

theorem start_letter (h : isStart w = true) : (w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') = true :=
  start_all (p := fun w => w.toList.head?.any fun c => 'a' ≤ c && c ≤ 'z') (by decide +kernel) (by decide +kernel) (fun w h => by
    simp only [isBlockWord, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide) h

/-- What begins instructions: nothing, a bracket in front of a keyword, or a keyword. -/
def BeginsSeq (us : List String) : Prop := us = [] ∨ (∃ w more, us = w :: more ∧ isStart w = true) ∨ ∃ w more, us = "(" :: w :: more ∧ isStart w = true

/-- What holds of a sequence in every context. -/
structure IsSeq (us : List String) : Prop where
  closed : Closed us
  begins : BeginsSeq us

theorem IsSeq.append (h : IsSeq us) (h' : IsSeq vs) : IsSeq (us ++ vs) := by
  refine ⟨Follows.append h.closed h'.closed, ?_⟩
  rcases h.begins with rfl | ⟨w, more, rfl, hw⟩ | ⟨w, more, rfl, hw⟩
  · exact h'.begins
  · exact .inr (.inl ⟨w, more ++ vs, rfl, hw⟩)
  · exact .inr (.inr ⟨w, more ++ vs, rfl, hw⟩)

theorem isSeq_nil : IsSeq [] := ⟨rfl, .inl rfl⟩

theorem IsSeq.flatten {uss : List (List String)} (h : ∀ us ∈ uss, IsSeq us) : IsSeq uss.flatten := by
  induction uss with
  | nil => exact isSeq_nil
  | cons us uss ih => exact (h us (List.mem_cons_self ..)).append (ih fun vs hm => h vs (List.mem_cons_of_mem _ hm))

theorem calm_structure {w : String} (h : isCalm w = true) : w ∉ structure_ := fun hw => (calm_words h).2.2 w hw rfl
theorem calm_word {w : String} (h : isCalm w = true) : w ≠ "(" ∧ w ≠ ")" := by
  have n : isCalm "(" = false ∧ isCalm ")" = false := by decide +kernel
  constructor <;> rintro rfl
  · rw [n.1] at h; cases h
  · rw [n.2] at h; cases h

theorem plain_seq {i : Instr} (g : Spec.Tplaininstr_ J us i) : IsSeq us := by
  have h := plain_words.mp g
  have first : ∃ w more, us = w :: more := by cases h <;> exact ⟨_, _, rfl⟩
  obtain ⟨w, more, rfl⟩ := first
  exact ⟨((fine_word (calm_word h.calm) (calm_structure h.calm)).append h.fine).follows, .inr (.inl ⟨w, more, rfl, h.start⟩)⟩

theorem repeated_fine {id? : Option Name} {bs? : Option (List String)} (same : id?.isSome = bs?.isSome) (each : ∀ nm bs, (nm, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs nm) : Fine (bs?.getD []) := option_fine id_fine same each

theorem bracket_seq {w : String} {more : List String} (h : Balanced (w :: more)) (hw : isStart w = true) : IsSeq ("(" :: (w :: more ++ [")"])) := ⟨follows_group h, .inr (.inr ⟨w, more ++ [")"], rfl, hw⟩)⟩

theorem block_word {w : String} (h : isBlockWord w = true) : Balanced [w] := balanced_word (structure_words (block_next h))

/-- From the head of a block to its end. -/
theorem block_seq (hw : isBlockWord w = true) (h : Follows 1 us 1) {e : String} (he : isEnd e = true) (h' : Fine vs) : IsSeq (w :: (us ++ e :: vs)) := by
  refine ⟨?_, .inr (.inl ⟨w, _, rfl, start_block hw⟩)⟩
  exact (follows_open (d := 0) hw).append (h.append ((follows_end (d := 0) he).append h'.follows))

/-- A part of a block behind a word that divides it. -/
theorem part_follows {div : String} {again inner : List String} (hd : isDivider div = true) (h : Fine again) (s : IsSeq inner) : Follows 1 (div :: (again ++ inner)) 1 := (follows_divider (d := 0) hd).append (h.follows.append (s.closed.at 1))

theorem follows_flatten {uss : List (List String)} (h : ∀ us ∈ uss, Follows 1 us 1) : Follows 1 uss.flatten 1 := by
  induction uss with
  | nil => exact follows_nil
  | cons us uss ih => exact (h us (List.mem_cons_self ..)).append (ih fun vs hm => h vs (List.mem_cons_of_mem _ hm))

theorem clause_fine {c : Catch} (g : Spec.Tcatch_ J us c) : Fine us ∨ ∃ word inner, us = "(" :: (word :: inner ++ [")"]) ∧ Balanced (word :: inner) ∧ (word = "catch" ∨ word = "catch_all" ∨ word = "catch_ref" ∨ word = "catch_all_ref") := by
  have b {as : List String} {word : String} (hw : word ≠ "(" ∧ word ≠ ")") (h : Balanced as) : Balanced (word :: as) := (balanced_word hw).append h
  rcases clause_words.mp g with ⟨as, bs, x, l, rfl, g, g', _⟩ | ⟨as, bs, x, l, rfl, g, g', _⟩ | ⟨as, l, rfl, g, _⟩ | ⟨as, l, rfl, g, _⟩
  · exact .inr ⟨"catch", as ++ bs, by simp, b (by decide) ((index_balanced g).append (index_balanced g')), .inl rfl⟩
  · exact .inr ⟨"catch_ref", as ++ bs, by simp, b (by decide) ((index_balanced g).append (index_balanced g')), .inr (.inr (.inl rfl))⟩
  · exact .inr ⟨"catch_all", as, by simp, b (by decide) (index_balanced g), .inr (.inl rfl)⟩
  · exact .inr ⟨"catch_all_ref", as, by simp, b (by decide) (index_balanced g), .inr (.inr (.inr rfl))⟩

theorem clause_follows {c : Catch} (g : Spec.Tcatch_ J us c) : Follows d us d := by
  rcases clause_fine g with h | ⟨word, inner, rfl, h, _⟩
  · exact h.follows
  · exact follows_group h

theorem mem_zip_of {α β : Type} {as : List α} {bs : List β} (same : as.length = bs.length) {b : β} (h : b ∈ bs) : ∃ a, (a, b) ∈ List.zip as bs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨as[i]'(by omega), List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩⟩

/-- A group in brackets, as a folded instruction is one. -/
def IsGroup (us : List String) : Prop := ∃ w more, us = "(" :: (w :: more ++ [")"]) ∧ Balanced (w :: more) ∧ isStart w = true

theorem IsGroup.seq (h : IsGroup us) : IsSeq us := by obtain ⟨w, more, rfl, h, hw⟩ := h; exact bracket_seq h hw

theorem group_part {word : String} {inner : List String} (hw : word ≠ "(" ∧ word ≠ ")") (h : Balanced inner) : Balanced ("(" :: (word :: inner ++ [")"])) := balanced_group ((balanced_word hw).append h)

theorem phrases_closed : (∀ {J : IdCtxt} {us : List String} {is : List Instr}, Spec.Tfoldedinstr_ J us is → IsGroup us) ∧ ∀ {J : IdCtxt} {us : List String} {is : List Instr}, Spec.Tinstrs_ J us is → IsSeq us := by
  have seqs {iss : List (List Instr)} {bss : List (List String)} (same : iss.length = bss.length) (ih : ∀ i b, (i, b) ∈ List.zip iss bss → IsSeq b) : ∀ b ∈ bss, IsSeq b := fun b hb => by obtain ⟨i, hi⟩ := mem_zip_of same hb; exact ih i b hi
  -- The clauses of a `try`, written out and folded.
  have clauses {ids : List (Option Name)} {as : List (Option (List String))} {xs : List Idx} {bs bs' : List (List String)} {J : IdCtxt} (l₃ : ids.length = as.length) (l₂ : ids.length = xs.length) (l₄ : ids.length = bs.length) (l₅ : ids.length = bs'.length)
      (h₁ : ∀ i b, (i, b) ∈ List.zip ids as → i.isSome = b.isSome) (h₂ : ∀ i b, (i, b) ∈ List.zip ids as → ∀ nm bs, (nm, bs) ∈ zip? i b → Lexeme Spec.Tid bs nm) (h₃ : ∀ x b, (x, b) ∈ List.zip xs bs → Spec.Ttagidx_ J b x) (h₄ : ∀ b ∈ bs', IsSeq b) :
      Follows 1 ((List.zip as (List.zip bs bs')).map fun (a, b, b') => ["catch"] ++ a.getD [] ++ b ++ b').flatten 1 := by
    refine follows_flatten fun us hm => ?_
    obtain ⟨⟨a, b, b'⟩, hz, rfl⟩ := List.mem_map.mp hm
    have ma := List.of_mem_zip hz
    have mb := List.of_mem_zip ma.2
    obtain ⟨i, hi⟩ := mem_zip_of l₃ ma.1
    obtain ⟨x, hx⟩ := mem_zip_of (as := xs) (by omega) mb.1
    have := part_follows (div := "catch") (again := a.getD [] ++ b) (by decide) ((repeated_fine (h₁ i a hi) (h₂ i a hi)).append (indexed_fine (s := .tagidx) (h₃ x b hx))) (h₄ b' mb.2)
    simpa using this
  have folded {as bs : List (List String)} {xs : List TagIdx} {J : IdCtxt} (l₁ : as.length = xs.length) (h₁ : ∀ a x, (a, x) ∈ List.zip as xs → Spec.Ttagidx_ J a x) (h₂ : ∀ b ∈ bs, IsSeq b) :
      Balanced ((List.zip as bs).map fun (a, b) => ["(", "catch"] ++ a ++ b ++ [")"]).flatten := by
    have all : ∀ (uss : List (List String)), (∀ us ∈ uss, Balanced us) → Balanced uss.flatten := by
      intro uss h
      induction uss with
      | nil => exact balanced_nil
      | cons us uss ih => exact (h us (List.mem_cons_self ..)).append (ih fun vs hm => h vs (List.mem_cons_of_mem _ hm))
    refine all _ fun us hm => ?_
    obtain ⟨⟨a, b⟩, hz, rfl⟩ := List.mem_map.mp hm
    have m := List.of_mem_zip hz
    obtain ⟨x, hx⟩ := mem_zip_of l₁.symm m.1
    have g := h₁ a x (mem_zip_swap hx)
    simpa using group_part (word := "catch") (by decide) ((index_balanced (s := .tagidx) g).append (h₂ b m.2).closed.balanced)
  refine ⟨@Spec.Tfoldedinstr_.rec (fun _ us _ _ => IsGroup us) (fun _ us _ _ => IsSeq us) (fun _ us _ _ => IsSeq us) (fun _ us _ _ => IsSeq us) ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18 ?c19 ?c20 ?c21,
    @Spec.Tinstrs_.rec (fun _ us _ _ => IsGroup us) (fun _ us _ _ => IsSeq us) (fun _ us _ _ => IsSeq us) (fun _ us _ _ => IsSeq us) ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18 ?c19 ?c20 ?c21⟩
  · -- A folded plain instruction.
    intro I bs i bs_1 is js g _ _ ih _
    obtain ⟨b, hb⟩ := plain_seq g
    have h := plain_words.mp g
    have first : ∃ w more, bs = w :: more := by cases h <;> exact ⟨_, _, rfl⟩
    obtain ⟨w, more, rfl⟩ := first
    exact ⟨w, more ++ bs_1, by simp, by simpa using b.balanced.append ih.closed.balanced, h.start⟩
  · intro I I' bs v bs_1 bt bs_2 is js gl gt _ _ ih _
    exact ⟨"block", bs ++ (bs_1 ++ bs_2), by simp, (block_word rfl).append ((label_fine gl).balanced.append ((block_fine gt).balanced.append ih.closed.balanced)), start_block rfl⟩
  · intro I I' bs v bs_1 bt bs_2 is js gl gt _ _ ih _
    exact ⟨"loop", bs ++ (bs_1 ++ bs_2), by simp, (block_word rfl).append ((label_fine gl).balanced.append ((block_fine gt).balanced.append ih.closed.balanced)), start_block rfl⟩
  · intro I is I' js? bs v bs_1 bt bs_2s iss bs_3 bs_4? ks gl gt same _ _ opt _ _ ihf ihs ihe _
    have c : Balanced bs_2s.flatten := (IsSeq.flatten fun us hm => by obtain ⟨i, hi⟩ := mem_zip_of same.symm hm; exact (ihf us i (mem_zip_swap hi)).seq).closed.balanced
    have e : Balanced ((bs_4?.map fun bs_4 => ["(", "else"] ++ bs_4 ++ [")"]).getD []) := by
      cases bs_4? with
      | none => exact balanced_nil
      | some bs_4 =>
        cases js? with
        | none => cases opt
        | some js => simpa using group_part (word := "else") (by decide) (ihe js bs_4 (by simp [zip?])).closed.balanced
    refine ⟨"if", bs ++ (bs_1 ++ (bs_2s.flatten ++ ("(" :: ("then" :: bs_3 ++ [")"]) ++ (bs_4?.map fun bs_4 => ["(", "else"] ++ bs_4 ++ [")"]).getD []))), by simp, ?_, start_block rfl⟩
    exact (block_word rfl).append ((label_fine gl).balanced.append ((block_fine gt).balanced.append (c.append ((group_part (by decide) ihs.closed.balanced).append e))))
  · intro I is I' iss bs v bs_1 bt bs_2 bs_3s xs bs_4s js gl gt _ l₁ l₂ l₃ h₁ _ _ ih ihs _
    have c := folded (by omega) h₁ (seqs l₃ ihs)
    refine ⟨"try", bs ++ (bs_1 ++ ("(" :: ("do" :: bs_2 ++ [")"]) ++ ((List.zip bs_3s bs_4s).map fun (bs_3, bs_4) => ["(", "catch"] ++ bs_3 ++ bs_4 ++ [")"]).flatten)), by simp, ?_, start_block rfl⟩
    exact (block_word rfl).append ((label_fine gl).balanced.append ((block_fine gt).balanced.append ((group_part (by decide) ih.closed.balanced).append c)))
  · intro I is I' iss js' bs v bs_1 bt bs_2 bs_3s xs bs_4s bs_5 js gl gt _ l₁ l₂ l₃ h₁ _ _ _ ih ihs ih' _
    have c := folded (by omega) h₁ (seqs l₃ ihs)
    refine ⟨"try", bs ++ (bs_1 ++ ("(" :: ("do" :: bs_2 ++ [")"]) ++ (((List.zip bs_3s bs_4s).map fun (bs_3, bs_4) => ["(", "catch"] ++ bs_3 ++ bs_4 ++ [")"]).flatten ++ "(" :: ("catch_all" :: bs_5 ++ [")"])))), by simp, ?_, start_block rfl⟩
    exact (block_word rfl).append ((label_fine gl).balanced.append ((block_fine gt).balanced.append ((group_part (by decide) ih.closed.balanced).append (c.append (group_part (by decide) ih'.closed.balanced)))))
  · intro I I' bs v bs_1 bt bs_2 is bs_3 l js gl gt _ g _ ih _
    refine ⟨"try", bs ++ (bs_1 ++ ("(" :: ("do" :: bs_2 ++ [")"]) ++ "(" :: ("delegate" :: bs_3 ++ [")"]))), by simp, ?_, start_block rfl⟩
    exact (block_word rfl).append ((label_fine gl).balanced.append ((block_fine gt).balanced.append ((group_part (by decide) ih.closed.balanced).append (group_part (by decide) (index_balanced (s := .labelidx) g)))))
  · intro I I' bs v bs_1 bt bs_2s cs bs_3 is js gl gt same each _ _ ih _
    have c : Balanced bs_2s.flatten := flatten_balanced fun us hm => by obtain ⟨c, hc⟩ := mem_zip_of same.symm hm; exact clause_whole (each us c (mem_zip_swap hc))
    refine ⟨"try_table", bs ++ (bs_1 ++ (bs_2s.flatten ++ bs_3)), by simp, ?_, start_block rfl⟩
    exact (block_word rfl).append ((label_fine gl).balanced.append ((block_fine gt).balanced.append (c.append ih.closed.balanced)))
  · intro I i bs g; exact plain_seq g
  · intro I i bs _ ih; exact ih
  · intro I ins bss same _ ih; exact IsSeq.flatten fun us hm => by obtain ⟨i, hi⟩ := mem_zip_of same hm; exact ih i us hi
  · intro I is js bs bs_1 _ _ ih ih'; exact ih.seq.append ih'
  · intro I i js bs bs_1 _ _ ih ih'; exact ih.append ih'
  · intro I bt is id? I' id'? bs bs_1 bs_2 bs_3? gl gt _ e₁ e₂ _ ih
    have := block_seq (w := "block") rfl ((label_fine gl).follows.append ((block_fine gt).follows.append (ih.closed.at 1))) (e := "end") rfl (repeated_fine e₁ e₂)
    simpa using this
  · intro I bt is id? I' id'? bs bs_1 bs_2 bs_3? gl gt _ e₁ e₂ _ ih
    have := block_seq (w := "loop") rfl ((label_fine gl).follows.append ((block_fine gt).follows.append (ih.closed.at 1))) (e := "end") rfl (repeated_fine e₁ e₂)
    simpa using this
  · intro I bt is js id? I' id_1? id_2? bs bs_1 bs_2 bs_3? bs_4 bs_5? gl gt _ e₁ e₂ _ e₃ e₄ _ _ ih ih'
    have := block_seq (w := "if") rfl ((label_fine gl).follows.append ((block_fine gt).follows.append ((ih.closed.at 1).append (part_follows (div := "else") rfl (repeated_fine e₁ e₂) ih')))) (e := "end") rfl (repeated_fine e₃ e₄)
    simpa using this
  · intro I bt is iss xs id? I' ids id_2? bs bs_1 bs_2 as bs_4s bs_5s bs_6? gl gt _ l₁ l₂ l₃ l₄ l₅ h₁ h₂ h₃ _ e₁ e₂ _ _ _ ih ihs
    have := block_seq (w := "try") rfl ((label_fine gl).follows.append ((block_fine gt).follows.append ((ih.closed.at 1).append (clauses l₃ l₂ l₄ l₅ h₁ h₂ h₃ (seqs (by omega) ihs))))) (e := "end") rfl (repeated_fine e₁ e₂)
    simpa using this
  · intro I bt is iss xs js id? I' ids id_3? id_2? bs bs_1 bs_2 as bs_4s bs_5s bs_6? bs_7 bs_8? gl gt _ l₁ l₂ l₃ l₄ l₅ h₁ h₂ h₃ _ e₁ e₂ _ e₃ e₄ _ _ _ _ ih ihs ih'
    have := block_seq (w := "try") rfl ((label_fine gl).follows.append ((block_fine gt).follows.append ((ih.closed.at 1).append ((clauses l₃ l₂ l₄ l₅ h₁ h₂ h₃ (seqs (by omega) ihs)).append (part_follows (div := "catch_all") rfl (repeated_fine e₁ e₂) ih')))))
      (e := "end") rfl (repeated_fine e₃ e₄)
    simpa using this
  · intro I bt is l id? I' id_2? bs bs_1 bs_2 bs_3? bs_4 gl gt _ e₁ e₂ g _ ih
    have := block_seq (w := "try") rfl ((label_fine gl).follows.append ((block_fine gt).follows.append (ih.closed.at 1))) (e := "delegate") rfl ((repeated_fine e₁ e₂).append (indexed_fine (s := .labelidx) g))
    simpa using this
  · intro I bt cs is id? I' id'? bs bs_1 bs_2s bs_3 bs_4? gl gt same each _ e₁ e₂ _ ih
    have c : Follows 1 bs_2s.flatten 1 := follows_flatten fun us hm => by obtain ⟨c, hc⟩ := mem_zip_of same hm; exact clause_follows (each c us hc)
    have := block_seq (w := "try_table") rfl ((label_fine gl).follows.append ((block_fine gt).follows.append (c.append (ih.closed.at 1)))) (e := "end") rfl (repeated_fine e₁ e₂)
    simpa using this
  · intro I I' bs v bs_1 bt bs_2 is bs_3? nm? i gl gt _ e₁ e₂ _ ih _
    have := block_seq (w := "if") rfl ((label_fine gl).follows.append ((block_fine gt).follows.append (ih.closed.at 1))) (e := "end") rfl (repeated_fine e₁.symm fun nm bs hm => e₂ bs nm (by revert hm; cases bs_3? <;> cases nm? <;> simp [zip?]; intro a b; exact ⟨b, a⟩))
    simpa using this

/-- What holds of every sequence of the grammar: it is well nested, blocks in it are closed, and it begins as an instruction. -/
theorem all_closed {is : List Instr} (h : Spec.Tinstrs_ J us is) : IsSeq us := phrases_closed.2 h

/-- A folded instruction is one group. -/
theorem fold_group {is : List Instr} (h : Spec.Tfoldedinstr_ J us is) : IsGroup us := phrases_closed.1 h

/-- What ends or divides a block. -/
def isStop (w : String) : Bool := isEnd w || isDivider w

theorem stop_words (h : isStop w = true) : w = "end" ∨ w = "delegate" ∨ w = "else" ∨ w = "catch" ∨ w = "catch_all" := by
  simp only [isStop, isEnd, isDivider, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

theorem stop_structure (h : isStop w = true) : w ∈ structure_ := by rcases stop_words h with rfl | rfl | rfl | rfl | rfl <;> decide

/-- What is closed has no end and no divider of a block that is around it. -/
theorem not_closed {a c : List String} (h : Closed a) (hv : isStop w = true) : ¬Closed (a ++ w :: c) := by
  unfold Closed Follows at *
  rw [follow_append, h]
  have : follow 0 0 (w :: c) = none := by rcases stop_words hv with rfl | rfl | rfl | rfl | rfl <;> (rw [follow]; rfl)
  show follow 0 0 (w :: c) ≠ _
  rw [this]; nofun

end Wasm.Text
