import Unicode.Normalization.Forms

/-!
# The canonical ordering (chapter 3, §3.11.5)

`order` ends with a text that has no Reorderable Pair, it only exchanges the characters of such pairs, and there is only one text
that both is so of. So D109 can leave open in which order the pairs are exchanged.
-/

namespace Unicode.Database

variable (db : Database)

/-- One exchange of the Canonical Ordering Algorithm (D109): the characters of a Reorderable Pair change their places. -/
inductive Exchange : List Nat → List Nat → Prop where
  | here {a b : Nat} (rest : List Nat) (h : db.isReorderable a b = true) : Exchange (a :: b :: rest) (b :: a :: rest)
  | later (a : Nat) {text text' : List Nat} (h : Exchange text text') : Exchange (a :: text) (a :: text')

/-- Some exchanges, one after the other. -/
inductive Exchanges : List Nat → List Nat → Prop where
  | none (text : List Nat) : Exchanges text text
  | more {a b c : List Nat} (first : db.Exchange a b) (rest : Exchanges b c) : Exchanges a c

/-- Whether a text has no reorderable pair (D109). -/
def IsOrdered : List Nat → Prop
  | a :: b :: rest => db.isReorderable a b = false ∧ IsOrdered (b :: rest)
  | _ => True

theorem isReorderable_iff {a b : Nat} : db.isReorderable a b = true ↔
    0 < db.canonicalCombiningClass b ∧ db.canonicalCombiningClass b < db.canonicalCombiningClass a := by
  simp only [isReorderable, Bool.and_eq_true, Nat.blt_eq]

theorem Exchanges.trans {a b c : List Nat} (h : db.Exchanges a b) (h' : db.Exchanges b c) : db.Exchanges a c := by
  induction h with
  | none => exact h'
  | more first _ ih => exact .more first (ih h')

theorem Exchanges.later (a : Nat) {text text' : List Nat} (h : db.Exchanges text text') : db.Exchanges (a :: text) (a :: text') :=
    by
  induction h with
  | none => exact .none _
  | more first _ ih => exact .more (.later a first) ih

theorem insert_exchanges (a : Nat) (rest : List Nat) : db.Exchanges (a :: rest) (db.insert a rest) := by
  induction rest with
  | nil => exact .none _
  | cons b rest ih =>
    rw [insert]
    split
    · next h => exact .more (.here rest h) (Exchanges.later db b ih)
    · exact .none _

/-- The ordering only exchanges the characters of Reorderable Pairs. -/
theorem order_exchanges (text : List Nat) : db.Exchanges text (db.order text) := by
  induction text with
  | nil => exact .none _
  | cons a rest ih => exact (Exchanges.later db a ih).trans db (db.insert_exchanges a _)

theorem isOrdered_insert (a : Nat) {rest : List Nat} (h : db.IsOrdered rest) : db.IsOrdered (db.insert a rest) := by
  induction rest with
  | nil => trivial
  | cons b rest ih =>
    rw [insert]
    split
    · next hab =>
      have hrest : db.IsOrdered rest := by cases rest with | nil => trivial | cons c rest => exact h.2
      have := ih hrest
      cases rest with
      | nil =>
        refine ⟨?_, trivial⟩
        rw [Bool.eq_false_iff]; intro hba
        have := (db.isReorderable_iff.1 hab).2; have := (db.isReorderable_iff.1 hba).2; omega
      | cons c rest =>
        cases hac : db.isReorderable a c with
        | true => simp only [insert, hac] at this ⊢; exact ⟨h.1, this⟩
        | false =>
          simp only [insert, hac] at this ⊢
          refine ⟨?_, this⟩
          rw [Bool.eq_false_iff]; intro hba
          have := (db.isReorderable_iff.1 hab).2; have := (db.isReorderable_iff.1 hba).2; omega
    · next hab => exact ⟨by simpa using hab, h⟩

/-- D109: at the end there is no Reorderable Pair. [Unicode Standard: 3.11.5/prose-3] -/
theorem isOrdered_order (text : List Nat) : db.IsOrdered (db.order text) := by
  induction text with
  | nil => trivial
  | cons a rest ih => exact db.isOrdered_insert a ih

/-- What is in order stays as it is. -/
theorem order_of_isOrdered {text : List Nat} (h : db.IsOrdered text) : db.order text = text := by
  induction text with
  | nil => rfl
  | cons a rest ih =>
    have hrest : db.IsOrdered rest := by cases rest with | nil => trivial | cons c rest => exact h.2
    rw [order, ih hrest]
    cases rest with
    | nil => rfl
    | cons b rest => rw [insert, h.1]

/-- The ordering of an ordered text is itself. -/
theorem order_order (text : List Nat) : db.order (db.order text) = db.order text :=
    db.order_of_isOrdered (db.isOrdered_order text)

/-- Two characters that are both put in front end up in the same places when they were exchanged before. -/
theorem insert_insert {a b : Nat} (h : db.isReorderable a b = true) (rest : List Nat) :
    db.insert a (db.insert b rest) = db.insert b (db.insert a rest) := by
  have hab := db.isReorderable_iff.1 h
  have hba : db.isReorderable b a = false := by
    rw [Bool.eq_false_iff]; intro hba; have := (db.isReorderable_iff.1 hba).2; omega
  induction rest with
  | nil => simp only [insert, h, hba]
  | cons c rest ih =>
    cases hbc : db.isReorderable b c with
    | true =>
      have hbc' := db.isReorderable_iff.1 hbc
      have hac : db.isReorderable a c = true := db.isReorderable_iff.2 ⟨hbc'.1, by omega⟩
      simp only [insert, hbc, hac, ih]
    | false =>
      cases hac : db.isReorderable a c with
      | true => simp only [insert, hbc, hac, h]
      | false => simp only [insert, hbc, hac, h, hba]

/-- An exchange doesn't change what the ordering gives. -/
theorem order_of_exchange {text text' : List Nat} (h : db.Exchange text text') : db.order text = db.order text' := by
  induction h with
  | here rest h => exact db.insert_insert h _
  | later a _ ih => rw [order, ih, order]

/-- spec 061 FR2, FR20: in whatever order the reorderable pairs are exchanged, the result is that of `order` when there is none
left (D109). [UAX #15: 1.2/requirement-1/1; Unicode Standard: 3.11.5/prose-2] -/
theorem order_unique {text text' : List Nat} (h : db.Exchanges text text') (hend : db.IsOrdered text') : text' = db.order text :=
    by
  induction h with
  | none => exact (db.order_of_isOrdered hend).symm
  | more first _ ih => rw [db.order_of_exchange first]; exact ih hend

/-- What the ordering gives of a text depends on its end only by what the ordering gives of that. -/
theorem order_append_congr (before : List Nat) {a b : List Nat} (h : db.order a = db.order b) :
    db.order (before ++ a) = db.order (before ++ b) := by
  induction before with
  | nil => exact h
  | cons c before ih => rw [List.cons_append, List.cons_append, order, order, ih]

/-- A character that is reorderable with each of some others can be before them or after them. -/
theorem order_move {c : Nat} {others : List Nat} (h : ∀ b ∈ others, db.isReorderable c b = true) (rest : List Nat) :
    db.order (c :: (others ++ rest)) = db.order (others ++ c :: rest) := by
  induction others with
  | nil => rfl
  | cons b others ih =>
    rw [List.cons_append, List.cons_append, order, order, db.insert_insert (h b (by simp)), order,
      ← ih fun b hb => h b (List.mem_cons_of_mem _ hb), order]

/-- The ordering gives the same characters. -/
theorem mem_insert {a c : Nat} {rest : List Nat} : c ∈ db.insert a rest ↔ c = a ∨ c ∈ rest := by
  induction rest with
  | nil => simp [insert]
  | cons b rest ih =>
    rw [insert]
    split
    · simp only [List.mem_cons, ih]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h =>
          by rcases h with h | h | h <;> simp [h]⟩
    · simp

theorem mem_order {c : Nat} {text : List Nat} : c ∈ db.order text ↔ c ∈ text := by
  induction text with
  | nil => rfl
  | cons a rest ih => rw [order, mem_insert, ih, List.mem_cons]

/-! ## Texts one after the other -/

/-- A starter keeps its place, and what is before it does not get behind it. -/
theorem insert_append {a : Nat} (before : List Nat) {s : Nat} (hs : db.isStarter s = true) (rest : List Nat) :
    db.insert a (before ++ s :: rest) = db.insert a before ++ s :: rest := by
  have hr : ∀ c, db.isReorderable c s = false := fun c => by
    have : db.canonicalCombiningClass s = 0 := Nat.eq_of_beq_eq_true hs
    rw [Bool.eq_false_iff]; intro h; have := (db.isReorderable_iff.1 h).1; omega
  induction before with
  | nil => simp only [List.nil_append, insert, hr, List.cons_append]
  | cons b before ih =>
    simp only [List.cons_append, insert]
    split
    · rw [ih]; rfl
    · rfl

/-- A starter parts a text for the ordering. -/
theorem order_append {s : Nat} (hs : db.isStarter s = true) (before rest : List Nat) :
    db.order (before ++ s :: rest) = db.order before ++ db.order (s :: rest) := by
  have hr : ∀ c, db.isReorderable s c = false := fun c => by
    have : db.canonicalCombiningClass s = 0 := Nat.eq_of_beq_eq_true hs
    rw [Bool.eq_false_iff]; intro h; have := (db.isReorderable_iff.1 h); omega
  have hhead : db.order (s :: rest) = s :: db.order rest := by
    rw [order]
    cases db.order rest with
    | nil => rfl
    | cons c _ => rw [insert, hr]
  induction before with
  | nil => rfl
  | cons a before ih => rw [List.cons_append, order, ih, hhead, db.insert_append _ hs, order]

end Unicode.Database
