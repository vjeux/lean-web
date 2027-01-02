import Unicode.Normalization.QuickCheckData

/-!
# Respecting canonical equivalence, and the forms of other encodings (chapter 3, P5; UAX #15 §8, §10)

Marks whose order makes no difference; what it means that a process treats equivalent texts alike, offsets into them included, and
what a normalization form is for a text that is in another encoding than Unicode.
-/

namespace Unicode

namespace Database

variable (db : Database)

/-! ## Marks in different orders (chapter 3, P5) -/

/-- The marks with a canonical mapping: U+0340, U+0341, U+0343 and U+0344. -/
def mappedMarks : Nat := Nat.lor (rangePoints 0x340 2) (rangePoints 0x343 2)

/-- What is checked of marks: these four are all that have a mapping, and what they are decomposed to has their combining class.
-/
def marksKeepTheirClass : Bool :=
  isWithin (Nat.land (Nat.land (db.mappedPoints .nfd) db.decompositionMappingTable.used)
      (db.classesTable.within (Gen.canonicalCombiningClassOfClass.bits fun n => Nat.blt 0 n))) mappedMarks &&
    [0x340, 0x341, 0x343, 0x344].all fun c =>
      (db.decompose false c).all fun d => Nat.beq (db.canonicalCombiningClass d) (db.canonicalCombiningClass c)

theorem marks_keep_their_class : ∀ db ∈ editions, db.marksKeepTheirClass = true := by decide +kernel

variable {db} in
/-- What a mark is decomposed to has its combining class. -/
theorem class_of_decompose (hdb : db ∈ editions) {c : Nat} (hc : db.canonicalCombiningClass c ≠ 0) :
    ∀ d ∈ db.decompose false c, db.canonicalCombiningClass d = db.canonicalCombiningClass c := by
  have h := marks_keep_their_class db hdb
  rw [marksKeepTheirClass, Bool.and_eq_true] at h
  cases hm : db.mapping? false c with
  | none =>
    intro d hd
    have : db.decompose false c = [c] := by rw [decompose, depths, decomposeWith, hm]
    rw [this, List.mem_singleton] at hd; rw [hd]
  | some text =>
    have hs := sets_are_quick db hdb
    simp only [setsAreQuick, Bool.and_eq_true] at hs
    obtain ⟨hh, hz, _⟩ := shapes_of_editions db hdb
    have hn := editions_are_normalizing hdb
    have hlt : c < 0x200000 := lt_of_mapping hdb (form := .nfd) (by rw [show Form.nfd.isCompatible = false from rfl, hm]; rfl)
    -- A syllable of Hangul is a starter, so the mapping is one of the table.
    have hhg : Hangul.mapping? c = none := by
      cases hg : Hangul.mapping? c with
      | none => rfl
      | some own =>
        obtain ⟨l, d, rfl⟩ : ∃ l d, own = [l, d] := by
          obtain ⟨i, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Hangul.mapping?_iff.1 hg <;> exact ⟨_, _, h⟩
        exact absurd (Nat.eq_of_beq_eq_true ((of_hangul hdb hg).1 c (by simp)).1) hc
    have hsome : (db.mapping? Form.nfd.isCompatible c).isSome = true := by rw [show Form.nfd.isCompatible = false from rfl, hm]; rfl
    rw [mapping?_isSome, hhg, Option.isSome_none, Bool.false_or, Bool.and_eq_true] at hsome
    have hin : mappedMarks.testBit c = true := of_isWithin h.1 (by
      rw [testBit_land, testBit_land, mappedPoints, testBit_points hs.1.1 hh hz classes_are_shaped.2, Table.testBit_used hs.1.2,
        testBit_points hs.1.1 hh hz ⟨marks_are_canonical.1, marks_are_canonical.2.2.1⟩]
      simp only [hlt, decide_true, Bool.true_and, Bool.and_eq_true]
      exact ⟨⟨hsome.2, hsome.1⟩, Nat.blt_eq.mpr (Nat.pos_of_ne_zero hc)⟩)
    rw [mappedMarks, testBit_lor, testBit_from, testBit_from, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hin
    simp only [decide_eq_true_iff] at hin
    have hfour : c ∈ [0x340, 0x341, 0x343, 0x344] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    intro d hd
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h.2 c hfour) d hd)

variable {db} in
/-- Marks that are each reorderable with each of some others are before them or after them in equivalent texts. -/
theorem order_exchange {others : List Nat} : {marks : List Nat} →
    (h : ∀ a ∈ marks, ∀ b ∈ others, db.isReorderable a b = true) → (rest : List Nat) →
    db.order (marks ++ (others ++ rest)) = db.order (others ++ (marks ++ rest))
  | [], _, _ => rfl
  | a :: marks, h, rest => by
    have ih := order_exchange (fun a' ha => h a' (List.mem_cons_of_mem a ha)) rest
    rw [List.cons_append, order, ih, ← order, db.order_move (h a (by simp)), List.cons_append]

variable {db} in
/-- spec 061 FR2: P5: in which order two marks stand means nothing when their combining classes are different and neither is 0:
the two texts are canonically equivalent. [Unicode Standard: 3.6.4/requirement-7/1, 2, requirement-8/1; explains: 3.6.4/requirement-8/2] -/
theorem areEquivalent_exchange (h : db ∈ editions) (before after : List Nat) {a b : Nat} (ha : db.canonicalCombiningClass a ≠ 0)
    (hb : db.canonicalCombiningClass b ≠ 0) (hne : db.canonicalCombiningClass a ≠ db.canonicalCombiningClass b) :
    db.areEquivalent false (before ++ a :: b :: after) (before ++ b :: a :: after) = true := by
  suffices key : ∀ {a b : Nat}, db.canonicalCombiningClass b ≠ 0 → db.canonicalCombiningClass b < db.canonicalCombiningClass a →
      db.areEquivalent false (before ++ a :: b :: after) (before ++ b :: a :: after) = true by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := key ha hlt; rw [areEquivalent, beq_iff_eq] at this ⊢; exact this.symm
    · exact key hb hlt
  intro a b hb hlt
  rw [areEquivalent, beq_iff_eq, decomposition, decomposition, List.flatMap_append, List.flatMap_append]
  refine db.order_append_congr _ ?_
  simp only [List.flatMap_cons]
  refine order_exchange (fun a' ha' b' hb' => ?_) _
  rw [isReorderable_iff, class_of_decompose h (by omega) a' ha', class_of_decompose h hb b' hb']
  exact ⟨Nat.pos_of_ne_zero hb, hlt⟩

/-! ## Processes and offsets (UAX #15 §10) -/

/-- Whether a process respects canonical equivalence (UAX #15 §10/requirement-1, the second and the third sentence): it does the same for equivalent texts. `same` is what that
means for what the process gives: for a text `db.areEquivalent false`, which is enough by §10/requirement-2, and for a yes or no that it is the same one. [UAX #15: 10/requirement-1/2; explains: 10/requirement-1/1, 3, 4; Unicode Standard: 3.2.2/requirement-4] -/
def Respects {β : Type} (same : β → β → Prop) (process : List Nat → β) : Prop :=
  ∀ a b, db.areEquivalent false a b = true → same (process a) (process b)

/-- Equivalent offsets (UAX #15 §10/prose-2 to §10/prose-5): what is before them is canonically equivalent, and so is what is after them. [UAX #15: 10/prose-3, prose-4] -/
def areOffsetsEquivalent (x : List Nat) (p : Nat) (y : List Nat) (q : Nat) : Bool :=
  db.areEquivalent false (x.take p) (y.take q) && db.areEquivalent false (x.drop p) (y.drop q)

/-- UAX #15 §10/prose-13: what it means for a process that takes a text and an offset and gives no offset, as one that says whether a word ends there: the same for equivalent offsets. [UAX #15: 10/prose-13/2; explains: 10/prose-13/1] -/
def RespectsAt {β : Type} (process : List Nat → Nat → β) : Prop :=
  ∀ x p y q, db.areOffsetsEquivalent x p y q = true → process x p = process y q

/-- UAX #15 §10/prose-15: and for one that gives an offset in the text, as one that looks for the next end of a word: what it gives for equivalent offsets are equivalent offsets. [UAX #15: 10/prose-15/2; explains: 10/prose-15/1] -/
def RespectsTo (process : List Nat → Nat → Nat) : Prop :=
  ∀ x p y q, db.areOffsetsEquivalent x p y q = true → db.areOffsetsEquivalent x (process x p) y (process y q) = true

variable {db : Database}

theorem areOffsetsEquivalent_iff (h : db ∈ editions) {x y : List Nat} {p q : Nat} : db.areOffsetsEquivalent x p y q = true ↔
    db.normalize .nfd (x.take p) = db.normalize .nfd (y.take q) ∧ db.normalize .nfd (x.drop p) = db.normalize .nfd (y.drop q) := by
  rw [areOffsetsEquivalent, Bool.and_eq_true]
  exact and_congr (areEquivalent_iff h .nfd _ _) (areEquivalent_iff h .nfd _ _)

/-- spec 061 FR20: UAX #15 §10/prose-13: a process with a text and an offset respects canonical equivalence exactly when all that it does depends on the NFD of what is before the offset and on that of what is behind it. [UAX #15: 10/prose-13/2] -/
theorem respectsAt_iff (h : db ∈ editions) {β : Type} {process : List Nat → Nat → β} : db.RespectsAt process ↔
    ∃ f : List Nat → List Nat → β, ∀ x p, process x p = f (db.normalize .nfd (x.take p)) (db.normalize .nfd (x.drop p)) := by
  constructor
  · intro hr
    refine ⟨fun a b => process (a ++ b) a.length, fun x p => hr _ _ _ _ ((areOffsetsEquivalent_iff h).2 ?_)⟩
    rw [List.take_left' rfl, List.drop_left' rfl, normalize_idempotent h, normalize_idempotent h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨f, hf⟩ x p y q he
    obtain ⟨h1, h2⟩ := (areOffsetsEquivalent_iff h).1 he
    rw [hf, hf, h1, h2]

/-- spec 061 FR20: UAX #15 §10/prose-15: and one that gives an offset in the text does when the NFD of what is before this offset, and that of what is behind it, depend on nothing else. [UAX #15: 10/prose-15/2] -/
theorem respectsTo_iff (h : db ∈ editions) {process : List Nat → Nat → Nat} : db.RespectsTo process ↔
    db.RespectsAt fun x p => (db.normalize .nfd (x.take (process x p)), db.normalize .nfd (x.drop (process x p))) := by
  constructor <;> intro hr x p y q he
  · obtain ⟨h1, h2⟩ := (areOffsetsEquivalent_iff h).1 (hr x p y q he)
    exact Prod.ext h1 h2
  · exact (areOffsetsEquivalent_iff h).2 ⟨congrArg Prod.fst (hr x p y q he), congrArg Prod.snd (hr x p y q he)⟩

/-- spec 061 FR2: UAX #15 §10: every form respects canonical equivalence: texts that are canonically equivalent have the same form. [Unicode Standard: 3.2.2/requirement-6/1; explains: 3.2.2/requirement-6/2] -/
theorem respects_normalize (h : db ∈ editions) (form : Form) : db.Respects Eq (db.normalize form) := by
  intro a b he
  have hd := (areEquivalent_iff h .nfd a b).1 he
  have := congrArg (db.normalize form) hd
  rwa [normalize_normalize h, normalize_normalize h, show Form.nfd.isCompatible = false from rfl, Bool.or_false,
    show Form.of form.isCompatible form.isComposed = form by cases form <;> rfl] at this

/-- spec 061 FR2: two texts in a canonical form that are equivalent are the same. So a process whose texts are all in that form
respects canonical equivalence (UAX #15 §10). -/
theorem eq_of_areEquivalent (h : db ∈ editions) {form : Form} (hf : form.isCompatible = false) {a b : List Nat}
    (ha : db.isNormalized form a = true) (hb : db.isNormalized form b = true) (he : db.areEquivalent false a b = true) : a = b := by
  rw [isNormalized, beq_iff_eq] at ha hb
  rw [← ha, ← hb]
  exact (areEquivalent_iff h form a b).1 (hf ▸ he)

/-- The beginnings of two equivalent texts are equivalent offsets, and so are their ends (UAX #15 §10/prose-6). [UAX #15: 10/prose-6/2; explains: 10/prose-6/1] -/
theorem areOffsetsEquivalent_ends {x y : List Nat} (h : db.areEquivalent false x y = true) :
    db.areOffsetsEquivalent x 0 y 0 = true ∧ db.areOffsetsEquivalent x x.length y y.length = true := by
  have hn : db.areEquivalent false [] [] = true := by rw [areEquivalent, beq_self_eq_true]
  simp only [areOffsetsEquivalent, List.take_zero, List.drop_zero, List.take_length, List.drop_length, h, hn, Bool.and_self, and_self]

end Database

/-! ## Legacy encodings (UAX #15 §8) -/

/-- UAX15-D1, an invertible transcoding of a legacy character set: the way to Unicode, and the way back, which gives every text
again. Both map whole texts, because the order of the characters can be another one, as in old encodings of Hebrew. A text with a
character that the set does not have is mapped to nothing. -/
structure Transcoding (α : Type) where
  toUnicode : List α → List Nat
  ofUnicode? : List Nat → Option (List α)
  ofUnicode?_toUnicode (s : List α) : ofUnicode? (toUnicode s) = some s

namespace Transcoding

variable {α : Type} (t : Transcoding α) (db : Database) (form : Form)

/-- UAX15-D2, the form of a text of such a set: that of its Unicode text, mapped back. -/
def normalize? (s : List α) : Option (List α) := t.ofUnicode? (db.normalize form (t.toUnicode s))

/-- Prenormalized (UAX #15 §8): all texts of the set are in the form already. -/
def IsPrenormalized : Prop := ∀ s, db.isNormalized form (t.toUnicode s) = true

/-- Normalizable (UAX #15 §8): not all are, but the form of each is a text of the set too. -/
def IsNormalizable : Prop := ¬t.IsPrenormalized db form ∧ ∀ s, (t.normalize? db form s).isSome

/-- Unnormalizable (UAX #15 §8): of some text the form is none of the set. -/
def IsUnnormalizable : Prop := ∃ s, t.normalize? db form s = none

variable {t db form}

/-- A string of a prenormalized set is its own form. -/
theorem IsPrenormalized.normalize?_eq (h : t.IsPrenormalized db form) (s : List α) : t.normalize? db form s = some s := by
  have := h s
  rw [Database.isNormalized, beq_iff_eq] at this
  rw [normalize?, this, t.ofUnicode?_toUnicode]

/-- A set is of one of the three categories. -/
theorem category (t : Transcoding α) (db : Database) (form : Form) :
    t.IsPrenormalized db form ∨ t.IsNormalizable db form ∨ t.IsUnnormalizable db form := by
  by_cases hp : t.IsPrenormalized db form
  · exact .inl hp
  · by_cases hs : ∀ s, (t.normalize? db form s).isSome
    · exact .inr (.inl ⟨hp, hs⟩)
    · refine .inr (.inr ?_)
      obtain ⟨s, hs⟩ := Classical.not_forall.1 hs
      exact ⟨s, by simpa using hs⟩

end Transcoding

/-- The transcoding of a set whose characters are one code point each: those of `points`, in the order of their numbers there. -/
def Transcoding.ofPoints (points : List Nat) (h : points.Nodup) : Transcoding (Fin points.length) where
  toUnicode s := s.map (points.get ·)
  ofUnicode? s := s.mapM fun c => points.finIdxOf? c
  ofUnicode?_toUnicode s := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      have hi : points.finIdxOf? (points.get i) = some i := by
        rw [List.finIdxOf?_eq_some_iff]
        exact ⟨rfl, fun j hj he => absurd (h.getElem_inj.1 he) (Nat.ne_of_lt hj)⟩
      rw [List.map_cons, List.mapM_cons, ih, hi]; rfl

/-- The bytes of ISO 8859-1, which are the first 256 code points. -/
def latin1 : Transcoding UInt8 where
  toUnicode s := s.map UInt8.toNat
  ofUnicode? s := s.mapM fun c => if c < 256 then some (UInt8.ofNat c) else none
  ofUnicode?_toUnicode s := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      rw [List.map_cons, List.mapM_cons, ih, ite_eq_left b.toNat_lt]
      simp

theorem firstCharacters_are_quick :
    ∀ db ∈ editions, (List.range 256).all (fun c => db.isStarter c && db.quickCheckOf .nfc c = .Yes) = true := by decide +kernel

/-- spec 061 FR2: every text in ISO 8859-1 is in NFC (UAX #15 §8). -/
theorem latin1_isPrenormalized {db : Database} (h : db ∈ editions) : latin1.IsPrenormalized db .nfc := by
  intro s
  refine Database.isNormalized_of_quickCheck_yes h ?_
  have hall := List.all_eq_true.1 (firstCharacters_are_quick db h)
  suffices ∀ last, db.quickCheckAfter .nfc last .Yes (s.map UInt8.toNat) = .Yes from this 0
  induction s with
  | nil => intro; rfl
  | cons b s ih =>
    intro last
    have hb := hall b.toNat (List.mem_range.2 b.toNat_lt)
    rw [Bool.and_eq_true, decide_eq_true_iff] at hb
    have h0 : db.canonicalCombiningClass b.toNat = 0 := Nat.eq_of_beq_eq_true hb.1
    rw [List.map_cons, Database.quickCheckAfter, h0, hb.2]
    show (match Nat.blt 0 last && Nat.blt 0 0, QuickCheck.Yes with
      | true, _ | _, .No => QuickCheck.No
      | _, .Maybe => db.quickCheckAfter .nfc 0 .Maybe (s.map UInt8.toNat)
      | _, .Yes => db.quickCheckAfter .nfc 0 .Yes (s.map UInt8.toNat)) = .Yes
    rw [show Nat.blt 0 0 = false from rfl, Bool.and_false]
    exact ih 0

end Unicode
