import Unicode.Normalization.Concatenation
import Unicode.Normalization.Equivalence
import Unicode.Normalization.Kinds

/-!
# What can be in a normalized text, and what stays as it is (UAX #15)

What the annex says of texts in a form beside the definitions: which characters none of them has, which texts a form leaves alone, and what one equivalence says of the other. Each statement names its sentence by the section and its
number there, `§1.2/prose-8`, as `marks.txt` does. Where the annex says more than is so, the page `docs/spec-issues/uax15-slips.md` has the sentence, and here is what is so.
-/

namespace Unicode.Database

variable {db : Database}

/-! ## The four forms (§1.2, §1.3) -/

/-- spec 061 FR20: UAX #15 §1.2/table-1, §1.2/prose-15 and §1.3/prose-2: NFD and NFKD are the two decompositions, and NFC and NFKC are what one and the same composition makes of them. [UAX #15: 1.2/prose-15/3; 1.3/prose-2/1 to 3, prose-4/1, 2] -/
theorem forms_by_table_1 (db : Database) (text : List Nat) :
    db.normalize .nfd text = db.decomposition false text ∧ db.normalize .nfc text = db.compose (db.decomposition false text) ∧
    db.normalize .nfkd text = db.decomposition true text ∧ db.normalize .nfkc text = db.compose (db.decomposition true text) := ⟨rfl, rfl, rfl, rfl⟩

/-- spec 061 FR20: UAX #15 §1.2/requirement-1: the marks of a text in a form are in canonical order, in all four forms. [UAX #15: 1.2/prose-2/1, requirement-1/1; 1.3/prose-3/1] -/
theorem isOrdered_normalize (h : db ∈ editions) (form : Form) (text : List Nat) : db.IsOrdered (db.normalize form text) :=
  ((editions_are_quick h).normalize_spec form text).1

/-- spec 061 FR20: UAX #15 §1.3/prose-3: the canonical ordering leaves each starter in its place. [UAX #15: 1.3/prose-3/4, 6] -/
theorem order_starters {text : List Nat} {i c : Nat} (hi : text[i]? = some c) (hc : db.isStarter c = true) : (db.order text)[i]? = some c := by
  obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.1 hi
  have hs : text = text.take i ++ c :: text.drop (i + 1) := by rw [← he, List.getElem_cons_drop, List.take_append_drop]
  have hl : (db.order (text.take i)).length = i := by rw [length_order, List.length_take]; omega
  have ho := db.order_append hc (text.take i) (text.drop (i + 1))
  rw [← hs] at ho
  rw [ho, order_starter hc, List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl

/-! ## Both equivalences (§1.1) -/

/-- spec 061 FR20: UAX #15 §1.1/requirement-2, and chapter 3, §3.7.2/prose-6: compatibility equivalence is the weaker one: texts that are canonically equivalent are compatibility equivalent. [UAX #15: 1.1/requirement-2/1; Unicode Standard: 3.7.2/prose-6] -/
theorem areEquivalent_compatible (h : db ∈ editions) {a b : List Nat} (he : db.areEquivalent false a b = true) : db.areEquivalent true a b = true := by
  rw [areEquivalent, beq_iff_eq] at he ⊢
  have hn := (editions_are_normalizing h).decomposition_decomposition true false
  rw [Bool.or_false] at hn
  rw [← hn a, ← hn b, he]

/-! ## Characters that no form has (§1.2, §5, §9) -/

theorem classOf_lt (db : Database) (c : Nat) : db.classOf c < 8192 := Nat.mod_lt _ (by decide)

/-- What is checked of the classes: a full composition exclusion is what has `No` for NFC, and then it has `No` for the other forms, too. And no class has `Maybe` for a form that only decomposes. -/
def classAgrees (k : Nat) : Bool :=
  Class.isFullCompositionExclusion k == decide (Class.nfcQuickCheck k = .No) &&
    (!Class.isFullCompositionExclusion k || (Class.nfkcQuickCheck k = .No && Class.nfdQuickCheck k = .No && Class.nfkdQuickCheck k = .No)) &&
    Class.nfdQuickCheck k != .Maybe && Class.nfkdQuickCheck k != .Maybe

/-- The same of sets of classes. -/
theorem sets_agree :
    Gen.isFullCompositionExclusionOfClass.bits (Nat.beq · 1) = Gen.nfcQuickCheckOfClass.bits (QuickCheck.ofNat · = .No) ∧
    ([Gen.nfkcQuickCheckOfClass, Gen.nfdQuickCheckOfClass, Gen.nfkdQuickCheckOfClass].all fun t => isWithin (Gen.isFullCompositionExclusionOfClass.bits (Nat.beq · 1)) (t.bits (QuickCheck.ofNat · = .No))) = true ∧
    Gen.nfdQuickCheckOfClass.bits (QuickCheck.ofNat · = .Maybe) = 0 ∧ Gen.nfkdQuickCheckOfClass.bits (QuickCheck.ofNat · = .Maybe) = 0 := by decide +kernel

theorem classAgrees_of (db : Database) (c : Nat) : classAgrees (db.classOf c) = true := by
  have hk : db.classOf c < 2 * 4096 := db.classOf_lt c
  have bit {t : Table} (h : t.isShaped = true ∧ t.half = 4096) (p : Nat → Bool) : (t.bits p).testBit (db.classOf c) = p (t.get (db.classOf c)) := by
    rw [Table.testBit_bits h.1, h.2, decide_eq_true hk, Bool.true_and]
  have hs := classes_are_shaped.1
  have he := compositionExclusion_is_shaped
  obtain ⟨h1, h2, h3, h4⟩ := sets_agree
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2
  obtain ⟨h2, h5, h6⟩ := h2
  have out (t : Table) (ht : t.isShaped = true ∧ t.half = 4096) (h : isWithin (Gen.isFullCompositionExclusionOfClass.bits (Nat.beq · 1)) (t.bits (QuickCheck.ofNat · = .No)) = true)
      (hc : Nat.beq (Gen.isFullCompositionExclusionOfClass.get (db.classOf c)) 1 = true) : QuickCheck.ofNat (t.get (db.classOf c)) = .No := by
    have := of_isWithin h (i := db.classOf c) (by rw [bit he]; exact hc)
    rw [bit ht] at this; exact of_decide_eq_true this
  have no {t : Table} (ht : t.isShaped = true ∧ t.half = 4096) (h : t.bits (QuickCheck.ofNat · = .Maybe) = 0) : QuickCheck.ofNat (t.get (db.classOf c)) ≠ .Maybe := by
    have := bit ht (QuickCheck.ofNat · = .Maybe)
    rw [h, Nat.zero_testBit] at this; exact of_decide_eq_false this.symm
  have h1 : Nat.beq (Gen.isFullCompositionExclusionOfClass.get (db.classOf c)) 1 = decide (QuickCheck.ofNat (Gen.nfcQuickCheckOfClass.get (db.classOf c)) = .No) := by
    have := bit he (Nat.beq · 1)
    rw [h1] at this; exact this.symm.trans (bit (hs .nfc) _)
  simp only [classAgrees, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨h1, ?_⟩, no (hs .nfd) h3⟩, no (hs .nfkd) h4⟩
  cases hc : Nat.beq (Gen.isFullCompositionExclusionOfClass.get (db.classOf c)) 1 with
  | false => exact .inl hc
  | true => exact .inr ⟨⟨out _ (hs .nfkc) h2 hc, out _ (hs .nfd) h5 hc⟩, out _ (hs .nfkd) h6 hc⟩

/-- spec 061 FR20: UAX #15 §5.2/prose-4: the full composition exclusions are the characters with NFC_Quick_Check=No. [UAX #15: 5.2/prose-4/1; explains: 5.2/prose-4/2] -/
theorem isFullCompositionExclusion_eq (db : Database) (c : Nat) : db.isFullCompositionExclusion c = decide (db.quickCheckOf .nfc c = .No) := by
  have := db.classAgrees_of c
  simp only [classAgrees, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1

/-- spec 061 FR20: UAX #15 §9/table-1, the row of NO: a text in a form has no character with that value for it. -/
theorem quickCheckOf_of_mem (h : db ∈ editions) {form : Form} {text : List Nat} {c : Nat} (hc : c ∈ db.normalize form text) : db.quickCheckOf form c ≠ .No :=
  ((editions_are_quick h).normalize_spec form text).2 c hc

/-- spec 061 FR20: UAX #15 §5/prose-2: no normalized text has a composition exclusion, in no form; nor has it one of the full ones. [UAX #15: 5/prose-2/2] -/
theorem not_mem_of_isFullCompositionExclusion (h : db ∈ editions) {c : Nat} (hc : db.isFullCompositionExclusion c = true) (form : Form) (text : List Nat) :
    c ∉ db.normalize form text := fun hm => by
  have := db.classAgrees_of c
  simp only [classAgrees, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at this
  have ho := this.1.1.2.resolve_left (by rw [show Class.isFullCompositionExclusion (db.classOf c) = true from hc]; decide)
  have hn := db.isFullCompositionExclusion_eq c
  rw [hc] at hn
  refine quickCheckOf_of_mem h hm ?_
  cases form with
  | nfc => exact of_decide_eq_true hn.symm
  | nfkc => exact ho.1.1
  | nfd => exact ho.1.2
  | nfkd => exact ho.2

/-- spec 061 FR20: UAX #15 §1.2/prose-8: no normalized text has a singleton, in no form. [UAX #15: 1.2/prose-8/2] -/
theorem not_mem_of_isSingleton (h : db ∈ editions) {c : Nat} (hc : db.isSingleton c = true) (form : Form) (text : List Nat) : c ∉ db.normalize form text :=
  not_mem_of_isFullCompositionExclusion h (by rw [exclusions_are_three_kinds h, hc, Bool.or_true, Bool.true_or]) form text

/-- spec 061 FR20: UAX #15 §9/prose-6: the quick check of a form that only decomposes never answers `Maybe`. [UAX #15: 9/prose-6/2] -/
theorem quickCheck_isDefinite (db : Database) {form : Form} (hf : form.isComposed = false) (text : List Nat) : db.quickCheck form text ≠ .Maybe := by
  have own (c : Nat) : db.quickCheckOf form c ≠ .Maybe := by
    have := db.classAgrees_of c
    simp only [classAgrees, Bool.and_eq_true, bne_iff_ne] at this
    cases form with
    | nfd => exact this.1.2
    | nfkd => exact this.2
    | nfc | nfkc => cases hf
  suffices ∀ last, db.quickCheckAfter form last .Yes text ≠ .Maybe from this 0
  induction text with
  | nil => intro _; rw [quickCheckAfter]; decide
  | cons c text ih =>
    intro last
    rw [quickCheckAfter]
    have := own c
    cases hq : db.quickCheckOf form c with
    | Maybe => exact absurd hq this
    | No => dsimp only; split <;> simp_all
    | Yes =>
      dsimp only
      split
      · decide
      · simp_all
      · simp_all
      · exact ih _

/-! ## Compatibility composites (§1.2) -/

/-- What is checked of the composites with `Maybe`: both decompositions are the same. -/
def maybesAreCanonical (db : Database) : Bool :=
  db.composites.toList.all fun (_, p) => db.nfkcQuickCheck p != .Maybe || db.decompose true p == db.decompose false p

set_option maxRecDepth 8000 in
theorem maybes_are_canonical : ∀ db ∈ editions, db.maybesAreCanonical = true := of_editions (by decide +kernel) (by decide +kernel)

/-- A character that NFKC can have is decomposed to the same by the canonical mappings as by all of them. -/
theorem decompose_eq_of_ne_no (h : db ∈ editions) {c : Nat} (hc : db.quickCheckOf .nfkc c ≠ .No) : db.decompose true c = db.decompose false c := by
  have hq := editions_are_quick h
  have yes (n : Nat) : ∀ c, (db.decompose true c).length ≤ n → db.quickCheckOf .nfkc c = .Yes → db.decompose true c = db.decompose false c := by
    induction n with
    | zero =>
      intro c hn _
      have h1 := (editions_are_normalizing h).length_le true [c]
      rw [decomposition, length_order] at h1
      simp at h1 hn
      rw [hn] at h1; simp at h1
    | succ n ih =>
      intro c hn hy
      cases hm : db.mapping? true c with
      | none => rw [decompose_of_none hm, decompose_of_none (mapping?_false hm)]
      | some text =>
        obtain ⟨_, l, d, _, hp, hl, hd, _⟩ := hq.ofYes (form := .nfkc) hm hy
        have hdt : db.decompose true d = [d] := decompose_of_none hd
        have hdf : db.decompose false d = [d] := decompose_of_none (mapping?_false hd)
        have h1 := (editions_are_normalizing h).decompose_composite true hp
        have h2 := (editions_are_normalizing h).decompose_composite false hp
        rw [hdt] at h1; rw [hdf] at h2
        rw [h1, List.length_append] at hn
        rw [h1, h2, ih l (by simp at hn; omega) hl]
  cases hv : db.quickCheckOf .nfkc c with
  | No => exact absurd hv hc
  | Yes => exact yes _ c (Nat.le_refl _) hv
  | Maybe =>
    cases hm : db.mapping? true c with
    | none => rw [decompose_of_none hm, decompose_of_none (mapping?_false hm)]
    | some text =>
      have hs : (db.mapping? Form.nfkc.isCompatible c).isSome := by rw [show Form.nfkc.isCompatible = true from rfl, hm]; rfl
      rcases (of_setsAreQuick h .nfkc (lt_of_mapping h hs)).2 hs with hn | ⟨_, hh | ⟨s, hs⟩⟩
      · exact absurd hn hc
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hh
        obtain ⟨l, d, rfl⟩ : ∃ l d, t = [l, d] := by obtain ⟨i, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Hangul.mapping?_iff.1 ht <;> exact ⟨_, _, h⟩
        have := (of_hangul h ht).1 c (by simp)
        rw [show db.quickCheckOf .nfkc c = .Yes from this.2.2] at hv; cases hv
      · have := List.all_eq_true.1 (maybes_are_canonical db h) _ hs
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
        exact this.resolve_left fun hn => hn hv

/-- What is checked of the composites with `Maybe`, of which there are some dozens: each is composed again from what it is decomposed to. -/
def maybesAreTheirOwn (db : Database) : Bool :=
  db.composites.toList.all fun (_, p) => [Form.nfc, .nfkc].all fun form => db.quickCheckOf form p != .Maybe || db.normalize form [p] == [p]

set_option maxRecDepth 8000 in
theorem maybes_are_their_own : ∀ db ∈ editions, db.maybesAreTheirOwn = true := of_editions (by decide +kernel) (by decide +kernel)

/-- spec 061 FR2, FR12: UAX #15 §9/table-1, of a character by itself: a form changes exactly the characters with the value No. What has Maybe is its own form, and only a text can tell. -/
theorem normalize_one_iff (h : db ∈ editions) (form : Form) (c : Nat) : db.normalize form [c] = [c] ↔ db.quickCheckOf form c ≠ .No := by
  refine ⟨fun hn => quickCheckOf_of_mem h (form := form) (text := [c]) (by rw [hn]; simp), fun hc => ?_⟩
  have one (k : Bool) : db.decomposition k [c] = db.order (db.decompose k c) := by rw [decomposition, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have alone (hm : db.mapping? form.isCompatible c = none) : db.normalize form [c] = [c] := by
    have hd : db.decomposition form.isCompatible [c] = [c] := by rw [one, decompose_of_none hm]; rfl
    unfold normalize
    split
    · exact hd
    · rw [hd, compose]; cases db.isStarter c <;> simp [composeAfter, compose]
  cases hq : db.quickCheckOf form c with
  | No => exact absurd hq hc
  | Yes =>
    have hy : db.quickCheck form [c] = .Yes := by
      rw [quickCheck, quickCheckAfter, hq]; rfl
    exact (editions_are_quick h).normalize_of_quickCheck_yes hy
  | Maybe =>
    have hf : form.isComposed = true := by
      have := db.classAgrees_of c
      simp only [classAgrees, Bool.and_eq_true, bne_iff_ne] at this
      cases form with
      | nfc | nfkc => rfl
      | nfd => exact absurd hq this.1.2
      | nfkd => exact absurd hq this.2
    cases hm : db.mapping? form.isCompatible c with
    | none => exact alone hm
    | some text =>
      rcases ((of_setsAreQuick h form (lt_of_mapping h (by rw [hm]; rfl))).2 (by rw [hm]; rfl)).resolve_left hc |>.2 with hh | ⟨s, hs⟩
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hh
        obtain ⟨l, d, rfl⟩ : ∃ l d, t = [l, d] := by obtain ⟨i, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Hangul.mapping?_iff.1 ht <;> exact ⟨_, _, h⟩
        have := (of_hangul h ht).1 c (by simp)
        rcases not_composed hf with rfl | rfl
        · rw [this.2.1] at hq; cases hq
        · rw [this.2.2] at hq; cases hq
      · have := List.all_eq_true.1 (List.all_eq_true.1 (maybes_are_their_own db h) _ hs) form (by simpa using not_composed hf)
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
        exact this.resolve_left fun hn => hn hq

/-- spec 061 FR20: UAX #15 §1.2/prose-21: no text in NFKD or NFKC has a compatibility decomposable character. -/
theorem not_mem_of_isCompatibilityDecomposable (h : db ∈ editions) {c : Nat} (hc : db.isCompatibilityDecomposable c = true) {form : Form}
    (hf : form.isCompatible = true) (text : List Nat) : c ∉ db.normalize form text := fun hm => by
  have one (k : Bool) : db.decomposition k [c] = db.order (db.decompose k c) := by rw [decomposition, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [isCompatibilityDecomposable, one, one, bne_iff_ne] at hc
  refine hc (congrArg db.order ?_)
  cases form with
  | nfd | nfc => cases hf
  | nfkd =>
    have : db.mapping? true c = none := (editions_are_normalizing h).isFull_decomposition c hm
    rw [decompose_of_none this, decompose_of_none (mapping?_false this)]
  | nfkc => exact decompose_eq_of_ne_no h (quickCheckOf_of_mem h hm)

/-- spec 061 FR20: UAX #15 §1.2/prose-20, and goal 2.1 of §7, as far as they are so: NFD keeps every character that only the compatibility mappings decompose. NFC can take it into another character: `compatibility_composites_in_nfc`. [UAX #15: heading-26/1/item-1] -/
theorem mem_nfd_of_mem {c : Nat} (hc : db.mapping? false c = none) {text : List Nat} (hm : c ∈ text) : c ∈ db.normalize .nfd text :=
  (db.mem_order).2 (List.mem_flatMap.2 ⟨c, hm, by rw [show Form.nfd.isCompatible = false from rfl, decompose_of_none hc]; exact List.mem_singleton.2 rfl⟩)

/-! ## Texts that a form leaves as they are (§1.3) -/

/-- Starters with `Yes` are a text in the form. -/
theorem isNormalized_of_starters (h : db ∈ editions) {form : Form} {text : List Nat} (ht : ∀ c ∈ text, db.isBoundary form c = true) :
    db.isNormalized form text = true := by
  refine isNormalized_of_quickCheck_yes h ?_
  suffices ∀ last, db.quickCheckAfter form last .Yes text = .Yes from this 0
  induction text with
  | nil => intro _; rfl
  | cons c text ih =>
    intro last
    have hc := ht c (by simp)
    rw [isBoundary, Bool.and_eq_true, decide_eq_true_iff] at hc
    have h0 : db.canonicalCombiningClass c = 0 := Nat.eq_of_beq_eq_true hc.1
    rw [quickCheckAfter, h0, hc.2]
    dsimp only
    rw [show Nat.blt 0 0 = false from rfl, Bool.and_false]
    exact ih (fun d hd => ht d (List.mem_cons_of_mem c hd)) 0

/-- spec 061 FR20: UAX #15 §7, heading-26/1/item-2, as far as it is so: NFC leaves a text in which no character is an exclusion, a mark, or the second part of a composite. Such a part needs to be no mark: `jamo_are_no_marks`. [UAX #15: heading-26/1/item-2/1, 2] -/
theorem isNormalized_of_noParts (h : db ∈ editions) {text : List Nat} (hs : ∀ c ∈ text, db.isStarter c = true) (he : ∀ c ∈ text, db.isFullCompositionExclusion c = false)
    (hm : ∀ c ∈ text, db.quickCheckOf .nfc c ≠ .Maybe) : db.isNormalized .nfc text = true :=
  isNormalized_of_starters h fun c hc => by
    rw [isBoundary, hs c hc, Bool.true_and, decide_eq_true_iff]
    have hn := db.isFullCompositionExclusion_eq c
    rw [he c hc] at hn
    cases hq : db.quickCheckOf .nfc c with
    | Yes => rfl
    | No => rw [hq] at hn; simp at hn
    | Maybe => exact absurd hq (hm c hc)

theorem firstCharacters_are_boundaries : ∀ db ∈ editions, ((List.range 128).all (fun c => [Form.nfd, .nfkd, .nfc, .nfkc].all (db.isBoundary · c)) &&
    (List.range 256).all (db.isBoundary .nfc ·)) = true := by decide +kernel

/-- spec 061 FR20: UAX #15 §1.3/prose-8: no form changes a text in ASCII. [UAX #15: 1.3/prose-8/1; explains: 1.3/prose-8/2, 3] -/
theorem isNormalized_ascii (h : db ∈ editions) (form : Form) {text : List Nat} (ht : ∀ c ∈ text, c < 128) : db.isNormalized form text = true :=
  isNormalized_of_starters h fun c hc => by
    have := firstCharacters_are_boundaries db h
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at this
    exact List.all_eq_true.1 (this.1 c (List.mem_range.2 (ht c hc))) form (by cases form <;> simp)

/-- spec 061 FR20: UAX #15 §1.3/prose-8: NFC doesn't change a text in Latin-1. [UAX #15: 1.3/prose-8/4, 5] -/
theorem isNormalized_latin1 (h : db ∈ editions) {text : List Nat} (ht : ∀ c ∈ text, c < 256) : db.isNormalized .nfc text = true :=
  isNormalized_of_starters h fun c hc => by
    have := firstCharacters_are_boundaries db h
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at this
    exact this.2 c (List.mem_range.2 (ht c hc))

/-! ## Chains of forms (§7) -/

/-- spec 061 FR20: UAX #15 §7, heading-25/table-1: its sixteen chains. -/
theorem chains_of_forms (h : db ∈ editions) (text : List Nat) :
    (∀ f ∈ [Form.nfc, .nfd], db.normalize .nfc (db.normalize f text) = db.normalize .nfc text ∧ db.normalize .nfd (db.normalize f text) = db.normalize .nfd text) ∧
    (∀ f ∈ [Form.nfkc, .nfkd], db.normalize .nfc (db.normalize f text) = db.normalize .nfkc text ∧ db.normalize .nfd (db.normalize f text) = db.normalize .nfkd text) ∧
    (∀ f ∈ [Form.nfc, .nfd, .nfkc, .nfkd], db.normalize .nfkc (db.normalize f text) = db.normalize .nfkc text ∧
      db.normalize .nfkd (db.normalize f text) = db.normalize .nfkd text) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩ <;> rw [normalize_normalize h, normalize_normalize h] <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;> rcases hf with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-! ## Processes that keep a form (§10) -/

/-- UAX #15 §10/prose-17: a process that preserves a form makes a text in that form of every text in it. [UAX #15: 10/prose-17/2; explains: 10/prose-17/1] -/
def Preserves (db : Database) (form : Form) (process : List Nat → List Nat) : Prop := ∀ text, db.isNormalized form text = true → db.isNormalized form (process text) = true

/-- spec 061 FR20: UAX #15 §10/prose-17, the second sentence, of what is here: a normalization to a form preserves it. [UAX #15: 10/prose-17/2] -/
theorem preserves_normalize (h : db ∈ editions) (form : Form) : db.Preserves form (db.normalize form) := fun text _ => (isNormalized_iff h form _).2 ⟨text, rfl⟩

/-- spec 061 FR20: UAX #15 §10/prose-17, as far as it is so: a process gives the same for two equivalent texts when both are in a canonical form, for then they are the same text. What it does with other texts, `Preserves` doesn't say
(`preserving_is_not_respecting`). [UAX #15: 10/prose-17/3] -/
theorem same_of_equivalent (h : db ∈ editions) {form : Form} (hf : form.isCompatible = false) {β : Type} (process : List Nat → β) {a b : List Nat}
    (ha : db.isNormalized form a = true) (hb : db.isNormalized form b = true) (he : db.areEquivalent false a b = true) : process a = process b :=
  congrArg process (eq_of_areEquivalent h hf ha hb he)

/-- spec 061 FR20: UAX #15 §10/1/item-1, the first strategy: of processes that respect canonical equivalence, one after the other, the whole does. -/
theorem Respects.comp {β : Type} {same : β → β → Prop} {second : List Nat → β} {first : List Nat → List Nat} (h : db.Respects same second)
    (h' : db.Respects (fun a b => db.areEquivalent false a b = true) first) : db.Respects same fun text => second (first text) :=
  fun a b he => h _ _ (h' a b he)

/-- spec 061 FR20: UAX #15 §10/1/item-2: of processes that preserve a form, one after the other, the whole does. [UAX #15: 10/prose-17/2] -/
theorem Preserves.comp {form : Form} {second first : List Nat → List Nat} (h : db.Preserves form second) (h' : db.Preserves form first) : db.Preserves form fun text => second (first text) :=
  fun text ht => h _ (h' text ht)

/-- spec 061 FR20: UAX #15 §10/1/item-5 and §10/1/item-6: behind a normalization of its input every process respects canonical equivalence. -/
theorem respects_behind_normalize (h : db ∈ editions) (form : Form) {β : Type} (process : List Nat → β) : db.Respects Eq fun text => process (db.normalize form text) :=
  fun a b he => congrArg process (respects_normalize h form a b he)

/-- spec 061 FR20: UAX #15 §10/1/item-3 and §10/1/item-4: a process that refuses every text that isn't in a canonical form gives one answer at most for equivalent texts: where it takes both, they are the same text. -/
theorem same_of_taken (h : db ∈ editions) {form : Form} (hf : form.isCompatible = false) {β : Type} (process : List Nat → β) {a b : List Nat} {x y : β}
    (he : db.areEquivalent false a b = true) (ha : (if db.isNormalized form a then some (process a) else none) = some x)
    (hb : (if db.isNormalized form b then some (process b) else none) = some y) : x = y := by
  split at ha
  · next h1 =>
    split at hb
    · next h2 => cases ha; cases hb; exact same_of_equivalent h hf process h1 h2 he
    · cases hb
  · cases ha

/-- spec 061 FR20: UAX #15 §10/1/item-7 to §10/1/item-10: whatever takes texts with a mark that says that they are in a form (item 8), normalizes each one without a mark (item 9), and refuses each one with a mark that isn't in the form (item 10), and else leaves it, gives only texts in the form,
and for two equivalent ones that it takes the same one. [UAX #15: 10/1/item-8, item-9] -/
theorem takes_one_text (h : db ∈ editions) {form : Form} (take : List Nat → (isMarked : Bool) → Option (List Nat)) (unmarked : ∀ text, take text false = some (db.normalize form text))
    (refused : ∀ text, db.isNormalized form text = false → take text true = none) (left : ∀ text, db.isNormalized form text = true → take text true = some text) {a b x y : List Nat} {m n : Bool}
    (ha : take a m = some x) (hb : take b n = some y) : db.isNormalized form x = true ∧ (db.areEquivalent false a b = true → x = y) := by
  have one {t z : List Nat} {m : Bool} (ht : take t m = some z) : z = db.normalize form t := by
    cases m with
    | false => rw [unmarked] at ht; exact (Option.some.inj ht).symm
    | true =>
      cases hn : db.isNormalized form t with
      | false => rw [refused t hn] at ht; cases ht
      | true => rw [left t hn] at ht; rw [beq_iff_eq.1 hn]; exact (Option.some.inj ht).symm
  rw [one ha, one hb]
  exact ⟨(isNormalized_iff h form _).2 ⟨a, rfl⟩, respects_normalize h form a b⟩

end Unicode.Database
