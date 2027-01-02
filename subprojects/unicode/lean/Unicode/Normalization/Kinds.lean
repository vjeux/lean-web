import Unicode.Normalization.QuickCheckData

/-!
# Kinds of decompositions, and what is excluded from composition (chapter 3, §3.7, §3.11; UAX #15 §5)

The names that the standard has for characters by how they are decomposed. The algorithms use the files' own list of what is
excluded; `exclusions_are_three_kinds` says that it is the one that the definitions give.
-/

namespace Unicode.Database

variable (db : Database)

/-! ## Decompositions -/

/-- D63, a decomposable character: it has a decomposition mapping of either kind, in the Character Database or by the arithmetic
of Hangul (§3.12). [Unicode Standard: 3.7/prose-3] -/
def isDecomposable (c : Nat) : Bool := (db.mapping? true c).isSome

/-- D69, a canonical decomposable character: its canonical decomposition is something else. [Unicode Standard: 3.7.2/requirement-1/1; explains: 3.7.2/requirement-1/2] -/
def isCanonicalDecomposable (c : Nat) : Bool := db.decomposition false [c] != [c]

/-- D66, a compatibility decomposable character: its two decompositions differ. [Unicode Standard: 3.7.1/requirement-1/1; explains: 3.7.1/requirement-1/2] -/
def isCompatibilityDecomposable (c : Nat) : Bool := db.decomposition true [c] != db.decomposition false [c]

/-- D110, a singleton decomposition: the canonical mapping is one other character. [UAX #15: 1.2/prose-8/1; heading-18/prose-1/1; explains: heading-18/prose-1/2; UAX #44: 5.7.3/requirement-1/1, 2; Unicode Standard: 3.11.6/prose-1] -/
def isSingleton (c : Nat) : Bool := match db.mapping? false c with
  | some [d] => d != c
  | _ => false

/-- D110a, an expanding canonical decomposition: the canonical mapping is several characters. [Unicode Standard: 3.11.6/prose-5] -/
def isExpanding (c : Nat) : Bool := match db.mapping? false c with
  | some (_ :: _ :: _) => true
  | _ => false

/-- D110b, a starter decomposition: an expanding one from a starter to a sequence that begins with another starter. [Unicode Standard: 3.11.6/prose-6] -/
def isStarterDecomposition (c : Nat) : Bool := match db.mapping? false c with
  | some (d :: _ :: _) => db.isStarter c && db.isStarter d
  | _ => false

/-- D111, a non-starter decomposition: any other expanding one. [UAX #15: heading-19/prose-1/1; explains: heading-19/prose-1/2; Unicode Standard: 3.11.6/prose-8] -/
def isNonStarterDecomposition (c : Nat) : Bool := db.isExpanding c && !db.isStarterDecomposition c

/-! ## Combining classes -/

/-- D105, a fixed position class: 10 to 199. D104, the combining class of a code point, is `canonicalCombiningClass`. [Unicode Standard: 3.11.2/prose-5] -/
def isFixedPosition (class' : Nat) : Bool := Nat.ble 10 class' && Nat.ble class' 199

/-! ## Composition -/

/-- D116, whether a pair is non-blocked, as the characters that begin and end a sequence: the last one is not blocked from the
first one (D115). [Unicode Standard: 3.11.6/prose-21/1, 2] -/
def isNonBlockedPair (sequence : List Nat) : Bool := match sequence, sequence.reverse with
  | a :: _ :: _, c :: before => !(db.isStarter a && db.isBlocked before.dropLast c)
  | _, _ => false

/-- What is checked of one entry of the table of mappings: by D113 a character is a full composition exclusion when it is on the
list of D112, or has a singleton decomposition or a non-starter decomposition; and, as the text at D111 says, no character that is
no starter has a decomposition that begins with one. `class'` is the class of the character, and `text` its mapping. -/
def isExcludedAsDefined (class' : Nat) (text : List Nat) : Bool :=
  match Nat.beq (Gen.decompositionTypeOfClass.get class') 0, text with
  | true, [_] => Class.isFullCompositionExclusion class'
  | true, d :: _ =>
    let isStarter := Nat.beq (Class.canonicalCombiningClass class') 0
    let isFirstStarter := db.isStarter d
    match Class.isFullCompositionExclusion class', Class.isCompositionExclusion class' || !isStarter || !isFirstStarter with
    | true, true | false, false => isStarter || !isFirstStarter
    | _, _ => false
  | _, _ => true

/-- What is checked of all entries of a version. -/
def entriesAreExcludedAsDefined : Bool := db.decompositionMappingTable.check fun c number =>
  withNumber (db.classOf c) fun class' => withNumber number fun number => db.isExcludedAsDefined class' (textOf number)

/-- What is checked of the sets: what is excluded has a canonical mapping, and what has one and is not excluded is a composite, or
a Hangul syllable; and no syllable is excluded. -/
def compositesArePrimary : Bool :=
  withNumber (db.classesTable.within (Gen.isFullCompositionExclusionOfClass.bits fun n => Nat.beq n 1)) fun excluded =>
    withNumber (Nat.land (db.mappedPoints .nfc) db.decompositionMappingTable.used) fun mapped =>
      isWithin excluded mapped && isWithin mapped (Nat.lor excluded (compositePoints db.composites.toList)) &&
        Nat.beq (Nat.land excluded (compositePoints db.composites.toList)) 0 && Nat.beq (Nat.land excluded syllables) 0

set_option maxRecDepth 4000 in
theorem entries_are_excluded : ∀ db ∈ editions, db.entriesAreExcludedAsDefined = true :=
  of_editions (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
theorem composites_are_primary : ∀ db ∈ editions, db.compositesArePrimary = true :=
  of_editions (by decide +kernel) (by decide +kernel)

theorem compositionExclusion_is_shaped : Gen.isFullCompositionExclusionOfClass.isShaped = true ∧
    Gen.isFullCompositionExclusionOfClass.half = 4096 := by decide +kernel

/-! ## What the statements say of every character -/

variable {db : Database}

theorem testBit_of_mem {pairs : List (List Nat × Nat)} {s : List Nat} {c : Nat} (h : (s, c) ∈ pairs) :
    (compositePoints pairs).testBit c = true := by
  induction pairs with
  | nil => cases h
  | cons pair pairs ih =>
    obtain ⟨s', p⟩ := pair
    rw [compositePoints, testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.1 h with h | h
    · cases h
      refine .inr ?_
      show (1 <<< c).testBit c = true
      rw [Nat.testBit_shiftLeft]; simp
    · exact .inl (ih h)

/-- What `compositesArePrimary` says of one code point. -/
theorem of_compositesArePrimary (hdb : db ∈ editions) {c : Nat} (hc : c < 0x200000) :
    (db.isFullCompositionExclusion c = true → (db.mapping? false c).isSome ∧ Hangul.mapping? c = none ∧
      ∀ s, (s, c) ∉ db.composites.toList) ∧
    ((db.mapping? false c).isSome → db.isFullCompositionExclusion c = true ∨ (Hangul.mapping? c).isSome ∨
      ∃ s, (s, c) ∈ db.composites.toList) := by
  have h := composites_are_primary db hdb
  simp only [compositesArePrimary, withNumber_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hs := sets_are_quick db hdb
  simp only [setsAreQuick, Bool.and_eq_true] at hs
  obtain ⟨hh, hz, _⟩ := shapes_of_editions db hdb
  have excluded : (db.classesTable.within (Gen.isFullCompositionExclusionOfClass.bits fun n => Nat.beq n 1)).testBit c =
      db.isFullCompositionExclusion c := by
    rw [testBit_points hs.1.1 hh hz compositionExclusion_is_shaped]; simp only [hc, decide_true, Bool.true_and]; rfl
  have mapped : (Nat.land (db.mappedPoints .nfc) db.decompositionMappingTable.used).testBit c =
      (!Nat.beq (db.decompositionMappingTable.get c) 0 && (db.decompositionType c).isApplied false) := by
    rw [testBit_land, mappedPoints, testBit_points hs.1.1 hh hz classes_are_shaped.2, Table.testBit_used hs.1.2, Bool.and_comm]
    simp only [hc, decide_true, Bool.true_and]; rfl
  have empty {a b : Nat} (h : Nat.beq (Nat.land a b) 0 = true) (ha : a.testBit c = true) : b.testBit c = false := by
    have := congrArg (·.testBit c) (Nat.eq_of_beq_eq_true h)
    simp only [testBit_land, Nat.zero_testBit, ha, Bool.true_and] at this; exact this
  have hsome := db.mapping?_isSome .nfc c
  rw [show Form.nfc.isCompatible = false from rfl] at hsome
  constructor
  · intro he
    rw [← excluded] at he
    refine ⟨?_, ?_, fun s hm => ?_⟩
    · rw [hsome, ← mapped, of_isWithin h1 he, Bool.or_true]
    · have := empty h4 he
      rw [testBit_syllables] at this
      cases hm : Hangul.mapping? c with
      | none => rfl
      | some _ => rw [hm] at this; cases this
    · have := empty h3 he
      rw [testBit_of_mem hm] at this; cases this
  · intro hm
    rw [hsome, Bool.or_eq_true, ← mapped] at hm
    rcases hm with hm | hm
    · exact .inr (.inl hm)
    · have := of_isWithin h2 hm
      rw [testBit_lor, Bool.or_eq_true, excluded] at this
      exact this.imp id fun h => .inr (testBit_compositePoints h)

/-- D114, a primary composite: a character with a canonical mapping that is no full composition exclusion. [Unicode Standard: 3.11.6/prose-17] -/
def isPrimaryComposite (db : Database) (c : Nat) : Bool := (db.mapping? false c).isSome && !db.isFullCompositionExclusion c

/-- spec 061 FR2: what `composite?` finds for two characters is the primary composite that is canonically equivalent to them
(D114, D117), and if there is one, it finds it. [UAX #15: 5.1/prose-1/1; heading-18/prose-1/3; heading-19/prose-1/3; Unicode Standard: 3.11.6/prose-18, prose-25] -/
theorem composite_iff (hdb : db ∈ editions) {l c p : Nat} :
    db.composite? l c = some p ↔ db.isPrimaryComposite p = true ∧ db.mapping? false p = some [l, c] := by
  have hn := editions_are_normalizing hdb
  constructor
  · intro h
    have hm := hn.ofComposite h
    have hlt : p < 0x200000 := lt_of_mapping hdb (form := .nfc) (by rw [show Form.nfc.isCompatible = false from rfl, hm]; rfl)
    refine ⟨?_, hm⟩
    rw [isPrimaryComposite, hm, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    refine ⟨rfl, fun he => ?_⟩
    obtain ⟨_, hh, hall⟩ := (of_compositesArePrimary hdb hlt).1 he
    rcases composite?_cases hdb h with h | ⟨_, h⟩
    · rw [hh] at h; cases h
    · exact hall _ h
  · rintro ⟨hp, hm⟩
    rw [isPrimaryComposite, Bool.and_eq_true, Bool.not_eq_true'] at hp
    have hlt : p < 0x200000 := lt_of_mapping hdb (form := .nfc) (by rw [show Form.nfc.isCompatible = false from rfl, hm]; rfl)
    have hr := composites_are_right db hdb
    rw [compositesAreRight, Bool.and_eq_true] at hr
    rcases (of_compositesArePrimary hdb hlt).2 hp.1 with he | hh | ⟨s, hs⟩
    · rw [he] at hp; cases hp.2
    · obtain ⟨text, hh⟩ := Option.isSome_iff_exists.1 hh
      rw [mapping?, hh] at hm
      cases hm
      rw [composite?, Hangul.compose_iff.2 hh]
    · have he : db.mapping? false p = some s := by simpa using List.all_eq_true.1 hr.2 _ hs
      rw [hm] at he
      cases he
      obtain ⟨_, _, _, _, _, hne⟩ := Strings.bounds hr.1 hs
      have hq := of_table hdb hs
      simp only [isQuickComposite, Bool.and_eq_true] at hq
      rw [composite?, Option.isNone_iff_eq_none.1 hq.1.1.1, (Strings.find_iff hr.1 [l, c] hne).2 hs]
      cases p with
      | zero => exact absurd rfl hne
      | succ p => rfl

/-- What `entriesAreExcludedAsDefined` says of a character with a mapping of the table. -/
theorem of_entriesAreExcludedAsDefined (hdb : db ∈ editions) {c : Nat} (hn : db.decompositionMappingTable.get c ≠ 0) :
    db.isExcludedAsDefined (db.classOf c) (textOf (db.decompositionMappingTable.get c)) = true := by
  have h : db.entriesAreExcludedAsDefined = true := entries_are_excluded db hdb
  have hr := mappings_are_right db hdb
  simp only [mappingsAreRight, Bool.and_eq_true] at hr
  have := Table.check_spec hr.1.1 hr.1.2 h hn
  rwa [withNumber_eq, withNumber_eq] at this

/-- What is in the list of exclusions is a full exclusion. -/
theorem list_is_excluded : Gen.isCompositionExclusionOfClass.isShaped = true ∧ Gen.isCompositionExclusionOfClass.half = 4096 ∧
    isWithin (Gen.isCompositionExclusionOfClass.bits fun n => Nat.beq n 1)
      (Gen.isFullCompositionExclusionOfClass.bits fun n => Nat.beq n 1) = true := by decide +kernel

/-- What is on the list of D112 is a full composition exclusion. [Unicode Standard: 3.11.6/prose-12, prose-13] -/
theorem isFullCompositionExclusion_of_list {c : Nat} (h : db.isCompositionExclusion c = true) :
    db.isFullCompositionExclusion c = true := by
  obtain ⟨h1, h2, h3⟩ := list_is_excluded
  obtain ⟨h4, h5⟩ := compositionExclusion_is_shaped
  have hk : db.classOf c < 2 * 4096 := Nat.mod_lt _ (by decide)
  have := of_isWithin h3 (i := db.classOf c) (by rw [Table.testBit_bits h1, h2]; simp only [hk, decide_true, Bool.true_and]; exact h)
  rw [Table.testBit_bits h4, h5, Bool.and_eq_true] at this
  exact this.2

/-- The type of a decomposition is Canonical where the table of classes has 0. -/
theorem canonical_iff (n : Nat) : DecompositionType.ofNat n = .Canonical ↔ Nat.beq n 0 = true := by
  match n with
  | 0 => decide
  | n + 1 =>
    constructor
    · intro h
      have : (DecompositionType.ofNat (n + 1)).ctorIdx = 0 := by rw [h]; rfl
      revert this
      unfold DecompositionType.ofNat
      simp only [Bool.cond_eq_ite, Nat.ble_eq]
      repeat' split
      all_goals first | omega | (intro h; cases h)
    · intro h; cases h

/-- No character is mapped to itself alone: what it is mapped to can't be decomposed for ever. -/
theorem singleton_ne (hdb : db ∈ editions) {c : Nat} (hm : db.mapping? false c = some [c]) : False := by
  have hf := (editions_are_normalizing hdb).isFull false c
  have hd : ∀ depth, db.decomposeWith false depth c = [c] := by
    intro depth
    induction depth with
    | zero => rfl
    | succ depth ih => rw [decomposeWith, hm]; simp [ih]
  have := hf c (by rw [show db.decompose false c = [c] from hd _]; simp)
  rw [hm] at this; cases this

/-- spec 061 FR1, FR2: D113 for every character: the full composition exclusions are those of the list, and the characters with a
singleton decomposition or a non-starter decomposition. [UAX #15: 5.1/prose-1/1; heading-18/prose-1/3; heading-19/prose-1/3; 5.2/prose-1, prose-3/2; explains: 5.2/prose-3/1; Unicode Standard: 3.11.6/prose-14, prose-15, prose-16] -/
theorem exclusions_are_three_kinds (hdb : db ∈ editions) (c : Nat) : db.isFullCompositionExclusion c =
    (db.isCompositionExclusion c || db.isSingleton c || db.isNonStarterDecomposition c) := by
  -- A code point beyond the table has the class 0, which is of none of these kinds.
  by_cases hc : c < 0x200000
  case neg =>
    have hb : Nat.blt c (Nat.add db.classesTable.half db.classesTable.half) = false := by
      rw [(shapes_of_editions db hdb).1, Bool.eq_false_iff]; intro hb; have : c < 0x100000 + 0x100000 := Nat.blt_eq.mp hb; omega
    have h0 : db.classOf c = 0 := by rw [classOf, Table.get, hb]; rfl
    have hm : db.mapping? false c = none := by
      cases hm : db.mapping? false c with
      | none => rfl
      | some _ => exact absurd (lt_of_mapping hdb (form := .nfc) (by rw [show Form.nfc.isCompatible = false from rfl, hm]; rfl)) hc
    have h1 : db.isFullCompositionExclusion c = false := by rw [isFullCompositionExclusion, h0]; decide +kernel
    have h2 : db.isCompositionExclusion c = false := by rw [isCompositionExclusion, h0]; decide +kernel
    rw [h1, h2, isSingleton, isNonStarterDecomposition, isExpanding, hm]; rfl
  cases hm : db.mapping? false c with
  | none =>
    have h1 : db.isFullCompositionExclusion c = false := by
      rw [Bool.eq_false_iff]; intro he
      have := ((of_compositesArePrimary hdb hc).1 he).1
      rw [hm] at this; cases this
    have h2 : db.isCompositionExclusion c = false := by
      rw [Bool.eq_false_iff]; intro he; rw [isFullCompositionExclusion_of_list he] at h1; cases h1
    rw [h1, h2, isSingleton, isNonStarterDecomposition, isExpanding, hm]; rfl
  | some text =>
    cases hh : Hangul.mapping? c with
    | some text' =>
      -- A syllable is a starter with two parts, the first of which is a starter, and it is in no list.
      obtain ⟨l, d, rfl⟩ : ∃ l d, text' = [l, d] := by
        obtain ⟨i, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Hangul.mapping?_iff.1 hh <;> exact ⟨_, _, h⟩
      have ht : text = [l, d] := by rw [mapping?, hh] at hm; exact (Option.some.inj hm).symm
      subst ht
      have hs := (of_hangul hdb hh).1
      have h1 : db.isFullCompositionExclusion c = false := by
        rw [Bool.eq_false_iff]; intro he
        have := ((of_compositesArePrimary hdb hc).1 he).2.1
        rw [hh] at this; cases this
      have h2 : db.isCompositionExclusion c = false := by
        rw [Bool.eq_false_iff]; intro he; rw [isFullCompositionExclusion_of_list he] at h1; cases h1
      rw [h1, h2, isSingleton, isNonStarterDecomposition, isExpanding, isStarterDecomposition, hm]
      simp [(hs l (by simp)).1, (hs c (by simp)).1]
    | none =>
      have hn : db.decompositionMappingTable.get c ≠ 0 := by
        intro h0; rw [mapping?, hh, sequence_eq_none h0] at hm; cases hm
      have he := of_entriesAreExcludedAsDefined hdb hn
      have hty : db.decompositionType c = .Canonical ∧ text = textOf (db.decompositionMappingTable.get c) := by
        rw [mapping?, hh, sequence_eq hn] at hm
        dsimp only at hm
        split at hm
        · next ht => exact ⟨by revert ht; cases db.decompositionType c <;> simp [DecompositionType.isApplied], (Option.some.inj hm).symm⟩
        · cases hm
      obtain ⟨hty, htx⟩ := hty
      rw [← htx] at he
      have hc0 : Nat.beq (Gen.decompositionTypeOfClass.get (db.classOf c)) 0 = true := (canonical_iff _).1 hty
      unfold isExcludedAsDefined at he
      simp only [hc0] at he
      rw [isSingleton, isNonStarterDecomposition, isExpanding, isStarterDecomposition, hm]
      match text, he, (editions_are_normalizing hdb).ofMapping hm with
      | [], _, h => exact absurd rfl h
      | [d], he, _ =>
        have hne : (d != c) = true := by
          rw [bne_iff_ne]; intro hd; subst hd
          exact singleton_ne hdb hm
        dsimp only
        rw [hne, Bool.or_true, Bool.true_or]
        exact he
      | d :: e :: rest, he, _ =>
        dsimp only at he ⊢
        rw [Bool.or_false]
        have hs : Nat.beq (Class.canonicalCombiningClass (db.classOf c)) 0 = db.isStarter c := rfl
        rw [hs] at he
        change (match db.isFullCompositionExclusion c, db.isCompositionExclusion c || !db.isStarter c || !db.isStarter d with
          | true, true | false, false => db.isStarter c || !db.isStarter d
          | _, _ => false) = true at he
        revert he
        cases db.isFullCompositionExclusion c <;> cases db.isCompositionExclusion c <;> cases db.isStarter c <;>
          cases db.isStarter d <;> simp

end Unicode.Database
