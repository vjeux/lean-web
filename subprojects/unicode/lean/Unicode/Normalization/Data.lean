import Unicode.Normalization.Laws
import Unicode.Sets

/-!
# The data of the versions are as the laws of normalization ask

`editions_are_normalizing`: decompositions end, composites are what they are decomposed to, and no mark has a compatibility
mapping. Hangul is arithmetic. Of the rest, the entries of the tables are looked at one by one, and what is about classes by sets
of them.
-/

namespace Unicode.Database

variable (db : Database)

/-! ## What is checked -/

/-- Whether a code point is no Hangul syllable and has no mapping in the table. -/
def isAlone (c : Nat) : Bool := Nat.beq (db.decompositionMappingTable.get c) 0 && (Nat.blt c 0xAC00 || Nat.blt 0xD7A3 c)

/-- Whether what a character can be decomposed to, `depth` times at most, can't be decomposed. -/
def isFullWith (isCompatible : Bool) : (depth : Nat) → (c : Nat) → Bool
  | 0, c => (db.mapping? isCompatible c).isNone
  | depth + 1, c => match db.mapping? isCompatible c with
    | none => true
    | some text => text.all (isFullWith isCompatible depth)

/-- The same function, of a number that is calculated first: the kernel would do it again wherever it is. -/
def ofNumber (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n + 1 => f (n + 1)

/-- The sequence that a number of the table of mappings stands for, as `Table.sequence` reads it. -/
def textOf (number : Nat) : List Nat := match Nat.blt number 0x200000 with
  | true => [number]
  | false => Gen.sequences.slice (Nat.mod (Nat.sub number 0x200000) 32) (Nat.div (Nat.sub number 0x200000) 32)

/-- Whether a character of a mapping can be decomposed twice at most, by the canonical mappings and by all. -/
def isRightPart (c : Nat) : Bool := db.isAlone c || (db.isFullWith true 2 c && db.isFullWith false 2 c)

/-- What is checked of the table of mappings. -/
def mappingsAreRight : Bool :=
  Nat.blt 0 db.decompositionMappingTable.digits &&
    db.decompositionMappingTable.root.hasLeaves db.decompositionMappingTable.digits
        (Nat.mul 2 db.decompositionMappingTable.half) &&
    db.decompositionMappingTable.check fun _ number =>
      !(textOf number).isEmpty && (textOf number).all (ofNumber db.isRightPart)

/-- What is checked of the composites. -/
def compositesAreRight : Bool :=
  db.composites.isOrdered 0 codePoints && db.composites.toList.all fun (s, p) => db.mapping? false p = some s

/-- What is checked of the jamo that Hangul syllables are decomposed to: they have no mapping. -/
def jamoAreAlone : Bool :=
  (List.range 19).all (fun i => db.isAlone (0x1100 + i)) && (List.range 21).all (fun i => db.isAlone (0x1161 + i)) &&
    (List.range 28).all fun i => db.isAlone (0x11A7 + i)

/-- Whether a type is one of compatibility mappings, by its number in the table of classes. -/
def isCompatibilityType (n : Nat) : Bool := match DecompositionType.ofNat n with
  | .None | .Canonical => false
  | _ => true

/-- What holds of the first version and of the others holds of every one. The kernel looks at them one after the other then, and
needs less memory than for all of them at once. -/
theorem of_editions {p : Database → Prop} (first : ∀ db ∈ editions.take 1, p db) (others : ∀ db ∈ editions.drop 1, p db) :
    ∀ db ∈ editions, p db := fun db h => by
  rw [← List.take_append_drop 1 editions] at h
  exact (List.mem_append.1 h).elim (first db) (others db)

set_option maxRecDepth 4000 in
theorem mappings_are_right : ∀ db ∈ editions, db.mappingsAreRight = true :=
  of_editions (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem composites_are_right : ∀ db ∈ editions, db.compositesAreRight = true :=
  of_editions (by decide +kernel) (by decide +kernel)

theorem jamo_are_alone : ∀ db ∈ editions, db.jamoAreAlone = true := by decide +kernel

/-- No class of characters that are no starters has a compatibility mapping. -/
theorem marks_are_canonical : Gen.canonicalCombiningClassOfClass.isShaped = true ∧ Gen.decompositionTypeOfClass.isShaped = true ∧
    Gen.canonicalCombiningClassOfClass.half = 4096 ∧ Gen.decompositionTypeOfClass.half = 4096 ∧
    Nat.land (Gen.canonicalCombiningClassOfClass.bits fun n => !Nat.beq n 0)
      (Gen.decompositionTypeOfClass.bits isCompatibilityType) = 0 := by
  decide +kernel

/-! ## What follows -/

variable {db}

theorem ofNumber_eq (f : Nat → Bool) (n : Nat) : ofNumber f n = f n := by cases n <;> rfl

theorem sequence_eq_none {c : Nat} (h : db.decompositionMappingTable.get c = 0) :
    db.decompositionMappingTable.sequence Gen.sequences c = none := by
  unfold Table.sequence
  split
  · rfl
  · next h0 => exact absurd h h0

theorem sequence_eq {c : Nat} (h : db.decompositionMappingTable.get c ≠ 0) :
    db.decompositionMappingTable.sequence Gen.sequences c = some (textOf (db.decompositionMappingTable.get c)) := by
  unfold Table.sequence textOf
  split
  · next h0 => exact absurd h0 h
  · split <;> next hb => simp only [hb]

theorem mapping?_of_isAlone {c : Nat} (h : db.isAlone c = true) (isCompatible : Bool) : db.mapping? isCompatible c = none := by
  simp only [isAlone, Bool.and_eq_true, Bool.or_eq_true] at h
  have hg : db.decompositionMappingTable.get c = 0 := Nat.eq_of_beq_eq_true h.1
  have hh : Hangul.mapping? c = none := by
    cases hm : Hangul.mapping? c with
    | none => rfl
    | some _ =>
      obtain ⟨i, hi, hi', _⟩ := Hangul.mapping?_iff.1 hm
      have h2 := h.2
      simp only [Nat.blt_eq] at h2
      omega
  unfold mapping?
  rw [hh, sequence_eq_none hg]

theorem isFull_of_isFullWith {isCompatible : Bool} {depth c : Nat} (h : db.isFullWith isCompatible depth c = true) :
    ∀ d ∈ db.decomposeWith isCompatible depth c, db.mapping? isCompatible d = none := by
  induction depth generalizing c with
  | zero =>
    intro d hd
    rw [decomposeWith, List.mem_singleton] at hd
    subst hd
    exact Option.isNone_iff_eq_none.1 h
  | succ depth ih =>
    rw [isFullWith] at h
    rw [decomposeWith]
    cases hm : db.mapping? isCompatible c with
    | none =>
      intro d hd
      have hd : d = c := List.mem_singleton.1 hd
      exact hd ▸ hm
    | some text =>
      rw [hm] at h
      intro d hd
      obtain ⟨e, he, hd⟩ := List.mem_flatMap.1 hd
      exact ih (List.all_eq_true.1 h e he) d hd

/-- What an alone character is decomposed to can't be decomposed: it is itself. -/
theorem isFull_of_isAlone {c : Nat} (h : db.isAlone c = true) (isCompatible : Bool) (depth : Nat) :
    ∀ d ∈ db.decomposeWith isCompatible depth c, db.mapping? isCompatible d = none := by
  intro d hd
  rw [decomposeWith_of_none (mapping?_of_isAlone h _), List.mem_singleton] at hd
  exact hd ▸ mapping?_of_isAlone h _

theorem of_mem_pair {a b d : Nat} (h : d ∈ [a, b]) : d = a ∨ d = b := by simpa using h

/-- The parts of a Hangul syllable can be decomposed once more at most. -/
theorem isFull_of_hangul (h : db.jamoAreAlone = true) (isCompatible : Bool) {c : Nat} {text : List Nat}
    (hm : Hangul.mapping? c = some text) :
    ∀ d ∈ text, ∀ e ∈ db.decomposeWith isCompatible 2 d, db.mapping? isCompatible e = none := by
  simp only [jamoAreAlone, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hl, hv⟩, ht⟩ := h
  -- An LV syllable is decomposed to two jamo.
  have lv {i : Nat} (hi : i < 11172) (h0 : i % 28 = 0) :
      ∀ e ∈ db.decomposeWith isCompatible 2 (0xAC00 + i), db.mapping? isCompatible e = none := by
    have hs : db.mapping? isCompatible (0xAC00 + i) = some [0x1100 + i / 588, 0x1161 + i % 588 / 28] := by
      unfold mapping?
      rw [Hangul.mapping?_iff.2 ⟨i, rfl, hi, .inl ⟨h0, rfl⟩⟩]
    intro e he
    rw [decomposeWith, hs] at he
    obtain ⟨d, hd, he⟩ := List.mem_flatMap.1 he
    rcases of_mem_pair hd with rfl | rfl
    · exact isFull_of_isAlone (hl _ (by omega)) _ _ e he
    · exact isFull_of_isAlone (hv _ (by omega)) _ _ e he
  obtain ⟨i, _, hi, ⟨h0, rfl⟩ | ⟨h0, rfl⟩⟩ := Hangul.mapping?_iff.1 hm
  · intro d hd
    rcases of_mem_pair hd with rfl | rfl
    · exact isFull_of_isAlone (hl _ (by omega)) _ _
    · exact isFull_of_isAlone (hv _ (by omega)) _ _
  · intro d hd
    rcases of_mem_pair hd with rfl | rfl
    · exact lv (by omega) (by omega)
    · exact isFull_of_isAlone (ht _ (by omega)) _ _

/-- Where the combining class is not 0, there is no compatibility mapping. -/
theorem isCompatibilityType_of_mark {k : Nat} (hk : k < 8192)
    (hs : Nat.beq (Gen.canonicalCombiningClassOfClass.get k) 0 = false) :
    isCompatibilityType (Gen.decompositionTypeOfClass.get k) = false := by
  obtain ⟨h1, h2, hh1, hh2, h0⟩ := marks_are_canonical
  have hb := congrArg (·.testBit k) h0
  simp only [Nat.zero_testBit] at hb
  rw [show ∀ a b : Nat, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.testBit_and, Table.testBit_bits h1, Table.testBit_bits h2,
      hh1,
    hh2, hs, decide_eq_true (show k < 2 * 4096 from hk)] at hb
  simpa using hb

theorem isNormalizing_of_right (h1 : db.mappingsAreRight = true) (h2 : db.compositesAreRight = true)
    (h3 : db.jamoAreAlone = true) : db.IsNormalizing := by
  simp only [mappingsAreRight, Bool.and_eq_true] at h1
  obtain ⟨⟨hd, hl⟩, hc⟩ := h1
  simp only [compositesAreRight, Bool.and_eq_true] at h2
  obtain ⟨ho, hp⟩ := h2
  refine ⟨fun isCompatible c => ?_, fun {l c p} hp' => ?_, fun {_ c _} hm => ?_, fun {c} hs => ?_⟩
  · show ∀ d ∈ db.decomposeWith isCompatible (2 + 1) c, _
    rw [decomposeWith]
    cases hm : db.mapping? isCompatible c with
    | none =>
      intro d hd
      have hd : d = c := List.mem_singleton.1 hd
      exact hd ▸ hm
    | some text =>
      intro d hd'
      obtain ⟨e, he, hd''⟩ := List.mem_flatMap.1 hd'
      clear hd'
      unfold mapping? at hm
      cases hh : Hangul.mapping? c with
      | some text' =>
        rw [hh] at hm
        cases hm
        exact isFull_of_hangul h3 isCompatible hh e he d hd''
      | none =>
        rw [hh] at hm
        have hn : db.decompositionMappingTable.get c ≠ 0 := by
          intro h0
          rw [sequence_eq_none h0] at hm; cases hm
        rw [sequence_eq hn] at hm
        dsimp only at hm
        split at hm
        · cases hm
          have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Table.check_spec hd hl hc hn)).2 e he
          rw [ofNumber_eq, isRightPart, Bool.or_eq_true, Bool.and_eq_true] at this
          rcases this with ha | ⟨ht, hf⟩
          · exact isFull_of_isAlone ha _ _ d hd''
          · cases isCompatible with
            | true => exact isFull_of_isFullWith ht d hd''
            | false => exact isFull_of_isFullWith hf d hd''
        · cases hm
  · unfold composite? at hp'
    split at hp'
    · next s hs =>
      cases hp'
      unfold mapping?
      rw [Hangul.compose_iff.1 hs]
    · split at hp'
      · cases hp'
      · next hne =>
        cases hp'
        have := List.all_eq_true.1 hp _ ((Strings.find_iff ho [l, c] hne).1 rfl)
        simpa using this
  · intro h0
    subst h0
    unfold mapping? at hm
    cases hh : Hangul.mapping? c with
    | some text' =>
      rw [hh] at hm; cases hm
      obtain ⟨i, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Hangul.mapping?_iff.1 hh <;> cases h
    | none =>
      rw [hh] at hm
      by_cases hn : db.decompositionMappingTable.get c = 0
      · rw [sequence_eq_none hn] at hm; cases hm
      · rw [sequence_eq hn] at hm
        have := (Bool.and_eq_true_iff.1 (Table.check_spec hd hl hc hn)).1
        dsimp only at hm
        split at hm
        · rw [Option.some.inj hm] at this; cases this
        · cases hm
  · have hk : db.classOf c < 8192 := Nat.mod_lt _ (by decide)
    have ht := isCompatibilityType_of_mark hk hs
    have : (db.decompositionType c).isApplied true = (db.decompositionType c).isApplied false := by
      show (DecompositionType.ofNat _).isApplied true = (DecompositionType.ofNat _).isApplied false
      unfold isCompatibilityType at ht
      split at ht
      · next hd => rw [hd]; rfl
      · next hd => rw [hd]; rfl
      · cases ht
    unfold mapping?
    rw [this]

/-- The data of every version that is here are as the laws of the forms ask. -/
theorem editions_are_normalizing {db : Database} (h : db ∈ editions) : db.IsNormalizing :=
  isNormalizing_of_right (mappings_are_right db h) (composites_are_right db h) (jamo_are_alone db h)

/-! ## The laws, for the versions -/

/-- spec 061 FR2, FR20: UAX #15 §7: one form after another is a single form: with the compatibility mappings when either has them,
and composed when the second one is. [UAX #15: heading-25/prose-2, prose-3, prose-4; UAX #44: 6.1/requirement-2] -/
theorem normalize_normalize {db : Database} (h : db ∈ editions) (f g : Form) (text : List Nat) :
    db.normalize f (db.normalize g text) = db.normalize (.of (f.isCompatible || g.isCompatible) f.isComposed) text :=
  (editions_are_normalizing h).normalize_normalize f g text

/-- spec 061 FR20: a form of a text in that form is the text (UAX #15 §7, goal 1.3). [UAX #15: heading-25/1/item-3; heading-25/prose-1] -/
theorem normalize_idempotent {db : Database} (h : db ∈ editions) (form : Form) (text : List Nat) :
    db.normalize form (db.normalize form text) = db.normalize form text := by
  rw [normalize_normalize h]; cases form <;> rfl

/-- A text is in a form exactly when it is what the form makes of some text. [UAX #15: 4/requirement-1/2, requirement-2/2; Unicode Standard: 3.2.7/requirement-1, requirement-2] -/
theorem isNormalized_iff {db : Database} (h : db ∈ editions) (form : Form) (text : List Nat) :
    db.isNormalized form text = true ↔ ∃ source, text = db.normalize form source := by
  rw [isNormalized, beq_iff_eq]
  exact ⟨fun e => ⟨text, e.symm⟩, fun ⟨source, e⟩ => by rw [e, normalize_idempotent h]⟩

/-- spec 061 FR20: two texts are equivalent exactly when their forms are the same, the canonical ones or the compatibility ones:
UAX #15 §7, goals 1.1 and 1.2, both ways, for the composed forms as well. [UAX #15: heading-25/1/intro/2, item-1, item-2; 1.2/prose-1/1, 2, prose-2/2; explains: heading-25/1/intro/1, 3; Unicode Standard: 3.11/prose-1/2; explains: 3.11/prose-1/1] -/
theorem areEquivalent_iff {db : Database} (h : db ∈ editions) (form : Form) (a b : List Nat) :
    db.areEquivalent form.isCompatible a b = true ↔ db.normalize form a = db.normalize form b := by
  rw [areEquivalent, beq_iff_eq]
  constructor
  · intro e; unfold normalize; rw [e]
  · intro e
    have hd := (editions_are_normalizing h).decomposition_normalize form.isCompatible form
    have := congrArg (db.decomposition form.isCompatible) e
    rwa [hd, hd, Bool.or_self] at this

/-- A text is equivalent to each of its forms. [UAX #15: 1.3/prose-4/6; Unicode Standard: 3.2.3/requirement-1] -/
theorem areEquivalent_normalize {db : Database} (h : db ∈ editions) (form : Form) (text : List Nat) :
    db.areEquivalent form.isCompatible (db.normalize form text) text = true :=
  (areEquivalent_iff h form _ _).2 (normalize_idempotent h form text)

end Unicode.Database
