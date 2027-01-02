import Unicode.Casing.Mappings
import Unicode.Normalization.Parts

/-!
# Identifiers and white space in programs (UAX #31)

`isIdentifier` is the annex's default identifier, UAX31-R1-1, which needs no more than the properties XID_Start and XID_Continue, and `isIdentifierWith` the definition behind it with other sets and words between its parts. Which one a language has is the language's matter.

What §5.1.3 says of them holds for every text, and is proved here: each of the four forms of an identifier is one (`isIdentifier_normalize`), a text whose NFC or NFD is an identifier is one itself (`isIdentifier_of_normalize`), and so are the lower case, the upper case and the
folding of an identifier (`isIdentifier_toLowercase` and the two after it).
-/

namespace Unicode.Database

variable (db : Database)

/-- UAX #31 §2/prose-4, UAX31-D1, from left to right: whether a text goes on as an identifier, behind its first character. `isOpen` says that a character for the middle was the last one, and then another one has to follow. -/
def isIdentifierAfter (isContinue isMedial : Nat → Bool) : (isOpen : Bool) → (text : List Nat) → Bool
  | isOpen, [] => !isOpen
  | isOpen, c :: text => match isContinue c, isOpen, isMedial c with
    | true, _, _ => isIdentifierAfter isContinue isMedial false text
    | false, false, true => isIdentifierAfter isContinue isMedial true text
    | false, _, _ => false

/-- UAX #31 §2/prose-3 and §2/prose-4, UAX31-D1: a character of `Start`, any number of `Continue`, and any number of groups of one of `Medial` and some of `Continue`. [UAX #31: 2/prose-3/1, 2, prose-11/1, 2] -/
def isIdentifierWith (isStart isContinue isMedial : Nat → Bool) : List Nat → Bool
  | [] => false
  | c :: text => isStart c && isIdentifierAfter isContinue isMedial false text

/-- UAX #31 §2/prose-10 and §2/requirement-4, UAX31-R1-1: a default identifier: XID_Start and XID_Continue, and nothing for the middle. [UAX #31: 2/requirement-4/1, 2, prose-10/1, 2] -/
def isIdentifier (text : List Nat) : Bool := isIdentifierWith db.isXidStart db.isXidContinue (fun _ => false) text

/-! ## White space (§4.1) -/

/-- What UAX31-R3a-1 makes of the characters with Pattern_White_Space. -/
inductive PatternSpace where
  | endOfLine
  | ignorable
  | horizontal
deriving Repr, DecidableEq

/-- UAX #31 §4.1/prose-2 to §4.1/prose-9, §4.1/requirement-6 to §4.1/requirement-8, UAX31-R3a-1: seven characters end a line, those that are ignorable are format controls, and all others are horizontal space. [UAX #31: 4.1/requirement-5/1, 2, prose-2/1, 2, prose-3, prose-4, prose-5, prose-6, prose-7, prose-8, requirement-7, prose-11/1, 2] -/
def patternSpace? (c : Nat) : Option PatternSpace :=
  if !db.isPatternWhiteSpace c then none
  else if [0xA, 0xB, 0xC, 0xD, 0x85, 0x2028, 0x2029].contains c then some .endOfLine
  else if db.isDefaultIgnorableCodePoint c then some .ignorable
  else some .horizontal

variable {db}

theorem isIdentifier_cons (db : Database) (c : Nat) (text : List Nat) : db.isIdentifier (c :: text) = (db.isXidStart c && text.all db.isXidContinue) := by
  have h : ∀ text, isIdentifierAfter db.isXidContinue (fun _ => false) false text = text.all db.isXidContinue := by
    intro text
    induction text with
    | nil => rfl
    | cons d text ih =>
      rw [List.all_cons, ← ih]
      show (match db.isXidContinue d, false, false with | true, _, _ => _ | false, false, true => _ | false, _, _ => false) = _
      cases db.isXidContinue d <;> rfl
  rw [isIdentifier, isIdentifierWith, h]

/-! ## Decompositions of identifiers (§5.1.3) -/

/-- The classes whose code points can begin an identifier, each as a bit. What is checked of the mappings of a version asks for a class once and for these sets after that, which costs the kernel half of what the properties do. -/
def xidStarts : Nat := Gen.isXidStartOfClass.bits (Nat.beq · 1)

/-- The classes whose code points can go on with an identifier. -/
def xidContinues : Nat := Gen.isXidContinueOfClass.bits (Nat.beq · 1)

theorem xid_is_shaped : (Gen.isXidStartOfClass.isShaped = true ∧ Gen.isXidStartOfClass.half = 4096) ∧ Gen.isXidContinueOfClass.isShaped = true ∧ Gen.isXidContinueOfClass.half = 4096 := by decide +kernel

theorem isIn_bits (db : Database) {t : Table} (h : t.isShaped = true ∧ t.half = 4096) (p : Nat → Bool) (c : Nat) : isIn (t.bits p) (db.classOf c) = p (t.get (db.classOf c)) := by
  have hk : db.classOf c < 2 * 4096 := db.classOf_lt c
  rw [isIn_eq, Table.testBit_bits h.1, h.2, decide_eq_true hk, Bool.true_and]

theorem isIn_xidStarts (db : Database) (c : Nat) : isIn xidStarts (db.classOf c) = db.isXidStart c := db.isIn_bits xid_is_shaped.1 ..

theorem isIn_xidContinues (db : Database) (c : Nat) : isIn xidContinues (db.classOf c) = db.isXidContinue c := db.isIn_bits xid_is_shaped.2 ..

/-- What is checked of the classes: an identifier can go on with whatever it can begin with, and what it can begin with is a starter. -/
theorem classes_of_identifiers : isWithin xidStarts xidContinues = true ∧ isWithin xidStarts (Gen.canonicalCombiningClassOfClass.bits (Nat.beq · 0)) = true := by decide +kernel

theorem of_isXidStart {c : Nat} (h : db.isXidStart c = true) : db.isXidContinue c = true ∧ db.isStarter c = true := by
  rw [← isIn_xidStarts, isIn_eq] at h
  have h1 := of_isWithin classes_of_identifiers.1 h
  have h2 := of_isWithin classes_of_identifiers.2 h
  rw [← isIn_eq] at h1 h2
  rw [isIn_xidContinues] at h1
  rw [db.isIn_bits ⟨marks_are_canonical.1, rfl⟩] at h2
  exact ⟨h1, h2⟩

/-- What is checked of a mapping: where its character can be in an identifier, all of its characters can, and where it can be the first one, so can theirs. By the canonical mappings that is so in both directions. -/
def mappingKeepsIdentifiers (db : Database) (c : Nat) (text : List Nat) (isBoth : Bool) : Bool :=
  (!db.isXidContinue c || text.all db.isXidContinue) && (!db.isXidStart c || text.head?.any db.isXidStart) &&
    (!isBoth || ((!text.all db.isXidContinue || db.isXidContinue c) && (!text.head?.any db.isXidStart || db.isXidStart c)))

/-- What is checked of each decomposition mapping. -/
def decompositionKeepsIdentifiers (db : Database) (c n : Nat) : Bool := mappingKeepsIdentifiers db c (textOf n) !(isCompatibilityType (Gen.decompositionTypeOfClass.get (db.classOf c)))

/-- `mappingKeepsIdentifiers` by the class of the character and the sets of classes. -/
def mappingKeepsIn (db : Database) (starts continues k : Nat) (text : List Nat) (isBoth : Bool) : Bool :=
  (!isIn continues k || text.all fun d => isIn continues (db.classOf d)) && (!isIn starts k || text.head?.any fun d => isIn starts (db.classOf d)) &&
    (!isBoth || ((!(text.all fun d => isIn continues (db.classOf d)) || isIn continues k) && (!(text.head?.any fun d => isIn starts (db.classOf d)) || isIn starts k)))

theorem mappingKeepsIn_eq (db : Database) (c : Nat) (text : List Nat) (isBoth : Bool) :
    db.mappingKeepsIn xidStarts xidContinues (db.classOf c) text isBoth = mappingKeepsIdentifiers db c text isBoth := by
  simp only [mappingKeepsIn, mappingKeepsIdentifiers, isIn_xidStarts, isIn_xidContinues]

/-- What is checked of all decomposition mappings of a version. -/
def decompositionsKeepIdentifiers (db : Database) : Bool :=
  withNumber xidStarts fun starts => withNumber xidContinues fun continues => withNumber (Gen.decompositionTypeOfClass.bits isCompatibilityType) fun others =>
    db.decompositionMappingTable.check fun c n => withNumber (db.classOf c) fun k => db.mappingKeepsIn starts continues k (textOf n) !(isIn others k)

theorem all_decompositions_keep_identifiers : ∀ db ∈ editions, db.decompositionsKeepIdentifiers = true := of_editions (by decide +kernel) (by decide +kernel)

theorem decompositions_keep_identifiers (db : Database) (h : db ∈ editions) : db.decompositionMappingTable.check db.decompositionKeepsIdentifiers = true := by
  rw [← all_decompositions_keep_identifiers db h]
  simp only [decompositionsKeepIdentifiers, withNumber_eq]
  congr 1
  funext c n
  rw [mappingKeepsIn_eq, db.isIn_bits ⟨marks_are_canonical.2.1, rfl⟩]; rfl

/-- What is checked of Hangul: each syllable and each of the jamo that syllables are made of can begin an identifier, but for the vowels and the trailing consonants, which can too. -/
def hangulIsXid (db : Database) : Bool := isWithin (Nat.lor syllables (Nat.lor (rangePoints 0x1100 19) (Nat.lor (rangePoints 0x1161 21) (rangePoints 0x11A8 27)))) (db.classesTable.within (Gen.isXidStartOfClass.bits (Nat.beq · 1)))

theorem hangul_is_xid : ∀ db ∈ editions, db.hangulIsXid = true := by decide +kernel

theorem isXidStart_hangul (h : db ∈ editions) {c : Nat}
    (hc : (Hangul.mapping? c).isSome = true ∨ (0x1100 ≤ c ∧ c - 0x1100 < 19) ∨ (0x1161 ≤ c ∧ c - 0x1161 < 21) ∨ (0x11A8 ≤ c ∧ c - 0x11A8 < 27)) : db.isXidStart c = true := by
  have hx := xid_is_shaped.1
  have hs := sets_are_quick db h
  simp only [setsAreQuick, Bool.and_eq_true] at hs
  obtain ⟨hh, hz, _⟩ := shapes_of_editions db h
  have := of_isWithin (hangul_is_xid db h) (i := c) (by
    simp only [testBit_lor, testBit_syllables, testBit_from, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]; exact hc)
  rw [testBit_points hs.1.1 hh hz hx, Bool.and_eq_true] at this
  exact this.2

theorem mapping?_ne_nil (h : db ∈ editions) {k : Bool} {c : Nat} : db.mapping? k c ≠ some [] := by
  intro hm
  rw [mapping?] at hm
  split at hm
  · next hh => obtain ⟨i, _, _, ⟨_, he⟩ | ⟨_, he⟩⟩ := Hangul.mapping?_iff.1 (hh.trans hm) <;> cases he
  · have h0 : db.decompositionMappingTable.get c ≠ 0 := fun h0 => by rw [sequence_eq_none h0] at hm; cases hm
    have ht : textOf (db.decompositionMappingTable.get c) = [] := by
      rw [sequence_eq h0] at hm; dsimp only at hm; split at hm
      · exact Option.some.inj hm
      · cases hm
    have hr := mappings_are_right db h
    simp only [mappingsAreRight, Bool.and_eq_true] at hr
    have := Table.check_spec hr.1.1 hr.1.2 hr.2 h0
    rw [ht] at this; cases this

theorem decomposeWith_ne_nil (h : db ∈ editions) (k : Bool) : ∀ (depth c : Nat), db.decomposeWith k depth c ≠ []
  | 0, _ => by rw [decomposeWith]; exact List.cons_ne_nil _ _
  | depth + 1, c => by
    rw [decomposeWith]
    cases hm : db.mapping? k c with
    | none => exact List.cons_ne_nil _ _
    | some text =>
      cases text with
      | nil => exact absurd hm (mapping?_ne_nil h)
      | cons d text => intro he; dsimp only at he; rw [List.flatMap_cons] at he; exact decomposeWith_ne_nil h k depth d (List.append_eq_nil_iff.1 he).1

theorem isCompatibilityType_of_applied {n : Nat} (h : (DecompositionType.ofNat n).isApplied false = true) : isCompatibilityType n = false := by
  unfold isCompatibilityType
  revert h
  cases DecompositionType.ofNat n <;> simp [DecompositionType.isApplied]

/-- A mapping keeps what can begin an identifier, and what can go on with one; a canonical one in both directions. -/
theorem mapping_keeps (h : db ∈ editions) {k : Bool} {c : Nat} {text : List Nat} (hm : db.mapping? k c = some text) :
    (db.isXidContinue c = true → text.all db.isXidContinue = true) ∧ (db.isXidStart c = true → text.head?.any db.isXidStart = true) ∧
      (k = false → (text.all db.isXidContinue = true → db.isXidContinue c = true) ∧ (text.head?.any db.isXidStart = true → db.isXidStart c = true)) := by
  have hm0 := hm
  rw [mapping?] at hm
  split at hm
  · next hh =>
    cases hm
    have hc := isXidStart_hangul h (c := c) (.inl (by rw [hh]; rfl))
    obtain ⟨i, rfl, hi, ⟨_, rfl⟩ | ⟨h0, rfl⟩⟩ := Hangul.mapping?_iff.1 hh
    · have h1 := isXidStart_hangul h (c := 0x1100 + i / 588) (.inr (.inl (by omega)))
      have h2 := isXidStart_hangul h (c := 0x1161 + i % 588 / 28) (.inr (.inr (.inl (by omega))))
      simp [hc, h1, (of_isXidStart hc).1, (of_isXidStart h1).1, (of_isXidStart h2).1]
    · have h1 := isXidStart_hangul h (c := 0xAC00 + i / 28 * 28) (.inl (Option.isSome_iff_exists.2 ⟨_, Hangul.mapping?_iff.2 ⟨i / 28 * 28, rfl, by omega, .inl ⟨by omega, rfl⟩⟩⟩))
      have h2 := isXidStart_hangul h (c := 0x11A7 + i % 28) (.inr (.inr (.inr (by omega))))
      simp [hc, h1, (of_isXidStart hc).1, (of_isXidStart h1).1, (of_isXidStart h2).1]
  · have h0 : db.decompositionMappingTable.get c ≠ 0 := fun h0 => by rw [sequence_eq_none h0] at hm; cases hm
    have ht : textOf (db.decompositionMappingTable.get c) = text := by rw [sequence_eq h0] at hm; dsimp only at hm; split at hm <;> cases hm; rfl
    have hr := mappings_are_right db h
    simp only [mappingsAreRight, Bool.and_eq_true] at hr
    have := Table.check_spec hr.1.1 hr.1.2 (decompositions_keep_identifiers db h) h0
    rw [decompositionKeepsIdentifiers, ht] at this
    simp only [mappingKeepsIdentifiers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_not] at this
    refine ⟨fun hc => (this.1.1).resolve_left (by rw [hc]; simp), fun hc => (this.1.2).resolve_left (by rw [hc]; simp), fun hk => ?_⟩
    subst hk
    have hcan : isCompatibilityType (Gen.decompositionTypeOfClass.get (db.classOf c)) = false := by
      rw [sequence_eq h0] at hm
      dsimp only at hm
      split at hm
      · next hi => exact isCompatibilityType_of_applied hi
      · cases hm
    have h2 := this.2.resolve_left (by rw [hcan]; decide)
    exact ⟨fun hc => h2.1.resolve_left (by rw [hc]; decide), fun hc => h2.2.resolve_left (by rw [hc]; decide)⟩

/-- What a mapping keeps its full decomposition keeps. -/
theorem decompose_keeps (h : db ∈ editions) (k : Bool) : ∀ (depth : Nat) (c : Nat),
    (db.isXidContinue c = true → (db.decomposeWith k depth c).all db.isXidContinue = true) ∧ (db.isXidStart c = true → (db.decomposeWith k depth c).head?.any db.isXidStart = true) ∧
      (k = false → ((db.decomposeWith k depth c).all db.isXidContinue = true → db.isXidContinue c = true) ∧ ((db.decomposeWith k depth c).head?.any db.isXidStart = true → db.isXidStart c = true))
  | 0, c => by simp [decomposeWith]
  | depth + 1, c => by
    rw [decomposeWith]
    cases hm : db.mapping? k c with
    | none => simp
    | some text =>
      obtain ⟨h1, h2, h3⟩ := mapping_keeps h hm
      have ih := decompose_keeps h k depth
      -- The first character of what a text is decomposed to is the first one of what its first character is.
      have hhead : (text.flatMap (db.decomposeWith k depth)).head?.any db.isXidStart = text.head?.any fun d => (db.decomposeWith k depth d).head?.any db.isXidStart := by
        cases text with
        | nil => rfl
        | cons d text =>
          have hne : db.decomposeWith k depth d ≠ [] := by
            intro he
            have := (editions_are_normalizing h).length_le k [d]
            cases depth with
            | zero => cases he
            | succ depth =>
              -- No mapping is empty.
              exact decomposeWith_ne_nil h k _ d he
          rw [List.flatMap_cons]
          cases he : db.decomposeWith k depth d with
          | nil => exact absurd he hne
          | cons x xs => simp [he]
      dsimp only
      rw [hhead]
      simp only [List.all_flatMap]
      refine ⟨fun hc => ?_, fun hc => ?_, fun hk => ⟨fun hc => ?_, fun hc => ?_⟩⟩
      · exact List.all_eq_true.2 fun d hd => (ih d).1 (List.all_eq_true.1 (h1 hc) d hd)
      · have := h2 hc
        cases text with
        | nil => cases this
        | cons d text => exact (ih d).2.1 this
      · exact (h3 hk).1 (List.all_eq_true.2 fun d hd => ((ih d).2.2 hk).1 (List.all_eq_true.1 hc d hd))
      · refine (h3 hk).2 ?_
        cases text with
        | nil => cases hc
        | cons d text => exact ((ih d).2.2 hk).2 hc

theorem isXidContinue_decompose (h : db ∈ editions) {k : Bool} {c : Nat} (hc : db.isXidContinue c = true) : ∀ d ∈ db.decompose k c, db.isXidContinue d = true :=
  List.all_eq_true.1 ((decompose_keeps h k depths c).1 hc)

theorem all_decomposition (h : db ∈ editions) {k : Bool} {text : List Nat} (ht : text.all db.isXidContinue = true) : (db.decomposition k text).all db.isXidContinue = true := by
  refine List.all_eq_true.2 fun d hd => ?_
  obtain ⟨c, hc, hd⟩ := List.mem_flatMap.1 ((db.mem_order).1 hd)
  exact isXidContinue_decompose h (List.all_eq_true.1 ht c hc) d hd

theorem all_of_decomposition (h : db ∈ editions) {text : List Nat} (ht : (db.decomposition false text).all db.isXidContinue = true) : text.all db.isXidContinue = true := by
  refine List.all_eq_true.2 fun c hc => ((decompose_keeps h false depths c).2.2 rfl).1 (List.all_eq_true.2 fun d hd => ?_)
  exact List.all_eq_true.1 ht d ((db.mem_order).2 (List.mem_flatMap.2 ⟨c, hc, hd⟩))

/-- The first character of a decomposition, when it is a starter, is that of the decomposition of the first character: the ordering moves nothing before it. -/
theorem head_decomposition (h : db ∈ editions) (k : Bool) {c : Nat} {text : List Nat} (hs : db.isXidStart c = true ∨ ∃ x xs, db.decomposition k (c :: text) = x :: xs ∧ db.isXidStart x = true) :
    (db.decomposition k (c :: text)).head? = (db.decompose k c).head? := by
  have hne := decomposeWith_ne_nil h k depths c
  rw [decomposition, List.flatMap_cons]
  cases hd : db.decompose k c with
  | nil => exact absurd hd hne
  | cons x xs =>
    rw [List.cons_append, order]
    have hx : db.isStarter x = true ∨ db.isStarter x = false := by cases db.isStarter x <;> simp
    rcases hx with hx | hx
    · cases db.order (xs ++ text.flatMap (db.decompose k)) with
      | nil => rfl
      | cons y ys => rw [insert, isReorderable_starter hx]; rfl
    · exfalso
      rcases hs with hs | ⟨y, ys, hy, hys⟩
      · have := (decompose_keeps h k depths c).2.1 hs
        rw [show db.decomposeWith k depths c = x :: xs from hd] at this
        rw [(of_isXidStart this).2] at hx; cases hx
      · -- A mark at the beginning stays before every starter.
        have hm : ∀ l : List Nat, ∃ z zs, db.insert x l = z :: zs ∧ db.isStarter z = false := by
          intro l
          cases l with
          | nil => exact ⟨x, [], rfl, hx⟩
          | cons a l =>
            rw [insert]
            cases hr : db.isReorderable x a with
            | true => exact ⟨a, _, rfl, by rw [Bool.eq_false_iff]; intro ha; rw [isReorderable_before ha] at hr; cases hr⟩
            | false => exact ⟨x, _, rfl, hx⟩
        obtain ⟨z, zs, hz, hzs⟩ := hm (db.order (xs ++ text.flatMap (db.decompose k)))
        rw [decomposition, List.flatMap_cons, hd, List.cons_append, order, hz] at hy
        cases hy
        rw [(of_isXidStart hys).2] at hzs; cases hzs

theorem isIdentifier_decomposition (h : db ∈ editions) (k : Bool) {text : List Nat} (ht : db.isIdentifier text = true) : db.isIdentifier (db.decomposition k text) = true := by
  cases text with
  | nil => cases ht
  | cons c text =>
    rw [isIdentifier_cons, Bool.and_eq_true] at ht
    have hall : (db.decomposition k (c :: text)).all db.isXidContinue = true := all_decomposition h (by rw [List.all_cons, (of_isXidStart ht.1).1, ht.2]; rfl)
    have hhead := head_decomposition h k (c := c) (text := text) (.inl ht.1)
    have hc := (decompose_keeps h k depths c).2.1 ht.1
    rw [show db.decomposeWith k depths c = db.decompose k c from rfl, ← hhead] at hc
    cases hd : db.decomposition k (c :: text) with
    | nil => rw [hd] at hc; cases hc
    | cons x xs =>
      rw [hd] at hc hall
      rw [isIdentifier_cons, show db.isXidStart x = true from hc]
      rw [List.all_cons, Bool.and_eq_true] at hall
      exact hall.2

theorem isIdentifier_of_decomposition (h : db ∈ editions) {text : List Nat} (ht : db.isIdentifier (db.decomposition false text) = true) : db.isIdentifier text = true := by
  cases text with
  | nil => cases ht
  | cons c text =>
    cases hd : db.decomposition false (c :: text) with
    | nil => rw [hd] at ht; cases ht
    | cons x xs =>
      rw [hd, isIdentifier_cons, Bool.and_eq_true] at ht
      have hall : (db.decomposition false (c :: text)).all db.isXidContinue = true := by rw [hd, List.all_cons, (of_isXidStart ht.1).1, ht.2]; rfl
      have h1 := all_of_decomposition h hall
      have hhead := head_decomposition h false (c := c) (text := text) (.inr ⟨x, xs, hd, ht.1⟩)
      have hc := ((decompose_keeps h false depths c).2.2 rfl).2 (by rw [show db.decomposeWith false depths c = db.decompose false c from rfl, ← hhead, hd]; exact ht.1)
      rw [List.all_cons, Bool.and_eq_true] at h1
      rw [isIdentifier_cons, hc, h1.2]; rfl

/-! ## Every form of an identifier is one (§5.1.3) -/

/-- spec 061 FR12: UAX #31 §5.1.3/prose-1 and §5.1.3/table-1: each of the four normalization forms of an identifier is an identifier. [UAX #31: 5.1.3/prose-1/1, 2] -/
theorem isIdentifier_normalize (h : db ∈ editions) (form : Form) {text : List Nat} (ht : db.isIdentifier text = true) : db.isIdentifier (db.normalize form text) = true := by
  refine isIdentifier_of_decomposition h ?_
  rw [(editions_are_normalizing h).decomposition_normalize false form, Bool.false_or]
  exact isIdentifier_decomposition h _ ht

/-- spec 061 FR12: UAX #31 §5.1.3/prose-6, §5.1.3/table-3, the first row, and §5.1.3/prose-11: a text whose NFC or NFD is an identifier is one, and the other way round. [UAX #31: 2.1/requirement-1/2; 5.1.3/prose-11/1, 2; explains: 2.1/requirement-1/3] -/
theorem isIdentifier_normalize_iff (h : db ∈ editions) {form : Form} (hf : form.isCompatible = false) (text : List Nat) : db.isIdentifier (db.normalize form text) = db.isIdentifier text := by
  rw [Bool.eq_iff_iff]
  refine ⟨fun hn => ?_, isIdentifier_normalize h form⟩
  have := isIdentifier_decomposition h false hn
  rw [(editions_are_normalizing h).decomposition_normalize false form, Bool.false_or, hf] at this
  exact isIdentifier_of_decomposition h this

/-! ## Case (§5.1.3) -/

/-- What is checked of a table of mappings: where its character can be in an identifier, all of its mapping can, and where it can be the first one, so can the first one of its mapping. -/
def caseTableKeeps (db : Database) (t : Table) : Bool :=
  Nat.blt 0 t.digits && t.root.hasLeaves t.digits (Nat.mul 2 t.half) && t.check fun c n => mappingKeepsIdentifiers db c (textOf n) false && !(textOf n).isEmpty

/-- What is checked of the three mappings of case, and of those with a condition. -/
def casesKeepIdentifiers (db : Database) : Bool :=
  db.caseTableKeeps db.lowercaseMappingTable && db.caseTableKeeps db.uppercaseMappingTable && db.caseTableKeeps db.caseFoldingTable &&
    db.specialCases.all fun s => [s.lower, s.upper].all fun text => mappingKeepsIdentifiers db s.point text false

/-- `casesKeepIdentifiers` by sets of classes. -/
def casesKeepIn (db : Database) : Bool :=
  withNumber xidStarts fun starts => withNumber xidContinues fun continues =>
    ([db.lowercaseMappingTable, db.uppercaseMappingTable, db.caseFoldingTable].all fun t => Nat.blt 0 t.digits && t.root.hasLeaves t.digits (Nat.mul 2 t.half) &&
      t.check fun c n => withNumber (db.classOf c) fun k => db.mappingKeepsIn starts continues k (textOf n) false && !(textOf n).isEmpty) &&
    db.specialCases.all fun s => [s.lower, s.upper].all fun text => mappingKeepsIdentifiers db s.point text false

set_option maxRecDepth 8000 in
theorem cases_keep_in : ∀ db ∈ editions, db.casesKeepIn = true := of_editions (by decide +kernel) (by decide +kernel)

theorem cases_keep_identifiers (db : Database) (h : db ∈ editions) : db.casesKeepIdentifiers = true := by
  have := cases_keep_in db h
  simp only [casesKeepIn, withNumber_eq, mappingKeepsIn_eq, List.all_cons, List.all_nil, Bool.and_true] at this
  simpa only [casesKeepIdentifiers, caseTableKeeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc] using this

/-- What of a mapping each character of an identifier keeps. -/
def Keeps (db : Database) (c : Nat) (text : List Nat) : Prop := (db.isXidContinue c = true → text.all db.isXidContinue = true) ∧ (db.isXidStart c = true → text.head?.any db.isXidStart = true)

theorem keeps_of_check {c : Nat} {text : List Nat} (h : mappingKeepsIdentifiers db c text false = true) : db.Keeps c text := by
  simp only [mappingKeepsIdentifiers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_false, Bool.true_or, and_true] at h
  exact ⟨fun hc => h.1.resolve_left (by rw [hc]; simp), fun hc => h.2.resolve_left (by rw [hc]; simp)⟩

theorem keeps_self (db : Database) (c : Nat) : db.Keeps c [c] := by simp [Keeps]

theorem keeps_sequence {t : Table} (ht : db.caseTableKeeps t = true) (c : Nat) : db.Keeps c ((t.sequence Gen.sequences c).getD [c]) := by
  simp only [caseTableKeeps, Bool.and_eq_true] at ht
  by_cases h0 : t.get c = 0
  · have : t.sequence Gen.sequences c = none := by unfold Table.sequence; split <;> simp_all
    rw [this]; exact keeps_self db c
  · have hc := Table.check_spec ht.1.1 ht.1.2 ht.2 h0
    rw [Bool.and_eq_true] at hc
    have : t.sequence Gen.sequences c = some (textOf (t.get c)) := by
      unfold Table.sequence textOf
      split
      · next h => exact absurd h h0
      · split <;> next hb => simp only [hb]
    rw [this]; exact keeps_of_check hc.1

theorem keeps_mapped (h : db ∈ editions) {to : LetterCase} (ht : to ≠ .title) (before : List Nat) (c : Nat) (after : List Nat) : db.Keeps c (db.mapped to none before c after) := by
  have hk := cases_keep_identifiers db h
  simp only [casesKeepIdentifiers, Bool.and_eq_true] at hk
  rw [mapped]
  split
  · next s hs =>
    have hmem := List.mem_of_find?_eq_some hs
    have hp := List.find?_some hs
    simp only [Bool.and_eq_true] at hp
    have hc := Nat.eq_of_beq_eq_true hp.1.1
    have := List.all_eq_true.1 hk.2 s hmem
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at this
    cases to with
    | lower => exact hc ▸ keeps_of_check this.1
    | upper => exact hc ▸ keeps_of_check this.2
    | title => exact absurd rfl ht
  · cases to with
    | lower => exact keeps_sequence hk.1.1.1 c
    | upper => exact keeps_sequence hk.1.1.2 c
    | title => exact absurd rfl ht

/-- What keeps of each character what an identifier needs makes an identifier of one. -/
theorem isIdentifier_of_keeps {c : Nat} {first rest : List Nat} {text : List Nat} (hf : db.Keeps c first) (hr : text.all db.isXidContinue = true → rest.all db.isXidContinue = true)
    (ht : db.isIdentifier (c :: text) = true) : db.isIdentifier (first ++ rest) = true := by
  rw [isIdentifier_cons, Bool.and_eq_true] at ht
  have h1 := hf.1 (of_isXidStart ht.1).1
  have h2 := hf.2 ht.1
  cases first with
  | nil => cases h2
  | cons x xs =>
    rw [List.all_cons, Bool.and_eq_true] at h1
    rw [List.cons_append, isIdentifier_cons, show db.isXidStart x = true from h2, List.all_append, h1.2, hr ht.2]; rfl

theorem all_convertAfter (h : db ∈ editions) {to : LetterCase} (ht : to ≠ .title) (before text : List Nat) (hx : text.all db.isXidContinue = true) :
    (db.convertAfter to none before text).all db.isXidContinue = true := by
  induction text generalizing before with
  | nil => rfl
  | cons c text ih =>
    rw [List.all_cons, Bool.and_eq_true] at hx
    rw [convertAfter, List.all_append, (keeps_mapped h ht before c text).1 hx.1, ih _ hx.2]; rfl

/-- spec 061 FR12: UAX #31 §5.1.3/prose-3 and §5.1.3/table-2: the lower case of an identifier is one. [UAX #31: 5.1.3/prose-3/1, 2] -/
theorem isIdentifier_toLowercase (h : db ∈ editions) {text : List Nat} (ht : db.isIdentifier text = true) : db.isIdentifier (db.toLowercase text) = true := by
  cases text with
  | nil => cases ht
  | cons c text => exact isIdentifier_of_keeps (keeps_mapped h (by decide) [] c text) (all_convertAfter h (by decide) [c] text) ht

/-- spec 061 FR12: UAX #31 §5.1.3/prose-3 and §5.1.3/table-2: and so is its upper case. [UAX #31: 5.1.3/prose-3/1, 2] -/
theorem isIdentifier_toUppercase (h : db ∈ editions) {text : List Nat} (ht : db.isIdentifier text = true) : db.isIdentifier (db.toUppercase text) = true := by
  cases text with
  | nil => cases ht
  | cons c text => exact isIdentifier_of_keeps (keeps_mapped h (by decide) [] c text) (all_convertAfter h (by decide) [c] text) ht

/-- spec 061 FR12: UAX #31 §5.1.3/prose-3 and §5.1.3/table-2: and its folding. [UAX #31: 5.1.3/prose-3/1, 2] -/
theorem isIdentifier_toCasefold (h : db ∈ editions) {text : List Nat} (ht : db.isIdentifier text = true) : db.isIdentifier (db.toCasefold text) = true := by
  have hk := cases_keep_identifiers db h
  simp only [casesKeepIdentifiers, Bool.and_eq_true] at hk
  have one (c : Nat) : db.Keeps c (db.folding false c) := keeps_sequence hk.1.2 c
  cases text with
  | nil => cases ht
  | cons c text =>
    rw [toCasefold, List.flatMap_cons]
    exact isIdentifier_of_keeps (one c) (fun hx => by
      rw [List.all_flatMap]; exact List.all_eq_true.2 fun d hd => (one d).1 (List.all_eq_true.1 hx d hd)) ht

end Unicode.Database
